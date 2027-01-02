(* Command line program for the extracted interpreter.

   Everything about BOBJ is in the extracted module [Bobj_core]; this file
   is the [host] record: files, standard input, the clock and the output. *)

open Bobj_core

let latin1_to_utf8 s =
  let b = Buffer.create (2 * String.length s) in
  String.iter (fun c -> Buffer.add_utf_8_uchar b (Uchar.of_char c)) s;
  Buffer.contents b

let read_file path =
  if Sys.file_exists path && not (Sys.is_directory path) then
    try
      let ic = open_in_bin path in
      let text = really_input_string ic (in_channel_length ic) in
      close_in ic;
      Some (if String.is_valid_utf_8 text then text else latin1_to_utf8 text)
    with Sys_error _ | End_of_file -> None
  else None

(* A line of standard input with its end, if it has one. *)
let read_line () =
  let b = Buffer.create 80 in
  let rec go () =
    match input_char stdin with
    | '\n' -> Buffer.add_char b '\n'
    | c -> Buffer.add_char b c; go ()
    | exception End_of_file -> () in
  go ();
  if Buffer.length b = 0 then None else Some (Buffer.contents b)

let host =
  { h_read = read_file;
    h_isDir = (fun p -> Sys.file_exists p && Sys.is_directory p);
    h_list = (fun p -> try Some (Array.to_list (Sys.readdir p)) with Sys_error _ -> None);
    h_line = (fun _ -> read_line ());
    h_clock = (fun _ -> Host.Big.of_float (1000. *. Unix.gettimeofday ()));
    h_emit = (fun n s -> print_string s; Stdlib.flush stdout; n + 1);
    h_floats = Host.float_functions }

let usage = "usage: bobj [FILE ...]
Runs the files, then reads commands from standard input; `in FILE` runs a file and `q` leaves."

(* Matching and reduction are recursive: run again with a larger stack. *)
let with_large_stack () =
  if Sys.getenv_opt "BOBJ_ROCQ_CHILD" = None then begin
    Unix.putenv "BOBJ_ROCQ_CHILD" "1";
    (* the stack of OCaml 5 is not the system's *)
    if Sys.getenv_opt "OCAMLRUNPARAM" = None then Unix.putenv "OCAMLRUNPARAM" "l=1G";
    let script =
      "ulimit -s unlimited 2>/dev/null || ulimit -s $(ulimit -H -s) 2>/dev/null; exec \"$0\" \"$@\"" in
    try
      Unix.execv "/bin/sh"
        (Array.append [| "/bin/sh"; "-c"; script; Sys.executable_name |]
           (Array.sub Sys.argv 1 (Array.length Sys.argv - 1)))
    with Unix.Unix_error _ -> ()
  end

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  if List.mem "--help" args then print_endline usage
  else begin
    with_large_stack ();
    let tty = Unix.isatty Unix.stdin in
    if tty then print_endline "BOBJ in Rocq. End commands with a period; `q` leaves.";
    match run host max_int 4000 (Sys.getcwd ()) args tty with
    | msg, _ -> if msg <> "" then prerr_endline msg
    | exception Stack_overflow -> prerr_endline "stack overflow"; exit 2
  end
