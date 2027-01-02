(* The extracted interpreter for JavaScript: one function from text to text.
   The first letter says what to do. Texts cross as UTF-8. Everything that
   the page shows is computed in theories/Web.v. *)

open Bobj_core

type js
external text : string -> js = "caml_jsstring_of_string"
external string : js -> string = "caml_string_of_jsstring"
external wrap : (js -> js) -> js = "caml_js_wrap_callback"
external global : string -> js = "caml_js_expr"
external set : js -> js -> js -> unit = "caml_js_set"

(* There are no files here, and the output is part of the results. *)
let host =
  { h_read = (fun _ -> None); h_isDir = (fun _ -> false); h_list = (fun _ -> None);
    h_line = (fun _ -> None);
    h_clock = (fun _ -> Host.Big.of_float (1000. *. Unix.gettimeofday ()));
    h_emit = (fun n _ -> n + 1);
    h_floats = Host.float_functions }

let web = ref web0

let dispatch req =
  let body = String.sub req 1 (String.length req - 1) in
  match req.[0] with
  | 'I' ->
      (* start: how deep reductions may nest, how many rewrites there may be *)
      let w = Scanf.sscanf body "%d %d" (webInit host max_int) in
      (match w with Inl msg -> failwith msg | Inr w -> web := w; "")
  | 'T' ->
      (* a document: how many items are still valid *)
      let n, w = webSource body !web in
      web := w; string_of_int n
  | 'S' ->
      (* the next item as JSON, nothing at the end *)
      let s, w = webStep !web in
      web := w; s
  | _ -> failwith "unknown request"

let () =
  set (global "globalThis") (text "bobjDispatch")
    (wrap (fun x ->
       text (try dispatch (string x) with
             | Stack_overflow -> "!stack overflow"
             | e -> "!" ^ Printexc.to_string e)))
