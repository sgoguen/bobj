/* What JavaScript calls.  Texts are returned in a buffer that stays valid
   until the next call. */
#include <lean/lean.h>
#include <emscripten.h>
#include <string.h>
#include <stdlib.h>
extern void lean_initialize_runtime_module(void);
extern lean_object* initialize_Bobj_Web(uint8_t builtin, lean_object*);
extern lean_object* bobj_web_init(uint32_t depth, uint32_t fuel, lean_object*);
extern lean_object* bobj_web_source(lean_object*, lean_object*);
extern lean_object* bobj_web_step(lean_object*);
static char* last = 0;
static void keep(const char* s){ free(last); last = strdup(s); }
static int ok(lean_object* r){
  if (lean_io_result_is_ok(r)) return 1;
  keep("the interpreter reported an internal error"); lean_io_result_show_error(r); return 0;
}
static int done(lean_object* r){ int k = ok(r); lean_dec_ref(r); return k; }
EMSCRIPTEN_KEEPALIVE int w_load(void){
  lean_initialize_runtime_module();
  int k = done(initialize_Bobj_Web(1, lean_io_mk_world()));
  lean_io_mark_end_initialization();
  return k;
}
/* how deep reductions may nest, and how many rewrites a command may do */
EMSCRIPTEN_KEEPALIVE int w_start(int depth, int fuel){ return done(bobj_web_init(depth, fuel, lean_io_mk_world())); }
EMSCRIPTEN_KEEPALIVE int w_source(const char* text){
  lean_object* r = bobj_web_source(lean_mk_string(text), lean_io_mk_world());
  int k = ok(r) ? (int)lean_unbox_uint32(lean_io_result_get_value(r)) : -1;
  lean_dec_ref(r); return k;
}
EMSCRIPTEN_KEEPALIVE const char* w_step(void){
  lean_object* r = bobj_web_step(lean_io_mk_world());
  if (ok(r)) keep(lean_string_cstr(lean_io_result_get_value(r)));
  lean_dec_ref(r); return last;
}
