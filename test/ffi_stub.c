#include <caml/mlvalues.h>
/* opaque counter handle: the OCaml value itself is the handle */
value lg_counter_new(value v) { return v; }
value lg_counter_read(value v) { return v; }

#include <caml/alloc.h>
#include <caml/memory.h>
#include <string.h>
value lg_blob_copy(value data) {
  CAMLparam1(data);
  CAMLlocal1(copy);
  mlsize_t length = caml_string_length(data);
  copy = caml_alloc_string(length);
  memcpy(Bytes_val(copy), Bytes_val(data), length);
  CAMLreturn(copy);
}
