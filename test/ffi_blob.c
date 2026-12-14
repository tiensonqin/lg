#include <stddef.h>

int lg_byte_sum(int seed, const unsigned char *data, size_t length) {
  for (size_t i = 0; i < length; ++i) seed += data[i];
  return seed;
}
