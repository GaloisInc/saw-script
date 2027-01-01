#include <stdint.h>

uint32_t next (uint32_t x) {
    return x + 1;
};

void increment (uint16_t *x, uint16_t y) {
    *x += y;
};

struct pair {
    uint16_t *first;
    uint32_t second;
};

uint16_t get_first (struct pair *t) {
    return *(t->first);
}

void set_first (struct pair *t, uint16_t x) {
    *(t->first) = x;
}
