/* Exercise each ordering through the generated public ABI. */
#include <assert.h>
#include <stdint.h>
#include <string.h>
#ifdef IPV6
#include "ipv6_reass.h"
#define INIT ipv6_reass_init
#define STEP ipv6_reass_step
#define MACHINE ipv6_reass_machine_t
#define FRAG IPV6_REASS_EV_REASS6_FRAG
#define CHECK IPV6_REASS_EV_REASS6_CHECK
#define OUT IPV6_REASS_MSG_REASSEMBLED
#define LEN 16
#else
#include "ipv4_reass.h"
#define INIT ipv4_reass_init
#define STEP ipv4_reass_step
#define MACHINE ipv4_reass_machine_t
#define FRAG IPV4_REASS_EV_REASS_FRAG
#define CHECK IPV4_REASS_EV_REASS_CHECK
#define OUT IPV4_REASS_MSG_REASSEMBLED
#define LEN 4
#endif

static int delivered;
static void receive(void *ctx, int message, const fsa_val_t *v, int count) {
    (void)ctx;
    if (message != OUT) return;
    assert(count == 5 && v[3].bytes.len == 32);
    for (int i = 0; i < 32; i++) assert(v[3].bytes.ptr[i] == i / 8 + 1);
    delivered++;
}

int main(void) {
    uint8_t src[LEN] = {1}, dst[LEN] = {2}, hdr[40] = {0}, payload[8];
    int runs = 0;
    for (unsigned order = 0; order < 256; order++) {
        unsigned mask = 0;
        for (int i = 0; i < 4; i++) mask |= 1U << ((order >> (2*i)) & 3);
        if (mask != 15) continue;
        MACHINE m;
        assert(INIT(&m) == FSA_OK);
        delivered = 0;
        for (int i = 0; i < 4; i++) {
            int k = (order >> (2*i)) & 3;
            memset(payload, k + 1, 8);
            fsa_val_t args[] = {fsa_val_bytes(src, LEN), fsa_val_bytes(dst, LEN),
                fsa_val_int(3), fsa_val_int(17), fsa_val_int(k*8), fsa_val_bool(k != 3),
                fsa_val_bytes(hdr, 40), fsa_val_bytes(payload, 8)};
            assert(STEP(&m, i, FRAG, args, 8, receive, NULL, NULL) == FSA_OK);
            assert(STEP(&m, i, CHECK, NULL, 0, receive, NULL, NULL) == FSA_OK);
        }
        assert(delivered == 1);
        ++runs;
    }
    assert(runs == 24);
    return 0;
}
