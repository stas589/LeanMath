#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// Bit d represents the outcome for the mover when trailing by d.
using Word = uint32_t;
struct Values { Word win, nonloss, reversedWin, reversedNonloss; };

Word reverse32(Word x) {
    x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u);
    x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u);
    x = ((x & 0x0f0f0f0fu) << 4) | ((x >> 4) & 0x0f0f0f0fu);
    return __builtin_bswap32(x);
}

// Reference evaluator works with absolute scores and named players.
int reference(Word set, int a, int b, bool first) {
    if (!set) return (a > b) - (a < b);
    int best = first ? -1 : 1;
    for (Word bits = set; bits; bits &= bits - 1) {
        Word pick = bits & -bits;
        int x = 1 + __builtin_ctz(pick);
        int aa = a + (first ? x : 0), bb = b + (first ? 0 : x);
        bool nextFirst = first ? aa < bb : bb >= aa;
        int value = reference(set ^ pick, aa, bb, nextFirst);
        best = first ? std::max(best, value) : std::min(best, value);
    }
    return best;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int n = std::atoi(argv[1]);
    if (n < 1 || n > 24) return 2;
    Word full = (1u << n) - 1;
    Word valid = (1u << (n+1)) - 1;
    std::vector<Values> dp(full+1);
    for (Word set=0; set<=full; ++set) {
        Word win=0, nonloss=(set == 0 ? 1u : 0u);
        for (Word bits=set; bits; bits &= bits-1) {
            Word pick=bits & -bits;
            int x=1+__builtin_ctz(pick);
            const Values& child=dp[set ^ pick];
            Word low=(1u << (x+1))-1;
            win |= ((child.win << x) & ~low) |
                   ((~child.reversedNonloss >> (31-x)) & low);
            nonloss |= ((child.nonloss << x) & ~low) |
                       ((~child.reversedWin >> (31-x)) & low);
        }
        win &= valid;
        nonloss &= valid;
        dp[set]={win,nonloss,reverse32(win),reverse32(nonloss)};
        if (n<=8) for (int d=0; d<=n; ++d) {
            int outcome=int((win>>d)&1u)+int((nonloss>>d)&1u)-1;
            if (reference(set,0,d,true)!=outcome) return 1;
        }
    }
    std::cout << "N=" << n << " openings (W/D/L): ";
    for (int x=1; x<=n; ++x) {
        auto child=dp[full ^ (1u<<(x-1))];
        std::cout << ((child.win>>x)&1u ? 'L' : (child.nonloss>>x)&1u ? 'D' : 'W');
    }
    std::cout << '\n';
}
