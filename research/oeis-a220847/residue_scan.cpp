#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <vector>

// The index range is 1..limit, endpoints included. Unsigned overflow
// computes the actual Horner numerator modulo 2^64.
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::uint32_t limit = 0;
    const auto end = argv[1] + std::char_traits<char>::length(argv[1]);
    const auto result = std::from_chars(argv[1], end, limit);
    if (result.ec != std::errc{} || result.ptr != end || limit == 0) return 2;
    std::vector<std::uint64_t> residues(limit);
    for (std::uint64_t d = 1; d <= limit; ++d)
        for (std::uint64_t n = d; n <= limit; n += d)
            residues[n-1] = residues[n-1] * d + 1;
    std::sort(residues.begin(), residues.end());
    std::uint64_t repeated = 0;
    for (std::size_t i = 1; i < residues.size(); ++i)
        if (residues[i-1] == residues[i]) {
            ++repeated;
            std::cout << "shared residue: " << residues[i] << '\n';
        }
    std::cout << "positive inputs " << limit << ", repeated residues " << repeated << '\n';
}
