# Spielman linear-time encodable and decodable codes

There are asymptotically good binary error-correcting codes that can be both encoded and decoded from a constant fraction of errors in linear time.

**Theorem (Spielman, 1996).** There are constants $R > 0$ and $\delta > 0$, an infinite set of lengths $n$, and an explicit family of binary linear codes $C_n \subseteq \{0,1\}^n$ of rate at least $R$ and relative minimum distance at least $2\delta$, such that encoding a message, and decoding any received word at Hamming distance strictly less than $\delta n$ from a codeword to that codeword, can each be performed in $O(n)$ time on a random-access machine with unit-cost operations on words of $O(\log n)$ bits, and by uniform Boolean circuits of size $O(n)$ and depth $O(\log n)$. (Distance at least $2\delta n$ makes the codeword within distance less than $\delta n$ unique.)

## Expansion

Build an error-reduction code from an unbalanced expander: check bits are XORs of neighboring message bits, and a parallel flip algorithm reduces the number of errors in the message bits by a constant factor in linear time provided the number of errors in check bits is small. Recursively combine error-reduction codes of geometrically decreasing lengths with a constant-size good code at the bottom, in a structure resembling a superconcentrator, so that encoding and decoding costs form a geometric series summing to $O(n)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Unbalanced bipartite expanders with unique-neighbor expansion.
- Error-reduction codes and the parallel flip decoder.
- Recursive (superconcentrator-like) code composition.

## Depends on

- [Expander code distance](../expander-code-distance.md)
- [Sipser-Spielman expander codes](../sipser-spielman-expander-codes.md)

## Proof depends on

- [Expander code distance](../expander-code-distance.md)
- [Sipser-Spielman expander codes](../sipser-spielman-expander-codes.md)
- [Distance delta(delta - lambda) and rate of bipartite Tanner codes](bipartite-tanner-code-distance-and-rate.md)
- [Gilbert–Varshamov bound](../bounds-on-code-size/exists-code-pow-le-card-mul-sum.md)

## Sources

- D. A. Spielman, "Linear-time encodable and decodable error-correcting codes", *IEEE Transactions on Information Theory* 42(6) (1996), 1723–1731, [doi:10.1109/18.556668](https://doi.org/10.1109/18.556668) (main theorem).
