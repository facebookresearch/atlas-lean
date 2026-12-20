# Change in equation length during one phase

Consider one phase of basic `WordEqSat` on a satisfiable word equation. Write $m=|U|+|V|$ for the length at the beginning of the phase, $m'$ for the length at its end, and $n_v$ for the number of variable occurrences in the input equation. For choices implementing the compressions and attaining the estimate for the explicit letters of the equation,

$$
m' \le m-\frac{m-3n_v-4}{12}+6n_v.
$$

Cutting introduces at most two symbols per variable occurrence, counting a popped block as one symbol. Each of the two popping steps introduces at most two more per occurrence. The negative term counts the decrease in the number of original letters, not merely the letters taking part in compression.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [One phase of recompression](phase.md)

## Proof depends on

- [Compression of explicit equation letters in one phase](explicit-equation-letters-compressed-in-one-phase.md)
- [Cutting prefixes and suffixes makes blocks noncrossing](cutting-uncrosses-blocks.md)
- [Popping makes the selected pairs noncrossing](popping-uncrosses-pairs.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §3, proof of Lemma 9, the count of introduced symbols and the displayed inequality following Claim 1.
