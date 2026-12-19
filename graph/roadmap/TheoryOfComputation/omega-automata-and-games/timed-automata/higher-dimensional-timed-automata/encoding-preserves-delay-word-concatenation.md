# Encoding preserves delay-word concatenation

Let $u,v$ be finite delay words over the same alphabet, with nonnegative delays and with a possible final delay. Write $uv$ for their concatenation modulo addition of adjacent delays. For the encoding $i_1$ by instantaneous starts and terminations,

$$
i_1(uv)=i_1(u)\,i_1(v).
$$

The product on the right is concatenation of interval delay words: the first ends and the second begins at the empty interface. Either word may consist of a delay alone.

## Depends on

- [Encoding delay words as interval delay words](encoding-delay-words-as-interval-delay-words.md)

## Proof depends on

None.

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §6.1 (concatenation and the definition of $i_1$) and §8, proof of Theorem 55 (the concatenation identity).
