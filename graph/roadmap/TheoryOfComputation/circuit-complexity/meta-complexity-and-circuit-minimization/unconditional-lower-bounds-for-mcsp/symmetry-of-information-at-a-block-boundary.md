# Symmetry of information at a block boundary

The proof of the MKTP collision lemma uses symmetry of information on a string $ar$, with a block $a$ of $v$ bits followed by an $(n-v)$-bit restriction string $r$. It needs a lower bound on the bitwise description length of $ar$ in terms of the description length of $r$ and the conditional description length of $a$ given $r$.

An expansion should specify how the fixed block boundary and the order of the two components enter this application of the chain rule for encoded pairs, and account for its $O(\log n)$ allowance in the bitwise machine convention.

## Depends on

- [Conditional bitwise description length](conditional-bitwise-description-length.md)

## Proof depends on

- [Kolmogorov–Levin chain rule for encoded pairs](plain-kolmogorov-chain-rule-for-pairs.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, Lemma 27 and the displayed inequality in the proof of Lemma 28.
- Alexander Shen, Vladimir A. Uspensky and Nikolay Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*, AMS, 2017, §§2.1–2.2, Theorem 21 (p. 37).
