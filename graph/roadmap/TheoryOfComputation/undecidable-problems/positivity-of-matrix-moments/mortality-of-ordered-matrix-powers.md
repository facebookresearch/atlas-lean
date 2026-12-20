# Mortality of ordered powers of integer matrices is undecidable

For sufficiently large fixed $s$ and $d$, no algorithm decides the following problem. The input is a tuple $A_1,\ldots,A_d$ of $s\times s$ integer matrices. Do there exist nonnegative integers $n_1,\ldots,n_d$ such that

$$
A_1^{n_1} A_2^{n_2}\cdots A_d^{n_d}=0?
$$

The order of the factors is prescribed; it is the exponents that may be chosen, with a zero exponent giving the identity matrix.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of Hilbert's tenth problem over the natural numbers](../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)
- [Hadamard products of integer rational word series are rational](hadamard-product-of-integer-rational-word-series.md) (used to square each coefficient of the encoding series).
- [Characteristic series of regular languages are recognizable](../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/characteristic-series-and-regular-languages.md) (the characteristic series of the complement of $x_1^*\cdots x_k^*$, where $x_1,\ldots,x_k$ are the encoding letters).
- [Kleene–Schützenberger theorem for rational and recognizable series](../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/kleene-schutzenberger-theorem.md)

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, [*Positive moments forever: Undecidable and decidable cases*](https://doi.org/10.1016/j.laa.2025.05.015), Linear Algebra and its Applications 722 (2025), 255–275; [arXiv:2404.15053v2](https://arxiv.org/abs/2404.15053v2), §4.1, Problem 17 and Proposition 18 (the formulation for sufficiently large $s$ and $d$).
- P. Bell, V. Halava, T. Harju, J. Karhumäki and I. Potapov, [*Matrix equations and Hilbert's tenth problem*](https://doi.org/10.1142/S0218196708004925), International Journal of Algebra and Computation 18 (2008), 1231–1241; [authors' technical report](https://users.utu.fi/harju/articles/MatrixEquations.pdf), §2.2 (word series, Hadamard product and Theorem 1) and §§3–4 (Theorem 2 and its reduction via the series encoding a Diophantine equation).
