# Testing permanent circuits reduces many-one to ACIT

For an $n \times n$ matrix $X = (x_{i,j})_{i,j=1}^n$ of indeterminates over $\mathbb{Z}$ ($n \ge 1$), the permanent polynomial is

$$
\mathrm{Perm}_n(X) = \sum_{\sigma \in S_n} \prod_{i=1}^n x_{i, \sigma(i)}.
$$

Define the language

$$
\mathrm{ACP} = \{C \mid C \text{ is a division-free arithmetic circuit over } \mathbb{Z} \text{ computing } \mathrm{Perm}_n \text{ of } n \times n \text{ integer matrices}\},
$$

where a circuit $C$ on $n^2$ input variables ($n \ge 1$) is tested for computing $\mathrm{Perm}_n$, and circuits whose number of input variables is not a positive perfect square are excluded from $\mathrm{ACP}$. Then $\mathrm{ACP}$ is polynomial-time many-one reducible to $\mathrm{ACIT}$ over $\mathbb{Z}$.

## Depends on

- [Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)](polynomial-identity-testing-problems.md)
- [Permanent of a square matrix](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-permanents/the-unsigned-permutation-sum.md)
- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None beyond the first-row expansion of the permanent.

## Remarks

The source's claims beyond the statement above. Kabanets and Impagliazzo (§3.1, Corollary 3.4, p. 19 of the author's copy) deduce immediately that if $\mathrm{ACIT}$ over $\mathbb{Z}$ belongs to $\mathsf{NP}$ (respectively, $\mathsf{NSUBEXP}$), then $\mathrm{ACP}$ belongs to $\mathsf{NP}$ (respectively, $\mathsf{NSUBEXP}$); in Corollary 3.5 (p. 19) they deduce the division-free case of placing the graph of 0-1 Permanent in $\mathsf{NP}$ (respectively, $\mathsf{NSUBEXP}$). In Lemma 3.6 and Corollaries 3.7–3.8 (p. 20 of the author's copy), they state the analogous polynomial-time many-one reduction from $\mathrm{AFP}$ (arithmetic formulas computing $\mathrm{Perm}$) to $\mathrm{AFIT}$.

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.1, Definition 2.1, p. 9; §3.1, equations (3.1)–(3.2) and Lemma 3.3, pp. 18–19; Corollaries 3.4–3.5, p. 19; Lemma 3.6 and Corollaries 3.7–3.8, p. 20.
