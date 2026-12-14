# Counting the even and the odd elements of a finite set of natural numbers is a p-morphism to ℕ²

The map sending a finite set of natural numbers to the numbers of its even and of its odd elements is a p-morphism from the finite sets under union to the pairs of natural numbers with an interval-valued product.

Let $\mathcal P_{\mathrm{fin}}(\mathbb N)$ be the set of finite subsets of $\mathbb N$, read as the pair $(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup)$ with the operation $X \cdot Y = \{X \cup Y\}$. Let $\mathbb N^2$ carry the operation $\cdot : \mathbb N^2 \times \mathbb N^2 \to \mathcal P(\mathbb N^2)$ given by

$$
(m'', n'') \in (m, n) \cdot (m', n') \quad \text{iff} \quad \max\{m, m'\} \le m'' \le m + m' \ \text{ and } \ \max\{n, n'\} \le n'' \le n + n'.
$$

Let $2\mathbb N = \{2n : n \in \mathbb N\}$ and $2\mathbb N + 1 = \{2n + 1 : n \in \mathbb N\}$ be the even and the odd natural numbers. Then the map

$$
f : \mathcal P_{\mathrm{fin}}(\mathbb N) \to \mathbb N^2, \qquad f(X) = (|X \cap 2\mathbb N|, |X \cap (2\mathbb N + 1)|),
$$

is a [p-morphism](p-morphisms.md) from $(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup)$ to $(\mathbb N^2, \cdot)$.

## Remarks

The source states: "**Lemma 5.4.** *Let $(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup)$ be the semilattice of finite subsets of $\mathbb N$ under union, and let $(\mathbb N^2, \cdot)$ be the structure where $(m, n) \cdot (m', n') \ni (m'', n'')$ iff $\max\{m, m'\} \le m'' \le m + m'$, and $\max\{n, n'\} \le n'' \le n + n'$. Let $2\mathbb N = \{2n \mid n \in \mathbb N\}$ denote the even numbers and $2\mathbb N + 1 = \{2n + 1 \mid n \in \mathbb N\}$ the odd numbers. Then $f : (\mathcal P_{\mathrm{fin}}(\mathbb N), \cup) \to (\mathbb N^2, \cdot)$ given by $f(X) := (|X \cap 2\mathbb N|, |X \cap (2\mathbb N + 1)|)$ is a p-morphism.*" (p. 21), where a semilattice is read as a frame through "$x \cdot y \ni z$ iff $x \sqcup y = z$" (Remark 2.9, p. 7).

## Depends on

- [P-morphisms between sets with a set-valued binary operation](p-morphisms.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.2, Remark 2.9, p. 7; Section 5.2, Lemma 5.4 with its proof, pp. 21–22. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
