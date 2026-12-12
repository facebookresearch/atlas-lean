# Symmetry of information: a lower bound on the Kolmogorov complexity of a concatenation

For strings $y$ and $z$, let $K(y \mid z)$ be the conditional [Kolmogorov complexity](../../../kolmogorov-complexity/k.md) of $y$ given $z$, the length of a shortest description of $y$ for the universal machine given $z$ as auxiliary input.

**Theorem.** There is a constant $c_1$ such that for all strings $z$ and $y$

$$K(zy) \ge K(z) + K(y \mid z) - c_1 \log |zy|.$$

## Expansion

A good expansion fixes a conditional description method, defines $K(y \mid z)$ for it with the unconditional $K$ of the linked page, and proves the inequality as in Li and Vitányi, Section 2.8.

## Depends on

- [Kolmogorov complexity](../../../kolmogorov-complexity/k.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994; read in ECCC TR02-028 revision 1 (May 16, 2002), <https://eccc.weizmann.ac.il/report/2002/028/revision/1/>, whose numbering the locators follow: Section 4.2, the claim in the proof of Lemma 23 ("This claim immediately follows from [LV93], Section 2.8").
- M. Li and P. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*, Springer (1993), Section 2.8; cited by Allender et al. as [LV93]; not read.
