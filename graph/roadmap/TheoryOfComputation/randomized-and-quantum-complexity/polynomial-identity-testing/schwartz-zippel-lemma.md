# Schwartz–Zippel lemma

Let $R$ be a commutative integral domain with decidable equality, let $n \in \mathbb{N}$, let $p \in R[x_0, \dots, x_{n-1}]$ be a nonzero multivariate polynomial of total degree $\deg(p)$, and let $S \subseteq R$ be a finite subset. Then, in the nonnegative rationals $\mathbb{Q}_{\ge 0}$ with the convention $a / 0 = 0$,

$$
\frac{|\{f : \{0, \dots, n - 1\} \to S \mid p(f) = 0\}|}{|S|^n} \le \frac{\deg(p)}{|S|}.
$$

In the degenerate cases: when $S = \emptyset$ and $n > 0$, both sides equal $0 / 0 = 0$; when $n = 0$, $p$ is a nonzero constant with $\deg(p) = 0$ and the unique empty tuple is not a root of $p$, so the left-hand side is $0 / 1 = 0$ and the right-hand side is $0$ whether or not $S$ is empty.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`MvPolynomial.schwartz_zippel_totalDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean#L192-L194 "MvPolynomial.schwartz_zippel_totalDegree").
- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.4, Lemma 2.18, p. 15 (citing DeMillo and Lipton 1978, Schwartz 1980, and Zippel 1979 (not read; unverified)).
- A. Shpilka and A. Yehudayoff, "Arithmetic Circuits: A Survey of Recent Results and Open Questions", *Foundations and Trends in Theoretical Computer Science* 5(3–4) (2010), 207–388, <https://doi.org/10.1561/0400000039> (not read; unverified), read as the authors' copy dated 10 March 2011 (<https://www.cs.tau.ac.il/~shpilka/publications/SY10.pdf>), whose page numbers are used: §4.2.1, Lemma 4.2, p. 57 (stated over a field $F$).
