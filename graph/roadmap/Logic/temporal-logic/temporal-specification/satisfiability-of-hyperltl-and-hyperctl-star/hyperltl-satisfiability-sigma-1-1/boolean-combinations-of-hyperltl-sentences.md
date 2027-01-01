# Boolean combinations of HyperLTL sentences are equivalent to HyperLTL sentences

Fix a finite set $AP$ whose elements are atomic propositions. A *Boolean combination* of [HyperLTL](../../hyperltl.md) sentences over $AP$ is built from such sentences with $\neg$, $\wedge$ and $\vee$, and a set $T \subseteq (2^{AP})^\omega$ of traces satisfies $\neg\chi_1$ when it does not satisfy $\chi_1$, satisfies $\chi_1 \wedge \chi_2$ when it satisfies both, and satisfies $\chi_1 \vee \chi_2$ when it satisfies at least one of them. For every Boolean combination $\chi$ of HyperLTL sentences over $AP$ there is a HyperLTL sentence over $AP$, a formula in prenex normal form with no free trace variables, that is equivalent to $\chi$: every set of traces over $AP$, the empty set included, satisfies it exactly when it satisfies $\chi$. With trace variables drawn from a fixed countably infinite set, such a sentence can be computed from $\chi$.

## Depends on

- [HyperLTL](../../hyperltl.md)

## Proof depends on

Dependencies not recorded.

## Expansion

Both sources state the closure and name the transformation into prenex normal form as its proof, without writing the proof out (Fortin, Kuijer, Totzke and Zimmermann, Section 2.1, p. 3:5; Finkbeiner and Zimmermann, Section 2, p. 30:3). A good expansion adds a page for the prenex laws of HyperLTL sentences that this transformation uses.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 2.1 (equivalence of formulas and closure of HyperLTL sentences under Boolean combinations, p. 3:5).
- B. Finkbeiner and M. Zimmermann, "The first-order logic of hyperproperties", in *34th Symposium on Theoretical Aspects of Computer Science (STACS 2017)*, Leibniz International Proceedings in Informatics 66, 2017, Article 30, pp. 30:1–30:14, <https://doi.org/10.4230/LIPIcs.STACS.2017.30>: Section 2 (closure under Boolean combinations, p. 30:3).
