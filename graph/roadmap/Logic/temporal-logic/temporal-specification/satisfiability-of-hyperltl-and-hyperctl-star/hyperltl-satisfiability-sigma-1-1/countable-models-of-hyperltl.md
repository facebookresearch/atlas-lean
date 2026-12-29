# Satisfiable HyperLTL sentences have countable models

Fix a finite set $AP$ whose elements are atomic propositions, and let $\varphi$ be a [HyperLTL](../../hyperltl.md) sentence over $AP$, a formula with no free trace variables. If some set $T \subseteq (2^{AP})^\omega$ of traces satisfies $\varphi$, then some countable set of traces over $AP$, finite or countably infinite, satisfies $\varphi$.

## Remarks

The source's claims beyond the statement above. Theorem 1 of the source gives a satisfiable sentence over $AP = \{a\}$ that no finite set of traces satisfies; its only model is the set of traces $\emptyset^n \{a\} \emptyset^\omega$ for $n \in \mathbb N$ (Section 3.1, p. 30:4).

## Depends on

- [HyperLTL](../../hyperltl.md)

## Proof depends on

None.

## Expansion

This page becomes ready once:

- Skolem functions for a model of a HyperLTL sentence: for a set of traces that satisfies the sentence, one function for each existential trace quantifier, from the traces chosen for the quantifiers before it to a trace of the set (proof prerequisite; not yet stated)
- A countable union of finite sets is countable (proof prerequisite; not yet stated)

## Sources

- B. Finkbeiner and M. Zimmermann, "The first-order logic of hyperproperties", in *34th Symposium on Theoretical Aspects of Computer Science (STACS 2017)*, Leibniz International Proceedings in Informatics 66, 2017, Article 30, pp. 30:1–30:14, <https://doi.org/10.4230/LIPIcs.STACS.2017.30>: Section 2 (HyperLTL, p. 30:3) and Section 3.1 (Theorems 1 and 2 with their proofs, p. 30:4).
- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 3.1 (the statement, as recalled there, pp. 3:6–3:7).
