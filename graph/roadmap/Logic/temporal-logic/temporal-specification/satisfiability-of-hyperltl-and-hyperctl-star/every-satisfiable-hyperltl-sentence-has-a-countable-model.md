# Every satisfiable HyperLTL sentence has a countable model

A HyperLTL sentence that holds in some set of traces already holds in a countable set of traces.

**Theorem (Finkbeiner and Zimmermann).** Every satisfiable [HyperLTL](../hyperltl.md) sentence has a countable model: if $T \models \varphi$ for some set $T$ of traces, then $T' \models \varphi$ for some countable set $T'$ of traces.

## Depends on

- [HyperLTL](../hyperltl.md)

## Proof depends on

None.

## Expansion

The source below uses the theorem as known and refers for it to Finkbeiner and Zimmermann (STACS 2017). A good expansion records the steps of their proof.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 3.1, the sentence before Lemma 3.2 and the proof of Lemma 3.2, which cite the result.
- B. Finkbeiner and M. Zimmermann, "The first-order logic of hyperproperties", in *STACS 2017*, LIPIcs 66, 30:1–30:14, doi:10.4230/LIPIcs.STACS.2017.30, as cited by the first source for this theorem.
