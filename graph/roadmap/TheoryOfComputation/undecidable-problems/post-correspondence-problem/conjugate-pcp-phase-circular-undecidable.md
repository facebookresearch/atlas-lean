# Blank-tape halting reduces to a phase-deterministic circular derivation

From a deterministic single-tape Turing machine $M$, one can effectively construct a finite semi-Thue system $T_M$ and a distinguished nonempty word $w_{0,M}$ such that $M$ halts from its blank initial tape if and only if

$$
w_{0,M}\mathrel{\to_{T_M}^+}w_{0,M},
$$

where $\to^+$ means a derivation using at least one rewriting step. Consequently, no algorithm decides this circular-derivation property on the family of pairs $(T_M,w_{0,M})$ produced by the construction.

The system has normal and overlined phases. Its alphabet has pairwise disjoint normal and overlined copies of a four-letter tape-and-border alphabet and of the state alphabet; ordinary simulation rules occur with their overlined copies, and two unique rules switch between the phases. The distinguished word is the encoded blank initial configuration.

## Depends on

- [A three-rule semi-Thue system has an undecidable individual word problem](../string-rewriting-systems/a-three-rule-semi-thue-system-has-undecidable.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

The source's construction still needs lower-level pages for the simulation rules, the cancellation from a halting configuration to the halting word, and the argument that a circular derivation must pass through both unique phase changes.

## Remarks

Lemma 4.1 calls this an undecidable individual circular word problem for $w_0$ after describing $T_M$ and $w_0$ as fixed for a particular machine. Literally, a fixed pair $(T_M,w_0)$ gives one proposition, not a decision problem. The uniform statement above is the corrected form: $M$ varies, and Sections 2–3 construct $(T_M,w_{0,M})$ effectively. No claim is made that one fixed system and one fixed word form an undecidable yes-or-no instance.

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: the machine simulation and restart rule in Section 2 on p. 4, the doubled phase construction and properties 1–3 in Section 3 on pp. 4–5, and Lemma 4.1 on p. 5 of the published version.
