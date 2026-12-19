# Tolerance between first-order theories

Let $U$ and $V$ be recursively enumerable first-order theories in finite signatures $L_U$ and $L_V$, with axiom sets whose codes are [recognizable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md). The theory $V$ *tolerates* $U$ (equivalently, $V$ *potentially interprets* $U$, written $V \Rsh U$) when there exists a [consistent](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) recursively enumerable extension $V' \supseteq_{\mathsf{e}} V$ in the same language $L_V$ such that $V'$ [interprets](interpretability-of-first-order-theories.md) $U$ ($V' \rhd U$).

The quantifier over $V'$ ranges over consistent RE extensions of $V$ in $L_V$, so an inconsistent theory $V$ has no such extension.

## Remarks

The source's claims beyond the statement above. Visser states two equivalent formulations in the parameter-free case: $V$ tolerates $U$ if and only if there is a translation $\tau$ of $L_U$ into $L_V$ such that $V + U_{\mathfrak{p}}^\tau$ is consistent, and if and only if there is a translation $\tau$ such that $V + \mathfrak{id}_U^\tau + U^\tau$ is consistent (Section 3.1, p. 539). When parameters with parameter domain $\alpha_\tau$ are allowed, the corresponding condition is that $V + \exists \vec{x}\, \alpha_\tau(\vec{x}) + \{\forall \vec{x}\, (\alpha_\tau(\vec{x}) \to \varphi^{\tau, \vec{x}}) \mid U \vdash \varphi\}$ is consistent (Section 3.1, footnote 6, p. 539). In Section 4.1, Remark 7 (p. 544), Visser notes that Tarski, Mostowski and Robinson (1953) (not read; unverified) introduced tolerance under the name *weak interpretability*, and in Example 4 (p. 544) notes that tolerance is not transitive.

## Depends on

- [Consistent set of formulas](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Interpretability of first-order theories](interpretability-of-first-order-theories.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.3, p. 537; Section 3.1, p. 539 and footnote 6; and Section 4.1, Remark 7 and Example 4, p. 544.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, North-Holland, 1953 (not read; unverified); cited through Visser (2024), Section 4.1, Remark 7, p. 544.
