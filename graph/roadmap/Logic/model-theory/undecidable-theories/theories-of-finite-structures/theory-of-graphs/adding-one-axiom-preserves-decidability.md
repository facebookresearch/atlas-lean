# Adding a single axiom to a decidable theory preserves decidability

Let $L$ be a finite first-order language, let $U$ be a first-order theory in $L$ (closed under logical consequence), and let $\varphi$ be an $L$-sentence. If $U$ is decidable (the set of codes of sentences in $U$ is [decidable](../../decides-sentence-set.md) by a [multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) with respect to a fixed finite-alphabet sentence coding), then the theory $U + \varphi$, consisting of all logical consequences of $U \cup \{\varphi\}$ in $L$, is also decidable.

## Remarks

The source's claims beyond the statement above. Visser states this as Theorem 12 under his standing convention that theories are recursively enumerable in a finite signature (Section 2.1, p. 530; Section 2.4, p. 539), and credits A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Chapter I, Theorem 5 (not read; unverified).

## Depends on

- [Decides Sentence Set](../../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Implication Code code Sentence](../../implication-code-code-sentence.md)
- [Computable implication Code](../../computable-implication-code.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, doi:10.1007/s00153-024-00911-y; read in the open-access published PDF at <https://research-portal.uu.nl/ws/portalfiles/portal/230468330/s00153-024-00911-y.pdf>: Section 2.1, p. 530, and Section 2.4, Theorem 12, p. 539.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Studies in Logic and the Foundations of Mathematics 13, North-Holland, 1953, Chapter I, Theorem 5 (not read; unverified), cited through Visser, p. 539.
