# A finitely axiomatizable undecidable theory is hereditarily undecidable

Let $L$ be a finite first-order language, and let $A$ be a first-order theory in $L$ (closed under logical consequence). Suppose $A$ is finitely axiomatizable, meaning there exists a finite (possibly empty) set of $L$-sentences whose logical consequences are exactly $A$. If $A$ is undecidable (with respect to a fixed finite-alphabet sentence coding, as on [Decides Sentence Set](../../decides-sentence-set.md)), then $A$ is [hereditarily undecidable](hereditarily-undecidable-theory.md) in Tarski's subtheory sense: every subtheory of $A$ in $L$ (closed under logical consequence) is undecidable.

## Remarks

The source's claims beyond the statement above. Visser states Theorem 18 for recursively enumerable theories in a finite signature and adds that if $A$ is finitely axiomatizable and essentially undecidable, then $A$ is essentially hereditarily undecidable, citing Theorem 12 and A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Chapter I, Theorem 6 (not read; unverified) (Visser, Section 2.1, p. 530; Section 3.5, p. 542). Tyrrell states that every finitely axiomatized undecidable theory is hereditarily undecidable, citing Tarski, Mostowski and Robinson, *Undecidable Theories*, Part I (not read; unverified), and Yu. L. Ershov, I. A. Lavrov, A. D. Taimanov and M. A. Taitslin, *Elementary theories*, Corollary 3.4.1 (not read; unverified) (Tyrrell 2023, Appendix A, p. 108).

## Depends on

- [Hereditarily undecidable theory](hereditarily-undecidable-theory.md)
- [Decides Sentence Set](../../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Adding a single axiom to a decidable theory preserves decidability](adding-one-axiom-preserves-decidability.md)
- [Exists finset subset](../../exists-finset-subset.md)
- [Decidable Consequences congr](../../decidable-consequences-congr.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, doi:10.1007/s00153-024-00911-y; read in the open-access published PDF at <https://research-portal.uu.nl/ws/portalfiles/portal/230468330/s00153-024-00911-y.pdf>: Section 2.1, p. 530, and Section 3.5, Theorem 18, p. 542.
- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023; read at <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A, p. 108.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Studies in Logic and the Foundations of Mathematics 13, North-Holland, 1953, Chapter I, Theorem 6 (not read; unverified), cited through Visser, p. 542, and Tyrrell 2023, p. 108.
