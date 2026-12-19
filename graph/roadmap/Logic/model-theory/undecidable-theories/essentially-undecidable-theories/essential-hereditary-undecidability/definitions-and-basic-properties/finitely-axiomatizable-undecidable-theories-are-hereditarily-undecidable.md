# Finitely axiomatizable undecidable theories are hereditarily undecidable

Let $A$ be a recursively enumerable first-order theory in a finite signature (under a bijective computable coding of sentences by natural numbers) that is *finitely axiomatizable*, meaning that there is a finite set of sentences in the language of $A$ with the same theorems as $A$. Then:

1. if $A$ is undecidable (its theorem-code set $A_{\mathfrak{p}}$ is not [decidable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)), then $A$ is hereditarily undecidable;
2. if $A$ is [essentially undecidable](../../essentially-undecidable-theory.md), then $A$ is [essentially hereditarily undecidable](essentially-hereditarily-undecidable-theory.md).

The statement includes the degenerate cases where $A$ is inconsistent or axiomatized by the empty set of sentences.

## Depends on

- [Essentially undecidable theory](../../essentially-undecidable-theory.md)
- [Essentially hereditarily undecidable theory](essentially-hereditarily-undecidable-theory.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Adding a sentence to a decidable theory preserves decidability](finite-extension-of-a-decidable-theory-is-decidable.md)
- [Characterization of essential hereditary undecidability by consistency](characterization-of-essential-hereditary-undecidability-by-consistency.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 3.5, Theorem 18, p. 542.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, North-Holland, 1953, Chapter I, Theorem 6 (not read; unverified); cited through Visser (2024), Section 3.5, p. 542.
