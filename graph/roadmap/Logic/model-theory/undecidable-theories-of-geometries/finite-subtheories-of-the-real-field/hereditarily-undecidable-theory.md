# Hereditarily undecidable theory

Let $\mathcal{L}$ be a finite first-order language, with sentences coded by natural numbers through a coding computable in both directions. A *theory* $T$ in $\mathcal{L}$ is a set of $\mathcal{L}$-sentences, identified with its set of logical consequences $\operatorname{Cons}(T) = \{\varphi : T \models \varphi\}$. A theory $T$ in $\mathcal{L}$ is *decidable* if the set of codes of sentences in $\operatorname{Cons}(T)$ is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

A theory $T$ in $\mathcal{L}$ is *hereditarily undecidable* if $T$ and every nonempty subtheory of $T$ in the same language $\mathcal{L}$ is undecidable.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023, <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A, p. 108 (definition of hereditarily undecidable theory).
