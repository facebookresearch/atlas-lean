# Definable integers or polynomial rings make the theory of a field hereditarily undecidable

Let $\mathcal L$ be a finite expansion of the language of rings. An $\mathcal L$-theory is *hereditarily undecidable* if every $\mathcal L$-theory contained in it is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). A subset $X$ of a structure $M$ is *$\mathcal L$-definable with parameters* in $M$ if $X = \{x \in M : M \models \varphi(x, \bar b)\}$ for a first-order $\mathcal L$-formula $\varphi(x, \bar y)$ and a tuple $\bar b$ of elements of $M$ (used without proof in Tyrrell, 2025, Section 1). Let $K$ be a [field](../../../../Algebra/rings-and-fields/field.md) of [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) $0$ in which $\mathbb Z$ is $\mathcal L$-definable with parameters, and let $L$ be a field of characteristic $p > 0$ containing an element $t$ transcendental over $\mathbb F_p$ such that $\mathbb F_p[t]$ is $\mathcal L$-definable with parameters in $L$. Then the [complete $\mathcal L$-theories](../../../first-order-logic/theory-of-structure.md) of $K$ and of $L$ are hereditarily undecidable.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

- [Lagrange's four-square theorem](../../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)
- [Robinson arithmetic Q is essentially undecidable](../essentially-undecidable-theories/robinson-arithmetic-q-is-essentially-undecidable.md)
- [The natural numbers are a model of Q](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-q.md)
- [Interpreting a model of a finitely axiomatized essentially undecidable theory gives hereditary undecidability](../essentially-undecidable-theories/interpreting-an-essentially-undecidable-model-gives-hereditary-undecidability.md)
- [Naming finitely many elements preserves hereditary undecidability of the reduct](../essentially-undecidable-theories/adding-constants-preserves-hereditary-undecidability.md)
- [The natural numbers are interpretable in a polynomial ring over a finite field](../essentially-undecidable-theories/natural-numbers-are-interpretable-in-a-polynomial-ring-over-a-finite-field.md)

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Corollary 1.8 and its proof.
