# Definable integers or polynomial rings make the theory of a field hereditarily undecidable

Let $\mathcal L$ be a finite expansion of the language of rings. An $\mathcal L$-theory is *hereditarily undecidable* if every $\mathcal L$-theory contained in it is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). A subset $X$ of a structure $M$ is *$\mathcal L$-definable with parameters* in $M$ if $X = \{x \in M : M \models \varphi(x, \bar b)\}$ for a first-order $\mathcal L$-formula $\varphi(x, \bar y)$ and a tuple $\bar b$ of elements of $M$ (used without definition in Tyrrell, 2025, Section 1). Let $K$ be a [field](../../../../Algebra/rings-and-fields/field.md) of [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) $0$ in which $\mathbb Z$ is $\mathcal L$-definable with parameters, and let $L$ be a field of characteristic $p > 0$ containing an element $t$ transcendental over $\mathbb F_p$ such that $\mathbb F_p[t]$ is $\mathcal L$-definable with parameters in $L$. Then the [complete $\mathcal L$-theories](../../../first-order-logic/theory-of-structure.md) of $K$ and of $L$ are hereditarily undecidable.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

- [Lagrange's four-square theorem](../../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)
- [Robinson arithmetic Q is essentially undecidable](../essentially-undecidable-theories/robinson-arithmetic-q-is-essentially-undecidable.md)

## Expansion

- Define a structure $M_1$ in a finite language $\mathcal L_1$ to be interpretable, possibly with parameters, in a structure $M_2$ if for some $n$ there are a set $D \subseteq M_2^n$, an equivalence relation $E$ on $D$ and, for each symbol of $\mathcal L_1$, a relation on $D$ compatible with $E$, all definable in $M_2$ with parameters, such that $D / E$ with the induced relations is isomorphic to $M_1$ (used without definition in Tyrrell, 2025, Theorem 1.6, citing Yu. L. Ershov, I. A. Lavrov, A. D. Taimanov and M. A. Taitslin, *Elementary theories*, 1965).
- Define a consistent theory $T$ to be essentially undecidable if every consistent theory in the language of $T$ that contains $T$ is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (used without definition in Tyrrell, 2025, Theorem 1.6, citing Yu. L. Ershov, I. A. Lavrov, A. D. Taimanov and M. A. Taitslin, *Elementary theories*, 1965).
- Prove that for finite languages $\mathcal L_1$ and $\mathcal L_2$, an $\mathcal L_2$-theory $T_2$ is hereditarily undecidable if some finitely axiomatized essentially undecidable $\mathcal L_1$-theory $T_1$ has a model interpretable in a model of $T_2$ (used without proof in Tyrrell, 2025, Theorem 1.6, citing Yu. L. Ershov, I. A. Lavrov, A. D. Taimanov and M. A. Taitslin, *Elementary theories*, 1965, pp. 87–89).
- Prove that if a structure $M$ in a finite language expanded by finitely many new constants has a hereditarily undecidable theory, then so does its reduct to the original language (used without proof in Tyrrell, 2025, Lemma 1.7, citing J. R. Shoenfield, *Recursion theory*, 1993, Proposition 11.2).
- Prove that the natural numbers are interpretable in the ring $\mathbb F_p[t]$ in the language of rings with a constant for $t$ (used without proof in Tyrrell, 2025, proof of Corollary 1.8, citing R. Robinson, "Undecidable rings", 1951, §4a–4b).

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Corollary 1.8 and its proof.
