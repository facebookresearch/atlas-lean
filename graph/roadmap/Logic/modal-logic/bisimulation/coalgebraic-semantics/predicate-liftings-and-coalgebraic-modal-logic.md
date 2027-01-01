# Predicate liftings and coalgebraic modal logic

Predicate liftings turn a functor into a modal language: each modal operator is interpreted by a natural way of lifting predicates on states to predicates on one-step behaviours.

Let $T$ be a functor on sets. An *$n$-ary predicate lifting* for $T$ is a family of maps $\lambda_X \colon \mathcal{P}(X)^n \to \mathcal{P}(TX)$, one for each set $X$, natural in $X$: for every function $f \colon X \to Y$ and all $A_1, \dots, A_n \subseteq Y$,

$$\lambda_X\big(f^{-1}[A_1], \dots, f^{-1}[A_n]\big) = (Tf)^{-1}\big[\lambda_Y(A_1, \dots, A_n)\big].$$

Fix a similarity type $\Lambda$ of modal operators with arities and assign to each $n$-ary $L \in \Lambda$ an $n$-ary predicate lifting $[\![L]\!]$. Formulas are built from propositional variables by Boolean connectives and by $L(\varphi_1, \dots, \varphi_n)$. Given a [$T$-coalgebra](coalgebra-of-a-set-endofunctor.md) $(C, \gamma)$ and a valuation $V$ of the variables, a state $c$ satisfies $p$ when $c \in V(p)$, Boolean connectives are classical, and

$$c \models L(\varphi_1, \dots, \varphi_n) \iff \gamma(c) \in [\![L]\!]_C\big([\![\varphi_1]\!], \dots, [\![\varphi_n]\!]\big),$$

where $[\![\varphi]\!]$ is the set of states satisfying $\varphi$.

Examples:

- On $\mathcal{P}$-coalgebras, that is Kripke frames, the lifting $[\![\Box]\!]_X(A) = \{Y \subseteq X : Y \subseteq A\}$ gives the usual box modality.
- On the infinite multiset functor $\mathcal{B}_\infty$, mapping $X$ to the functions $X \to \mathbb{N} \cup \{\infty\}$, the liftings $[\![\ge k]\!]_X(A) = \{f : \sum_{x \in A} f(x) \ge k\}$ give graded modal logic on multigraphs.
- On finitely supported probability distributions, $[\![L_p]\!]_X(A) = \{\mu : \sum_{x \in A} \mu(x) \ge p\}$ for rational $p \in [0, 1]$ gives probabilistic modal logic.

A set of liftings is *separating* when every element $t \in TX$ is determined by the set of one-step formulas $L(A_1, \dots, A_n)$, with $A_i \subseteq X$, that it satisfies. Naturality is the condition that makes the logic invariant under coalgebra morphisms.

## Depends on

- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

- [Image containment and preimages](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/characterising-the-range-of-a-function/image-containment-and-preimages.md): naturality of the box lifting on the covariant powerset functor.

## Expansion

- [Rank-one modal axiom](rank-one-modal-axiom.md)
- [One-step semantics](one-step-semantics.md)
- [One-step soundness](one-step-soundness.md)
- [Strong one-step completeness over finite sets](strong-one-step-completeness-finite.md)
- Naturality of graded threshold liftings on the infinite multiset functor
- Naturality of probability threshold liftings on finitely supported distributions

## Sources

- L. Schröder and D. Pattinson, "Strong completeness of coalgebraic modal logics", STACS 2009, LIPIcs 3, 673–684, [doi:10.4230/LIPIcs.STACS.2009.1855](https://doi.org/10.4230/LIPIcs.STACS.2009.1855): Section 1, Definition 1.6 (predicate liftings and their naturality, structures for a similarity type, the satisfaction relation), Examples 1.7 (box, graded and probabilistic liftings) and Definition 1.8 (one-step semantics and separating sets of liftings).
- A. Kurz, "Coalgebras and their logics", *ACM SIGACT News* 37(2), 2006, 57–77 (Logic Column), [doi:10.1145/1140612.1140628](https://doi.org/10.1145/1140612.1140628), open copy [arXiv:cs/0605128v1](https://arxiv.org/abs/cs/0605128v1): Section 1.2 (modal operators as predicate liftings $2^X \to 2^{TX}$, the semantics $[\![\Box\varphi]\!] = \xi^{-1} \circ [\![\Box]\!][\![\varphi]\!]$, and naturality as the reason for invariance).
