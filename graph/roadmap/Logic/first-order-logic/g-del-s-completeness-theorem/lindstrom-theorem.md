# Lindström's theorem: characterization of first-order logic by compactness and Löwenheim–Skolem

First-order logic is maximal among all regular abstract logics that enjoy both the Compactness Theorem and the downward Löwenheim–Skolem Theorem—no strictly more expressive logic can retain both model-theoretic properties.

**Theorem (Lindström, 1969).** Let $\mathcal{L}$ be a regular abstract logic extending first-order logic $\mathcal{L}_{\omega\omega}$ (closed under isomorphism invariance, renaming, reducts, Boolean connectives, relativization, and finite-vocabulary dependence) such that:

1. (**Countable Compactness**) Every countable set of $\mathcal{L}$-sentences whose finite subsets are all satisfiable is satisfiable.
2. (**Downward Löwenheim–Skolem property**) Every satisfiable $\mathcal{L}$-sentence has a countable (finite or countably infinite) model.

Then $\mathcal{L}$ has the same expressive power as first-order logic: for every vocabulary $\tau$ and every $\mathcal{L}[\tau]$-sentence $\varphi$, there exists a first-order $\tau$-sentence $\psi$ such that for all $\tau$-structures $\mathfrak{A}$, $\mathfrak{A} \models_{\mathcal{L}} \varphi \iff \mathfrak{A} \models \psi$.

## Depends on

- [Compactness theorem for first-order logic](../../model-theory/compactness-theorem-for-first-order-logic.md)
- [Downward Löwenheim–Skolem theorem](../../model-theory/downward-lowenheim-skolem-theorem.md)

## Proof depends on

- [Compactness theorem for first-order logic](../../model-theory/compactness-theorem-for-first-order-logic.md)
- [Downward Löwenheim–Skolem theorem](../../model-theory/downward-lowenheim-skolem-theorem.md)
- [Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Expansion

Formalize regular abstract logics $(\mathcal{L}, \models_{\mathcal{L}})$ over many-sorted / relational vocabularies and the notions of countable compactness and downward Löwenheim–Skolem. Prove: (1) by Karp's / Fraïssé's theorem, two countable structures that admit a non-empty back-and-forth system of partial isomorphisms are isomorphic; (2) assume for contradiction that an $\mathcal{L}$-sentence $\varphi$ is not equivalent to any first-order sentence of any finite quantifier rank $q$, so for every $q$ there exist models $\mathfrak{A}_q \models_{\mathcal{L}} \varphi$ and $\mathfrak{B}_q \models_{\mathcal{L}} \neg \varphi$ satisfying $\mathfrak{A}_q \equiv_q \mathfrak{B}_q$ (with winning Duplicator strategies in the $q$-round EF game); (3) encode pairs $(\mathfrak{A}_q, \mathfrak{B}_q)$ together with a non-standard linear order and winning EF strategy into a single first-order + $\mathcal{L}$ theory, apply Compactness and Downward Löwenheim–Skolem to produce countable structures $\mathfrak{A} \models_{\mathcal{L}} \varphi$ and $\mathfrak{B} \models_{\mathcal{L}} \neg \varphi$ sharing a full back-and-forth system, hence $\mathfrak{A} \cong \mathfrak{B}$, contradicting isomorphism invariance of $\mathcal{L}$.

## Sources

- P. Lindström, "On extensions of elementary logic", *Theoria* 35(1) (1969), 1–11.
- H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, 2nd ed., Springer, 1994.
