# No PAC field is finitely axiomatizable

A [field](../../../../Algebra/rings-and-fields/field.md) $K$ is *pseudo-algebraically closed* (PAC) if every geometrically irreducible $K$-variety has a $K$-rational point. Here a $K$-variety is a variety defined over $K$; it is *geometrically irreducible* if it remains irreducible over an algebraic closure of $K$, and a *$K$-rational point* of it is a point with coordinates in $K$; and the *degree of imperfection* of a field $K$ of characteristic $p > 0$ is the $e$ with $[K : K^p] = p^e$, or $\infty$ when $[K : K^p]$ is infinite, where $K^p$ is the subfield of $p$-th powers, while it is $0$ in characteristic $0$ (used without definition in Tyrrell, 2024, Section 3). No PAC field is finitely axiomatizable, even among the PAC fields of the same [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) and degree of imperfection: for a PAC field $L$ there is no sentence $\gamma$ of the language of rings such that a PAC field $F$ of the same characteristic and degree of imperfection as $L$ satisfies $\gamma$ exactly when $F$ is elementarily equivalent to $L$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

None.

## Expansion

- Define a profinite group $G$ to be projective if for every epimorphism $\alpha : B \to A$ of finite groups and every continuous epimorphism $\varphi : G \to A$ there is a continuous homomorphism $\gamma : G \to B$ with $\alpha \circ \gamma = \varphi$ (used without definition in Tyrrell, 2024, Section 3).
- Define the absolute Galois group of a field $K$ as the Galois group $\mathrm{Gal}(K^s / K)$ of a separable closure $K^s$ of $K$, with the Krull topology (used without definition in Tyrrell, 2024, Section 3).
- Prove that if $L/K$ is a Galois extension, $G$ a projective profinite group and $\alpha : G \to \mathrm{Gal}(L/K)$ an epimorphism, then $K$ has a PAC extension $E$ of any prescribed degree of imperfection, linearly disjoint from $L$, with an isomorphism $\gamma$ from the absolute Galois group of $E$ to $G$ such that $\alpha \circ \gamma$ is the restriction map to $L$ (used without proof in Tyrrell, 2024, Theorem 3.5, citing M. D. Fried and M. Jarden, *Field arithmetic*, 2008, Theorem 23.1.1).
- Prove that the maximal pro-$\mathcal C$ quotient of a projective profinite group is projective for a full formation $\mathcal C$ of finite groups (used without proof in Tyrrell, 2024, proof of Theorem 3.21, citing M. D. Fried and M. Jarden, *Field arithmetic*, 2008, Proposition 22.4.8).
- Prove that the free product of two projective profinite groups is projective (used without proof in Tyrrell, 2024, proof of Theorem 3.21, citing M. D. Fried and M. Jarden, *Field arithmetic*, 2008, Proposition 22.4.10).
- Prove that a PAC field is axiomatized by its characteristic and degree of imperfection, the PAC axioms, the sentences saying which monic irreducible polynomials over its prime field have a root in it, and the translations of the sentences of the cotheory of its absolute Galois group with constants from the absolute Galois group of its algebraic part (Tyrrell, 2024, Corollary 3.4).

## Sources

- B. Tyrrell, "Finite undecidability in PAC and PRC fields", *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465; read as arXiv:2212.12918v2, <https://arxiv.org/abs/2212.12918v2>: Theorem 3.21 and its proof.
