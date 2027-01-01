# Torsors under a torus over a finite field are trivial

Let $k$ be a finite field with $q$ elements, $\bar k$ an algebraic closure and $T$ a $k$-torus, that is, a $k$-group of multiplicative type whose character module $M=\operatorname{Hom}_{\bar k\text{-groups}}(T_{\bar k},\mathbb G_m)$ is a free abelian group of finite rank. Let $F$ be the Frobenius automorphism of $\bar k$ over $k$, acting on $T(\bar k)$.

1. The homomorphism $T(\bar k)\to T(\bar k)$, $u\mapsto F(u)u^{-1}$, is surjective.
2. Every $T$-torsor over $k$ has a $k$-point. So $H^1(k,T)=0$.

This is the case of tori in Lang's theorem on connected algebraic groups over finite fields.

## Depends on

- [Torsors and first cohomology](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md)

## Proof depends on

- The product of a square integer matrix and its adjugate is the determinant times the identity matrix (`Matrix.mul_adjugate` in Mathlib).

## Expansion

State Lang's theorem for all connected algebraic groups over a finite field, and derive this page from it.

## Sources

- S. Lang, *Algebraic groups over finite fields*, American Journal of Mathematics 78 (1956), 555–563 (not read; unverified): background, for the theorem on connected algebraic groups.
- The proof for tori is derived here.
