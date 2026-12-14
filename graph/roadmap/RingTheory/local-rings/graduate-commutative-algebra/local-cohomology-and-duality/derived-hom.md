# Derived Hom

Let $R$ be a ring. Write $D(R)$ for the derived category of $R$-modules and $D(R)^{\mathrm{opp}}$
for its opposite category. *Derived Hom* is the internal Hom functor

$$
D(R)^{\mathrm{opp}} \times D(R) \longrightarrow D(R),
\qquad (K,L) \longmapsto R\operatorname{Hom}_R(K,L),
$$

characterized by the formula

$$
\operatorname{Hom}_{D(R)}\bigl(K,R\operatorname{Hom}_R(L,M)\bigr)
=
\operatorname{Hom}_{D(R)}\bigl(K\otimes_R^{\mathbf L}L,M\bigr)
$$

for all objects $K,L,M$ of $D(R)$. Here $\operatorname{Hom}_{D(R)}(X,Y)$ denotes the set of
morphisms from $X$ to $Y$ in $D(R)$, and $K\otimes_R^{\mathbf L}L$ denotes their derived tensor
product. The quantifiers include the zero object of $D(R)$.

## Depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)

## Proof depends on

- The Stacks Project, version a04446e (28 July 2026), Section 15.73 (Derived hom), opening
  paragraph, for the internal Hom characterization.

## Expansion

Define the derived tensor product. For the construction in Stacks Section 15.73, define
K-injective complexes and Hom complexes and state the existence of a K-injective complex
representing an object of $D(R)$. The source invokes the Yoneda lemma for uniqueness from the
internal Hom formula. It invokes the cohomology formula for Hom complexes and the Derived
Categories lemma on K-injective complexes for the cohomology identity and independence of the
chosen K-injective representative. Supply those source steps as separate results, with their
proof dependencies, before treating this definition as ready.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 15.73 (Derived hom), opening
  paragraph, <https://stacks.math.columbia.edu>.
