# Morphisms of synthetic vector fields

Work in a representable tangent category of synthetic spaces, with tangent
functor $T(M)=M^D$, where $D$ is the object of square-zero infinitesimals of
the geometric line. Let $X:M\to M^D$ and $Y:N\to N^D$ be vector fields,
that is, sections of evaluation at zero.

A **morphism of vector fields** from $(M,X)$ to $(N,Y)$ is a map $f:M\to N$
for which the square of tangent maps commutes:

$$
T(f)\circ X=Y\circ f.
$$

Here $T(f)$ acts on a tangent vector by composing it with $f$. In terms of
infinitesimal transformations, the equation reads

$$
f(X(m)(d))=Y(f(m))(d)\qquad(m\in M,\ d\in D).
$$

Sources:

- J. R. B. Cockett, G. S. H. Cruttwell and J.-S. P. Lemay, [*Differential Equations in a Tangent Category I: Complete Vector Fields, Flows, and Exponentials*](https://arxiv.org/pdf/1911.12120v2), *Applied Categorical Structures* **29** (2021), §2.2, Definition 2.6, Example 2.7(ii) and Definition 2.8.
- A. Kock, [*Synthetic Geometry of Manifolds*](https://tildeweb.au.dk/au76680/SGM-final.pdf), author's version of 7 August 2009, §4.1, Definition 4.1.1 and equation (4.1.1), for $D$, evaluation at zero and postcomposition; §4.9, opening paragraph, for the infinitesimal-transformation description of a vector field on a manifold.
- A. Kock, *Synthetic Differential Geometry*, 2nd ed. (2006), §I.1, pp. 2–3, and §I.8, Exercise 8.2, p. 31.

## Depends on

- [Tangent bundle M^D](../tangent-bundles/tangent-bundle.md)
- [Vector field](vector-field.md)

## Proof depends on

None.
