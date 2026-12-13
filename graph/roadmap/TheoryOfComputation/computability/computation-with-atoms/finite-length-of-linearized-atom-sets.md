# Finite length of linearized orbit-finite sets

Over equality atoms or ordered rational atoms, the free vector space on an equivariant orbit-finite set can have infinite dimension, yet strict chains of equivariant subspaces have a uniform finite length bound.

Fix any field $K$ with trivial atom action, and a nonempty equivariant orbit-finite set $Q$. Let $n$ be its number of orbits and let $k$ be the least integer such that every element is supported by at most $k$ atoms. Length counts strict inclusions in chains of subspaces invariant under all automorphisms of the chosen atom structure. For ordered atoms $(\mathbb Q,<)$ the length of $\operatorname{Lin}_K(Q)$ is at most $n(k+1)!$. For equality atoms $(\mathbb N,=)$ it is at most $n\,k!(k+1)!$. The empty indexing set gives the zero vector space and length zero.

The distinction from ordinary dimension is essential: individual named atoms can be added to a basis one at a time, but the resulting coordinate subspaces need not be invariant. The extra factor for equality atoms reflects the order types obtained when a tuple of distinct atoms is viewed with a linear order.

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)

## Proof depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)

## Expansion

For ordered atoms, bound the length for increasing $k$-tuples by induction (Lemma 4.5), then pass to a surjective image and to a disjoint union of orbits. For equality atoms, an equivariant chain remains invariant under the smaller group preserving a chosen dense linear order. A single orbit of distinct $k$-tuples then splits into $k!$ ordered orbits. Use Lemma 4.3(ii) for disjoint unions and Lemma 4.3(iii) for surjective linear images.

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), Definition 4.1, Theorem 4.8 and Corollary 4.9 in the published journal edition.
