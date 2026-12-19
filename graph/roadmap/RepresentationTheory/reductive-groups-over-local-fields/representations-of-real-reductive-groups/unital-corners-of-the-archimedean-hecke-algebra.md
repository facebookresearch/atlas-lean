# Unital corners of the archimedean Hecke algebra

**Lemma (Cogdell, Lecture 3, §1.0.1, pp. 21–22).** Let $G$ be a reductive algebraic group over a number field $k$, let $v$ be an archimedean place of $k$, and let $K_v$ be a maximal compact subgroup of $G(k_v)$, where $k_v$ is the completion of $k$ at $v$. Write $\mathcal H_v$ for the complex convolution algebra of complex-valued distributions on $G(k_v)$ supported in $K_v$ whose left and right translates by $K_v$ each span a finite-dimensional $\mathbb C$-vector space. Write $*$ for convolution.

There exist a nonempty index set $I$ and a family $(e_i)_{i\in I}$ of elements of $\mathcal H_v$ with $e_i*e_i=e_i$ for every $i\in I$. Each corner $C_i=e_i*\mathcal H_v*e_i=\{e_i*h*e_i:h\in\mathcal H_v\}$ is a subalgebra of $\mathcal H_v$ with identity $e_i$. The corners are directed by inclusion: any two are contained in a third. Moreover,

$$
\mathcal H_v=\bigcup_{i\in I} C_i.
$$

## Depends on

- [Linear algebraic groups over local fields and their groups of rational points](../linear-algebraic-groups-over-local-fields.md), for the local group and its maximal compact subgroup
- [Vector-valued integrals and distributions on Lie groups](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md), for convolution of distributions

## Proof depends on

- [Unitary representations of locally compact groups and representations of compact groups](../../lie-and-topological-representations/unitary-representations-and-representations-of-compact-groups.md), for normalized Haar measure on $K_v$, complete reducibility of finite-dimensional $K_v$-representations, and Schur orthogonality of irreducible $K_v$-characters, used to construct the finite-sum idempotents $e_i$

## Sources

- J. W. Cogdell, “Lectures on L-functions, converse theorems, and functoriality for GL_n,” in *Lectures on Automorphic L-functions*, Fields Institute Monographs 20, American Mathematical Society, 2004; author's version <https://people.math.osu.edu/cogdell.1/fields-www.pdf>, Lecture 3, §1.0.1, opening paragraph on p. 21 (directed union and corner identities) and clause (ii) on p. 22 (archimedean convolution algebra).
