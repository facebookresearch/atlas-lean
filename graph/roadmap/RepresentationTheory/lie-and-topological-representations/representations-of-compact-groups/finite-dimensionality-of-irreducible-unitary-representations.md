# Irreducible unitary representations of a compact group are finite dimensional

Let $K$ be a compact group whose topology is Hausdorff and has a countable basis, with continuous
multiplication and inversion. A unitary representation $\tau$ of $K$ on a complex Hilbert space $V$
is a homomorphism from $K$ to the group of unitary operators on $V$ such that $g \mapsto \tau(g)v$
is continuous for every $v \in V$; it is irreducible when $\{0\}$ and $V$ are the only closed
subspaces of $V$ that every $\tau(g)$ maps into themselves. Every irreducible unitary representation
$\tau$ of $K$ on $V$ is finite dimensional. Its character, the function
$\chi_\tau(g) = \operatorname{tr} \tau(g) = \sum_{i=1}^{n} \langle \tau(g) e_i, e_i \rangle$ for
any orthonormal basis $e_1, \dots, e_n$ of $V$, is continuous on $K$ and satisfies
$\chi_\tau(h^{-1} g h) = \chi_\tau(g)$ for all $g, h \in K$.

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md), for the setting

## Proof depends on

- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md),
  for the invariant measure of finite total mass on $K$

## Sources

- P. Garrett, *Unitary representations of topological groups*, notes, 3 August 2014,
  <https://www-users.cse.umn.edu/~garrett/m/repns/notes_2014-15/06a_unitary_of_top.pdf>: §1,
  pp. 3–4 (unitary representations and irreducibility), §12, p. 20 (matrix coefficient functions
  are continuous), §25, Corollary [25.0.1] (i), p. 35, with $Z = \{1\}$ (finite dimensionality),
  and §29, Definition [29.0.1], p. 39, and p. 40 (the character, a function constant on conjugacy
  classes). The notes assume throughout that groups are locally compact, Hausdorff and countably
  based (§1, p. 3).
