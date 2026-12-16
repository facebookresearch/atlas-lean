# Schur orthogonality on a compact group

Let $K$ be a compact group whose topology is Hausdorff and has a countable basis, with continuous
multiplication and inversion, and let $dg$ be its Haar measure normalized to total mass $1$. Inner
products are linear in the first argument and conjugate-linear in the second. Irreducible unitary
representations of $K$ are finite dimensional. For a nonzero irreducible unitary representation
$\tau$ of $K$ on $V$ and $u, v \in V$, write $c_{u,v}(g) = \langle \tau(g)u, v \rangle$, and for a
nonzero irreducible unitary representation $\tau'$ of $K$ on $V'$ and $x, y \in V'$, write
$c'_{x,y}(g) = \langle \tau'(g)x, y \rangle$.

1. If $\tau$ and $\tau'$ are not isomorphic, then
   $\int_K c_{u,v}(g) \, \overline{c'_{x,y}(g)} \, dg = 0$ for all $u, v \in V$ and $x, y \in V'$.
2. For all $u, v, x, y \in V$,

   $$
   \int_K c_{u,v}(g) \, \overline{c_{x,y}(g)} \, dg = \frac{1}{\dim V} \, \langle u, x \rangle \, \overline{\langle v, y \rangle} .
   $$

   In particular, for an orthonormal basis $e_1, \dots, e_n$ of $V$, the matrix coefficients
   $\tau_{ij} = c_{e_i, e_j}$ satisfy
   $\int_K \tau_{ij}(g) \, \overline{\tau_{lm}(g)} \, dg = \delta_{il} \delta_{jm} / n$.
3. Let $L^2_{\mathrm{cen}}(K)$ be the closed subspace of $L^2(K, dg)$, for this normalized Haar
   measure, of the functions $f$ such that, for every $h \in K$, $f(h^{-1} g h) = f(g)$ for almost
   every $g \in K$. The characters $\chi_\tau(g) = \operatorname{tr} \tau(g)$, one for each
   isomorphism class of irreducible unitary representations $\tau$ of $K$, form an orthonormal basis
   of $L^2_{\mathrm{cen}}(K)$ for the inner product of $L^2(K, dg)$.

## Depends on

- [Irreducible unitary representations of a compact group are finite dimensional](finite-dimensionality-of-irreducible-unitary-representations.md),
  for unitary representations, irreducibility, the finite dimension of $V$ and the characters
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for $dg$ and $L^2(K, dg)$
- [Topological group](../../../Topology/topological-groups/topological-group.md), for the setting

## Proof depends on

- [Irreducible unitary representations of a compact group are finite dimensional](finite-dimensionality-of-irreducible-unitary-representations.md),
  for the finite dimension that identifies the constant in 2 with $1 / \dim V$
- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md),
  for the normalized Haar measure

## Sources

- P. Garrett, *Unitary representations of topological groups*, notes, 3 August 2014,
  <https://www-users.cse.umn.edu/~garrett/m/repns/notes_2014-15/06a_unitary_of_top.pdf>: §12,
  p. 20 (matrix coefficient functions), §13, Theorems [13.0.1] and [13.0.2], pp. 22–23 (Schur
  orthogonality and the formal degree), §25, Corollary [25.0.1] (i) and (iv), p. 35, with
  $Z = \{1\}$ (every irreducible unitary representation is in the discrete series, and its formal
  degree is its dimension divided by the total mass), and §29, Definition [29.0.3] and Theorem
  [29.0.4], pp. 39–40 (the central functions in $L^2$, and the characters, an orthogonal basis of
  them, each of squared norm the total mass). The notes assume throughout that groups are locally
  compact, Hausdorff and countably based (§1, p. 3).
