# Quotients of the unit filtration of a local field

Let $B$ be a discrete valuation ring with maximal ideal $\mathfrak{m}$ and residue field $k = B/\mathfrak{m}$.
Write $U = B^\times$ and $U^i = 1 + \mathfrak{m}^i$ for integers $i \ge 1$.
For a local field $L$ in the sense of Fontaine–Ouyang (a complete discretely valued field with perfect residue
field of characteristic $p > 0$), take $B = \mathcal{O}_L$, its ring of integers. Then $U = U_L$ and $U^i = U_L^i$.

1. Reduction modulo $\mathfrak{m}$ induces a group isomorphism $U/U^1 \cong k^\times$.
2. For each $i \ge 1$, the map $1 + y \mapsto y \bmod \mathfrak{m}^{i+1}$ for $y \in \mathfrak{m}^i$ induces a
   canonical isomorphism from $U^i/U^{i+1}$ to the additive group of $\mathfrak{m}^i/\mathfrak{m}^{i+1}$.
   For each uniformizer $\pi$ (a generator of $\mathfrak{m}$), the map sending the class of $r \in B$ in $k$
   to the class of $r\pi^i$ in $\mathfrak{m}^i/\mathfrak{m}^{i+1}$ is a $k$-linear isomorphism. Its inverse
   identifies the graded piece with the additive group of $k$ by dividing by $\pi^i$ and reducing modulo
   $\mathfrak{m}$. This identification uses the choice of $\pi$.

For item 1 over an arbitrary valuation subring of a field, see Mathlib's
`ValuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits`.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3, p. 21 (the notation $U_L$, $U_L^i$); §1.3.1, p. 23, Proposition 1.63 ("We recall the following result from
  study of units of local fields": $U_L/U_L^1 = k_L^\times$, and $U_L^i/U_L^{i+1}$ "canonically isomorphic to the group
  $\mathfrak{m}_L^i/\mathfrak{m}_L^{i+1}$, which is itself isomorphic (non-canonically) to the additive group of the
  residue field $k_L$").
