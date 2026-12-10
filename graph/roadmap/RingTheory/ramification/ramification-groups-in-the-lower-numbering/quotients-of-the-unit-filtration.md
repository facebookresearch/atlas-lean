# Quotients of the unit filtration of a local field

Let $L$ be a local field in the sense of Fontaine–Ouyang, a complete discretely valued field whose residue field is
perfect of characteristic $p > 0$, with ring of integers $\mathcal{O}_L$, maximal ideal $\mathfrak{m}_L$ and residue
field $k_L$, let $U_L = \mathcal{O}_L^\times$ and $U_L^i = 1 + \mathfrak{m}_L^i$ for $i \ge 1$. Then:

1. reduction modulo $\mathfrak{m}_L$ induces an isomorphism $U_L/U_L^1 \cong k_L^\times$;
2. for $i \ge 1$, the map $1 + y \mapsto y \bmod \mathfrak{m}_L^{i+1}$ induces an isomorphism of
   $U_L^i/U_L^{i+1}$ with the additive group $\mathfrak{m}_L^i/\mathfrak{m}_L^{i+1}$, which does not depend on any
   choice; and multiplication by $\pi_L^{-i}$ for a uniformizer $\pi_L$ identifies $\mathfrak{m}_L^i/\mathfrak{m}_L^{i+1}$
   with the additive group of $k_L$, an isomorphism that depends on $\pi_L$.

Item 1 holds for any valuation subring of a field, as Mathlib's
`ValuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits`.

## Depends on

This page has no prerequisites.

## Proof depends on

This page has no prerequisites.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3, p. 21 (the notation $U_L$, $U_L^i$); §1.3.1, p. 23, Proposition 1.63 ("We recall the following result from
  study of units of local fields": $U_L/U_L^1 = k_L^\times$, and $U_L^i/U_L^{i+1}$ "canonically isomorphic to the group
  $\mathfrak{m}_L^i/\mathfrak{m}_L^{i+1}$, which is itself isomorphic (non-canonically) to the additive group of the
  residue field $k_L$").
