# Quotients of the unit filtration of a local field

Let $B$ be a discrete valuation ring, such as the ring of integers of a local field, with maximal ideal $\mathfrak{m}$ and [residue field](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) $k$, and let $U^i = 1 + \mathfrak{m}^i \subseteq B^\times$ be its [principal units](../../local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units.md) of level $i$, for $i \ge 1$. Then:

1. reduction modulo $\mathfrak{m}$ induces an isomorphism $B^\times/U^1 \cong k^\times$, sending the class of a unit $u$ to the reduction of $u$;
2. for $i \ge 1$, the map $1 + y \mapsto y \bmod \mathfrak{m}^{i+1}$ induces an isomorphism of $U^i/U^{i+1}$ with the additive group [$\mathfrak{m}^i/\mathfrak{m}^{i+1}$](../tame-ramification-and-the-different/maximal-ideal-graded-piece.md), sending the class of $u$ to the class of $u - 1$, which involves no choice; and for every uniformizer $\varpi$, the map $k \to \mathfrak{m}^i/\mathfrak{m}^{i+1}$ sending the class of $r$ to the class of $r\varpi^i$ is a $k$-linear isomorphism, whose inverse is multiplication by $\varpi^{-i}$ and which depends on $\varpi$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3, p. 21 (the notation $U_L$, $U_L^i$); §1.3.1, p. 23, Proposition 1.63 ("We recall the following result from
  study of units of local fields": $U_L/U_L^1 = k_L^\times$, and $U_L^i/U_L^{i+1}$ "canonically isomorphic to the group
  $\mathfrak{m}_L^i/\mathfrak{m}_L^{i+1}$, which is itself isomorphic (non-canonically) to the additive group of the
  residue field $k_L$"). The source states this for $U_L = \mathcal O_L^\times$, where $L$ is a finite Galois extension of a local field $K$, a local field being a complete discrete valuation field whose residue field is perfect of characteristic $p > 0$ (Definition 1.16, p. 7); the statement for any discrete valuation ring is derived here.
