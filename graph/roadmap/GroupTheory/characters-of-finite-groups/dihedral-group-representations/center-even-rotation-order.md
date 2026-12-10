# Center of a finite dihedral group with even rotation order

If $n=2m\ge4$ and $r$ is the counterclockwise rotation through $2\pi/n$ in the dihedral group $D_n$ of order $2n$, then $Z(D_n)=\{1,r^m\}$.

## Depends on

- [Dihedral group](../../group-basics/products-and-standard-examples/dihedral-group.md)
- [Center of a group](../../group-basics/group-center.md)

## Proof depends on

- [Conjugacy classes in a dihedral group with even rotation order](conjugacy-classes-even-rotation-order.md)

## Sources

- K. Conrad, [*Dihedral groups*](https://kconrad.math.uconn.edu/blurbs/grouptheory/dihedral.pdf), August 2023 PDF, §2, p. 3 (generators); §3, Theorem 3.4, p. 6 (even case); §4, p. 8, after Theorem 4.1 (singleton classes).
- For the subgroup formulation, including the infinite dihedral group at parameter zero: [`DihedralGroup.center_eq_closure_of_even_ne_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L315 "DihedralGroup.center_eq_closure_of_even_ne_two").
