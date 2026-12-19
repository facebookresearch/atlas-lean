# Nilpotent group

For a group $G$, define the upper central series by $Z_0(G)=1$ and by taking $Z_{i+1}(G)$ to be the inverse image of the center of $G/Z_i(G)$ under the quotient homomorphism.

The group $G$ is **nilpotent** if $Z_c(G)=G$ for some natural number $c$. No finiteness assumption is part of this definition. The trivial group is included, with $c=0$.

## Sources

- Mathlib, [`Group.IsNilpotent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L230 "Group.IsNilpotent").
