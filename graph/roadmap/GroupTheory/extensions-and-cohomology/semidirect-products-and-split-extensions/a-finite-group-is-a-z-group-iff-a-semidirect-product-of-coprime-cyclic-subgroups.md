# A finite group is a Z-group exactly when it is a semidirect product of two cyclic subgroups of coprime orders

Let $G$ be a finite group. Then $G$ is a Z-group (every Sylow subgroup of $G$ is cyclic) if and only if there exist subgroups $N$ and $H$ of $G$ and a homomorphism $\varphi\colon H \to \operatorname{Aut}(N)$ such that $N$ and $H$ are cyclic, their orders $|N|$ and $|H|$ are coprime, and $G$ is isomorphic to the semidirect product $N \rtimes_\varphi H$.

## Remarks

The source's claims beyond the statement above. Conrad, Remark 10.3, p. 23, citing Isaacs, *Finite Group Theory*: "a finite group $G$ has all Sylow subgroups being cyclic if and only if $G \cong G' \rtimes (G/G')$ where $G'$ and $G/G'$ are both cyclic with relatively prime orders", where $G'$ is the commutator subgroup.

## Sources

- K. Conrad, *Semidirect products*, expository note, <https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf> (version dated 25 April 2026), Remark 10.3, p. 23.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`isZGroup_iff_exists_mulEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L320 "isZGroup_iff_exists_mulEquiv"), in `Mathlib.GroupTheory.SpecificGroups.ZGroup`.
