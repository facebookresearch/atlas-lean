# A group with a normal subgroup and a complement is a semidirect product

Let $G$ be a group, $H$ a normal subgroup and $K$ a subgroup such that $H$ and $K$ are complements: every $g \in G$ can be written uniquely as $g = hk$ with $h \in H$ and $k \in K$. Let $K$ act on $H$ by conjugation, $\varphi(k)(h) = k h k^{-1}$. Then $(h, k) \mapsto hk$ is an isomorphism of groups $H \rtimes_\varphi K \to G$.

**Remark (not part of the linked statement).** The complement condition is equivalent to $HK = G$ and $H \cap K = 1$ (Milne, p. 46, condition (15)).

## Sources

- At the Mathlib revision below, the equivalent complement condition is given by `Subgroup.IsComplement.mul_eq`, `Subgroup.IsComplement'.disjoint` and `Subgroup.isComplement'_of_disjoint_and_mul_eq_univ` in `Mathlib.GroupTheory.Complement`.
- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Definition 3.8 and condition (15), p. 46.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`SemidirectProduct.mulEquivSubgroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SemidirectProduct.lean#L238 "SemidirectProduct.mulEquivSubgroup").
