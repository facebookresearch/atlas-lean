/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Product of two solvable normal subgroups is solvable

This module proves that if `H` and `K` are solvable normal subgroups of a group `G`, then their
join `H ⊔ K` (which equals the set product `HK`) is solvable.

## Main statements

* `MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted.product_solvable_normal_subgroups`:
  for solvable normal subgroups `H` and `K` of `G`, `H ⊔ K` is solvable.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted

/-- **Product of two solvable normal subgroups is solvable.** Let $G$ be a group and let $H$ and
$K$ be normal subgroups of $G$. If $H$ and $K$ are solvable, then the subgroup $HK = \{hk : h \in
H, k \in K\}$ of $G$ is solvable. The product $HK$ is formalized as `H ⊔ K`, whose carrier
coincides with the set product by `Subgroup.mul_normal`.

Source: K. Conrad, _Subgroup series I_, author's PDF generated 18 June 2025, Corollary 5.13(2),
p. 17, https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf -/
@[nolint unusedArguments]
public theorem product_solvable_normal_subgroups {G : Type*} [Group G]
    (H K : Subgroup G) (hH : H.Normal) (hK : K.Normal)
    (hHs : Group.IsSolvable ↥H) (hKs : Group.IsSolvable ↥K) :
    Group.IsSolvable ↥(H ⊔ K) := by
  let _ : H.Normal := hH
  let _ : K.Normal := hK
  let _ : Group.IsSolvable ↥H := hHs
  let _ : Group.IsSolvable ↥K := hKs
  rw [sup_comm]
  let N : Subgroup ↥(K ⊔ H) := H.subgroupOf (K ⊔ H)
  let _ : N.Normal := Subgroup.normal_subgroupOf
  let _ : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf
  let _ : Group.IsSolvable ↥N :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe (le_sup_right : H ≤ K ⊔ H)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe (le_sup_right : H ≤ K ⊔ H)).injective
  let _ : Group.IsSolvable (↥(K ⊔ H) ⧸ N) :=
    Group.isSolvable_of_surjective
      (f := (QuotientGroup.quotientInfEquivProdNormalQuotient K H).toMonoidHom)
      (QuotientGroup.quotientInfEquivProdNormalQuotient K H).surjective
  exact Group.isSolvable_of_subgroup_quotient N

end MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted
