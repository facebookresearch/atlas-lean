/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Solvable

@[expose] public section

namespace MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted

/-- **Product of two solvable normal subgroups is solvable.** Let $G$ be a group and let $H$ and
$K$ be normal subgroups of $G$. If $H$ and $K$ are solvable, then the subgroup $HK = \{hk : h \in
H, k \in K\}$ of $G$ is solvable. The product $HK$ is formalized as `H ⊔ K`, whose carrier
coincides with the set product by `Subgroup.mul_normal`.

Source: K. Conrad, _Subgroup series I_, author's PDF generated 18 June 2025, Corollary 5.13(2),
p. 17, https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf -/
public theorem_wanted product_solvable_normal_subgroups {G : Type*} [Group G]
    (H K : Subgroup G) (hH : H.Normal) (hK : K.Normal)
    (hHs : Group.IsSolvable ↥H) (hKs : Group.IsSolvable ↥K) :
    Group.IsSolvable ↥(H ⊔ K)

end MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted
