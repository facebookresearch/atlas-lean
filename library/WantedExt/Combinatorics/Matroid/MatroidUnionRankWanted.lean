/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import MathlibExt.Combinatorics.Matroid.MatroidUnion

/-! # Union rank on a finite set for a finite family of matroids with a common ground set -/

namespace Matroid

/-- **Edmonds' matroid union theorem.** Let `M` be a finite family of matroids on a common
ground set `E` and let `X` be any finite set in the ambient type. The rank of the union on `X`
is the minimum of $|X \setminus U| + \sum_i r_{M_i}(U)$ over all subsets `U` of `X`. It is
also the maximum size of a subset of `X` that is a union of independent sets, one from each
`M i`, with overlaps allowed.

We take the union on the subtype `X`: pulling each matroid back along the inclusion preserves
exactly the independent sets contained in `X`. Thus `E` need not be finite. The common ground
hypothesis `_hE` records the convention of the statement; `finiteUnion` itself permits different
grounds.

Source: ATLAS, *Edmonds' matroid union theorem* (`af_1da489e68c2ab85d220d8140`, statement)
and *Matroid union* (`af_36b9c6f068810dac3fb46dce`, definition).
References listed there (not read; unverified). -/
public theorem_wanted edmonds_matroid_union {α ι : Type*} [inst : Fintype ι]
    (M : ι → Matroid α) {E : Set α} (_hE : ∀ i, (M i).E = E) (X : Set α) (hX : X.Finite) :
    letI : Finite X := hX.to_subtype
    let N := finiteUnion fun i ↦ (M i).comap (Subtype.val : X → α)
    IsLeast ((fun U : Set α ↦ (X \ U).encard + ∑ i, (M i).eRk U) '' 𝒫 X) N.eRank ∧
      IsGreatest (Set.encard '' {I : Set X | N.Indep I}) N.eRank

end Matroid
