/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Images

/-!
# Valid test panels from betweenness

A test pair `(y, z)` with leaf sets `S_Y`, `S_Z` below its roots is co-hanging as soon as both
roots lie, in that order, on the path between every leaf of `S_Y` and every leaf of `S_Z`. With
matching distances, a panel built this way satisfies the pair requirements of a battery, and the
difference of its root distances in the two trees is that of any cross pair of leaves.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

theorem ancE_subset_of_prefix' {y a : List Bool} (h : y <+: a) : ancE y ⊆ ancE a := by
  intro e he
  have hy : y ≠ [] := by rintro rfl; simp [ancE] at he
  obtain ⟨p, n0, n1⟩ := (mem_ancE_iff hy).mp he
  have ha : a ≠ [] := by rintro rfl; exact hy (List.prefix_nil.mp h)
  exact (mem_ancE_iff ha).mpr ⟨p.trans h, n0, n1⟩

theorem mem_edgesBelow_ancE {T : UTree X} {y : List Bool} (hy : y ≠ []) {S : Finset X}
    {e : List Bool} (he : e ∈ edgesBelow T y S) :
    e ∉ ancE y ∧ ∃ x ∈ S, e ∈ ancE (uaddr T x) := by
  obtain ⟨hye, hne, x, hx, hex⟩ := mem_edgesBelow_iff.mp he
  have hlen : y.length < e.length :=
    lt_of_le_of_ne hye.length_le fun h => hne (hye.eq_of_length h).symm
  have he0 : e ≠ [] := by rintro rfl; simp at hlen
  have he1 : e ≠ [false] := by
    rintro rfl; have := List.length_pos_of_ne_nil hy
    simp only [List.length_cons, List.length_nil] at hlen; omega
  have hx0 : uaddr T x ≠ [] := by
    intro h; rw [h] at hex; exact he0 (List.prefix_nil.mp hex)
  refine ⟨fun h => ?_, x, hx, (mem_ancE_iff hx0).mpr ⟨hex, he0, he1⟩⟩
  have := ((mem_ancE_iff hy).mp h).1.length_le
  omega

/- **Co-hanging from betweenness.** -/
theorem cohang_of_btw {T : UTree X} {y z : List Bool} (hy0 : y ≠ []) (hz0 : z ≠ [])
    {SY SZ : Finset X} (hSY : SY.Nonempty) (hSZ : SZ.Nonempty)
    (hz : ∀ b ∈ SZ, z <+: uaddr T b)
    (hb : ∀ a ∈ SY, ∀ b ∈ SZ, btw (uaddr T a) y (uaddr T b) ∧ btw y z (uaddr T b)) :
    Disjoint (edgesBelow T y SY) (edgesBelow T z SZ) ∧
      Disjoint (pathE y z) (edgesBelow T y SY ∪ edgesBelow T z SZ) := by
  constructor
  · rw [Finset.disjoint_left]
    intro e hey hez
    obtain ⟨ny, a, ha, hea⟩ := mem_edgesBelow_ancE hy0 hey
    obtain ⟨nz, b, hb', heb⟩ := mem_edgesBelow_ancE hz0 hez
    exact (hb a ha b hb').1 e ⟨⟨fun _ => heb, fun _ => hea⟩, fun h => ny (h.mpr hea)⟩
  · rw [Finset.disjoint_left]
    intro e hp he
    rcases Finset.mem_union.mp he with hey | hez
    · obtain ⟨ny, a, ha, hea⟩ := mem_edgesBelow_ancE hy0 hey
      have hez : e ∈ ancE z := by
        rcases Finset.mem_symmDiff.mp hp with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h ny
        · exact h
      obtain ⟨b, hb'⟩ := hSZ
      have heb : e ∈ ancE (uaddr T b) := ancE_subset_of_prefix' (hz b hb') hez
      exact (hb a ha b hb').1 e ⟨⟨fun _ => heb, fun _ => hea⟩, fun h => ny (h.mpr hea)⟩
    · obtain ⟨nz, b, hb', heb⟩ := mem_edgesBelow_ancE hz0 hez
      have hey : e ∈ ancE y := by
        rcases Finset.mem_symmDiff.mp hp with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h nz
      obtain ⟨a, ha⟩ := hSY
      exact (hb a ha b hb').2 e ⟨⟨fun _ => heb, fun _ => hey⟩, fun h => nz (h.mpr hey)⟩

/- A test subtree with its leaves below a vertex. -/
theorem testTree_of_below {T : UTree X} (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels)
    {y : List Bool} (hy0 : y ≠ []) {S : Finset X} (hS : S.Nonempty)
    (hy : ∀ a ∈ S, y <+: uaddr T a) :
    ∃ R, testTree T y S = some R ∧ R.labels.toFinset = S := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨t, ht⟩ : ∃ t, usub T y = some t :=
    Option.isSome_iff_exists.mp (usub_isSome_of_prefix (hy a ha) hy0
      (by rw [usub_uaddr (hL a)]; rfl))
  have hsub : S ⊆ rtreeLeafset t := fun x hx => by
    rw [← ubelow_of_usub ht]; exact (mem_ubelow_iff hnd (hL x) hy0).mpr (hy x hx)
  rcases hp : prune S t with _ | R
  · rw [prune_eq_none_iff] at hp
    have : a ∈ S ∩ rtreeLeafset t := Finset.mem_inter.mpr ⟨ha, hsub ha⟩
    rw [hp] at this; simp at this
  · refine ⟨R, by simp [testTree, ht, hp], ?_⟩
    rw [prune_labels hp, Finset.inter_eq_left.mpr hsub]

omit [DecidableEq X] in
theorem edist_comm (T : UTree X) (a b : List Bool) : edist T a b = edist T b a := by
  unfold edist pathE; rw [symmDiff_comm]

/- **A valid test panel**: betweenness of the roots in both trees, leaves below the roots in
`T#`, and matching give the pair requirements, and the root-distance difference is that of any
cross pair of leaves. -/
theorem panel_valid {T₀ T₁ : UTree X} (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
    (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels) {ℓ ℘ : ℕ}
    {y₀ z₀ y₁ z₁ : List Bool} {SY SZ : Finset X} {RY RZ : RTreeU X}
    (hRY : testTree T₀ y₀ SY = some RY) (hSY : RY.labels.toFinset = SY) (hDY : LocDense ℓ ℘ RY)
    (hRZ : testTree T₀ z₀ SZ = some RZ) (hSZ : RZ.labels.toFinset = SZ) (hDZ : LocDense ℓ ℘ RZ)
    (hSY0 : SY.Nonempty) (hSZ0 : SZ.Nonempty)
    (h0 : ∀ a ∈ SY, ∀ b ∈ SZ, btw (uaddr T₀ a) y₀ (uaddr T₀ b) ∧ btw y₀ z₀ (uaddr T₀ b))
    (hy1 : y₁ ≠ []) (hz1 : z₁ ≠ []) (hb1 : ∀ a ∈ SY, y₁ <+: uaddr T₁ a)
    (hc1 : ∀ b ∈ SZ, z₁ <+: uaddr T₁ b)
    (h1 : ∀ a ∈ SY, ∀ b ∈ SZ, btw (uaddr T₁ a) y₁ (uaddr T₁ b) ∧ btw y₁ z₁ (uaddr T₁ b))
    (hMY : Matching T₀ T₁ y₀ y₁ SY) (hMZ : Matching T₀ T₁ z₀ z₁ SZ) :
    PairOK T₀ ℓ ℘ y₀ z₀ SY SZ ∧ PairCoh T₁ y₁ z₁ SY SZ ∧
      ∀ a ∈ SY, ∀ b ∈ SZ, edist T₀ y₀ z₀ - edist T₁ y₁ z₁ =
        edist T₀ (uaddr T₀ a) (uaddr T₀ b) - edist T₁ (uaddr T₁ a) (uaddr T₁ b) := by
  obtain ⟨tY, htY, hpY⟩ := testTree_some hRY
  obtain ⟨tZ, htZ, hpZ⟩ := testTree_some hRZ
  have bZ := below_of_prune hnd₀ htZ hpZ hSZ
  have hy00 := ne_nil_of_usub htY
  have hz00 := ne_nil_of_usub htZ
  obtain ⟨c0, d0⟩ := cohang_of_btw hy00 hz00 hSY0 hSZ0 (fun b hb => (bZ b hb).2) h0
  obtain ⟨c1, d1⟩ := cohang_of_btw hy1 hz1 hSY0 hSZ0 hc1 h1
  obtain ⟨R1, hR1, hS1⟩ := testTree_of_below hnd₁ hL₁ hy1 hSY0 hb1
  obtain ⟨R2, hR2, hS2⟩ := testTree_of_below hnd₁ hL₁ hz1 hSZ0 hc1
  refine ⟨⟨⟨RY, hRY, hSY, hDY⟩, ⟨RZ, hRZ, hSZ, hDZ⟩, c0, d0⟩, ⟨⟨R1, hR1, hS1⟩, ⟨R2, hR2, hS2⟩,
    c1, d1⟩, fun a ha b hb => ?_⟩
  -- distances add up through the roots in both trees
  have u0 : ∀ x : X, usub T₀ (uaddr T₀ x) = some (.leaf x) := fun x => usub_uaddr (hL₀ x)
  have u1 : ∀ x : X, usub T₁ (uaddr T₁ x) = some (.leaf x) := fun x => usub_uaddr (hL₁ x)
  obtain ⟨ty1, hty1⟩ : ∃ t, usub T₁ y₁ = some t := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix (hb1 a ha) hy1 (by rw [u1 a]; rfl))
  obtain ⟨tz1, htz1⟩ : ∃ t, usub T₁ z₁ = some t := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix (hc1 b hb) hz1 (by rw [u1 b]; rfl))
  have e0a := edist_btw (u0 a) htY (u0 b) (h0 a ha b hb).1
  have e0b := edist_btw htY htZ (u0 b) (h0 a ha b hb).2
  have e1a := edist_btw (u1 a) hty1 (u1 b) (h1 a ha b hb).1
  have e1b := edist_btw hty1 htz1 (u1 b) (h1 a ha b hb).2
  have m1 := hMY.2 a ha
  have m2 := hMZ.2 b hb
  rw [edist_comm T₀ (uaddr T₀ a) y₀, edist_comm T₁ (uaddr T₁ a) y₁] at *
  linarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
