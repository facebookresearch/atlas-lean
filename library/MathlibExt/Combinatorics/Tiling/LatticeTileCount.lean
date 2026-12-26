/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Complement

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases

/-!
# Counting translational tiles of the integer lattice

For each fixed positive dimension `d`, the number of subsets of `{1, …, n}^d` that tile
`ℤ^d` by translations has exponential growth with base `3^(1/3)` and exponent
`n^d + o(n^d)`.

The lower bound counts choices of representatives of residue classes. For the upper bound,
tiles of low density are counted directly. Every tile of higher density is a maximal
independent set of the conflict graph associated to a small set of translations.

The proof is promoted from an earlier FormalizedPapers formalization of Theorem 1 of
Itai Benjamini, Gady Kozma and Elad Tzalik, *The number of tiles of ℤ^d*, arXiv:2303.07956v2,
in `FormalizedPapers.Combinatorics.BenjaminiKozmaTzalik2023.NumberOfTiles.NumberOfTiles`.
-/

open Finset Filter
open scoped Topology

namespace DiscreteTiling

/-- The number of subsets of the integer box `{1, …, n}^d` admitting an additive complement
in `Fin d → ℤ`. -/
@[expose] public noncomputable def latticeTileCount (n d : ℕ) : ℕ := by
  classical
  exact ((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (n : ℤ)).powerset.filter
    fun (S : Finset (Fin d → ℤ)) ↦ ∃ T : Set (Fin d → ℤ), AddSubgroup.IsComplement T ↑S).card

private def latticeCube (n d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 1 (n : ℤ)

private lemma latticeTileCount_of_cube_eq_singleton {n d : ℕ} {x : Fin d → ℤ}
    (h : latticeCube n d = {x}) : latticeTileCount n d = 1 := by
  classical
  have htile : ∃ T : Set (Fin d → ℤ), AddSubgroup.IsComplement T {x} :=
    ⟨Set.univ, AddSubgroup.isComplement_univ_singleton⟩
  unfold latticeCube at h
  rw [latticeTileCount, h]
  apply Finset.card_eq_one.mpr
  refine ⟨{x}, ?_⟩
  ext S
  simp only [mem_filter, mem_powerset, subset_singleton_iff, mem_singleton]
  constructor
  · rintro ⟨rfl | hS, hT⟩
    · obtain ⟨T, hT⟩ := hT
      have hbad := AddSubgroup.not_isComplement_empty_right (S := T)
      exact (hbad (by simpa only [coe_empty] using hT)).elim
    · exact hS
  · rintro rfl
    exact ⟨Or.inr rfl, by simpa using htile⟩

/-- In dimension zero the lattice consists of a single point, which is its only tile. -/
@[simp] public theorem latticeTileCount_zero_dim (n : ℕ) : latticeTileCount n 0 = 1 := by
  classical
  apply latticeTileCount_of_cube_eq_singleton (x := 0)
  ext x
  simp only [latticeCube, Fintype.mem_piFinset, mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩

/-- A box of side length zero in positive dimension contains no tiles. -/
public theorem latticeTileCount_zero_side {d : ℕ} (hd : 0 < d) : latticeTileCount 0 d = 0 := by
  classical
  have h : latticeCube 0 d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hx ⟨0, hd⟩)
    exact (by decide : ¬ (1 : ℤ) ≤ 0) (hi.1.trans hi.2)
  unfold latticeCube at h
  rw [latticeTileCount, h, powerset_empty, filter_singleton]
  simp [AddSubgroup.not_isComplement_empty_right]

/-- The unit box contains exactly one tile, namely its single point. -/
@[simp] public theorem latticeTileCount_one (d : ℕ) : latticeTileCount 1 d = 1 := by
  classical
  apply latticeTileCount_of_cube_eq_singleton (x := fun _ ↦ 1)
  simp [latticeCube, Fintype.piFinset_singleton]

/-- The tile count is monotone in the side length at each fixed dimension. -/
public theorem latticeTileCount_mono (d : ℕ) : Monotone (fun n ↦ latticeTileCount n d) := by
  intro m n hmn
  classical
  unfold latticeTileCount
  apply card_le_card
  apply filter_subset_filter
  apply powerset_mono.mpr
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  exact mem_Icc.mpr ⟨h₁, h₂.trans (by exact_mod_cast hmn)⟩

private noncomputable def maximalFamilies {α : Type*}
    (R : α → α → Prop) (U : Finset α) : Finset (Finset α) := by
  classical
  exact U.powerset.filter fun S =>
    (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) ∧
    (∀ x ∈ U, ∃ y ∈ S, x = y ∨ R x y)

private noncomputable def closedNeighbors {α : Type*}
    (R : α → α → Prop) (U : Finset α) (x : α) : Finset α := by
  classical
  exact U.filter fun y => y = x ∨ R x y

private lemma mem_maximalFamilies {α : Type*}
    {R : α → α → Prop} {U S : Finset α} :
    S ∈ maximalFamilies R U ↔ S ⊆ U ∧
    (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) ∧
    (∀ x ∈ U, ∃ y ∈ S, x = y ∨ R x y) := by
  classical
  simp [maximalFamilies]

private lemma mem_closedNeighbors {α : Type*}
    {R : α → α → Prop} {U : Finset α} {x y : α} :
    y ∈ closedNeighbors R U x ↔ y ∈ U ∧ (y = x ∨ R x y) := by
  classical
  simp [closedNeighbors]

private lemma nat_cube_le_three_pow (n : ℕ) : (n : ℝ) ^ 3 ≤ 3 ^ n := by
  have step : ∀ k : ℕ, 3 ≤ k → ((k : ℝ) + 1) ^ 3 ≤ 3 * (k : ℝ) ^ 3 := by
    intro k hk
    have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hsq : 9 ≤ (k : ℝ) ^ 2 := by nlinarith
    have hcu : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
    nlinarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 3
    · interval_cases n <;> norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hk : 3 ≤ k := by omega
      calc
        ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 3 * (k : ℝ) ^ 3 := by
          simpa only [Nat.cast_add, Nat.cast_one] using step k hk
        _ ≤ 3 * 3 ^ k := mul_le_mul_of_nonneg_left (ih k (by omega)) (by norm_num)
        _ = 3 ^ (k + 1) := by rw [pow_succ]; ring

private lemma nat_le_exp_third (n : ℕ) :
    (n : ℝ) ≤ Real.exp (Real.log 3 / 3 * n) := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (Real.exp_nonneg _)
  calc
    (n : ℝ) ^ 3 ≤ 3 ^ n := nat_cube_le_three_pow n
    _ = Real.exp (Real.log 3 / 3 * n) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      have he : (3 : ℝ) * (Real.log 3 / 3 * n) = (n : ℝ) * Real.log 3 := by ring
      rw [he, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]

private lemma maximal_remove {α : Type*} [DecidableEq α]
    {R : α → α → Prop} (hsym : ∀ x y, R x y → R y x)
    {U S : Finset α} {v : α}
    (hS : S ∈ maximalFamilies R U) (hv : v ∈ S) :
    S.erase v ∈ maximalFamilies R (U \ closedNeighbors R U v) := by
  classical
  obtain ⟨hsub, hi, hm⟩ := mem_maximalFamilies.mp hS
  apply mem_maximalFamilies.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxv, hxS⟩ := mem_erase.mp hx
    refine mem_sdiff.mpr ⟨hsub hxS, ?_⟩
    intro h
    rcases (mem_closedNeighbors.mp h).2 with h | h
    · exact hxv h
    · exact hi v hv x hxS h
  · intro x hx y hy
    exact hi x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  · intro x hx
    obtain ⟨hxU, hxN⟩ := mem_sdiff.mp hx
    obtain ⟨y, hy, hxy⟩ := hm x hxU
    have hyv : y ≠ v := by
      intro he
      subst y
      apply hxN
      apply mem_closedNeighbors.mpr
      exact ⟨hxU, hxy.imp id (hsym x v)⟩
    exact ⟨y, mem_erase.mpr ⟨hyv, hy⟩, hxy⟩

private lemma maximalFamilies_bound {α : Type*}
    (R : α → α → Prop) (hsym : ∀ x y, R x y → R y x)
    (U : Finset α) :
    ((maximalFamilies R U).card : ℝ) ≤
      Real.exp (Real.log 3 / 3 * U.card) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨v, hv, hmin⟩ := U.exists_min_image (fun x => (closedNeighbors R U x).card) hU
      let N := closedNeighbors R U v
      have hNU : N ⊆ U := filter_subset _ _
      have hvN : v ∈ N := mem_closedNeighbors.mpr ⟨hv, Or.inl rfl⟩
      have hcover : maximalFamilies R U ⊆
          N.biUnion (fun w => (maximalFamilies R U).filter fun S => w ∈ S) := by
        intro S hS
        obtain ⟨w, hw, hvw⟩ := (mem_maximalFamilies.mp hS).2.2 v hv
        apply mem_biUnion.mpr
        refine ⟨w, mem_closedNeighbors.mpr ⟨(mem_maximalFamilies.mp hS).1 hw, ?_⟩,
          mem_filter.mpr ⟨hS, hw⟩⟩
        exact hvw.imp Eq.symm id
      have hfiber (w : α) (hw : w ∈ N) :
          (((maximalFamilies R U).filter fun S => w ∈ S).card : ℝ) ≤
            Real.exp (Real.log 3 / 3 * ((U.card : ℝ) - N.card)) := by
        have hwU := hNU hw
        have hwW : w ∈ closedNeighbors R U w := mem_closedNeighbors.mpr ⟨hwU, Or.inl rfl⟩
        have hWsub : closedNeighbors R U w ⊆ U := filter_subset _ _
        have hh : U \ closedNeighbors R U w ⊂ U :=
          sdiff_ssubset hWsub ⟨w, hwW⟩
        have hcard : ((maximalFamilies R U).filter fun S => w ∈ S).card ≤
            (maximalFamilies R (U \ closedNeighbors R U w)).card := by
          apply card_le_card_of_injOn (fun S => S.erase w)
          · intro S hS
            exact maximal_remove hsym (mem_filter.mp hS).1 (mem_filter.mp hS).2
          · intro S hS S' hS' he
            have h1 := (mem_filter.mp hS).2
            have h2 := (mem_filter.mp hS').2
            calc
              S = insert w (S.erase w) := (insert_erase h1).symm
              _ = insert w (S'.erase w) := congrArg (insert w) he
              _ = S' := insert_erase h2
        calc
          _ ≤ ((maximalFamilies R (U \ closedNeighbors R U w)).card : ℝ) := by exact_mod_cast hcard
          _ ≤ Real.exp (Real.log 3 / 3 * (U \ closedNeighbors R U w).card) := ih _ hh
          _ ≤ Real.exp (Real.log 3 / 3 * ((U.card : ℝ) - N.card)) := by
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hc := card_sdiff_add_card_eq_card hWsub
            have hmn := hmin w hwU
            have hc' : ((U \ closedNeighbors R U w).card : ℝ) +
                (closedNeighbors R U w).card = U.card := by exact_mod_cast hc
            have hmn' : (N.card : ℝ) ≤ (closedNeighbors R U w).card := by exact_mod_cast hmn
            linarith
      calc
        ((maximalFamilies R U).card : ℝ) ≤
            ((N.biUnion fun w => (maximalFamilies R U).filter fun S => w ∈ S).card : ℝ) := by
          exact_mod_cast card_le_card hcover
        _ ≤ ∑ w ∈ N, (((maximalFamilies R U).filter fun S => w ∈ S).card : ℝ) := by
          exact_mod_cast (card_biUnion_le :
            (N.biUnion (fun w => (maximalFamilies R U).filter fun S => w ∈ S)).card ≤ _)
        _ ≤ ∑ _w ∈ N, Real.exp (Real.log 3 / 3 * ((U.card : ℝ) - N.card)) :=
          sum_le_sum hfiber
        _ = (N.card : ℝ) * Real.exp (Real.log 3 / 3 * ((U.card : ℝ) - N.card)) := by simp
        _ ≤ Real.exp (Real.log 3 / 3 * N.card) *
            Real.exp (Real.log 3 / 3 * ((U.card : ℝ) - N.card)) :=
          mul_le_mul_of_nonneg_right (nat_le_exp_third N.card) (Real.exp_nonneg _)
        _ = Real.exp (Real.log 3 / 3 * U.card) := by
          rw [← Real.exp_add]
          congr 1
          ring
    · have he : U = ∅ := not_nonempty_iff_eq_empty.mp hU
      subst U
      have hle := card_filter_le (∅ : Finset α).powerset
        (fun S => (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) ∧
          ∀ x ∈ (∅ : Finset α), ∃ y ∈ S, x = y ∨ R x y)
      simpa [maximalFamilies] using (show ((maximalFamilies R ∅).card : ℝ) ≤ 1 by
        exact_mod_cast (show (maximalFamilies R ∅).card ≤ 1 by simpa [maximalFamilies] using hle))

private lemma cube_mem {n d : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeCube n d ↔ ∀ i, 1 ≤ x i ∧ x i ≤ n := by
  simp [latticeCube, Fintype.mem_piFinset]

private lemma cube_card (n d : ℕ) : (latticeCube n d).card = n ^ d := by
  simp [latticeCube, Fintype.card_piFinset, Int.card_Icc]

private def shiftBox (n d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

private def sumBox (n d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (1 - (n : ℤ)) (2 * n)

private lemma shiftBox_card (n d : ℕ) : (shiftBox n d).card = (2 * n + 1) ^ d := by
  have h : ((n : ℤ) + 1 + (n : ℤ)).toNat = 2 * n + 1 := by omega
  simp [shiftBox, Fintype.card_piFinset, Int.card_Icc, h]

private lemma sumBox_card (n d : ℕ) : (sumBox n d).card = 3 ^ d * n ^ d := by
  have h : (2 * (n : ℤ) + 1 - (1 - n)).toNat = 3 * n := by omega
  simp [sumBox, Fintype.card_piFinset, Int.card_Icc, h, mul_pow]

private def conflict {d : ℕ} (T : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) : Prop :=
  x ≠ y ∧ ∃ z ∈ T, ∃ w ∈ T, x + z = y + w

private lemma conflict_symm {d : ℕ} (T : Finset (Fin d → ℤ)) (x y : Fin d → ℤ)
    (h : conflict T x y) : conflict T y x := by
  obtain ⟨hne, z, hz, w, hw, he⟩ := h
  exact ⟨hne.symm, w, hw, z, hz, he.symm⟩

private lemma local_translations {n d : ℕ} (hn : 0 < n) {S : Finset (Fin d → ℤ)}
    (hsub : S ⊆ latticeCube n d)
    (ht : ∃ T : Set (Fin d → ℤ), AddSubgroup.IsComplement T (S : Set (Fin d → ℤ)))
    (hdense : n ^ d ≤ 12 * S.card) :
    ∃ T : Finset (Fin d → ℤ), T ⊆ shiftBox n d ∧ T.card ≤ 12 * 3 ^ d ∧
      S ∈ maximalFamilies (conflict T) (latticeCube n d) := by
  classical
  obtain ⟨T₀, hT₀⟩ := ht
  have hunique := AddSubgroup.isComplement_iff_existsUnique_neg_add_mem.mp hT₀
  obtain ⟨z₀, -, -⟩ := hunique 0
  let T₁ : Set (Fin d → ℤ) := {z | z + z₀.val ∈ T₀}
  have hzero : (0 : Fin d → ℤ) ∈ T₁ := by simpa only [T₁, Set.mem_ofPred_eq, zero_add] using z₀.property
  have htiling : ∀ x : Fin d → ℤ, ∃! z, z ∈ T₁ ∧ x - z ∈ S := by
    intro x
    obtain ⟨z, hz, huniq⟩ := hunique (x + z₀.val)
    refine ⟨z.val - z₀.val, ⟨?_, ?_⟩, ?_⟩
    · simpa only [T₁, Set.mem_ofPred_eq, sub_add_cancel] using z.property
    · change -z.val + (x + z₀.val) ∈ S at hz
      convert hz using 1
      abel
    · intro w hw
      have he := huniq ⟨w + z₀.val, hw.1⟩ (by
        change -(w + z₀.val) + (x + z₀.val) ∈ S
        convert hw.2 using 1
        abel)
      exact eq_sub_iff_add_eq.mpr (congrArg Subtype.val he)
  let T := (shiftBox n d).filter fun z => z ∈ T₁
  have hTin : ∀ z ∈ T, z ∈ T₁ := fun _ hz => (mem_filter.mp hz).2
  have hdiff {x s : Fin d → ℤ} (hx : x ∈ latticeCube n d)
      (hs : s ∈ latticeCube n d) : x - s ∈ shiftBox n d := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hx' := cube_mem.mp hx i
    have hs' := cube_mem.mp hs i
    simp only [mem_Icc, Pi.sub_apply]
    omega
  have hcover : ∀ x ∈ latticeCube n d, ∃ z ∈ T, x - z ∈ S := by
    intro x hx
    obtain ⟨z, hz, _⟩ := htiling x
    refine ⟨z, mem_filter.mpr ⟨?_, hz.1⟩, hz.2⟩
    convert hdiff hx (hsub hz.2) using 1; abel
  have h0T : (0 : Fin d → ℤ) ∈ T := by
    apply mem_filter.mpr
    refine ⟨?_, hzero⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    simp
  have hdisj {s s' z z' : Fin d → ℤ} (hs : s ∈ S) (hs' : s' ∈ S)
      (hz : z ∈ T) (hz' : z' ∈ T) (he : s + z = s' + z') : s = s' ∧ z = z' := by
    have hp : ∀ w, w ∈ T → s + z - w ∈ S → w = z := by
      intro w hw hsw
      obtain ⟨u, _, hu⟩ := htiling (s + z)
      have hzu := hu z ⟨hTin z hz, by simpa using hs⟩
      exact (hu w ⟨hTin w hw, hsw⟩).trans hzu.symm
    have hzz := hp z' hz' (by rw [he]; simpa using hs')
    subst z'
    exact ⟨add_right_cancel he, rfl⟩
  have hpack : S.card * T.card ≤ 3 ^ d * n ^ d := by
    rw [← card_product, ← sumBox_card]
    apply card_le_card_of_injOn (fun p : (Fin d → ℤ) × (Fin d → ℤ) => p.1 + p.2)
    · intro p hp
      obtain ⟨hs, hz⟩ := mem_product.mp hp
      apply Fintype.mem_piFinset.mpr
      intro i
      have hs' := cube_mem.mp (hsub hs) i
      have hz' := Fintype.mem_piFinset.mp (mem_filter.mp hz).1 i
      simp only [mem_Icc] at hz' ⊢
      change 1 - (n : ℤ) ≤ p.1 i + p.2 i ∧ p.1 i + p.2 i ≤ 2 * n
      omega
    · intro p hp q hq he
      obtain ⟨hs, hz⟩ := mem_product.mp hp
      obtain ⟨hs', hz'⟩ := mem_product.mp hq
      exact Prod.ext (hdisj hs hs' hz hz' he).1 (hdisj hs hs' hz hz' he).2
  refine ⟨T, filter_subset _ _, ?_, ?_⟩
  · have hv : 0 < n ^ d := pow_pos hn _
    have hh : T.card * n ^ d ≤ (12 * 3 ^ d) * n ^ d := by
      nlinarith
    exact Nat.le_of_mul_le_mul_right hh hv
  · apply mem_maximalFamilies.mpr
    refine ⟨hsub, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨hne, z, hz, w, hw, he⟩ := hxy
      exact hne (hdisj hx hy hz hw he).1
    · intro x hx
      obtain ⟨z, hz, hs⟩ := hcover x hx
      refine ⟨x - z, hs, ?_⟩
      by_cases he : x = x - z
      · exact Or.inl he
      · exact Or.inr ⟨he, 0, h0T, z, hz, by abel⟩

private lemma bounded_powerset_card {α : Type*} (D : Finset α) (L : ℕ) :
    (D.powerset.filter fun T => T.card ≤ L).card ≤ (L + 1) * (D.card + 1) ^ L := by
  classical
  have hc : D.powerset.filter (fun T => T.card ≤ L) ⊆
      (range (L + 1)).biUnion fun i => D.powersetCard i := by
    intro T hT
    obtain ⟨hT, hL⟩ := mem_filter.mp hT
    exact mem_biUnion.mpr ⟨T.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp hT, rfl⟩⟩
  calc
    _ ≤ ((range (L + 1)).biUnion fun i => D.powersetCard i).card := card_le_card hc
    _ ≤ ∑ i ∈ range (L + 1), (D.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (L + 1), (D.card + 1) ^ L := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard]
      calc
        D.card.choose i ≤ D.card ^ i := Nat.choose_le_pow _ _
        _ ≤ (D.card + 1) ^ i := Nat.pow_le_pow_left (by omega) _
        _ ≤ (D.card + 1) ^ L := Nat.pow_le_pow_right (by omega) (by simpa using mem_range.mp hi)
    _ = _ := by simp

private lemma small_exponent : Real.log (5 / 4 : ℝ) + Real.log 4 / 12 ≤ Real.log 3 / 3 := by
  have h : (5 / 4 : ℝ) ^ 12 * 4 ≤ 3 ^ 4 := by norm_num
  have hh := Real.log_le_log (by positivity : (0 : ℝ) < (5 / 4 : ℝ) ^ 12 * 4) h
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith

private lemma small_subsets_bound {α : Type*} (U : Finset α) :
    ((U.powerset.filter fun S => 12 * S.card < U.card).card : ℝ) ≤
      Real.exp (Real.log 3 / 3 * U.card) := by
  classical
  let F := U.powerset.filter fun S => 12 * S.card < U.card
  have hexp (k : ℕ) : (1 / 4 : ℝ) ^ k = Real.exp (-Real.log 4 * k) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    simp
  have hterm (S : Finset α) (hS : S ∈ F) :
      1 ≤ Real.exp (Real.log 4 / 12 * U.card) * (1 / 4 : ℝ) ^ S.card := by
    rw [hexp, ← Real.exp_add, Real.one_le_exp_iff]
    have hS' : (12 : ℝ) * S.card ≤ U.card := by
      exact_mod_cast (Nat.le_of_lt (mem_filter.mp hS).2)
    have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith
  have hsum : ∑ S ∈ U.powerset, (1 / 4 : ℝ) ^ S.card = (5 / 4 : ℝ) ^ U.card := by
    convert U.sum_pow_mul_eq_add_pow (1 / 4 : ℝ) 1 using 1 <;> norm_num
  calc
    (F.card : ℝ) = ∑ _S ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ S ∈ F, Real.exp (Real.log 4 / 12 * U.card) * (1 / 4 : ℝ) ^ S.card :=
      sum_le_sum hterm
    _ = Real.exp (Real.log 4 / 12 * U.card) * (∑ S ∈ F, (1 / 4 : ℝ) ^ S.card) := by
      rw [mul_sum]
    _ ≤ Real.exp (Real.log 4 / 12 * U.card) * (5 / 4 : ℝ) ^ U.card := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [← hsum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = Real.exp ((Real.log (5 / 4 : ℝ) + Real.log 4 / 12) * U.card) := by
      have he : (5 / 4 : ℝ) ^ U.card = Real.exp ((U.card : ℝ) * Real.log (5 / 4 : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]
      rw [he, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (Real.log 3 / 3 * U.card) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right small_exponent (Nat.cast_nonneg _))

private lemma latticeTileCount_upper {n d : ℕ} (hn : 0 < n) :
    (latticeTileCount n d : ℝ) ≤
      (1 + (12 * 3 ^ d + 1 : ℕ) * (((2 * n + 1) ^ d + 1 : ℕ) : ℝ) ^ (12 * 3 ^ d)) *
        Real.exp (Real.log 3 / 3 * (n ^ d : ℕ)) := by
  classical
  let U := latticeCube n d
  let D := shiftBox n d
  let L := 12 * 3 ^ d
  let F := D.powerset.filter fun T => T.card ≤ L
  let B := U.powerset.filter fun S => 12 * S.card < U.card
  have hsub : U.powerset.filter
      (fun (S : Finset (Fin d → ℤ)) ↦ ∃ T : Set (Fin d → ℤ), AddSubgroup.IsComplement T ↑S) ⊆
      B ∪ F.biUnion (fun T => maximalFamilies (conflict T) U) := by
    intro S hS
    obtain ⟨hS, ht⟩ := mem_filter.mp hS
    by_cases hsmall : 12 * S.card < U.card
    · exact mem_union_left _ (mem_filter.mpr ⟨hS, hsmall⟩)
    · have hdense : n ^ d ≤ 12 * S.card := by
        simpa [U, cube_card] using Nat.le_of_not_gt hsmall
      obtain ⟨T, hTD, hTL, hTS⟩ := local_translations hn (mem_powerset.mp hS) ht hdense
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨T, mem_filter.mpr ⟨mem_powerset.mpr hTD, hTL⟩, hTS⟩)
  have hF : (F.card : ℝ) ≤ (L + 1 : ℕ) * ((D.card + 1 : ℕ) : ℝ) ^ L := by
    exact_mod_cast bounded_powerset_card D L
  have hB := small_subsets_bound U
  have hmax (T : Finset (Fin d → ℤ)) :
      ((maximalFamilies (conflict T) U).card : ℝ) ≤ Real.exp (Real.log 3 / 3 * U.card) :=
    maximalFamilies_bound (conflict T) (conflict_symm T) U
  have htotal : (latticeTileCount n d : ℝ) ≤
      (1 + (L + 1 : ℕ) * ((D.card + 1 : ℕ) : ℝ) ^ L) *
        Real.exp (Real.log 3 / 3 * U.card) := by
    calc
      (latticeTileCount n d : ℝ) ≤
          ((B ∪ F.biUnion (fun T => maximalFamilies (conflict T) U)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      _ ≤ (B.card : ℝ) + ((F.biUnion (fun T => maximalFamilies (conflict T) U)).card : ℝ) := by
        exact_mod_cast card_union_le B (F.biUnion fun T => maximalFamilies (conflict T) U)
      _ ≤ Real.exp (Real.log 3 / 3 * U.card) +
          ∑ T ∈ F, ((maximalFamilies (conflict T) U).card : ℝ) := by
        apply add_le_add hB
        exact_mod_cast (card_biUnion_le :
          (F.biUnion (fun T => maximalFamilies (conflict T) U)).card ≤ _)
      _ ≤ Real.exp (Real.log 3 / 3 * U.card) +
          ∑ _T ∈ F, Real.exp (Real.log 3 / 3 * U.card) :=
        add_le_add_right (sum_le_sum fun T _ => hmax T) _
      _ = (1 + F.card) * Real.exp (Real.log 3 / 3 * U.card) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right hF 1) (Real.exp_nonneg _)
  simpa only [U, D, L, cube_card, shiftBox_card] using htotal

private def residueHom (t n d : ℕ) : (Fin (d + 1) → ℤ) →+ ZMod t × (Fin d → ZMod n) where
  toFun x := ((x 0 : ZMod t), fun i => (x i.succ : ZMod n))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private def chosenRep {t n d : ℕ} (c : (ZMod t × (Fin d → ZMod n)) → Fin 3)
    (q : ZMod t × (Fin d → ZMod n)) : Fin (d + 1) → ℤ :=
  Fin.cons ((q.1.val : ℤ) + 1 + (t : ℤ) * (c q).val)
    (fun i => ((q.2 i).val : ℤ) + 1)

private lemma chosenRep_residue {t n d : ℕ} [NeZero t] [NeZero n]
    (c : (ZMod t × (Fin d → ZMod n)) → Fin 3)
    (q : ZMod t × (Fin d → ZMod n)) :
    residueHom t n d (chosenRep c q) = q + 1 := by
  ext i <;> simp [residueHom, chosenRep]

private lemma chosenRep_mem {t n d : ℕ} [NeZero t] [NeZero n] (htn : 3 * t ≤ n)
    (c : (ZMod t × (Fin d → ZMod n)) → Fin 3)
    (q : ZMod t × (Fin d → ZMod n)) :
    chosenRep c q ∈ latticeCube n (d + 1) := by
  apply cube_mem.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 1 ≤ (q.1.val : ℤ) + 1 + (t : ℤ) * (c q).val ∧
        (q.1.val : ℤ) + 1 + (t : ℤ) * (c q).val ≤ n
    have hv : (q.1.val : ℤ) < t := by exact_mod_cast q.1.val_lt
    have hc : ((c q).val : ℤ) < 3 := by exact_mod_cast (c q).isLt
    have htn' : (3 : ℤ) * t ≤ n := by exact_mod_cast htn
    have hq : (0 : ℤ) ≤ q.1.val := Int.natCast_nonneg _
    have htc : (0 : ℤ) ≤ (t : ℤ) * (c q).val := by positivity
    have hm : (t : ℤ) * (c q).val ≤ (t : ℤ) * 2 := by
      apply mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    constructor <;> omega
  · change 1 ≤ ((q.2 j).val : ℤ) + 1 ∧ ((q.2 j).val : ℤ) + 1 ≤ n
    have hv : ((q.2 j).val : ℤ) < n := by exact_mod_cast (q.2 j).val_lt
    have hq : (0 : ℤ) ≤ (q.2 j).val := Int.natCast_nonneg _
    omega

private lemma affine_sections_tile {d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (π : (Fin d → ℤ) →+ G) (f : G → (Fin d → ℤ)) (b : G)
    (hf : ∀ q, π (f q) = q + b) :
    ∃ T : Set (Fin d → ℤ), AddSubgroup.IsComplement T (↑(univ.image f) : Set (Fin d → ℤ)) := by
  classical
  refine ⟨{z | π z = 0}, AddSubgroup.isComplement_iff_existsUnique_neg_add_mem.mpr ?_⟩
  intro x
  let q := π x - b
  have hker : π (x - f q) = 0 := by
    rw [map_sub, hf]
    dsimp [q]
    abel
  refine ⟨⟨x - f q, hker⟩, ?_, ?_⟩
  · change -(x - f q) + x ∈ univ.image f
    exact mem_image.mpr ⟨q, mem_univ q, by abel⟩
  · intro z hz
    change -z.val + x ∈ univ.image f at hz
    obtain ⟨r, _, hr⟩ := mem_image.mp hz
    have hz' : π z.val = 0 := z.property
    have hrq : r = q := by
      have he := congrArg π hr
      rw [hf, map_add, map_neg, hz', neg_zero, zero_add] at he
      exact eq_sub_iff_add_eq.mpr he
    apply Subtype.ext
    change z.val = x - f q
    rw [← hrq, hr]
    abel

private lemma sections_image_eq {d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (π : (Fin d → ℤ) →+ G) {f g : G → (Fin d → ℤ)} {b : G}
    (hf : ∀ q, π (f q) = q + b) (hg : ∀ q, π (g q) = q + b)
    (he : univ.image f = univ.image g) : f = g := by
  classical
  funext q
  have hmem : f q ∈ univ.image g := by rw [← he]; exact mem_image.mpr ⟨q, mem_univ _, rfl⟩
  obtain ⟨r, _, hr⟩ := mem_image.mp hmem
  have hrq : r = q := by
    have hh := congrArg π hr
    rw [hg, hf] at hh
    exact add_right_cancel hh
  simpa [hrq] using hr.symm

private lemma latticeTileCount_lower_rect {n t d : ℕ} (ht : 0 < t) (htn : 3 * t ≤ n) :
    3 ^ (t * n ^ d) ≤ latticeTileCount n (d + 1) := by
  classical
  have hn : 0 < n := by omega
  let : NeZero t := ⟨ht.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let Q := ZMod t × (Fin d → ZMod n)
  let f : (Q → Fin 3) → Finset (Fin (d + 1) → ℤ) := fun c => univ.image (chosenRep c)
  have hf : ∀ c, f c ∈ (latticeCube n (d + 1)).powerset.filter
      (fun (S : Finset (Fin (d + 1) → ℤ)) ↦ ∃ T : Set (Fin (d + 1) → ℤ), AddSubgroup.IsComplement T ↑S) := by
    intro c
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨q, _, rfl⟩ := mem_image.mp hx
      exact chosenRep_mem htn c q
    · exact affine_sections_tile (residueHom t n d) (chosenRep c) 1 (chosenRep_residue c)
  have hfinj : Function.Injective f := by
    intro c e he
    have hh : chosenRep c = chosenRep e := sections_image_eq (residueHom t n d)
      (chosenRep_residue c) (chosenRep_residue e) he
    funext q
    have hq := congrFun (congrFun hh q) 0
    change (q.1.val : ℤ) + 1 + (t : ℤ) * (c q).val =
      (q.1.val : ℤ) + 1 + (t : ℤ) * (e q).val at hq
    have ht' : (t : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
    have hv : ((c q).val : ℤ) = (e q).val :=
      mul_left_cancel₀ ht' (add_left_cancel hq)
    apply Fin.ext
    exact_mod_cast hv
  have hc := card_le_card_of_injOn f (fun c (_ : c ∈ (univ : Finset (Q → Fin 3))) => hf c)
    hfinj.injOn
  simpa [latticeTileCount, latticeCube, Q, Fintype.card_fun, ZMod.card] using hc

private lemma polynomial_prefactor_bound (n d L : ℕ) (hn : 0 < n) :
    1 + (L + 1) * ((2 * n + 1) ^ d + 1) ^ L ≤
      ((L + 2) * (3 ^ d + 1) ^ L) * n ^ (d * L) := by
  have hv : 1 ≤ n ^ d := Nat.one_le_pow d n hn
  have hp : (2 * n + 1) ^ d + 1 ≤ (3 ^ d + 1) * n ^ d := by
    have hh := Nat.pow_le_pow_left (show 2 * n + 1 ≤ 3 * n by omega) d
    rw [mul_pow] at hh
    nlinarith
  have hq := Nat.pow_le_pow_left hp L
  rw [mul_pow, ← pow_mul] at hq
  have hone : 1 ≤ (3 ^ d + 1) ^ L * n ^ (d * L) := by
    have h1 : 1 ≤ (3 ^ d + 1 : ℕ) ^ L := Nat.one_le_pow L _ (by positivity)
    have h2 := Nat.one_le_pow (d * L) n hn
    nlinarith
  nlinarith

private lemma latticeTileCount_polynomial_upper (d : ℕ) :
    ∃ C M : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (latticeTileCount n d : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ M *
        Real.exp (Real.log 3 / 3 * (n : ℝ) ^ d) := by
  let L := 12 * 3 ^ d
  refine ⟨(L + 2) * (3 ^ d + 1) ^ L, d * L, by positivity, ?_⟩
  intro n hn
  have h := polynomial_prefactor_bound n d L hn
  have h' : (1 : ℝ) + (L + 1 : ℕ) * (((2 * n + 1) ^ d + 1 : ℕ) : ℝ) ^ L ≤
      (((L + 2) * (3 ^ d + 1) ^ L : ℕ) : ℝ) * (n : ℝ) ^ (d * L) := by
    exact_mod_cast h
  have hh := latticeTileCount_upper (d := d) hn
  dsimp [L] at h' ⊢
  push_cast at hh h' ⊢
  exact hh.trans (mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _))

private lemma lower_error_small (k : ℕ) :
    (fun n : ℕ => ((n % 3 : ℕ) : ℝ) * (n : ℝ) ^ k) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (k + 1)) := by
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact fun h => (ne_of_gt (pow_pos hn' _) h).elim
  · apply (tendsto_mod_div_atTop_nhds_zero_nat (by norm_num : (0 : ℕ) < 3)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [pow_succ]
    field_simp

private lemma logarithmic_error_small {d : ℕ} (hd : 0 < d) (A B c : ℝ) :
    (fun n : ℕ => (A + B * Real.log n) / c) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ d) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ d) atTop atTop :=
    (tendsto_pow_atTop (Nat.ne_of_gt hd)).comp hnat
  have hconst : (fun _n : ℕ => A) =o[atTop] (fun n : ℕ => (n : ℝ) ^ d) :=
    (Asymptotics.isLittleO_const_id_atTop A).comp_tendsto hpow
  have hlog : (fun n : ℕ => Real.log n) =o[atTop] (fun n : ℕ => (n : ℝ) ^ d) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (isLittleO_log_rpow_atTop (by exact_mod_cast hd : (0 : ℝ) < d)).comp_tendsto hnat
  have hh := (hconst.add (hlog.const_mul_left B)).const_mul_left c⁻¹
  convert hh using 1
  ext n
  ring

private lemma third_power_eq_exp (x : ℝ) :
    ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ x = Real.exp (Real.log 3 / 3 * x) := by
  rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
    Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  congr 1
  ring

private lemma latticeTileCount_lower_with_error {n k : ℕ} (hn : 3 ≤ n) :
    ((3 : ℝ) ^ (1 / 3 : ℝ)) ^
        ((n : ℝ) ^ (k + 1) - ((n % 3 : ℕ) : ℝ) * (n : ℝ) ^ k) ≤
      (latticeTileCount n (k + 1) : ℝ) := by
  have ht : 0 < n / 3 := Nat.div_pos hn (by norm_num)
  have htn : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  have h := latticeTileCount_lower_rect (d := k) ht htn
  have he : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + ((n % 3 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n 3).symm
  rw [third_power_eq_exp]
  have hpow : Real.log 3 / 3 *
      ((n : ℝ) ^ (k + 1) - ((n % 3 : ℕ) : ℝ) * (n : ℝ) ^ k) =
        ((n / 3 * n ^ k : ℕ) : ℝ) * Real.log 3 := by
    push_cast
    rw [pow_succ]
    have hh := congrArg (fun x : ℝ => Real.log 3 / 3 * x * (n : ℝ) ^ k) he
    nlinarith [hh]
  rw [hpow, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  exact_mod_cast h

/-- For fixed positive `d`, `latticeTileCount n d` is eventually bounded below and above
by real powers of `3^(1/3)` with exponents `n^d - lowerError n` and `n^d + upperError n`,
where both error functions are little-o of `n^d` (Benjamini–Kozma–Tzalik, Theorem 1). -/
public theorem latticeTileCount_rpow_bounds (d : ℕ) (hd : 0 < d) :
    ∃ lowerError upperError : ℕ → ℝ,
      lowerError =o[atTop] (fun n : ℕ => (n : ℝ) ^ d) ∧
      upperError =o[atTop] (fun n : ℕ => (n : ℝ) ^ d) ∧
      ∀ᶠ n : ℕ in atTop,
        ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ ((n : ℝ) ^ d - lowerError n) ≤ (latticeTileCount n d : ℝ) ∧
        (latticeTileCount n d : ℝ) ≤ ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ ((n : ℝ) ^ d + upperError n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  obtain ⟨C, M, hC, hupper⟩ := latticeTileCount_polynomial_upper (k + 1)
  let c : ℝ := Real.log 3 / 3
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨fun n => ((n % 3 : ℕ) : ℝ) * (n : ℝ) ^ k,
    fun n => (Real.log C + M * Real.log n) / c,
    lower_error_small k, logarithmic_error_small hd _ _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  refine ⟨latticeTileCount_lower_with_error hn, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  rw [third_power_eq_exp]
  change (latticeTileCount n (k + 1) : ℝ) ≤
    Real.exp (c * ((n : ℝ) ^ (k + 1) + (Real.log C + M * Real.log n) / c))
  have he : c * ((n : ℝ) ^ (k + 1) + (Real.log C + M * Real.log n) / c) =
      Real.log C + (M : ℝ) * Real.log n + c * (n : ℝ) ^ (k + 1) := by
    field_simp
    ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_log hC', Real.exp_nat_mul, Real.exp_log hn']
  exact hupper n (by omega)

end DiscreteTiling
