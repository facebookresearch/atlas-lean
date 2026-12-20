/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InteriorTilesPositiveDensity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tests for interior-tile positive density

The two-element shape `{1, a}` tiles the cyclic group `C4` of order four with centers `{1, b}`,
and the constant full-group sequence is right Følner. On this instance every center is interior,
the interior centers are eventually nonempty by the main theorem, and any density constant is at
most one half.

On `Multiplicative ℤ`, the intervals from zero to `n` form a right Følner sequence, and the
shape `{0, 1}` tiles the group with even centers. The test
`MathlibExtTest.GroupTheory.InteriorTilesPositiveDensity.integer_density_with_boundary` applies
`MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted.interiorTilesPositiveDensity_holds`
and combines its eventual density bound with a tile crossing each even interval endpoint.
-/

namespace MathlibExtTest.GroupTheory.InteriorTilesPositiveDensity

open MetaMathlibExt
open MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted
open scoped Pointwise

private abbrev C4 := Multiplicative (ZMod 4)
private abbrev a : C4 := Multiplicative.ofAdd 1
private abbrev b : C4 := Multiplicative.ofAdd 2

-- The translate of {1,a} by b is {b,b*a}, so the two translates have no common element.
private theorem separated : ({1, b} : Set C4).PairwiseDisjoint
    (fun t => t • (↑({1, a} : Finset C4) : Set C4)) := by
  have h : Disjoint (↑({1, a} : Finset C4) : Set C4) (b • ↑({1, a} : Finset C4)) := by
    rw [Set.disjoint_left]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_smul_set,
      smul_eq_mul]
    rintro x (rfl | rfl) ⟨y, (rfl | rfl), he⟩ <;> exact (by decide : ¬ _) he
  intro s hs t ht hst
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (hst rfl).elim
  · simpa only [Function.onFun, one_smul] using h
  · simpa only [Function.onFun, one_smul] using h.symm
  · exact (hst rfl).elim

-- The same two translates cover all four residues.
private theorem covers : ∀ x : C4, ∃ t ∈ ({1, b} : Set C4), ∃ e ∈ ({1, a} : Finset C4),
    t * e = x := by
  have h : ∀ x : C4, ∃ t ∈ ({1, b} : Finset C4), ∃ e ∈ ({1, a} : Finset C4),
      t * e = x := by
    decide
  simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using h

/-- The two-element shape tiles `C4` with centers `1` and `b`. -/
private theorem tiling : IsETiling ({1, a} : Finset C4) ({1, b} : Set C4) :=
  isETiling_iff_exists_mul.mpr ⟨by simp, separated, {1, a}, covers⟩

/-- The constant full-group sequence is right Følner on `C4`. -/
private theorem folnerSeq :
    RightFolner.IsRightFolnerSequence (fun _ : ℕ ↦ (Finset.univ : Finset C4)) :=
  RightFolner.isRightFolnerSequence_univ

/-- On `C4`, every tiling center is interior for the full group. -/
theorem interior_full : interiorTiles ({1, b} : Set C4) ({1, a} : Finset C4)
    Finset.univ = ({1, b} : Set C4) := by
  ext t
  simp [interiorTiles]

/-- On `C4`, the interior centers are eventually nonempty by the main theorem. -/
theorem interior_nonempty_eventually : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (interiorTiles ({1, b} : Set C4) ({1, a} : Finset C4) Finset.univ).Nonempty := by
  obtain ⟨α, hα, n₀, hn₀⟩ := interiorTilesPositiveDensity_holds C4
    (fun _ : ℕ ↦ (Finset.univ : Finset C4)) folnerSeq ({1, a} : Finset C4)
    ({1, b} : Set C4) tiling
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hbound := hn₀ n hn
  have hcard : (0 : ℝ) < ((Finset.univ : Finset C4).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Finset.mem_univ 1⟩
  have hpos : (0 : ℝ) < ((interiorTiles ({1, b} : Set C4) ({1, a} : Finset C4)
      Finset.univ).ncard : ℝ) :=
    lt_of_lt_of_le (mul_pos hα hcard) hbound
  apply Set.nonempty_of_ncard_ne_zero
  exact_mod_cast ne_of_gt hpos

/-- On `C4`, any density constant for the eventual bound is at most one half. -/
theorem density_le_half : ∀ α : ℝ, 0 < α →
    (∃ n₀ : ℕ, ∀ n ≥ n₀, α * ((Finset.univ : Finset C4).card : ℝ) ≤
      ((interiorTiles ({1, b} : Set C4) ({1, a} : Finset C4) Finset.univ).ncard : ℝ)) →
    α ≤ 1 / 2 := by
  intro α _ ⟨n₀, hn₀⟩
  have hbound := hn₀ n₀ (le_refl n₀)
  have h4 : (Finset.univ : Finset C4).card = 4 := by decide
  have h2 : (interiorTiles ({1, b} : Set C4) ({1, a} : Finset C4)
      Finset.univ).ncard = 2 := by
    rw [interior_full]
    exact Set.ncard_pair (by decide)
  rw [h4, h2] at hbound
  norm_num at hbound
  linarith

private abbrev Z := Multiplicative ℤ

private def interval (n : ℕ) : Finset Z :=
  (Finset.Icc (0 : ℤ) n).map Multiplicative.ofAdd.toEmbedding

private def shape : Finset Z := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}

private def centers : Set Z := {t | Multiplicative.toAdd t % 2 = 0}

private theorem mem_interval (n : ℕ) (x : Z) :
    x ∈ interval n ↔ 0 ≤ Multiplicative.toAdd x ∧ Multiplicative.toAdd x ≤ n := by
  simp [interval, Finset.mem_map_equiv]

private theorem card_interval (n : ℕ) : (interval n).card = n + 1 := by
  simp [interval, Int.card_Icc]

private theorem mem_translate_interval (n : ℕ) (g x : Z) :
    x ∈ RightFolner.translate (interval n) g ↔
      0 ≤ Multiplicative.toAdd x - Multiplicative.toAdd g ∧
        Multiplicative.toAdd x - Multiplicative.toAdd g ≤ n := by
  simp [RightFolner.translate, Finset.mem_map_equiv, Equiv.mulRight_symm, mem_interval]

private theorem boundary_card (n : ℕ) (g : Z) :
    (interval n \ RightFolner.translate (interval n) g).card ≤
      (Multiplicative.toAdd g).natAbs := by
  let k := Multiplicative.toAdd g
  by_cases hk : 0 ≤ k
  · have hcard : (Finset.Ico (0 : ℤ) k).card = k.natAbs := by
      rw [Int.card_Ico, sub_zero]
      apply Int.ofNat_injective
      change (k.toNat : ℤ) = (k.natAbs : ℤ)
      rw [Int.toNat_of_nonneg hk, Int.natAbs_of_nonneg hk]
    change _ ≤ k.natAbs
    rw [← hcard]
    apply Finset.card_le_card_of_injOn
      (fun x : Z ↦ Multiplicative.toAdd x) (t := Finset.Ico (0 : ℤ) k)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sdiff, mem_interval,
        mem_translate_interval] at hx
      have hk' : 0 ≤ Multiplicative.toAdd g := hk
      simp only [Finset.mem_coe, Finset.mem_Ico]
      constructor
      · exact hx.1.1
      · change Multiplicative.toAdd x < Multiplicative.toAdd g
        omega
    · exact Multiplicative.toAdd.injective.injOn
  · have hcard : (Finset.Ico (0 : ℤ) (-k)).card = k.natAbs := by
      rw [Int.card_Ico, sub_zero, ← Int.natAbs_neg k]
      apply Int.ofNat_injective
      have hneg : 0 ≤ -k := by omega
      change ((-k).toNat : ℤ) = ((-k).natAbs : ℤ)
      rw [Int.toNat_of_nonneg hneg, Int.natAbs_of_nonneg hneg]
    change _ ≤ k.natAbs
    rw [← hcard]
    apply Finset.card_le_card_of_injOn
      (fun x : Z ↦ (n : ℤ) - Multiplicative.toAdd x) (t := Finset.Ico (0 : ℤ) (-k))
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sdiff, mem_interval,
        mem_translate_interval] at hx
      have hk' : ¬ 0 ≤ Multiplicative.toAdd g := hk
      simp only [Finset.mem_coe, Finset.mem_Ico]
      change 0 ≤ (n : ℤ) - Multiplicative.toAdd x ∧
        (n : ℤ) - Multiplicative.toAdd x < -Multiplicative.toAdd g
      omega
    · intro x _ y _ h
      apply Multiplicative.toAdd.injective
      change (n : ℤ) - Multiplicative.toAdd x = (n : ℤ) - Multiplicative.toAdd y at h
      omega

private theorem integer_folner : RightFolner.IsRightFolnerSequence interval := by
  apply (RightFolner.isRightFolnerSequence_iff_sdiff interval).mpr
  refine ⟨fun n ↦ ⟨Multiplicative.ofAdd 0, (mem_interval n _).mpr (by simp)⟩, fun g ↦ ?_⟩
  have hden : Filter.Tendsto (fun n : ℕ ↦ ((interval n).card : ℝ))
      Filter.atTop Filter.atTop := by
    simp only [card_interval, Nat.cast_add, Nat.cast_one]
    exact Filter.tendsto_atTop_add_const_right _ 1
      (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge)
  have hbound : ∀ n, ((interval n \ RightFolner.translate (interval n) g).card : ℝ) /
      (interval n).card ≤ ((Multiplicative.toAdd g).natAbs : ℝ) / (interval n).card := by
    intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast boundary_card n g
  exact squeeze_zero (fun n ↦ by positivity) hbound (tendsto_const_nhds.div_atTop hden)

private theorem integer_tiling : IsETiling shape centers := by
  apply isETiling_iff_exists_mul.mpr
  refine ⟨by simp [shape], ?_, shape, ?_⟩
  · intro s hs t ht hst
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, hux⟩ := Set.mem_smul_set.mp hx
    obtain ⟨v, hv, hvx⟩ := Set.mem_smul_set.mp hy
    have heq : Multiplicative.toAdd s + Multiplicative.toAdd u =
        Multiplicative.toAdd t + Multiplicative.toAdd v :=
      congrArg Multiplicative.toAdd (hux.trans hvx.symm)
    change Multiplicative.toAdd s % 2 = 0 at hs
    change Multiplicative.toAdd t % 2 = 0 at ht
    simp only [shape, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    apply hst
    apply Multiplicative.toAdd.injective
    have hu' : Multiplicative.toAdd u = 0 ∨ Multiplicative.toAdd u = 1 := by
      rcases hu with rfl | rfl <;> simp
    have hv' : Multiplicative.toAdd v = 0 ∨ Multiplicative.toAdd v = 1 := by
      rcases hv with rfl | rfl <;> simp
    omega
  · intro x
    let k := Multiplicative.toAdd x
    refine ⟨Multiplicative.ofAdd (k - k % 2), ?_, Multiplicative.ofAdd (k % 2), ?_, ?_⟩
    · change (k - k % 2) % 2 = 0
      omega
    · have hnonneg := Int.emod_nonneg k (by decide : (2 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
      have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hcases with h | h <;> simp [shape, h]
    · apply Multiplicative.toAdd.injective
      change (k - k % 2) + k % 2 = k
      omega

private theorem crossing_tile (n : ℕ) :
    Multiplicative.ofAdd (2 * (n : ℤ)) ∈ centers ∧
      (∃ x : Z, x ∈ Multiplicative.ofAdd (2 * (n : ℤ)) • (shape : Set Z) ∧
        x ∈ interval (2 * n)) ∧
      Multiplicative.ofAdd (2 * (n : ℤ)) ∉ interiorTiles centers shape (interval (2 * n)) := by
  refine ⟨?_, ?_, ?_⟩
  · change (2 * (n : ℤ)) % 2 = 0
    omega
  · refine ⟨Multiplicative.ofAdd (2 * (n : ℤ)), ?_, ?_⟩
    · have h := Set.smul_mem_smul_set (a := Multiplicative.ofAdd (2 * (n : ℤ)))
        (show Multiplicative.ofAdd 0 ∈ (shape : Set Z) by simp [shape])
      have hzero : Multiplicative.ofAdd (0 : ℤ) = (1 : Z) := rfl
      simpa only [smul_eq_mul, hzero, mul_one] using h
    · rw [mem_interval]
      change 0 ≤ 2 * (n : ℤ) ∧ 2 * (n : ℤ) ≤ (2 * n : ℕ)
      omega
  · intro h
    have hmem := h.2 (Set.smul_mem_smul_set (a := Multiplicative.ofAdd (2 * (n : ℤ)))
      (show Multiplicative.ofAdd 1 ∈ (shape : Set Z) by simp [shape]))
    have hle := ((mem_interval (2 * n) _).mp hmem).2
    change 2 * (n : ℤ) + 1 ≤ (2 * n : ℕ) at hle
    omega

/-- `MathlibExtTest.GroupTheory.InteriorTilesPositiveDensity.integer_density_with_boundary`
applies the positive-density theorem while an even endpoint's tile crosses every interval. -/
theorem integer_density_with_boundary : ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    α * ((interval (2 * n)).card : ℝ) ≤
      ((interiorTiles centers shape (interval (2 * n))).ncard : ℝ) ∧
    Multiplicative.ofAdd (2 * (n : ℤ)) ∈ centers ∧
    (∃ x : Z, x ∈ Multiplicative.ofAdd (2 * (n : ℤ)) • (shape : Set Z) ∧
      x ∈ interval (2 * n)) ∧
    Multiplicative.ofAdd (2 * (n : ℤ)) ∉ interiorTiles centers shape (interval (2 * n)) := by
  let _ : Countable Z := Countable.of_equiv ℤ Multiplicative.ofAdd
  obtain ⟨α, hα, n₀, hn₀⟩ := interiorTilesPositiveDensity_holds Z interval integer_folner
    shape centers integer_tiling
  exact ⟨α, hα, n₀, fun n hn ↦ ⟨hn₀ (2 * n) (by omega), crossing_tile n⟩⟩

end MathlibExtTest.GroupTheory.InteriorTilesPositiveDensity
