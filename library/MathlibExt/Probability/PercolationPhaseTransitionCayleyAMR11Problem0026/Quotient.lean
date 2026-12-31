/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import MathlibExt.GroupTheory.GroupGrowthFreeAndSubgroups
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.KernelGrowth
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.VirtualCharacter
import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Quotient
import Mathlib

/-!
# From a subsequence of polynomial volume to a cyclic quotient

Let `P` be a finite generating family of a group `G`, and let `γ(n) = P.growth n` be the number of
elements of `G` of word length at most `n`.

* `extensionOnSubsequence`: if `G` is infinite and, for some natural number `C`, the bound
  `γ(n) ≤ C * (n + 1) ^ 12` holds for infinitely many `n`, then a subgroup of finite index in `G`
  maps onto the infinite cyclic group with finitely generated kernel. If `P` has polynomial growth,
  this combines `GroupTheory.PolynomialGrowth.virtual_character` (the map) with
  `GroupTheory.PolynomialGrowth.kernel_growth` (generators of its kernel). Otherwise,
  `γ(n) ≤ n ^ 16` for infinitely many `n`, and `CayleyBonds.cyclic_quotient` applies.
* `wordCorrelation`: let `f : G → ℝ` vanish outside a finite set `D`, and let
  `u = ∑ x ∈ D, f x ^ 2`. For every natural number `r`, with `s` running over the elements of word
  length at most one,
  `γ(r) * (u - r ^ 2 * ∑ s, (u - ∑ x ∈ D, f x * f (x * s))) ≤ (∑ x ∈ D, |f x|) ^ 2`.
  The proof compares `f` with its right translates in the space of square-summable functions.
-/

noncomputable section

open Filter Function

namespace MathlibExt.Probability.CayleyPhaseTransition

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)

private def region (r : ℕ) : Finset G :=
  (show {g | P.wordLength g ≤ r}.Finite from
    Set.finite_coe_iff.mp (P.finite_wordLength_le r)).toFinset

private def directions := region P 1

open Finset
open scoped RealInnerProductSpace

private lemma inRegion (n : ℕ) (x : G) : x ∈ region P n ↔ P.wordLength x ≤ n := by
  simp [region]

private lemma countRegion (n : ℕ) : (region P n).card = P.growth n := by
  rw [region, ← Set.ncard_eq_toFinset_card _ (Set.finite_coe_iff.mp (P.finite_wordLength_le n))]
  exact (Nat.card_coe_set_eq _).symm

private lemma wordStep (s : ι × Bool) : cond s.2 (P.val s.1) (P.val s.1)⁻¹ ∈ directions P := by
  apply (inRegion P _ _).mpr
  exact (P.wordLength_le_iff _).mpr ⟨[s], le_rfl, by simp [P.wordProd_cons, P.wordProd_nil]⟩

private abbrev Vec (G : Type) := lp (fun _ : G => ℝ) 2

private def moved (s : G) (f : Vec G) : Vec G :=
  ⟨fun x => f (x * s), memℓp_gen ((Equiv.mulRight s).summable_iff.mpr
    ((lp.memℓp f).summable (by norm_num)))⟩

private def shift (s : G) : Vec G →ₗᵢ[ℝ] Vec G where
  toFun := moved s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g := moved s f
    change ‖g‖ = ‖f‖
    have he : ⟪g,g⟫ = ⟪f,f⟫ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      exact (Equiv.mulRight s).tsum_eq fun i => ⟪f i,f i⟫
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg f, norm_nonneg g]

private lemma shift_mul (x y : G) (f : Vec G) : shift (x*y) f = shift x (shift y f) := by
  apply lp.ext
  funext t
  exact congrArg (fun g => f g) (mul_assoc t x y).symm

private lemma shift_one (f : Vec G) : shift 1 f = f := by
  apply lp.ext
  funext t
  exact congrArg (fun g => f g) (mul_one t)

private theorem wordBound (f : Vec G) (a : ℝ) (h : ∀ s ∈ directions P, ‖shift s f - f‖ ≤ a)
    (x : G) : ‖shift x f - f‖ ≤ P.wordLength x * a := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic x
  rw [show P.wordLength (P.wordProd l) = l.length from hl]
  clear hl
  induction l with
  | nil => simp [P.wordProd_nil, shift_one]
  | cons s l ih =>
    let g := cond s.2 (P.val s.1) (P.val s.1)⁻¹
    rw [P.wordProd_cons, shift_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (shift g f) _).trans ?_
    rw [← map_sub, LinearIsometry.norm_map]
    exact add_le_add ih (h _ (wordStep P s))

/- The same finite-volume correlation bound controls the killed heat kernel. -/
public theorem wordCorrelation (D : Finset G) (f : G → ℝ) (h : ∀ x ∉ D, f x = 0) (r : ℕ) :
    let S := (show {x | P.wordLength x ≤ 1}.Finite from
      Set.finite_coe_iff.mp (P.finite_wordLength_le 1)).toFinset
    let u := ∑ x ∈ D, (f x)^2
    (P.growth r : ℝ) * (u - (r:ℝ)^2 * ∑ s ∈ S, (u - ∑ x ∈ D, f x * f (x*s))) ≤
      (∑ x ∈ D, |f x|)^2 := by
  classical
  let v : Vec G := ⟨f, memℓp_gen (summable_of_ne_finset_zero (s := D)
    (by intro x hx; simp [h x hx]))⟩
  let u := ∑ x ∈ D, (f x)^2
  let c (s : G) := ∑ x ∈ D, f x * f (x*s)
  have hc (s) : ⟪v, shift s v⟫ = c s := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := D) (fun x hx => by
      change ⟪f x, f (x*s)⟫ = 0
      rw [h x hx, inner_zero_left])]
    exact sum_congr rfl fun x _ => Real.inner_apply _ _
  have hv : ‖v‖^2 = u := by
    have ht := hc 1
    rw [shift_one, real_inner_self_eq_norm_sq] at ht
    simpa only [c, mul_one, u, sq] using ht
  have he (s) : ‖shift s v - v‖^2 = 2 * (u - c s) := by
    rw [norm_sub_sq_real, LinearIsometry.norm_map, real_inner_comm, hc, hv]
    ring
  let E := ∑ s ∈ directions P, (u - c s)
  have hn (s) (_ : s ∈ directions P) : 0 ≤ u - c s := by
    linarith [he s, sq_nonneg ‖shift s v - v‖]
  have hE : 0 ≤ E := sum_nonneg hn
  have hw (s) (hs : s ∈ directions P) : ‖shift s v - v‖ ≤ Real.sqrt (2 * E) := by
    apply Real.le_sqrt_of_sq_le
    rw [he]
    exact mul_le_mul_of_nonneg_left (single_le_sum hn hs) (by norm_num)
  have hl (s) (hs : s ∈ region P r) : u - (r:ℝ)^2 * E ≤ c s := by
    have hd := (wordBound P v _ hw s).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((inRegion P _ _).mp hs)) (Real.sqrt_nonneg _))
    have hq := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [he, mul_pow, Real.sq_sqrt (by positivity)] at hq
    linarith
  have hu (x : G) : ∑ s ∈ region P r, |f (x*s)| ≤ ∑ y ∈ D, |f y| := by
    rw [← sum_image (f := fun y => |f y|) (mul_right_injective x).injOn]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := D))
      (fun _ _ _ => abs_nonneg _))
    exact le_of_eq (sum_subset subset_union_right (fun y _ hy => by rw [h y hy, abs_zero])).symm
  have hh := sum_le_sum hl
  rw [sum_const, nsmul_eq_mul, countRegion] at hh
  apply hh.trans
  unfold c
  rw [sum_comm, sq (∑ x ∈ D, |f x|), sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (hu x)) (abs_nonneg _)

public theorem extensionOnSubsequence [Infinite G]
    (h : ∃ C : ℕ, ∃ᶠ n in atTop, P.growth n ≤ C * (n + 1) ^ 12) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ,
      Surjective f ∧ Group.FG f.ker := by
  by_cases hp : P.HasPolynomialGrowth
  · have hG := P.fg
    obtain ⟨_, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp hG
    obtain ⟨H, hi, f, hf⟩ := GroupTheory.PolynomialGrowth.virtual_character Q
      (hp.of_injective Q (φ := MonoidHom.id G) injective_id)
    obtain ⟨_, ⟨R⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp H.fg_of_index_ne_zero
    obtain ⟨_, C, d, hC⟩ := hp.of_injective R H.subtype_injective
    obtain ⟨_, K, _⟩ := GroupTheory.PolynomialGrowth.kernel_growth R f hf fun r =>
      (hC r).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right r.succ_pos d.le_succ))
    exact ⟨H, hi, f, hf, K.fg⟩
  obtain ⟨C, hC⟩ := h
  have hs : CayleyBonds.sparse P := by
    refine (hC.and_eventually (eventually_gt_atTop (C * 2 ^ 12))).mono fun n ⟨hn, hn'⟩ => ?_
    calc
      P.growth n ≤ C * (n + 1) ^ 12 := hn
      _ ≤ C * (2 * n) ^ 12 := by gcongr; omega
      _ = C * 2 ^ 12 * n ^ 12 := by ring
      _ ≤ n ^ 4 * n ^ 12 := by gcongr; exact hn'.le.trans (Nat.le_self_pow (by decide) n)
      _ = n ^ 16 := (pow_add n 4 12).symm
  obtain ⟨H, hi, f, hf, hk, _⟩ := CayleyBonds.cyclic_quotient P hs hp
  exact ⟨H, hi, f, hf, hk⟩

end MathlibExt.Probability.CayleyPhaseTransition
