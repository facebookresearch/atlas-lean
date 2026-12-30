/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Int
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import MathlibExt.NumberTheory.Height.LogHeightAlgebraMap

/-!
# The determinant certificate

The reduction of the lower bound to the case `Hard` (`reduce`), and the contradiction between the
product formula and a `Minor`, a nonzero determinant whose value at the embedding is too small
(`Minor.impossible`).
-/

namespace MatveevTwoLogsComplex.Internal
open Finset Matrix
variable {ι γ : Type*}

-- Lower bound on the cost of distinct orders, allowing repetitions at a high cutoff.
private lemma distinct_orders (s : Finset ι) (d : ι → ℕ) (L : ℕ) (hs : s.card ≤ L)
    (hin : ∀ i ∈ s, ∀ j ∈ s, d i = d j → d i < L → i = j) :
    ∑ k ∈ range s.card, k ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with h|h
    · simp [h]
    have hp := card_pos.mpr h
    have : ∃ i ∈ s, s.card - 1 ≤ d i := by
      by_contra! hf
      have hmap : Set.MapsTo d (s : Set ι) (range (s.card - 1) : Set ℕ) :=
        fun i hi => mem_range.mpr (hf i hi)
      have hle := card_le_card_of_injOn d hmap (fun i hi j hj eq =>
        hin i hi j hj eq (lt_of_lt_of_le (hf i hi) (by omega)))
      rw [card_range] at hle
      omega
    obtain ⟨i, hi, hd⟩ := this
    have aux := ih (s.erase i) (erase_ssubset hi) (le_trans (card_le_card (erase_subset _ _)) hs)
      (fun x hx y hy => hin x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    have he : s.card = (s.erase i).card + 1 := by rw [card_erase_of_mem hi]; omega
    rw [he, sum_range_succ, ← sum_erase_add s d hi]
    exact Nat.add_le_add aux ((card_erase_of_mem hi).le.trans hd)

variable [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- The sum over the groups of `0 + 1 + ⋯ + (n - 1)`, where `n` is the size of the group. -/
@[expose] public noncomputable def orderGain (group : ι → γ) : ℕ :=
  ∑ u, ∑ k ∈ range #{i | group i = u}, k

private lemma det_rows_bound (A : Matrix ι ι ℂ) (d : ι → ℕ) {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ i j, ‖A i j‖ ≤ C / 6 ^ (d i)) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * C ^ Fintype.card ι / 6^(∑ i, d i) := by
  let B := C ^ Fintype.card ι / 6^(∑ i, d i)
  have hs (σ : Equiv.Perm ι) :
      ‖(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, A (σ i) i‖ ≤ B := by
    have hu : ‖(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
    rw [norm_mul, hu, one_mul, norm_prod]
    refine (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [Equiv.prod_comp σ (fun i => C / 6 ^ d i), prod_div_distrib, prod_const,
      card_univ, prod_pow_eq_pow_sum]
  rw [Matrix.det_apply']
  refine (norm_sum_le_of_le _ (n := fun _ => B) (fun σ _ => hs σ)).trans ?_
  simp [B, Fintype.card_perm, mul_div_assoc]

-- Row-group Taylor compression, with a common cutoff `L`. Write the jth term as
-- `c i j • V i j`; for j < L the vector depends only on the row group. At j = L
-- use any row for the remainder, including a perturbation. Absorb the factor 3 into C.
private theorem compress (A : Matrix ι ι ℂ) (group : ι → γ) (L : ℕ)
    (hg : ∀ u, #{i | group i = u} ≤ L) (c : ι → Fin (L + 1) → ℂ)
    (V : ι → Fin (L + 1) → ι → ℂ)
    (hV : ∀ i j, group i = group j → ∀ a : Fin (L + 1), a.val < L → V i a = V j a)
    (hA : ∀ i, A i = ∑ a, c i a • V i a)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i a j, ‖c i a * V i a j‖ ≤ C / 6^a.val) :
    ‖A.det‖ ≤ ((L : ℝ)+1)^Fintype.card ι *
      ((Fintype.card ι).factorial * C ^ Fintype.card ι / 6^orderGain group) := by
  let D := (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).toMultilinearMap
  let B := (Fintype.card ι).factorial * C ^ Fintype.card ι / 6^orderGain group
  have hs (a : ι → Fin (L + 1)) : ‖D (fun i => c i (a i) • V i (a i))‖ ≤ B := by
    let U := Matrix.of (fun i => V i (a i))
    by_cases h0 : U.det = 0
    · rw [D.map_smul_univ]
      change ‖_ • U.det‖ ≤ B
      rw [h0, smul_zero, norm_zero]
      unfold B; positivity
    let d : ι → ℕ := fun i => (a i).val
    have he : orderGain group ≤ ∑ i, d i := by
      unfold orderGain
      rw [← sum_fiberwise univ group d]
      refine sum_le_sum fun u _ => distinct_orders _ d L (hg u) ?_
      intro i hi j hj eq hlt
      have heq : group i = group j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hij : a i = a j := Fin.ext eq
      by_contra hne
      apply h0
      apply det_zero_of_row_eq hne
      change V i (a i) = V j (a j)
      rw [hV i j heq (a i) hlt, hij]
    let W := Matrix.of (fun i => c i (a i) • V i (a i))
    change ‖W.det‖ ≤ B
    refine (det_rows_bound W d hC (fun i j => hb i (a i) j)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) he)
  change ‖D (fun i => A i)‖ ≤ _
  simp_rw [hA]
  rw [D.map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => B) (fun a _ => hs a)).trans ?_
  simp [B]

end MatveevTwoLogsComplex.Internal

noncomputable section
namespace MatveevTwoLogsComplex.Internal
open Height Height.AdmissibleAbsValues Real Module
variable {K : Type*} [Field K] [NumberField K]

-- A product-formula estimate with one copy of the selected archimedean place
-- debited by `G`. The elements `x i` account for the exponents in the determinant.
private theorem charge {ι : Type*} [Fintype ι] (x : ι → K) (f : K →+* ℂ) {d : K} (hd : d ≠ 0)
    {C G : ℝ}
    (ha : ∀ v ∈ archAbsVal, v d ≤ exp C * ∏ i, max (v (x i)) 1)
    (hf : exp G * ‖f d‖ ≤ exp C * ∏ i, max (NumberField.place f (x i)) 1)
    (hn : ∀ v ∈ nonarchAbsVal, v d ≤ ∏ i, max (v (x i)) 1) :
    G ≤ finrank ℚ K * C + ∑ i, logHeight₁ (x i) := by
  classical
  let w : AbsoluteValue K ℝ := NumberField.place f
  let P (v : AbsoluteValue K ℝ) := ∏ i, max (v (x i)) 1
  have hw : w ∈ archAbsVal := NumberField.mem_multisetInfinitePlace.mpr ⟨f,rfl⟩
  have ha' : exp G * (archAbsVal.map (fun v => v d)).prod ≤
      (archAbsVal.map (fun v => exp C * P v)).prod := by
    obtain ⟨s, he⟩ := Multiset.exists_cons_of_mem hw
    rw [he, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        ← mul_assoc]
    exact mul_le_mul hf (Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => v.nonneg d)
      fun v hv => ha v (he.symm ▸ Multiset.mem_cons_of_mem hv))
      (Multiset.prod_map_nonneg fun v _ => v.nonneg d) (by unfold P; positivity)
  have hs (i : ι) :
      Function.HasFiniteMulSupport (fun v : nonarchAbsVal => max (v.val (x i)) 1) := by
    by_cases h : x i = 0
    · simp [h, Function.HasFiniteMulSupport]
    exact (hasFiniteMulSupport h).comp (g := fun t : ℝ => max t 1) (by simp)
  have hn' : (∏ᶠ v : nonarchAbsVal, v.val d) ≤ ∏ᶠ v : nonarchAbsVal, P v.val := by
    unfold P
    exact finprod_le_finprod₀ (hasFiniteMulSupport hd) (fun v => v.val.nonneg _)
      (Function.HasFiniteMulSupport.prod hs _) (fun v => hn v.val v.property)
  apply exp_le_exp.mp
  rw [exp_add, exp_nat_mul, exp_sum]
  simp only [logHeight₁_eq_log_mulHeight₁, exp_log (mulHeight₁_pos _)]
  simp only [mulHeight₁_eq]
  rw [← NumberField.totalWeight_eq_finrank, totalWeight, Finset.prod_mul_distrib,
    ← Multiset.prod_replicate, ← Multiset.map_const, ← finprod_prod_comm _ _ (fun i _ => hs i),
    ← Multiset.prod_map_prod, ← mul_assoc, ← Multiset.prod_map_mul]
  simpa only [Function.const_apply, P, mul_assoc, product_formula hd, mul_one]
    using mul_le_mul ha' hn' (finprod_nonneg fun v => v.val.nonneg d)
      (Multiset.prod_map_nonneg fun v _ => by unfold P; positivity)

open IntermediateField in
/-- `[K : ℚ] h(x)` is the logarithmic height `logHeight₁ x` in `K`. -/
public lemma normalized (x : K) :
    (finrank ℚ K : ℝ) * NumberField.absLogHeight₁ x = logHeight₁ x := by
  classical
  have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let F := IntermediateField.adjoin ℚ {x}
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hx
  let : NumberField F := {}
  have hp := Height.logHeight_algebraMap (K := F) (L := K) ![AdjoinSimple.gen ℚ x, 1]
  have hmap : (fun i : Fin 2 => algebraMap F K (![AdjoinSimple.gen ℚ x, 1] i)) = ![x, 1] := by
    funext i; fin_cases i <;> rfl
  rw [hmap, ← logHeight₁_eq_logHeight, ← logHeight₁_eq_logHeight] at hp
  have hF : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [NumberField.absLogHeight₁, NumberField.absMulHeight₁, dite_eq_left hx,
    log_rpow (mulHeight₁_pos _), ← logHeight₁_eq_log_mulHeight₁]
  change _ * ((finrank ℚ F : ℝ)⁻¹ * logHeight₁ (AdjoinSimple.gen ℚ x)) = _
  rw [hp, ← finrank_mul_finrank ℚ F K, Nat.cast_mul]
  field_simp

private lemma local_lower (f : K →+* ℂ) {x : K} (hx : x ≠ 0) :
    -logHeight₁ x ≤ log ‖f x‖ := by
  have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr hx)
  have h := charge (fun _ : Unit => x) f hx (C := 0) (G := -log ‖f x‖)
    (fun v _ => by simp) (by
      rw [exp_neg, exp_log hpos, inv_mul_cancel₀ hpos.ne']
      simp) (fun v _ => by simp)
  simpa using (neg_le_neg h)

/-- The case of the lower bound that `reduce` leaves. -/
public structure Hard (f : K →+* ℂ) (x y : K) (a b : ℤ) (B A A' E : ℝ) : Prop where
  x0 : x ≠ 0
  y0 : y ≠ 0
  aB : |(a : ℝ)| ≤ B
  bB : |(b : ℝ)| ≤ B
  ax : max (max (logHeight₁ x) ‖Complex.log (f x)‖) 0.16 ≤ A
  ay : max (max (logHeight₁ y) ‖Complex.log (f y)‖) 0.16 ≤ A'
  e : E = 9.20483 * 10 ^ 11 * (finrank ℚ K : ℝ) ^ 2 * A * A' *
      (1 + log (finrank ℚ K : ℝ)) * (1 + log (2 * B))
  big : 70000000000 * (finrank ℚ K : ℝ)^2 < B
  htpos : 0 < logHeight₁ (x^a * y^b)
  branch : ∃ c : ℤ, |(c : ℝ)| ≤ B + 1 ∧
    ‖(a : ℂ) * Complex.log (f x) + b * Complex.log (f y) + c * (2 * π * Complex.I)‖ ≤ 2 * exp (-E)

private lemma branch_bound {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {a b : ℤ} {B E : ℝ}
    (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B) (hE : log 2 ≤ E)
    (hs : ‖x ^ a * y ^ b - 1‖ ≤ exp (-E)) :
    ∃ c : ℤ, |(c : ℝ)| ≤ B + 1 ∧
    ‖(a : ℂ) * Complex.log x + b * Complex.log y + c * (2 * π * Complex.I)‖ ≤ 2 * exp (-E) := by
  let z := x ^ a * y ^ b
  have hz : z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy)
  have he : Complex.exp (Complex.log z) = Complex.exp (a * Complex.log x + b * Complex.log y) := by
    rw [Complex.exp_log hz, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul,
      Complex.exp_log hx, Complex.exp_log hy]
  obtain ⟨c, hc⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨c, ?_, ?_⟩
  · have hi := congrArg Complex.im hc
    simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.I_im, mul_one, Complex.I_re,
      sub_self] at hi
    have h₁ : |(a : ℝ) * x.arg| ≤ B * π := by
      rw [abs_mul]
      exact mul_le_mul ha (Complex.abs_arg_le_pi _) (abs_nonneg _) ((abs_nonneg _).trans ha)
    have h₂ : |(b : ℝ) * y.arg| ≤ B * π := by
      rw [abs_mul]
      exact mul_le_mul hb (Complex.abs_arg_le_pi _) (abs_nonneg _) ((abs_nonneg _).trans hb)
    have h₃ := Complex.abs_arg_le_pi z
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> apply le_of_mul_le_mul_right _ pi_pos <;> linarith
  · rw [← hc, show z = 1 + (z - 1) by ring]
    have hsmall : ‖z - 1‖ ≤ 1/2 := by
      refine hs.trans ((exp_le_exp.mpr (neg_le_neg hE)).trans ?_)
      rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2), one_div]
    exact (Complex.norm_log_one_add_half_le_self hsmall).trans
      (mul_le_mul (by norm_num) hs (norm_nonneg _) (by norm_num))

private lemma big_coefficient {D B A A' E : ℝ} (hd : 1 ≤ D) (hb : 1 ≤ B)
    (hx : 0.16 ≤ A) (hy : 0.16 ≤ A')
    (e : E = 9.20483 * 10 ^ 11 * D ^ 2 * A * A' * (1 + log D) * (1 + log (2 * B))) :
    D * log 2 + 70000000000 * D^2 * (A + A') < E := by
  have hA : 0.32 ≤ A + A' := by linarith
  have hprod : 0.08 * (A + A') ≤ A * A' := by
    nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ A' by linarith),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ A by linarith)]
  have hlog := log_nonneg hd
  have hlog' := log_nonneg (show 1 ≤ 2 * B by linarith)
  have hp : 0 ≤ A * A' := by linarith
  calc
    _ < 920483000000 * D^2 * (0.08 * (A + A')) := by
      nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg D),
        mul_le_mul_of_nonneg_left log_two_lt_d9.le (show 0 ≤ D by linarith),
        mul_le_mul_of_nonneg_left hd (show 0 ≤ D by linarith)]
    _ ≤ 920483000000 * D^2 * (A * A') := by gcongr
    _ ≤ E := by
      rw [e, show (9.20483 : ℝ) * 10 ^ 11 = 920483000000 by norm_num,
        mul_assoc (920483000000 * D^2) A A']
      exact (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hlog)).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hlog'))

/-- Under the stated bounds, a nonzero `f x ^ a * f y ^ b - 1` of norm `≤ exp (-E)` gives `Hard`. -/
public theorem reduce (f : K →+* ℂ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    {a b : ℤ} {B A A' E : ℝ} (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B)
    (ax : max (max (logHeight₁ x) ‖Complex.log (f x)‖) 0.16 ≤ A)
    (ay : max (max (logHeight₁ y) ‖Complex.log (f y)‖) 0.16 ≤ A')
    (e : E = 9.20483 * 10 ^ 11 * (finrank ℚ K : ℝ) ^ 2 * A * A' *
      (1 + log (finrank ℚ K : ℝ)) * (1 + log (2 * B)))
    (hne : f x ^ a * f y ^ b - 1 ≠ 0) (hs : ‖f x ^ a * f y ^ b - 1‖ ≤ exp (-E)) :
    Hard f x y a b B A A' E := by
  let d : ℝ := finrank ℚ K
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)
  have hb1 : 1 ≤ B := by
    by_contra! h
    have small (n : ℤ) (hn : |(n : ℝ)| ≤ B) : n = 0 := by
      have hi : |n| < 1 := by exact_mod_cast hn.trans_lt h
      rw [abs_lt] at hi
      omega
    simp [small a ha, small b hb] at hne
  obtain ⟨⟨ha₁, _⟩, ha₂⟩ := (and_congr_left' (max_le_iff)).mp (max_le_iff.mp ax)
  obtain ⟨⟨hb₁, _⟩, hb₂⟩ := (and_congr_left' (max_le_iff)).mp (max_le_iff.mp ay)
  let z := x^a * y^b
  have hz : f (z - 1) = f x^a * f y^b - 1 := by simp [z, map_zpow₀]
  have hz0 : z - 1 ≠ 0 := by intro he; rw [← hz, he, map_zero] at hne; contradiction
  have hp : E ≤ d * log 2 + logHeight₁ z := by
    have hh := logHeight₁_sub_le z 1
    rw [logHeight₁_one, add_zero, NumberField.totalWeight_eq_finrank] at hh
    have hl := local_lower f hz0
    rw [hz] at hl
    have hu := log_le_log (norm_pos_iff.mpr hne) hs
    rw [log_exp] at hu
    unfold d
    linarith
  have hbig := big_coefficient hd hb1 ha₂ hb₂ e
  have hi : 0 < logHeight₁ z := by
    have ht : 0 ≤ 70000000000 * d^2 * (A + A') := by positivity
    linarith
  refine ⟨hx, hy, ha, hb, ax, ay, e, ?_, hi, ?_⟩
  · have hu := logHeight₁_mul_le (x^a) (y^b)
    rw [logHeight₁_zpow, logHeight₁_zpow] at hu
    have ha' : (a.natAbs : ℝ) ≤ B := by simpa using ha
    have hb' : (b.natAbs : ℝ) ≤ B := by simpa using hb
    have hle : logHeight₁ z ≤ B * (A + A') := by
      rw [mul_add]
      exact hu.trans (add_le_add (mul_le_mul ha' ha₁ (by positivity) (by positivity))
        (mul_le_mul hb' hb₁ (by positivity) (by positivity)))
    change 70000000000 * d^2 < B
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ A + A' by linarith)
    linarith
  · apply branch_bound ((map_ne_zero_iff f f.injective).mpr hx)
        ((map_ne_zero_iff f f.injective).mpr hy) ha hb _ hs
    have ht : 0 ≤ 70000000000 * d^2 * (A + A') := by positivity
    linarith [le_mul_of_one_le_left (log_nonneg (show (1:ℝ) ≤ 2 by norm_num)) hd]

/-- A nonzero determinant with bounds at all places whose value at `f` is too small. -/
public structure Minor (f : K →+* ℂ) (ι γ : Type) [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] where
  /-- The cutoff of the Taylor expansions. -/
  L : ℕ
  /-- The groups of rows. -/
  group : ι → γ
  size : ∀ u, (Finset.univ.filter (fun i => group i = u)).card ≤ L
  /-- The matrix. -/
  D : Matrix (ι) (ι) K
  ne : D.det ≠ 0
  /-- The elements that bound the entries at each place. -/
  X : ι × Fin 4 → K
  /-- The bound at the archimedean places. -/
  C : ℝ
  /-- The bound for the Taylor growth at `f`. -/
  R : ℝ
  arch : ∀ v ∈ archAbsVal, ∀ i j, v (D i j) ≤ exp C * ∏ k : Fin 4, max (v (X (i,k))) 1
  finite : ∀ v ∈ nonarchAbsVal, ∀ i j, v (D i j) ≤ ∏ k : Fin 4, max (v (X (i,k))) 1
  /-- The complex matrix with the same determinant at `f`. -/
  U : Matrix (ι) (ι) ℂ
  eq : f D.det = U.det
  /-- The coefficients of the rows of `U`. -/
  c : ι → Fin (L + 1) → ℂ
  /-- The vectors of the rows of `U`. -/
  V : ι → Fin (L + 1) → ι → ℂ
  same : ∀ i j, group i = group j → ∀ a : Fin (L + 1), a.val < L → V i a = V j a
  expand : ∀ i, U i = ∑ a, c i a • V i a
  terms : ∀ i a j, ‖c i a * V i a j‖ ≤ exp R / 6^a.val
  budget : (finrank ℚ K : ℝ) * (log (Fintype.card ι).factorial + (Fintype.card ι) * C) +
      (∑ i, logHeight₁ (X i)) + (Fintype.card ι) * (log (L + 1 : ℝ) + R - C) <
    orderGain group * log 6

omit [NumberField K] in
private lemma perm_bound {ι : Type} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι K)
    (v : AbsoluteValue K ℝ) {w : ι → ℝ} (h : ∀ i j, v (D i j) ≤ w i) (σ : Equiv.Perm ι) :
    v (Equiv.Perm.sign σ • ∏ i, D (σ i) i) ≤ ∏ i, w i := by
  rw [v.map_units_int_smul, v.map_prod, ← Equiv.prod_comp σ w]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => h _ _

/-- There is no `Minor`. -/
public theorem Minor.impossible {f : K →+* ℂ} {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] (M : Minor f ι γ) : False := by
  let C₀ := log (Fintype.card ι).factorial + (Fintype.card ι) * M.C
  let G := orderGain M.group * log 6 - (Fintype.card ι) * (log (M.L + 1 : ℝ) + M.R - M.C)
  have hfac : 0 < ((Fintype.card ι).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hC : exp C₀ = (Fintype.card ι).factorial * exp M.C ^ (Fintype.card ι) := by
    unfold C₀
    rw [exp_add, exp_log hfac, exp_nat_mul]
  have z : G ≤ (finrank ℚ K : ℝ) * C₀ + ∑ i, logHeight₁ (M.X i) := by
    apply charge M.X f M.ne
    · intro v hv
      rw [Matrix.det_apply, hC, Fintype.prod_prod_type]
      refine (v.sum_le _ _).trans
        ((Finset.sum_le_sum fun σ _ => perm_bound M.D v (M.arch v hv) σ).trans ?_)
      rw [Finset.sum_const, Finset.prod_mul_distrib, Finset.prod_const]
      simp [Fintype.card_perm, mul_assoc]
    · rw [M.eq]
      have hu := compress M.U M.group M.L M.size M.c M.V M.same M.expand (exp_pos M.R).le M.terms
      refine (mul_le_mul_of_nonneg_left hu (exp_pos G).le).trans ?_
      refine le_trans (b := exp C₀) ?_ (le_mul_of_one_le_right (exp_pos _).le
        (Finset.one_le_prod₀ (fun i _ => le_max_right _ _)))
      have hL : (0 : ℝ) < M.L + 1 := by positivity
      have h6 : (0 : ℝ) < 6 := by norm_num
      unfold G
      rw [hC, exp_sub, exp_nat_mul, exp_log h6, exp_nat_mul, exp_sub, exp_add, exp_log hL]
      exact le_of_eq (by rw [div_pow, mul_pow]; field_simp)
    · intro v hv
      rw [Matrix.det_apply, Fintype.prod_prod_type]
      refine ((isNonarchimedean v hv).apply_sum_le_sup Finset.univ_nonempty).trans ?_
      exact Finset.sup'_le _ _ (fun σ _ => perm_bound M.D v (M.finite v hv) σ)
  unfold C₀ G at z
  linarith only [M.budget, z]

end MatveevTwoLogsComplex.Internal

end
