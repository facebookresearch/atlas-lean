/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.MulChar.Basic
import MathlibExt.NumberTheory.FiniteFieldLine.LogDerivative
import MathlibExt.NumberTheory.FunctionField.Multiplicity
import MathlibExt.NumberTheory.HasseDavenport
import MathlibExt.NumberTheory.LSeries.Burgess.SimpleRootFibers
import Mathlib.FieldTheory.Finite.Extension

/-!
# Character sums of products of shifts with one simple factor

Over a finite field with `q` elements, the complete sum of a nontrivial complex multiplicative
character at `x * ∏ i ∈ s, (x + a i) ^ e i`, with every shift `a i` nonzero, has norm at most
`#s * √q`.

The square-root bound for multiplicative character sums of polynomials, which implies this one,
was first proved by A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948),
204–207. The formalization here makes no claim of independence or priority.
-/

open Finset Polynomial Module

namespace MulChar

section

variable {F : Type} [Field F] [Fintype F]

-- The value of `χ` at `f 0 * ∏ i ∈ s, f (a i) ^ e i`, multiplicative in the function `f`.
private noncomputable def splitWeight {ι : Type*} (χ : MulChar F ℂ) (s : Finset ι)
    (a : ι → F) (e : ι → ℕ) : (F → F) →* ℂ where
  toFun f := χ (f 0 * ∏ i ∈ s, f (a i) ^ e i)
  map_one' := by simp
  map_mul' f g := by
    simp only [Pi.mul_apply, mul_pow, prod_mul_distrib, map_mul]
    ring

-- A polynomial as the function it defines on `F`.
private noncomputable def evalHom : F[X] →* (F → F) where
  toFun P t := P.eval t
  map_one' := by ext; simp
  map_mul' P Q := by ext; simp

-- For nontrivial `χ` and nonzero shifts, the monic sums of the weight vanish in every degree
-- above `#s`.
private lemma sliceSum_splitWeight [DecidableEq F] {ι : Type*} {χ : MulChar F ℂ} (hχ : χ ≠ 1)
    {s : Finset ι} {a : ι → F} (ha : ∀ i ∈ s, a i ≠ 0) (e : ι → ℕ) {j : ℕ} (hj : #s < j) :
    MetaMathlibExt.FiniteFieldLine.sliceSum ((splitWeight χ s a e).comp evalHom) j = 0 := by
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  let H : F[X] := ∏ i ∈ s, (X - C (a i))
  have hH : H.eval 0 ≠ 0 := by
    simp only [H, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
    exact prod_ne_zero_iff.mpr fun i hi => neg_ne_zero.mpr (ha i hi)
  have hHa (i : ι) (hi : i ∈ s) : H.eval (a i) = 0 := by
    simp only [H, eval_prod]
    exact prod_eq_zero hi (by simp)
  have hHd : H.natDegree ≤ #s := by
    refine (natDegree_prod_le _ _).trans ?_
    simp
  let T (v : F) (P : F[X]) : F[X] := P + C ((v - 1) * P.eval 0 / H.eval 0) * H
  have hT₀ (v : F) (P : F[X]) : (T v P).eval 0 = v * P.eval 0 := by
    simp only [T, eval_add, eval_mul, eval_C, div_mul_cancel₀ _ hH]
    ring
  have hTa (v : F) (P : F[X]) (i : ι) (hi : i ∈ s) : (T v P).eval (a i) = P.eval (a i) := by
    simp only [T, eval_add, eval_mul, eval_C, hHa i hi, mul_zero, add_zero]
  have hmem (v : F) (P : F[X]) (hP : P ∈ MetaMathlibExt.fixedDegreeMonic F j) :
      T v P ∈ MetaMathlibExt.fixedDegreeMonic F j := by
    obtain ⟨hm, hd⟩ := MetaMathlibExt.mem_fixedDegreeMonic.mp hP
    have hl : (C ((v - 1) * P.eval 0 / H.eval 0) * H).natDegree < P.natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by omega)
    exact MetaMathlibExt.mem_fixedDegreeMonic.mpr
      ⟨hm.add_of_left (degree_lt_degree hl), (natDegree_add_eq_left_of_natDegree_lt hl).trans hd⟩
  have hinv (v w : F) (h : w * v = 1) (P : F[X]) : T w (T v P) = P := by
    change T v P + C ((w - 1) * (T v P).eval 0 / H.eval 0) * H = P
    rw [hT₀]
    simp only [T]
    rw [add_assoc, ← add_mul, ← map_add, ← add_div,
      show (v - 1) * P.eval 0 + (w - 1) * (v * P.eval 0) = 0 by
        linear_combination P.eval 0 * h,
      zero_div, map_zero, zero_mul, add_zero]
  have hW (v : F) (P : F[X]) : (splitWeight χ s a e).comp evalHom (T v P) =
      χ v * (splitWeight χ s a e).comp evalHom P := by
    simp only [MonoidHom.comp_apply, splitWeight, evalHom, MonoidHom.coe_mk, OneHom.coe_mk, hT₀]
    rw [prod_congr rfl fun i hi => by rw [hTa v P i hi], mul_assoc, map_mul]
  apply eq_zero_of_mul_eq_self_left hu
  rw [MetaMathlibExt.FiniteFieldLine.sliceSum, Finset.mul_sum]
  refine sum_nbij' (T u) (T ↑u⁻¹) (hmem _) (hmem _) (fun P _ => hinv _ _ (by simp) P)
    (fun P _ => hinv _ _ (by simp) P) fun P _ => ?_
  rw [hW]

-- In degree one the monic sum of the weight is the character sum of the statement.
private lemma sliceSum_one_splitWeight [DecidableEq F] {ι : Type*} (χ : MulChar F ℂ)
    (s : Finset ι) (a : ι → F) (e : ι → ℕ) :
    MetaMathlibExt.FiniteFieldLine.sliceSum ((splitWeight χ s a e).comp evalHom) 1 =
      ∑ x : F, χ (x * ∏ i ∈ s, (x + a i) ^ e i) := by
  symm
  refine sum_nbij' (fun x => X + C x) (fun P => P.coeff 0) (fun x _ => ?_)
    (fun _ _ => mem_univ _) (fun x _ => by simp) (fun P hP => ?_) (fun x _ => ?_)
  · exact MetaMathlibExt.mem_fixedDegreeMonic.mpr ⟨monic_X_add_C _, natDegree_X_add_C _⟩
  · obtain ⟨hm, hd⟩ := MetaMathlibExt.mem_fixedDegreeMonic.mp hP
    exact (hm.eq_X_add_C hd).symm
  · simp only [MonoidHom.comp_apply, splitWeight, evalHom, MonoidHom.coe_mk, OneHom.coe_mk,
      eval_add, eval_X, eval_C, zero_add]
    simp_rw [add_comm (a _) x]

-- Any `B` satisfying the recurrence of `monic_sum_recurrence` for the monic sums of `w` agrees
-- with the prime power moments of `w` in every positive degree.
private lemma eq_moment [DecidableEq F] (w : F[X] →* ℂ) (B : ℕ → ℂ)
    (hB : ∀ n : ℕ, (n : ℂ) * MetaMathlibExt.FiniteFieldLine.sliceSum w n =
      ∑ k ∈ Icc 1 n, B k * MetaMathlibExt.FiniteFieldLine.sliceSum w (n - k)) (m : ℕ) :
    B (m + 1) = MetaMathlibExt.FiniteFieldLine.moment w (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have h₁ := hB (m + 1)
    have h₂ := MetaMathlibExt.FiniteFieldLine.recurrence w m
    have hre : ∑ k ∈ Icc 1 (m + 1), B k * MetaMathlibExt.FiniteFieldLine.sliceSum w (m + 1 - k) =
        ∑ i ∈ range (m + 1), B (i + 1) * MetaMathlibExt.FiniteFieldLine.sliceSum w (m - i) := by
      refine (sum_nbij' (fun k => k - 1) (fun i => i + 1) (fun k hk => ?_) (fun i hi => ?_)
        (fun k hk => ?_) (fun i _ => rfl) (fun k hk => ?_)).trans rfl
      · simp only [mem_Icc, mem_range] at hk ⊢; omega
      · simp only [mem_Icc, mem_range] at hi ⊢; omega
      · simp only [mem_Icc] at hk; omega
      · simp only [mem_Icc] at hk
        obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        congr 2
        omega
    rw [hre, sum_range_succ, Nat.sub_self, MetaMathlibExt.FiniteFieldLine.sliceSum_zero,
      mul_one] at h₁
    rw [sum_range_succ, Nat.sub_self, MetaMathlibExt.FiniteFieldLine.sliceSum_zero,
      mul_one] at h₂
    have hs : ∑ i ∈ range m, B (i + 1) * MetaMathlibExt.FiniteFieldLine.sliceSum w (m - i) =
        ∑ i ∈ range m, MetaMathlibExt.FiniteFieldLine.moment w (i + 1) *
          MetaMathlibExt.FiniteFieldLine.sliceSum w (m - i) :=
      sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]
    push_cast at h₁
    linear_combination -h₁ - h₂ - hs

-- For `‖z‖ ≤ 1`, the real part of `∑ n < N, z ^ n` is at least `-(2 / ‖z - 1‖)`.
private lemma neg_le_re_geom_sum {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    -(2 / ‖z - 1‖) ≤ (∑ n ∈ range N, z ^ n).re := by
  by_cases h : z = 1
  · simp [h]
  have hb : ‖∑ n ∈ range N, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
    rw [geom_sum_eq h, norm_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_pow, norm_one]
    linarith [pow_le_one₀ (norm_nonneg z) hz (n := N)]
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1

-- The same bound summed over a multiset of ratios `y / x` of norm at most one.
private lemma neg_le_re_sum_geom_sum (x : ℂ) (N : ℕ) (Z : Multiset ℂ)
    (hZ : ∀ y ∈ Z, ‖y / x‖ ≤ 1) :
    -(Z.map fun y => 2 / ‖y / x - 1‖).sum ≤
      (∑ n ∈ range N, (Z.map fun y => (y / x) ^ n).sum).re := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons y Z ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, sum_add_distrib, Complex.add_re, neg_add]
    exact add_le_add (neg_le_re_geom_sum (hZ y (Multiset.mem_cons_self _ _)) N)
      (ih fun z hz => hZ z (Multiset.mem_cons_of_mem hz))

-- For `R ≥ 0`, if every positive power sum of a multiset of complex numbers has norm at most
-- `C * R ^ n`, then every element has norm at most `R`.
private lemma norm_le_of_powerSum_le {Z : Multiset ℂ} {C R : ℝ} (hR : 0 ≤ R)
    (h : ∀ n : ℕ, 0 < n → ‖(Z.map (· ^ n)).sum‖ ≤ C * R ^ n) : ∀ z ∈ Z, ‖z‖ ≤ R := by
  classical
  by_contra! hz
  obtain ⟨z₀, hz₀, hlt⟩ := hz
  obtain ⟨x, hx, hmax⟩ := Z.toFinset.exists_max_image (‖·‖) ⟨z₀, Multiset.mem_toFinset.mpr hz₀⟩
  have hx' : x ∈ Z := Multiset.mem_toFinset.mp hx
  have hM : R < ‖x‖ := hlt.trans_le (hmax z₀ (Multiset.mem_toFinset.mpr hz₀))
  have hx₀ : 0 < ‖x‖ := hR.trans_lt hM
  have hxne : x ≠ 0 := norm_pos_iff.mp hx₀
  let r := R / ‖x‖
  have hr₀ : 0 ≤ r := div_nonneg hR hx₀.le
  have hr₁ : r < 1 := (div_lt_one hx₀).mpr hM
  have hle (y : ℂ) (hy : y ∈ Z) : ‖y / x‖ ≤ 1 := by
    rw [norm_div, div_le_one hx₀]
    exact hmax y (Multiset.mem_toFinset.mpr hy)
  obtain ⟨Z', hZ'⟩ := Multiset.exists_cons_of_mem hx'
  let D := (Z'.map fun y => 2 / ‖y / x - 1‖).sum
  let c := max C 0
  obtain ⟨N, hN⟩ := exists_nat_gt ((Multiset.card Z : ℝ) + c / (1 - r) + D)
  let S := ∑ n ∈ range (N + 1), (Z.map fun y => (y / x) ^ n).sum
  -- each positive term is controlled by the hypothesis
  have hterm (n : ℕ) : ‖(Z.map fun y => (y / x) ^ (n + 1)).sum‖ ≤ c * r ^ (n + 1) := by
    have he : (Z.map fun y => (y / x) ^ (n + 1)).sum = (Z.map (· ^ (n + 1))).sum *
        (x ^ (n + 1))⁻¹ := by
      simp only [div_eq_mul_inv, mul_pow, inv_pow, Multiset.sum_map_mul_right]
    rw [he, norm_mul, norm_inv, norm_pow]
    calc ‖(Z.map (· ^ (n + 1))).sum‖ * (‖x‖ ^ (n + 1))⁻¹
        ≤ C * R ^ (n + 1) * (‖x‖ ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right (h (n + 1) n.succ_pos) (by positivity)
      _ ≤ c * R ^ (n + 1) * (‖x‖ ^ (n + 1))⁻¹ := by
          gcongr
          exact le_max_left _ _
      _ = c * r ^ (n + 1) := by
          rw [div_pow, div_eq_mul_inv, mul_assoc]
  have hgeom : ∑ n ∈ range N, r ^ (n + 1) ≤ 1 / (1 - r) := by
    have h₁ : ∑ n ∈ range N, r ^ (n + 1) ≤ ∑ n ∈ range (N + 1), r ^ n := by
      rw [sum_range_succ']
      linarith [pow_zero r]
    refine h₁.trans ?_
    rw [le_div_iff₀ (sub_pos.mpr hr₁), ← neg_sub r, mul_neg, geom_sum_mul]
    linarith [pow_nonneg hr₀ (N + 1)]
  have hup : ‖S‖ ≤ Multiset.card Z + c / (1 - r) := by
    simp only [S]
    rw [sum_range_succ']
    refine (norm_add_le _ _).trans ?_
    have h₀ : ‖(Z.map fun y => (y / x) ^ 0).sum‖ = Multiset.card Z := by simp
    rw [h₀, add_comm]
    gcongr
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hterm n).trans ?_)
    rw [← mul_sum, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hgeom (le_max_right _ _)
  have hlow : ((N + 1 : ℕ) : ℝ) - D ≤ S.re := by
    have hS : S = ∑ n ∈ range (N + 1), (1 + (Z'.map fun y => (y / x) ^ n).sum) := by
      simp only [S, hZ', Multiset.map_cons, Multiset.sum_cons, div_self hxne, one_pow]
    rw [hS, sum_add_distrib, Complex.add_re, sum_const, card_range, nsmul_eq_mul, mul_one,
      Complex.natCast_re]
    have := neg_le_re_sum_geom_sum x (N + 1) Z' fun y hy =>
      hle y (hZ' ▸ Multiset.mem_cons_of_mem hy)
    linarith
  have := (hlow.trans (Complex.re_le_norm _)).trans hup
  push_cast at this
  linarith

-- The norm lift of a nontrivial character to a finite field extension is nontrivial.
omit [Fintype F] in
private lemma normLift_ne_one {E : Type*} [Field E] [Finite E] [Algebra F E]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) : χ.normLift E ≠ 1 := by
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective F E u
  refine MulChar.ne_one_iff.mpr ⟨x, ?_⟩
  rw [MulChar.normLift_apply, show Algebra.norm F (x : E) = u from congrArg Units.val hx]
  exact hu

-- The order of the norm lift to a finite field extension divides the order of the character.
omit [Fintype F] in
private lemma orderOf_normLift_dvd (E : Type*) [Field E] [Finite E] [Algebra F E]
    (χ : MulChar F ℂ) : orderOf (χ.normLift E) ∣ orderOf χ := by
  refine orderOf_dvd_of_pow_eq_one (MulChar.ext fun u => ?_)
  rw [MulChar.pow_apply_coe, MulChar.normLift_apply, MulChar.one_apply_coe]
  have h := MulChar.pow_apply_coe χ (orderOf χ) (Units.map (Algebra.norm F) u)
  rw [pow_orderOf_eq_one, MulChar.one_apply_coe] at h
  exact h.symm

-- The statement for fields in `Type`; the general case follows by transport.
private theorem norm_sum_mul_prod_shifts_le_of_type {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ι : Type*}
    (s : Finset ι) (a : ι → F) (ha : ∀ i ∈ s, a i ≠ 0) (e : ι → ℕ) :
    ‖∑ x : F, χ (x * ∏ i ∈ s, (x + a i) ^ e i)‖ ≤ #s * Real.sqrt (Fintype.card F) := by
  classical
  let W := splitWeight χ s a e
  let w := W.comp evalHom
  obtain ⟨B, he, hB⟩ := HasseDavenport.monic_sum_recurrence.{0, 0, 0} W
    (MetaMathlibExt.fixedDegreeMonic F) (fun _ _ => MetaMathlibExt.mem_fixedDegreeMonic)
  have hmom (m : ℕ) : B (m + 1) = MetaMathlibExt.FiniteFieldLine.moment w (m + 1) :=
    eq_moment w B he m
  obtain ⟨Z, hZ, hspec⟩ := MetaMathlibExt.FiniteFieldLine.exists_spectrum w (n := #s + 1)
    fun j hj => sliceSum_splitWeight hχ ha e (by omega)
  -- the bound in every finite extension
  let d := 1 + ∑ i ∈ s, e i
  let r := orderOf χ
  let K : ℕ := 4 * (1 + d + 4 * r ^ 2 * (1 + r * d)) + d
  have hbound (n : ℕ) (hn : 0 < n) :
      ‖(Z.map (· ^ n)).sum‖ ≤ K * Real.sqrt (Fintype.card F) ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [zero_add, ← norm_neg, ← hspec _ (Nat.succ_pos m), ← hmom]
    have : NeZero (m + 1) := ⟨m.succ_ne_zero⟩
    obtain ⟨_, hp, _⟩ := FiniteField.card F (ringChar F)
    have := Fact.mk hp
    let E := FiniteField.Extension F (ringChar F) (m + 1)
    let := Fintype.ofFinite E
    have hext : finrank F E = m + 1 := FiniteField.finrank_extension _ _ _
    have hcard : Fintype.card E = Fintype.card F ^ (m + 1) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact FiniteField.natCard_extension F (ringChar F) (m + 1)
    have hsqrt : Real.sqrt (Fintype.card E) = Real.sqrt (Fintype.card F) ^ (m + 1) := by
      rw [hcard, Nat.cast_pow, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
        ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
    have hsum := hB E
    rw [hext] at hsum
    let b (i : ι) : E := algebraMap F E (a i)
    let g : E[X] := ∏ i ∈ s, (X + C (b i)) ^ e i
    have hg : constantCoeff g ≠ 0 := by
      simp only [g, map_prod, map_pow, map_add, constantCoeff_apply, coeff_X_zero, coeff_C_zero,
        zero_add]
      exact prod_ne_zero_iff.mpr fun i hi =>
        pow_ne_zero _ ((_root_.map_ne_zero (algebraMap F E)).mpr (ha i hi))
    have hg₀ : g ≠ 0 := fun h => hg (by rw [h, map_zero])
    have hf : (X * g).natTrailingDegree = 1 := by
      rw [natTrailingDegree_mul X_ne_zero hg₀, natTrailingDegree_X,
        natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hg, add_zero]
    have hd : (X * g).natDegree ≤ d := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      refine Nat.add_le_add_left ((natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)) 1
      refine natDegree_pow_le.trans ?_
      rw [natDegree_X_add_C, mul_one]
    have hrw : ∑ x : E, W (fun t => Algebra.norm F (algebraMap F E t - x)) =
        ∑ y : E, χ.normLift E ((X * g).eval y) := by
      refine Fintype.sum_equiv (Equiv.neg E) _ _ fun x => ?_
      simp only [W, splitWeight, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.neg_apply,
        MulChar.normLift_apply, g, b, eval_mul, eval_X, eval_prod, eval_pow, eval_add, eval_C,
        map_zero, zero_sub, map_mul, map_prod, map_pow, neg_add_eq_sub]
    rw [hsum, hrw, ← hsqrt]
    refine (norm_sum_mulChar_eval_le (χ.normLift E) (normLift_ne_one hχ) rfl (X * g) hf hd).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hr : orderOf (χ.normLift E) ≤ r :=
      Nat.le_of_dvd (orderOf_pos χ) (orderOf_normLift_dvd E χ)
    have hK : 4 * (1 + d + 4 * orderOf (χ.normLift E) ^ 2 * (1 + orderOf (χ.normLift E) * d)) +
        d ≤ K := by
      change _ ≤ 4 * (1 + d + 4 * r ^ 2 * (1 + r * d)) + d
      gcongr
    exact_mod_cast hK
  have hroot := norm_le_of_powerSum_le (Real.sqrt_nonneg _) hbound
  -- the sum of the statement is the first moment
  have h₁ := MetaMathlibExt.FiniteFieldLine.recurrence w 0
  simp only [zero_add, sum_range_one, Nat.sub_zero, MetaMathlibExt.FiniteFieldLine.sliceSum_zero,
    mul_one, Nat.cast_zero, one_mul] at h₁
  rw [sliceSum_one_splitWeight, hspec 1 one_pos] at h₁
  rw [← h₁, norm_neg]
  simp only [pow_one, Multiset.map_id']
  refine (norm_multiset_sum_le Z).trans ?_
  calc (Z.map norm).sum ≤ (Z.map fun _ => Real.sqrt (Fintype.card F)).sum :=
        Multiset.sum_map_le_sum_map _ _ hroot
    _ = Multiset.card Z * Real.sqrt (Fintype.card F) := by simp [nsmul_eq_mul]
    _ ≤ #s * Real.sqrt (Fintype.card F) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) (Real.sqrt_nonneg _)

end

/-- **Character sums of products of shifts with one simple factor.** Let $F$ be a finite field
with $q$ elements and let $\chi$ be a nontrivial multiplicative character of $F$ with complex
values, so that $\chi(0)=0$. Let $s$ be a finite set of indices and, for each $i\in s$, let
$a_i\in F$ be nonzero and let $e_i\ge 0$ be an integer. Then

$$
\Bigl|\sum_{x\in F}\chi\Bigl(x\prod_{i\in s}(x+a_i)^{e_i}\Bigr)\Bigr|\le |s|\sqrt q.
$$

The $a_i$ need not be distinct, and some $e_i$ may be zero. This generalizes
`MulChar.norm_sum_four_shifts_le`, which follows from the case $|s|=3$.

Source: A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948), 204–207,
first proof of the square-root bound for multiplicative character sums of polynomials, which
implies this bound. This case is formalized here. -/
public theorem norm_sum_mul_prod_shifts_le {F : Type*} [Field F] [Fintype F] {χ : MulChar F ℂ}
    (hχ : χ ≠ 1) {ι : Type*} (s : Finset ι) (a : ι → F) (ha : ∀ i ∈ s, a i ≠ 0) (e : ι → ℕ) :
    ‖∑ x : F, χ (x * ∏ i ∈ s, (x + a i) ^ e i)‖ ≤ #s * Real.sqrt (Fintype.card F) := by
  obtain ⟨_, hp, _⟩ := FiniteField.card F (ringChar F)
  have := Fact.mk hp
  let G := FiniteField.Extension F (ringChar F) 1
  let := Fintype.ofFinite G
  have hcard : Fintype.card F = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      FiniteField.natCard_extension, pow_one]
  let φ : F ≃+* G := FiniteField.ringEquivOfCardEq hcard
  let ψ : MulChar G ℂ := MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map φ.symm.toMonoidHom))
  have hψ (y : G) : ψ y = χ (φ.symm y) := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [MulChar.map_zero, map_zero, MulChar.map_zero]
    · lift y to Gˣ using isUnit_iff_ne_zero.mpr hy
      rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom, Units.coe_map]
      rfl
  have hψ₁ : ψ ≠ 1 := by
    obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
    refine MulChar.ne_one_iff.mpr ⟨Units.map φ.toMonoidHom u, ?_⟩
    rw [hψ, Units.coe_map]
    simpa using hu
  have h := norm_sum_mul_prod_shifts_le_of_type hψ₁ s (fun i => φ (a i))
    (fun i hi => (map_ne_zero φ).mpr (ha i hi)) e
  rw [← hcard] at h
  refine le_of_eq_of_le (congrArg norm (Fintype.sum_equiv φ.toEquiv _ _ fun x => ?_)) h
  have hφ : φ x * ∏ i ∈ s, (φ x + φ (a i)) ^ e i = φ (x * ∏ i ∈ s, (x + a i) ^ e i) := by
    simp [map_prod]
  change χ _ = ψ (φ x * ∏ i ∈ s, (φ x + φ (a i)) ^ e i)
  rw [hφ, hψ, RingEquiv.symm_apply_apply]

end MulChar
