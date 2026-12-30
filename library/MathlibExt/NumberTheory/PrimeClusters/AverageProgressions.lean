/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.NumberTheory.PrimeClusters.SmallCharacters
import MathlibExt.NumberTheory.MonotoneCharacterSums
import MathlibExt.NumberTheory.DirichletCharacter.PrimitiveEquiv
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.SmoothPrimePairsEH.Progressions
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import Mathlib.Tactic

/-!
# Character sums for the prime cluster sieve

The primitive character estimate uses the weighted large sieve at the reduced fractions.
Only a bound with an absolute constant in front of the square of the level is needed.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset DirichletCharacter
open scoped ComplexConjugate

private lemma parsevalUnits {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u, χ⁻¹ (u : (ZMod q)ˣ) * f u‖ ^ 2) =
      (q.totient : ℝ) * ∑ u, ‖f u‖ ^ 2 := by
  have orth (u v : (ZMod q)ˣ) :
      ∑ χ : DirichletCharacter ℂ q, χ⁻¹ u * conj (χ⁻¹ v) =
        if u = v then (q.totient : ℂ) else 0 := by
    have h (χ : DirichletCharacter ℂ q) : conj (χ⁻¹ v) = χ v := by
      rw [← Complex.star_def, MulChar.star_apply', inv_inv]
    simp_rw [h, MulChar.inv_apply, Ring.inverse_unit, ← ZMod.inv_coe_unit]
    simpa only [Units.val_inj] using sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul, sum_mul_sum]
  have h (χ : DirichletCharacter ℂ q) (u v : (ZMod q)ˣ) :
      χ⁻¹ u * f u * (conj (χ⁻¹ v) * conj (f v)) =
        (χ⁻¹ u * conj (χ⁻¹ v)) * (f u * conj (f v)) := by ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  simp_rw [← sum_mul, orth]
  simp

private lemma gaussLift {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (N : ℕ) (a : ℕ → ℂ) :
    (∑ u : (ZMod q)ˣ, χ⁻¹ u * ∑ n ∈ range N, a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))) =
      (∑ n ∈ range N, a n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  simp_rw [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun n _ ↦ ?_
  have hg : (∑ u : (ZMod q)ˣ, χ⁻¹ u * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))) =
      χ n * gaussSum χ⁻¹ ZMod.stdAddChar := by
    have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod q)
    rw [inv_inv] at h
    refine Eq.trans ?_ h
    apply Fintype.sum_of_injective Units.val Units.val_injective
    · intro x hx
      rw [MulChar.map_nonunit _ (show ¬IsUnit x from fun ⟨u, hu⟩ ↦ hx ⟨u, hu⟩), zero_mul]
    · exact fun _ ↦ rfl
  rw [mul_assoc, ← hg, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

open Classical in
private lemma sieveAtLevel (q : ℕ) [NeZero q] (N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ range N, a n * χ n‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ,
        ‖∑ n ∈ range N, a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))‖ ^ 2 := by
  let f (u : (ZMod q)ˣ) := ∑ n ∈ range N, a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [div_mul_eq_mul_div₀, div_le_iff₀ hp, mul_comm _ (q.totient : ℝ), ← parsevalUnits f, mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_univ_sum_of_nonneg
    (s := univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)) (fun _ ↦ sq_nonneg _))
  refine sum_congr rfl fun χ hχ ↦ ?_
  have h := (mem_filter.mp hχ).2
  dsimp only [f]
  rw [gaussLift h, norm_mul, mul_pow, norm_gaussSum_stdAddChar h.inv, Real.sq_sqrt (by positivity),
    mul_comm]

private lemma fractionSpacing {r s D a b : ℕ} (hr : 0 < r) (hs : 0 < s)
    (har : a < r) (hbs : b < s) (hrD : r ≤ D) (hsD : s ≤ D) (hne : a * s ≠ b * r) :
    1 / (D : ℝ) ^ 2 ≤ ‖(((a : ℝ) / r - (b : ℝ) / s : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  let d := (a : ℝ) / r - (b : ℝ) / s
  let z : ℤ := a * (s : ℤ) - b * (r : ℤ) - round d * (r * s : ℤ)
  have hz : (z : ℝ) = (d - round d) * (r * (s : ℝ)) := by
    simp only [z, d]
    push_cast
    field_simp
  have hne' : z ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, eq_comm, mul_eq_zero,
      or_iff_left (mul_pos hr' hs').ne', sub_eq_zero] at hz
    have hx : (a : ℝ) / r < 1 := (div_lt_one hr').mpr (by exact_mod_cast har)
    have hy : (b : ℝ) / s < 1 := (div_lt_one hs').mpr (by exact_mod_cast hbs)
    have hu : (-1 : ℤ) < round d ∧ round d < 1 := by
      have h0 : (0 : ℝ) ≤ a / (r : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ b / (s : ℝ) := by positivity
      exact_mod_cast (show (-1 : ℝ) < round d ∧ (round d : ℝ) < 1 by
        rw [← hz]; unfold d; constructor <;> linarith)
    rw [show round d = 0 by omega, Int.cast_zero] at hz
    have heq := sub_eq_zero.mp hz
    exact hne (by exact_mod_cast (div_eq_div_iff hr'.ne' hs'.ne').mp heq)
  rw [UnitAddCircle.norm_eq]
  have h : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne'
  rw [hz, abs_mul, abs_of_pos (mul_pos hr' hs')] at h
  refine (one_div_le_one_div_of_le (mul_pos hr' hs') ?_).trans
    ((div_le_iff₀ (mul_pos hr' hs')).mpr h)
  rw [sq]
  gcongr

open Classical in
/-- For positive `D`, the primitive Dirichlet character second moment over moduli `1` through
`D`, weighted by the modulus divided by its totient, is bounded by `N + 3 D² / 2` times the
sum of squared coefficient norms. The character sums run over `0 ≤ n < N`. -/
public theorem primitiveCharacterSieve (D N : ℕ) (hD : 0 < D) (a : ℕ → ℂ) :
    (∑ i : Fin D, ((i.val + 1 : ℕ) : ℝ) / (i.val + 1).totient *
      ∑ χ : DirichletCharacter ℂ (i.val + 1) with χ.IsPrimitive,
        ‖∑ n ∈ range N, a n * χ n‖ ^ 2) ≤
      ((N : ℝ) + 3 * (D : ℝ) ^ 2 / 2) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let I := Σ i : Fin D, (ZMod (i.val + 1))ˣ
  let x (p : I) := ((p.2 : ZMod (p.1.val + 1)).val : ℝ) / (p.1.val + 1 : ℕ)
  have sep (p t : I) (hne : p ≠ t) :
      1 / (D : ℝ) ^ 2 ≤ ‖((x p - x t : ℝ) : AddCircle (1 : ℝ))‖ := by
    obtain ⟨i,u⟩ := p
    obtain ⟨j,v⟩ := t
    refine fractionSpacing (Nat.succ_pos i.val) (Nat.succ_pos j.val)
      (ZMod.val_lt (u : ZMod (i.val + 1))) (ZMod.val_lt (v : ZMod (j.val + 1)))
      i.isLt j.isLt ?_
    intro he
    have hcop {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) : (a : ZMod m).val.Coprime m := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact a.isUnit
    have hij : i = j := by
      apply Fin.ext
      apply Nat.succ.inj
      apply Nat.dvd_antisymm
      · exact (hcop u).symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left _ _)
      · exact (hcop v).symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
    subst j
    have huv := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) he
    exact hne (congrArg (Sigma.mk i) (Units.ext (ZMod.val_injective _ huv)))
  have h := PrimeCounting.weightedLargeSieve N x (fun _ ↦ 1 / (D : ℝ) ^ 2) a
    (fun _ ↦ by positivity) sep
  rw [← mul_sum, inv_mul_le_iff₀ (by positivity)] at h
  rw [show 3 / (2 * (1 / (D : ℝ) ^ 2)) = 3 * (D : ℝ) ^ 2 / 2 by field_simp] at h
  refine le_trans ?_ h
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun i _ ↦ (sieveAtLevel (i.val + 1) N a).trans (le_of_eq ?_)
  refine sum_congr rfl fun u _ ↦ ?_
  congr 2
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1
  rw [show (n : ZMod (i.val + 1)) * (u : ZMod (i.val + 1)) =
      (((n * (u : ZMod (i.val + 1)).val : ℕ) : ℤ) : ZMod (i.val + 1)) by simp,
    ZMod.stdAddChar_coe]
  simp only [x]
  push_cast
  congr 1
  ring

open MeasureTheory Complex

variable {q : ℕ}

private noncomputable def twistPrefix (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ)
    (M : ℕ) := ∑ n ∈ Ioc 0 M, χ n * (f n : ℂ)

private noncomputable def smoothSum (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ)
    (Y : ℝ) := ∑ n ∈ Ioc 0 ⌊Y⌋₊, χ n * (f n : ℂ) * logWeight Y n

private lemma smooth_convolution (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) :
    smoothSum χ (f * g) Y = ∑ p ∈ Ioc 0 ⌊Y⌋₊ ×ˢ Ioc 0 ⌊Y⌋₊,
      (χ p.1 * (f p.1 : ℂ)) * (χ p.2 * (g p.2 : ℂ)) * logWeight Y (p.1 * p.2) := by
  let S := Ioc 0 ⌊Y⌋₊
  let F (p : ℕ × ℕ) := (χ p.1 * (f p.1 : ℂ)) * (χ p.2 * (g p.2 : ℂ)) * logWeight Y (p.1 * p.2)
  have h (n : ℕ) (hn : n ∈ S) : χ n * (((f * g) n : ℝ) : ℂ) * logWeight Y n =
      ∑ p ∈ S ×ˢ S with p.1 * p.2 = n, F p := by
    obtain ⟨hp,hle⟩ := mem_Ioc.mp hn
    rw [ArithmeticFunction.mul_apply, ofReal_sum, mul_sum, sum_mul,
      Nat.divisorsAntidiagonal_eq_prod_filter_of_le hp.ne' hle]
    refine sum_congr rfl fun p hpn ↦ ?_
    rw [← (mem_filter.mp hpn).2, Nat.cast_mul, map_mul, ofReal_mul]
    unfold F
    ring
  unfold smoothSum
  rw [sum_congr rfl h]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hpn : p.1 * p.2 ∈ S
  · rw [sum_ite_eq, ite_eq_left hpn]
  have hpos := Nat.mul_pos (mem_Ioc.mp (mem_product.mp hp).1).1 (mem_Ioc.mp (mem_product.mp hp).2).1
  have hgt := Nat.lt_of_floor_lt (lt_of_not_ge fun hle ↦ hpn (mem_Ioc.mpr ⟨hpos, hle⟩))
  have hz : logWeight Y (p.1 * p.2) = 0 := by
    rw [logWeight, ite_eq_right hpos.ne', max_eq_left (sub_nonpos.mpr
      (Real.log_le_log (by linarith) hgt.le))]
  simp [F, hz]

private lemma log_box_eq (Y : ℝ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (z : ℂ) :
    (∫ t in Set.Icc (0 : ℝ) (Real.log Y),
      (Set.Icc (Real.log m) (Real.log Y - Real.log n)).indicator (fun _ ↦ z) t) =
        z * logWeight Y (m * n) := by
  have hsub : Set.Icc (Real.log m) (Real.log Y - Real.log n) ⊆ Set.Icc 0 (Real.log Y) :=
    Set.Icc_subset_Icc (Real.log_natCast_nonneg _) (sub_le_self _ (Real.log_natCast_nonneg _))
  rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub,
    setIntegral_const, Real.volume_real_Icc, logWeight, ite_eq_right (mul_pos hm hn).ne',
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    show Real.log Y - Real.log n - Real.log m = Real.log Y - (Real.log m + Real.log n) by ring,
    max_comm, Complex.real_smul, mul_comm]

private noncomputable def boxSum (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ)
    (Y t : ℝ) := twistPrefix χ f ⌊Real.exp t⌋₊ * twistPrefix χ g ⌊Real.exp (Real.log Y - t)⌋₊

private lemma twistPrefix_filter (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ)
    {Y t : ℝ} (hY : 1 ≤ Y) (ht : t ≤ Real.log Y) :
    twistPrefix χ f ⌊Real.exp t⌋₊ =
      ∑ n ∈ Ioc 0 ⌊Y⌋₊ with Real.log (n : ℕ) ≤ t, χ n * (f n : ℂ) := by
  unfold twistPrefix
  apply sum_congr _ fun _ _ ↦ rfl
  ext n
  have hle := Nat.floor_mono ((Real.le_log_iff_exp_le (by linarith : 0 < Y)).mp ht)
  simp only [mem_filter, mem_Ioc]
  by_cases hn : 0 < n
  · rw [Real.log_le_iff_le_exp (by positivity), ← Nat.le_floor_iff (Real.exp_pos t).le]
    omega
  simp [hn]

private lemma convolution_boxes (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) :
    IntegrableOn (boxSum χ f g Y) (Set.Icc 0 (Real.log Y)) ∧
    smoothSum χ (f * g) Y = ∫ t in Set.Icc 0 (Real.log Y), boxSum χ f g Y t := by
  let S := Ioc 0 ⌊Y⌋₊ ×ˢ Ioc 0 ⌊Y⌋₊
  let F (p : ℕ × ℕ) := (Set.Icc (Real.log p.1) (Real.log Y - Real.log p.2)).indicator
    (fun _ ↦ (χ p.1 * (f p.1 : ℂ)) * (χ p.2 * (g p.2 : ℂ)))
  have hi (p : ℕ × ℕ) (_ : p ∈ S) : IntegrableOn (F p) (Set.Icc 0 (Real.log Y)) :=
    (integrableOn_const (C := (χ p.1 * (f p.1 : ℂ)) * (χ p.2 * (g p.2 : ℂ)))
      measure_Icc_lt_top.ne).indicator measurableSet_Icc
  have he (t : ℝ) (ht : t ∈ Set.Icc 0 (Real.log Y)) : boxSum χ f g Y t = ∑ p ∈ S, F p t := by
    rw [boxSum, twistPrefix_filter χ f hY ht.2, twistPrefix_filter χ g hY (sub_le_self _ ht.1),
      sum_filter, sum_filter, sum_mul_sum, sum_product]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
    simp only [F, Set.indicator, Set.mem_Icc, le_sub_comm (a := t), ite_mul, zero_mul, mul_ite,
      mul_zero]
    split_ifs <;> simp_all only [and_true, and_false, not_true_eq_false]
  have ha : boxSum χ f g Y =ᵐ[volume.restrict (Set.Icc 0 (Real.log Y))] fun t ↦ ∑ p ∈ S, F p t :=
    ae_restrict_of_forall_mem measurableSet_Icc he
  refine ⟨(integrable_finsetSum S hi).congr ha.symm, ?_⟩
  rw [integral_congr_ae ha, integral_finsetSum S hi, smooth_convolution χ f g hY]
  refine sum_congr rfl fun p hp ↦ ?_
  exact (log_box_eq Y _ _ (mem_Ioc.mp (mem_product.mp hp).1).1
    (mem_Ioc.mp (mem_product.mp hp).2).1 _).symm

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log vonMangoldt_sum)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private def shortPart (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then f n else 0, by simp⟩

private lemma shortPart_abs_le (f : ArithmeticFunction ℝ) (U n : ℕ) :
    |shortPart f U n| ≤ |f n| := by
  change |if n ≤ U then f n else 0| ≤ _
  split <;> simp

private lemma longPart_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    (f - shortPart f U) n = if n ≤ U then 0 else f n := by
  change f n - (if n ≤ U then f n else 0) = _
  split <;> simp

private lemma shortProduct_vanish (f g : ArithmeticFunction ℝ) {U n : ℕ} (hn : U ^ 2 < n) :
    (shortPart f U * shortPart g U) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp ↦ ?_
  have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
  change (if p.1 ≤ U then f p.1 else 0) * (if p.2 ≤ U then g p.2 else 0) = 0
  split_ifs with h₁ h₂
  · exact (hn.not_ge (h ▸ (sq U).symm ▸ Nat.mul_le_mul h₁ h₂)).elim
  all_goals simp

private lemma shortProduct_le (U n : ℕ) :
    |(shortPart (μ : ArithmeticFunction ℝ) U * shortPart vonMangoldt U) n| ≤ Real.log n := by
  have hmu (m : ℕ) : |shortPart (μ : ArithmeticFunction ℝ) U m| ≤ 1 := by
    refine (shortPart_abs_le _ _ _).trans ?_
    rw [ArithmeticFunction.intCoe_apply]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
  rw [ArithmeticFunction.mul_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he : (∑ p ∈ n.divisorsAntidiagonal, vonMangoldt p.2) = Real.log n := by
    rw [← vonMangoldt_sum]
    refine (sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap)
      (fun p h ↦ Nat.swap_mem_divisorsAntidiagonal.mpr h)
      (fun p h ↦ Nat.swap_mem_divisorsAntidiagonal.mpr h)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (g := fun p ↦ vonMangoldt p.1)
      (fun _ _ ↦ rfl)).trans ?_
    exact Nat.sum_divisorsAntidiagonal (fun x _ ↦ vonMangoldt x)
  refine le_trans (sum_le_sum ?_) he.le
  intro p _
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hmu p.1)).trans ?_
  exact (shortPart_abs_le _ _ _).trans_eq (abs_of_nonneg vonMangoldt_nonneg)

private lemma longLambda_le (U n : ℕ) :
    |((vonMangoldt - shortPart vonMangoldt U) * (ζ : ArithmeticFunction ℝ)) n| ≤ Real.log n := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ ↦ ?_)
  rw [longPart_apply]
  split <;> simp [vonMangoldt_nonneg, abs_of_nonneg]

private lemma longLambda_vanish {U n : ℕ} (hn : n ≤ U) :
    ((vonMangoldt - shortPart vonMangoldt U) * (ζ : ArithmeticFunction ℝ)) n = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine sum_eq_zero fun d hd ↦ ?_
  obtain ⟨hdiv,hne⟩ := Nat.mem_divisors.mp hd
  rw [longPart_apply, ite_eq_left ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv).trans hn)]

private lemma vaughan (A B : ArithmeticFunction ℝ) :
    vonMangoldt = B + A * ArithmeticFunction.log - A * B * (ζ : ArithmeticFunction ℝ) +
      ((μ : ArithmeticFunction ℝ) - A) * ((vonMangoldt - B) * (ζ : ArithmeticFunction ℝ)) := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  have h : (μ * ζ : ArithmeticFunction ℝ) = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  linear_combination (norm := ring) (B - vonMangoldt) * h

private abbrev CharIndex := Σ q : ℕ, DirichletCharacter ℂ q

open Classical in
private noncomputable def primitive (D : ℕ) : Finset CharIndex :=
  (Ioc 0 D).sigma fun q ↦ univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)

private lemma mem_primitive {D : ℕ} {i : CharIndex} :
    i ∈ primitive D ↔ (0 < i.1 ∧ i.1 ≤ D) ∧ i.2.IsPrimitive := by
  simp [primitive]

private lemma level_sum (D : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 0 D, f n = ∑ i : Fin D, f (i.val + 1) := by
  rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add', ← range_eq_Ico]
  exact (Fin.sum_univ_eq_sum_range (fun n ↦ f (n+1)) D).symm

private lemma prefix_sieve {D M : ℕ} (hD : 0 < D) (f : ArithmeticFunction ℝ) :
    ∑ i ∈ primitive D, (i.1 : ℝ) / i.1.totient * ‖twistPrefix i.2 f M‖ ^ 2 ≤
      (((M + 1 : ℕ) : ℝ) + 3 * (D : ℝ) ^ 2 / 2) * ∑ n ∈ Ioc 0 M, |f n| ^ 2 := by
  have he (g : ℕ → ℝ) (h : g 0 = 0) : ∑ n ∈ range (M + 1), g n = ∑ n ∈ Ioc 0 M, g n := by
    rw [sum_range_succ', h, add_zero, range_eq_Ico, sum_Ico_add', Ico_add_one_add_one_eq_Ioc]
  have h := primitiveCharacterSieve D (M + 1) hD (fun n ↦ (f n : ℂ))
  rw [primitive, sum_sigma, level_sum, ← he (fun n ↦ |f n| ^ 2) (by simp)]
  simp only [norm_real, Real.norm_eq_abs] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun χ _ ↦ ?_
  dsimp only
  rw [sum_range_succ', ArithmeticFunction.map_zero, ofReal_zero, zero_mul, add_zero,
    range_eq_Ico, sum_Ico_add' (fun k : ℕ ↦ (f k : ℂ) * χ k) 0 M 1,
    Ico_add_one_add_one_eq_Ioc]
  simp only [twistPrefix, mul_comm]

private lemma long_moment {D M : ℕ} (hD : 0 < D) (S : Finset CharIndex)
    (hS : S ⊆ primitive D) (f : ArithmeticFunction ℝ) (hf : ∀ n ≤ D ^ 2, f n = 0)
    {L : ℝ} (hb : ∀ n ∈ Ioc 0 M, |f n| ≤ L) :
    ∑ i ∈ S, (i.1 : ℝ) / i.1.totient * ‖twistPrefix i.2 f M‖ ^ 2 ≤ (2 * M * L) ^ 2 := by
  by_cases hm : M ≤ D ^ 2
  · have hz (i : CharIndex) : twistPrefix i.2 f M = 0 :=
      sum_eq_zero fun n hn ↦ by rw [hf n ((mem_Ioc.mp hn).2.trans hm), ofReal_zero, mul_zero]
    simpa [hz] using (sq_nonneg (2 * (M : ℝ) * L))
  refine (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)).trans
    ((prefix_sieve (M := M) hD f).trans ?_)
  have hu : (D : ℝ) ^ 2 ≤ M := by exact_mod_cast (not_le.mp hm).le
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hsum : ∑ n ∈ Ioc 0 M, |f n| ^ 2 ≤ M * L ^ 2 := by
    simpa using (sum_le_sum (s := Ioc 0 M) (f := fun n ↦ |f n| ^ 2) (g := fun _ ↦ L ^ 2)
      fun n hn ↦ pow_le_pow_left₀ (abs_nonneg _) (hb n hn) 2)
  calc
    _ ≤ 4 * M * ((M : ℝ) * L ^ 2) := mul_le_mul (by push_cast; linarith) hsum
      (by positivity) (by positivity)
    _ = _ := by ring

private lemma long_box {D M N : ℕ} (hD : 0 < D) (S : Finset CharIndex)
    (hS : S ⊆ primitive D) {P : ℝ} (hp : 0 < P) (hP : ∀ i ∈ S, P ≤ i.1)
    (f g : ArithmeticFunction ℝ) (hf : ∀ n ≤ D ^ 2, f n = 0) (hg : ∀ n ≤ D ^ 2, g n = 0)
    {L : ℝ} (hL : 0 ≤ L) (hfm : ∀ n ∈ Ioc 0 M, |f n| ≤ L)
    (hgn : ∀ n ∈ Ioc 0 N, |g n| ≤ L) {X : ℝ} (hmn : (M : ℝ) * N ≤ X) :
    ∑ i ∈ S, ‖twistPrefix i.2 f M * twistPrefix i.2 g N‖ / i.1.totient ≤ 4 * X * L ^ 2 / P := by
  let w (i : CharIndex) := (i.1 : ℝ) / i.1.totient
  let F (i : CharIndex) := w i * ‖twistPrefix i.2 f M‖ ^ 2
  let G (i : CharIndex) := w i * ‖twistPrefix i.2 g N‖ ^ 2
  have hw (i : CharIndex) : 0 ≤ w i := by unfold w; positivity
  rw [le_div_iff₀ hp, sum_mul]
  calc
    _ ≤ ∑ i ∈ S, Real.sqrt (F i) * Real.sqrt (G i) := by
      refine sum_le_sum fun i hi ↦ ?_
      dsimp only [F, G]
      rw [Real.sqrt_mul (hw i), Real.sqrt_mul (hw i), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _), mul_mul_mul_comm (Real.sqrt _), Real.mul_self_sqrt (hw i),
        norm_mul]
      refine (mul_le_mul_of_nonneg_left (hP i hi) (by positivity :
        0 ≤ ‖twistPrefix i.2 f M‖ * ‖twistPrefix i.2 g N‖ / i.1.totient)).trans_eq ?_
      unfold w
      ring
    _ ≤ Real.sqrt (∑ i ∈ S, F i) * Real.sqrt (∑ i ∈ S, G i) :=
      Real.sum_sqrt_mul_sqrt_le S (fun i ↦ mul_nonneg (hw i) (sq_nonneg _))
        (fun i ↦ mul_nonneg (hw i) (sq_nonneg _))
    _ ≤ Real.sqrt ((2 * (M : ℝ) * L) ^ 2) * Real.sqrt ((2 * (N : ℝ) * L) ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt (long_moment hD S hS f hf hfm))
        (Real.sqrt_le_sqrt (long_moment hD S hS g hg hgn)) (by positivity) (by positivity)
    _ = 4 * (M * (N : ℝ)) * L ^ 2 := by
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      ring
    _ ≤ _ := by gcongr

private lemma sum_smooth_le (S : Finset CharIndex) (f g : ArithmeticFunction ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) (C : ℝ)
    (hb : ∀ t ∈ Set.Icc 0 (Real.log Y), ∑ i ∈ S, ‖boxSum i.2 f g Y t‖ / i.1.totient ≤ C) :
    ∑ i ∈ S, ‖smoothSum i.2 (f * g) Y‖ / i.1.totient ≤ C * Real.log Y := by
  let R := Set.Icc 0 (Real.log Y)
  let F (i : CharIndex) (t : ℝ) := ‖boxSum i.2 f g Y t‖ / i.1.totient
  have hi (i : CharIndex) (_ : i ∈ S) : Integrable (F i) (volume.restrict R) := by
    have h : Integrable (boxSum i.2 f g Y) (volume.restrict R) := (convolution_boxes i.2 f g hY).1
    exact h.norm.div_const _
  calc
    _ ≤ ∑ i ∈ S, ∫ t in R, F i t := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [(convolution_boxes i.2 f g hY).2, show F i = _ from rfl, integral_div]
      exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ t in R, ∑ i ∈ S, F i t := (integral_finsetSum S hi).symm
    _ ≤ ∫ _ in R, C := setIntegral_mono_on (integrable_finsetSum S hi)
      (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hb
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (Real.log_nonneg hY), sub_zero, smul_eq_mul,
        mul_comm]

private lemma box_lengths {Y t : ℝ} (hY : 1 ≤ Y) (ht : t ∈ Set.Icc 0 (Real.log Y)) :
    (⌊Real.exp t⌋₊ : ℝ) ≤ Y ∧ (⌊Real.exp (Real.log Y - t)⌋₊ : ℝ) ≤ Y ∧
    (⌊Real.exp t⌋₊ : ℝ) * ⌊Real.exp (Real.log Y - t)⌋₊ ≤ Y := by
  have hy : 0 < Y := by linarith
  have h1 := Nat.floor_le (Real.exp_pos t).le
  have h2 := Nat.floor_le (Real.exp_pos (Real.log Y - t)).le
  refine ⟨h1.trans ((Real.le_log_iff_exp_le hy).mp ht.2),
    h2.trans ((Real.le_log_iff_exp_le hy).mp (sub_le_self _ ht.1)),
    (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_⟩
  rw [← Real.exp_add, add_sub_cancel, Real.exp_log hy]

private lemma long_convolution {D : ℕ} (hD : 0 < D) (S : Finset CharIndex)
    (hS : S ⊆ primitive D) {P : ℝ} (hp : 0 < P) (hP : ∀ i ∈ S, P ≤ i.1)
    (f g : ArithmeticFunction ℝ) (hf : ∀ n ≤ D ^ 2, f n = 0) (hg : ∀ n ≤ D ^ 2, g n = 0)
    {X Y L : ℝ} (hY : 1 ≤ Y) (hy : Y ≤ X) (hL : 1 ≤ L) (hX : Real.log X ≤ L)
    (hfm : ∀ n : ℕ, (n : ℝ) ≤ X → |f n| ≤ L) (hgn : ∀ n : ℕ, (n : ℝ) ≤ X → |g n| ≤ L) :
    ∑ i ∈ S, ‖smoothSum i.2 (f * g) Y‖ / i.1.totient ≤ 4 * X * L ^ 3 / P := by
  have hx : 0 < X := by linarith
  refine (sum_smooth_le S f g hY (4 * X * L ^ 2 / P) ?_).trans ?_
  · intro t ht
    obtain ⟨h1,h2,h3⟩ := box_lengths hY ht
    exact long_box hD S hS hp hP f g hf hg (by linarith : 0 ≤ L)
      (fun n hn ↦ hfm n ((Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (h1.trans hy)))
      (fun n hn ↦ hgn n ((Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (h2.trans hy))) (h3.trans hy)
  exact (mul_le_mul_of_nonneg_left ((Real.log_le_log (by linarith) hy).trans hX)
    (by positivity : 0 ≤ 4 * X * L ^ 2 / P)).trans_eq (by ring)

private lemma mass_le {D : ℕ} (S : Finset CharIndex) (hS : S ⊆ primitive D) :
    ∑ i ∈ S, (1 : ℝ) / i.1.totient ≤ D := by
  refine (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)).trans ?_
  rw [primitive, sum_sigma]
  calc
    _ ≤ ∑ _ ∈ Ioc 0 D, (1 : ℝ) := by
      refine sum_le_sum fun q hq ↦ ?_
      have hp := (mem_Ioc.mp hq).1
      have : NeZero q := ⟨hp.ne'⟩
      have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
      have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
      refine (sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)).trans ?_
      simp only [sum_const, card_univ, nsmul_eq_mul, hc, mul_one_div_cancel hφ.ne', le_refl]
    _ = _ := by simp

private lemma sum_fam_le {D : ℕ} (S : Finset CharIndex) (hS : S ⊆ primitive D)
    (F : CharIndex → ℂ) {A : ℝ} (hA : 0 ≤ A) (h : ∀ i ∈ S, ‖F i‖ ≤ A) :
    ∑ i ∈ S, ‖F i‖ / i.1.totient ≤ A * D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_le S hS) hA)
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (h i hi) (by positivity)

private lemma prefix_trivial (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ)
    {M U : ℕ} {L : ℝ} (hL : 0 ≤ L) (hvan : ∀ n : ℕ, U < n → f n = 0)
    (hb : ∀ n ∈ Ioc 0 M, |f n| ≤ L) : ‖twistPrefix χ f M‖ ≤ U * L := by
  have hs : Ioc 0 (min U M) ⊆ Ioc 0 M := Ioc_subset_Ioc le_rfl (min_le_right ..)
  rw [twistPrefix, ← sum_subset hs (by
    intro n hn hnot
    have hu : U < n := by simp only [mem_Ioc, le_min_iff] at hn hnot; omega
    rw [hvan n hu, ofReal_zero, mul_zero])]
  calc
    _ ≤ ∑ _ ∈ Ioc 0 (min U M), L := by
      refine norm_sum_le_of_le _ fun n hn ↦ ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans (hb n (hs hn))
    _ ≤ U * L := by
      rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      gcongr
      exact min_le_left ..

private lemma prefix_log [NeZero q] {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1)
    {M : ℕ} {L : ℝ} (hl : 1 ≤ L) (hm : Real.log M ≤ L) :
    ‖twistPrefix χ ArithmeticFunction.log M‖ ≤ 2 * q * L := by
  cases M with
  | zero => simpa [twistPrefix] using (show (0 : ℝ) ≤ 2 * q * L by positivity)
  | succ n =>
    have h := norm_sum_monotone_weights hc (fun i ↦ Real.log i) 1 n (Or.inl (by
      intro a ha b _ hab
      exact Real.log_le_log (by exact_mod_cast (show 0 < a from ha.1)) (by exact_mod_cast hab)))
    rw [twistPrefix, ← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add', ← range_eq_Ico]
    simp only [ArithmeticFunction.log_apply]
    simp only [Complex.real_smul, Nat.cast_one, Real.log_one, sub_zero, Nat.add_comm 1,
      abs_of_nonneg (Real.log_natCast_nonneg _)] at h
    simp_rw [mul_comm (χ _)]
    refine h.trans ?_
    rw [show 2 * (q : ℝ) * L = q * (L + L) by ring]
    gcongr

private lemma prefix_zeta [NeZero q] {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1) (M : ℕ) :
    ‖twistPrefix χ (ζ : ArithmeticFunction ℝ) M‖ ≤ q := by
  cases M with
  | zero => simp [twistPrefix]
  | succ n =>
    have h := norm_sum_monotone_weights hc (fun _ ↦ 1) 1 n (Or.inl monotoneOn_const)
    rw [twistPrefix, ← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add', ← range_eq_Ico]
    simpa [Nat.add_comm, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] using h

private lemma short_convolution {D U : ℕ} (S : Finset CharIndex) (hS : S ⊆ primitive D)
    (hχ : ∀ i ∈ S, i.2 ≠ 1) (f g : ArithmeticFunction ℝ) (hf : ∀ n : ℕ, U < n → f n = 0)
    {X Y L : ℝ} (hY : 1 ≤ Y) (hy : Y ≤ X) (hL : 1 ≤ L) (hX : Real.log X ≤ L)
    (hfm : ∀ n : ℕ, (n : ℝ) ≤ X → |f n| ≤ L)
    (hgn : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ N : ℕ, (N : ℝ) ≤ X → ‖twistPrefix χ g N‖ ≤ 2 * q * L) :
    ∑ i ∈ S, ‖smoothSum i.2 (f * g) Y‖ / i.1.totient ≤ 2 * (D : ℝ) ^ 2 * U * L ^ 3 := by
  have hl : 0 ≤ L := by linarith
  have hl' := (Real.log_le_log (by linarith) hy).trans hX
  refine (sum_smooth_le S f g hY ((U * L * (2 * D * L)) * D) ?_).trans ?_
  · intro t ht
    obtain ⟨h1,h2,_⟩ := box_lengths hY ht
    refine sum_fam_le S hS (fun i ↦ boxSum i.2 f g Y t) (by positivity) fun i hi ↦ ?_
    obtain ⟨hp,hd⟩ := (mem_primitive.mp (hS hi)).1
    have : NeZero i.1 := ⟨hp.ne'⟩
    rw [boxSum, norm_mul]
    refine mul_le_mul (prefix_trivial _ _ hl hf (fun n hn ↦
      hfm n ((Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (h1.trans hy))))
      ((hgn i.1 i.2 (hχ i hi) _ (h2.trans hy)).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
  exact (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ U * L * (2 * D * L) * D)).trans_eq
    (by ring)

private lemma log_le_scale {X L : ℝ} (hL : 1 ≤ L) (hX : Real.log X ≤ L) {n : ℕ}
    (hn : (n : ℝ) ≤ X) : Real.log n ≤ L := by
  rcases n.eq_zero_or_pos with rfl | hp
  · simp; linarith
  exact (Real.log_le_log (by positivity) hn).trans hX

private lemma smooth_short_le (χ : DirichletCharacter ℂ q) (U : ℕ) {Y L : ℝ} (hY : 1 ≤ Y)
    (hL : 1 ≤ L) (h : Real.log Y ≤ L) :
    ‖smoothSum χ (shortPart vonMangoldt U) Y‖ ≤ U * L ^ 2 := by
  let f : ArithmeticFunction ℝ := ⟨fun n ↦ shortPart vonMangoldt U n * logWeight Y n, by simp⟩
  have he : smoothSum χ (shortPart vonMangoldt U) Y = twistPrefix χ f ⌊Y⌋₊ := by
    unfold smoothSum twistPrefix
    exact sum_congr rfl fun n _ ↦ by simp [f, mul_assoc]
  rw [he]
  refine prefix_trivial χ f (sq_nonneg _) ?_ ?_
  · intro n hn
    change (if n ≤ U then vonMangoldt n else 0) * _ = 0
    rw [ite_eq_right hn.not_ge, zero_mul]
  intro n hn
  have hn' := (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mp (mem_Ioc.mp hn).2
  change |shortPart vonMangoldt U n * logWeight Y n| ≤ _
  rw [abs_mul, sq]
  refine mul_le_mul ((shortPart_abs_le _ _ _).trans ?_) ?_ (abs_nonneg _) (by linarith)
  · rw [abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans (log_le_scale hL h hn')
  rw [logWeight, ite_eq_right (mem_Ioc.mp hn).1.ne', abs_of_nonneg (le_max_left _ _)]
  exact max_le (by linarith) (by linarith [Real.log_natCast_nonneg n])

private lemma smooth_vaughan_le (χ : DirichletCharacter ℂ q) (A B : ArithmeticFunction ℝ)
    (Y : ℝ) : ‖smoothSum χ vonMangoldt Y‖ ≤
      ‖smoothSum χ B Y‖ + ‖smoothSum χ (A * ArithmeticFunction.log) Y‖ +
      ‖smoothSum χ (A * B * (ζ : ArithmeticFunction ℝ)) Y‖ +
      ‖smoothSum χ (((μ : ArithmeticFunction ℝ) - A) *
        ((vonMangoldt - B) * (ζ : ArithmeticFunction ℝ))) Y‖ := by
  have add (a b : ArithmeticFunction ℝ) : smoothSum χ (a + b) Y =
      smoothSum χ a Y + smoothSum χ b Y := by
    simp only [smoothSum, add_apply, ofReal_add, mul_add, add_mul,
      sum_add_distrib]
  have sub (a b : ArithmeticFunction ℝ) : smoothSum χ (a - b) Y =
      smoothSum χ a Y - smoothSum χ b Y := by
    have h := add (a - b) b
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  conv_lhs => rw [vaughan A B, add, sub, add]
  exact (norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans
    (add_le_add (norm_add_le ..) le_rfl)) le_rfl)

private lemma vaughan_mean {D : ℕ} (hD : 0 < D) (S : Finset CharIndex) (hS : S ⊆ primitive D)
    (hχ : ∀ i ∈ S, i.2 ≠ 1) {P : ℝ} (hp : 0 < P) (hP : ∀ i ∈ S, P ≤ i.1)
    {X Y L : ℝ} (hY : 1 ≤ Y) (hy : Y ≤ X) (hL : 1 ≤ L) (hX : Real.log X ≤ L) :
    ∑ i ∈ S, ‖smoothSum i.2 vonMangoldt Y‖ / i.1.totient ≤
      5 * (D : ℝ) ^ 6 * L ^ 3 + 4 * X * L ^ 3 / P := by
  let U := D ^ 2
  let A := shortPart (μ : ArithmeticFunction ℝ) U
  let B := shortPart vonMangoldt U
  have hm (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
    rw [ArithmeticFunction.intCoe_apply]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hB := sum_fam_le S hS (fun i ↦ smoothSum i.2 B Y) (show 0 ≤ U * L ^ 2 by positivity)
    (fun i _ ↦ smooth_short_le i.2 U hY hL ((Real.log_le_log (by linarith) hy).trans hX))
  have h1 := short_convolution (U := U) S hS hχ A ArithmeticFunction.log
    (fun n hn ↦ ite_eq_right hn.not_ge) hY hy hL hX
    (fun n _ ↦ (shortPart_abs_le _ _ _).trans ((hm n).trans hL))
    (fun _ _ _ hc _ hN ↦ prefix_log hc hL (log_le_scale hL hX hN))
  have h2 := short_convolution (U := U ^ 2) S hS hχ (A * B) (ζ : ArithmeticFunction ℝ)
    (fun _ hn ↦ shortProduct_vanish _ _ hn) hY hy hL hX
    (fun n hn ↦ (shortProduct_le U n).trans (log_le_scale hL hX hn))
    (fun q _ _ hc N _ ↦ (prefix_zeta hc N).trans (by
      have hq : 0 ≤ (q : ℝ) := by positivity
      nlinarith))
  have h3 := long_convolution hD S hS hp hP ((μ : ArithmeticFunction ℝ) - A)
    ((vonMangoldt - B) * (ζ : ArithmeticFunction ℝ))
    (fun n hn ↦ by rw [show A = _ from rfl, longPart_apply, ite_eq_left hn])
    (fun _ hn ↦ longLambda_vanish hn) hY hy hL hX
    (fun n _ ↦ by
      unfold A
      rw [longPart_apply]
      split
      · rw [abs_zero]; linarith
      exact (hm n).trans hL)
    (fun n hn ↦ (longLambda_le U n).trans (log_le_scale hL hX hn))
  have hall := sum_le_sum (s := S) fun i _ ↦ div_le_div_of_nonneg_right
    (smooth_vaughan_le i.2 A B Y) (Nat.cast_nonneg (α := ℝ) i.1.totient)
  simp only [add_div, sum_add_distrib] at hall
  refine hall.trans ((add_le_add (add_le_add (add_le_add hB h1) h2) h3).trans ?_)
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  apply add_le_add_left
  unfold U
  push_cast
  have h4 : (D : ℝ) ^ 4 * L ^ 3 ≤ (D : ℝ) ^ 6 * L ^ 3 := by gcongr; norm_num
  have h5 : (D : ℝ) ^ 3 * L ^ 2 ≤ (D : ℝ) ^ 6 * L ^ 3 := by gcongr <;> norm_num
  linarith

/-- The triangle-weighted sum of a character times the von Mangoldt function. -/
@[expose] public noncomputable def triangleTwist (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑ n ∈ range (⌊X⌋₊ + 1), χ n * (vonMangoldt n : ℂ) * triangle X n

private lemma smoothSum_eq (χ : DirichletCharacter ℂ q) {Y X : ℝ} (hY : 1 ≤ Y)
    (hy : Y ≤ X) :
    ∑ n ∈ range (⌊X⌋₊ + 1), χ n * (vonMangoldt n : ℂ) * logWeight Y n =
      smoothSum χ vonMangoldt Y := by
  refine (sum_subset (s₁ := Ioc 0 ⌊Y⌋₊) ?_ ?_).symm
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Ioc.mp hn).2.trans (Nat.floor_mono hy)))
  intro n _ hn
  rcases n.eq_zero_or_pos with rfl | hp
  · simp
  have hl := Nat.lt_of_floor_lt (lt_of_not_ge fun h ↦ hn (mem_Ioc.mpr ⟨hp,h⟩))
  rw [logWeight, ite_eq_right hp.ne', max_eq_left
    (sub_nonpos.mpr (Real.log_le_log (by linarith) hl.le)), ofReal_zero, mul_zero]

private lemma triangleTwist_le (χ : DirichletCharacter ℂ q) {X : ℝ} (hx : 4 ≤ X) :
    ‖triangleTwist χ X‖ ≤ ‖smoothSum χ vonMangoldt X‖ +
      2 * ‖smoothSum χ vonMangoldt (X / 2)‖ + ‖smoothSum χ vonMangoldt (X / 4)‖ := by
  have he : triangleTwist χ X = smoothSum χ vonMangoldt X -
      2 * smoothSum χ vonMangoldt (X / 2) + smoothSum χ vonMangoldt (X / 4) := by
    rw [← smoothSum_eq χ (X := X) (by linarith : 1 ≤ X) le_rfl,
      ← smoothSum_eq χ (X := X) (by linarith : 1 ≤ X / 2) (by linarith),
      ← smoothSum_eq χ (X := X) (by linarith : 1 ≤ X / 4) (by linarith),
      triangleTwist, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [triangle, ofReal_add, ofReal_sub, ofReal_mul, ofReal_ofNat]
    ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add_left ((norm_sub_le ..).trans_eq ?_) _)
  rw [norm_mul, norm_ofNat]

/-- Let `D > 0`, `P > 0`, `X ≥ 4`, and `1 ≤ log X`. For any finite set of primitive
nonprincipal characters of positive levels `q` with `P ≤ q ≤ D`, the sum of the absolute
triangle twists at `X` divided by the respective totients is at most
`20 D⁶ (log X)³ + 16 X (log X)³ / P`. -/
public theorem large_character_mean {D : ℕ} (hD : 0 < D)
    (S : Finset (Σ q : ℕ, DirichletCharacter ℂ q))
    (hS : ∀ i ∈ S, (0 < i.1 ∧ i.1 ≤ D) ∧ i.2.IsPrimitive) (hχ : ∀ i ∈ S, i.2 ≠ 1)
    {P : ℝ} (hp : 0 < P) (hP : ∀ i ∈ S, P ≤ i.1) {X : ℝ} (hx : 4 ≤ X) (hL : 1 ≤ Real.log X) :
    ∑ i ∈ S, ‖triangleTwist i.2 X‖ / i.1.totient ≤
      20 * (D : ℝ) ^ 6 * Real.log X ^ 3 + 16 * X * Real.log X ^ 3 / P := by
  have hs : S ⊆ primitive D := fun i hi ↦ mem_primitive.mpr (hS i hi)
  have h (Y : ℝ) (hY : 1 ≤ Y) (hy : Y ≤ X) :=
    vaughan_mean hD S hs hχ hp hP hY hy hL le_rfl
  have ht := sum_le_sum (s := S) fun i _ ↦ div_le_div_of_nonneg_right
    (triangleTwist_le i.2 hx) (Nat.cast_nonneg (α := ℝ) i.1.totient)
  simp only [add_div, mul_div_assoc, sum_add_distrib, ← mul_sum] at ht
  refine ht.trans ((add_le_add (add_le_add (h X (by linarith) le_rfl)
    (mul_le_mul_of_nonneg_left (h (X / 2) (by linarith) (by linarith)) (by norm_num : (0:ℝ) ≤ 2)))
    (h (X / 4) (by linarith) (by linarith))).trans_eq ?_)
  ring

/-- The total von Mangoldt mass in the logarithmic triangle at scale `X`. -/
@[expose] public noncomputable def triangleMass (X : ℝ) : ℝ :=
  ∑ n ∈ range (⌊X⌋₊ + 1), vonMangoldt n * triangle X n

/-- The triangle weight times the logarithm at primes and zero at every other integer. -/
@[expose] public noncomputable def primeWeight (X : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then vonMangoldt n * triangle X n else 0

/-- If `X > 0` and `primeWeight X n ≠ 0`, then `n` is prime and `X/4 < n < X`. -/
public lemma primeWeight_support {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : primeWeight X n ≠ 0) :
    n.Prime ∧ X / 4 < n ∧ (n : ℝ) < X := by
  unfold primeWeight at hn
  split at hn
  · exact ⟨by assumption,
      lt_of_not_ge fun h ↦ hn (by rw [triangle_eq_zero hX (Or.inl h), mul_zero]),
      lt_of_not_ge fun h ↦ hn (by rw [triangle_eq_zero hX (Or.inr h), mul_zero])⟩
  contradiction

private lemma term_bounds {X : ℝ} (hx : 1 ≤ X) {n : ℕ} (hn : n ∈ range (⌊X⌋₊ + 1)) :
    0 ≤ vonMangoldt n * triangle X n ∧ vonMangoldt n * triangle X n ≤ Real.log X := by
  obtain ⟨ha,hb⟩ := triangle_bounds (zero_lt_one.trans_le hx) n
  refine ⟨mul_nonneg vonMangoldt_nonneg ha,
    (mul_le_of_le_one_right vonMangoldt_nonneg hb).trans (vonMangoldt_le_log.trans ?_)⟩
  rcases n.eq_zero_or_pos with rfl | hp
  · simpa using Real.log_nonneg hx
  exact Real.log_le_log (by positivity)
    ((Nat.le_floor_iff (by linarith)).mp (Nat.le_of_lt_succ (mem_range.mp hn)))

/-- For `X ≥ 1` the prime weights lie in the interval `[0, log X]`. -/
public lemma primeWeight_bounds {X : ℝ} (hx : 1 ≤ X) (n : ℕ) :
    0 ≤ primeWeight X n ∧ primeWeight X n ≤ Real.log X := by
  by_cases h : primeWeight X n = 0
  · rw [h]; exact ⟨le_rfl,Real.log_nonneg hx⟩
  obtain ⟨hp,_,hl⟩ := primeWeight_support (zero_lt_one.trans_le hx) h
  rw [primeWeight, ite_eq_left hp]
  exact term_bounds hx (mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_floor_iff (by linarith)).mpr hl.le)))

/-- The triangle prime count in a residue class, with a logarithmic factor at each prime. -/
@[expose] public noncomputable def primeProgression (X : ℝ) (a : ZMod q) : ℝ :=
  ∑ n ∈ range (⌊X⌋₊ + 1), if a = (n : ZMod q) then primeWeight X n else 0

private lemma unit_of_weight {X : ℝ} (hx : 0 < X) (hq : 0 < q) (hqX : (q : ℝ) ≤ X / 4)
    {n : ℕ} (h : primeWeight X n ≠ 0) : IsUnit (n : ZMod q) := by
  obtain ⟨hp,hn,_⟩ := primeWeight_support hx h
  rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
  exact fun hd ↦ (hqX.trans_lt hn).not_ge (by exact_mod_cast Nat.le_of_dvd hq hd)

private lemma nonprime_error {X : ℝ} (hx : 1 ≤ X) (χ : DirichletCharacter ℂ q) :
    ‖(∑ n ∈ range (⌊X⌋₊ + 1), χ n * primeWeight X n) - triangleTwist χ X‖ ≤
      2 * Real.sqrt X * Real.log X := by
  rw [triangleTwist, ← sum_sub_distrib]
  refine le_trans (norm_sum_le ..) (le_trans ?_ (Chebyshev.psi_sub_theta_le hx))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, sum_filter]
  have he : ∀ g : ℕ → ℝ, g 0 = 0 → ∑ n ∈ Ioc 0 ⌊X⌋₊, g n = ∑ n ∈ range (⌊X⌋₊ + 1), g n := by
    intro g hg
    rw [sum_range_succ', hg, add_zero, range_eq_Ico, sum_Ico_add', Ico_add_one_add_one_eq_Ioc]
  rw [he _ (by simp)]
  refine sum_le_sum fun n hn ↦ ?_
  by_cases hp : n.Prime
  · simp [primeWeight, hp, mul_assoc]
  simp only [primeWeight, ite_eq_right hp, ofReal_zero, mul_zero, zero_sub, norm_neg,
    ite_eq_left hp, norm_mul, Complex.norm_of_nonneg vonMangoldt_nonneg,
    Complex.norm_of_nonneg (triangle_bounds (zero_lt_one.trans_le hx) n).1]
  exact (mul_le_of_le_one_right (by positivity) (triangle_bounds (zero_lt_one.trans_le hx) n).2)
    |>.trans (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _))

private lemma prime_twist_error [NeZero q] {X : ℝ} (hx : 1 ≤ X) (hqX : (q : ℝ) ≤ X / 4)
    (χ : DirichletCharacter ℂ q) :
    ‖(∑ n ∈ range (⌊X⌋₊ + 1), χ n * primeWeight X n) - triangleTwist χ.primitiveCharacter X‖ ≤
      2 * Real.sqrt X * Real.log X := by
  have he (n : ℕ) : χ n * primeWeight X n = χ.primitiveCharacter n * primeWeight X n := by
    by_cases h : primeWeight X n = 0
    · simp [h]
    have hc := (ZMod.isUnit_iff_coprime n q).mp
      (unit_of_weight (zero_lt_one.trans_le hx) (NeZero.pos _) hqX h)
    have heq := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
    simp only [Int.cast_natCast] at heq
    rw [heq]
  simp_rw [he]
  exact nonprime_error hx χ.primitiveCharacter

private lemma prime_ap_characters [NeZero q] (X : ℝ) {a : ZMod q} (ha : IsUnit a) :
    (q.totient : ℂ) * primeProgression X a =
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ *
        ∑ n ∈ range (⌊X⌋₊ + 1), χ n * primeWeight X n := by
  simp only [primeProgression, ofReal_sum, mul_sum, ← mul_assoc]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← sum_mul, sum_char_inv_mul_char_eq ℂ ha]
  split <;> simp

private lemma trivial_inducer [NeZero q] (X : ℝ) :
    triangleTwist (1 : DirichletCharacter ℂ q).primitiveCharacter X = (triangleMass X : ℂ) := by
  have h (n : ℕ) : (1 : DirichletCharacter ℂ q).primitiveCharacter n = 1 := by
    rw [primitiveCharacter_one, MulChar.one_apply]
    rw [ZMod.isUnit_iff_coprime, conductor_one]
    exact Nat.coprime_one_right _
  simp [triangleTwist, triangleMass, h]

open Classical in
private lemma progression_diff [NeZero q] {X : ℝ} (hx : 1 ≤ X) (hqX : (q : ℝ) ≤ X / 4)
    {a : ZMod q} (ha : IsUnit a) :
    |primeProgression X a - triangleMass X / q.totient| ≤ 2 * Real.sqrt X * Real.log X +
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖triangleTwist χ.primitiveCharacter X‖) / q.totient := by
  let F (χ : DirichletCharacter ℂ q) := χ a⁻¹ *
    ∑ n ∈ range (⌊X⌋₊ + 1), χ n * primeWeight X n
  let G (χ : DirichletCharacter ℂ q) := χ a⁻¹ * triangleTwist χ.primitiveCharacter X
  let s := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have herr : ‖∑ χ, (F χ - G χ)‖ ≤ q.totient * (2 * Real.sqrt X * Real.log X) := by
    have h (χ : DirichletCharacter ℂ q) : ‖F χ - G χ‖ ≤ 2 * Real.sqrt X * Real.log X := by
      rw [show F χ = _ from rfl, show G χ = _ from rfl, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (prime_twist_error hx hqX χ)
    simpa [hc] using norm_sum_le_of_le univ (fun χ _ ↦ h χ)
  have hsum : ‖∑ χ ∈ s, G χ‖ ≤ ∑ χ ∈ s, ‖triangleTwist χ.primitiveCharacter X‖ := by
    refine norm_sum_le_of_le _ fun χ _ ↦ ?_
    rw [show G χ = _ from rfl, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hG : G 1 = triangleMass X := by
    have hinv : IsUnit a⁻¹ := by
      obtain ⟨u,rfl⟩ := ha
      rw [ZMod.inv_coe_unit]; exact Units.isUnit _
    unfold G
    rw [trivial_inducer, MulChar.one_apply hinv, one_mul]
  have heq : ((q.totient : ℝ) * primeProgression X a - triangleMass X : ℝ) =
      ((∑ χ, (F χ - G χ)) + ∑ χ ∈ s, G χ : ℂ) := by
    rw [ofReal_sub, ofReal_mul, ofReal_natCast, prime_ap_characters X ha, sum_sub_distrib,
      ← sum_erase_add univ G (mem_univ 1), hG]
    unfold F s
    ring
  rw [← mul_le_mul_iff_right₀ hφ, mul_add, mul_div_cancel₀ _ hφ.ne',
    ← abs_of_pos hφ, ← abs_mul]
  rw [abs_of_pos hφ, mul_sub, mul_div_cancel₀ _ hφ.ne', ← Real.norm_eq_abs, ← norm_real, heq]
  exact (norm_add_le ..).trans (add_le_add herr hsum)

open Filter MetaMathlibExt.DirichletPolynomial

/-- The supremum of the absolute errors of the triangle prime sums over unit classes mod
`q`, relative to the total von Mangoldt mass divided by Euler's totient. -/
@[expose] public noncomputable def primeError (X : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |primeProgression X a.val - triangleMass X / q.totient|

/-- The progression error bound includes nonunits with zero main term for `0 < q ≤ X/4`. -/
public lemma primeProgression_error [NeZero q] {X : ℝ} (hx : 0 < X) (hqX : (q : ℝ) ≤ X / 4)
    (a : ZMod q) :
    |primeProgression X a - (if IsUnit a then triangleMass X / q.totient else 0)| ≤
      primeError X q := by
  unfold primeError
  have hb := Set.finite_range (fun u : (ZMod q)ˣ ↦
    |primeProgression X u.val - triangleMass X / q.totient|)
  split
  · obtain ⟨u,rfl⟩ := ‹IsUnit a›
    exact le_ciSup hb.bddAbove u
  · have hz : primeProgression X a = 0 := by
      refine sum_eq_zero fun n _ ↦ ?_
      split
      · subst a
        exact by_contra fun h ↦ ‹¬IsUnit _› (unit_of_weight hx (NeZero.pos _) hqX h)
      rfl
    rw [hz, sub_zero, abs_zero]
    exact (abs_nonneg _).trans (le_ciSup hb.bddAbove 1)

private lemma inv_totient_le (hq : 0 < q) :
    (1 : ℝ) / q.totient ≤ (q.divisors.card : ℝ) / q := by
  have ht := Nat.totient_pos.mpr hq
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  simpa only [one_mul] using MetaMathlibExt.SmoothPrimePairsEH.le_tau_totient one_pos hq

private lemma multiples {S : Finset ℕ} {D t : ℕ} (hS : S ⊆ Icc 1 D)
    (ht : 0 < t) (A : ℝ) (ha : 0 ≤ A) :
    ∑ q ∈ S with t ∣ q, A / q.totient ≤ A / t.totient * (1 + Real.log D) ^ 2 := by
  have hd {q : ℕ} (h : q ∈ S.filter (t ∣ ·)) : 0 < q ∧ q ≤ D ∧ t ∣ q := by
    obtain ⟨hs,htq⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp (hS hs)).1,(mem_Icc.mp (hS hs)).2,htq⟩
  have hm {q : ℕ} (h : q ∈ S.filter (t ∣ ·)) : 0 < q / t :=
    Nat.div_pos (Nat.le_of_dvd (hd h).1 (hd h).2.2) ht
  have hbound := mul_le_mul_of_nonneg_left (sum_divisor_pow_div_le 1 D)
    (show 0 ≤ A / t.totient by positivity)
  rw [mul_sum, pow_one] at hbound
  refine le_trans ?_ hbound
  refine sum_le_sum_of_injOn (· / t) (fun q h r hr he ↦ ?_) ?_ (fun q h ↦ ?_)
    (by intros; positivity)
  · exact (Nat.mul_div_cancel' (hd h).2.2).symm.trans
      ((congrArg (t * ·) he).trans (Nat.mul_div_cancel' (hd hr).2.2))
  · intro u hu
    obtain ⟨q,h,rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr ⟨hm h,(Nat.div_le_self _ _).trans (hd h).2.1⟩
  · have hq := Nat.totient_super_multiplicative t (q / t)
    rw [Nat.mul_div_cancel' (hd h).2.2] at hq
    have hp := Nat.totient_pos.mpr (hm h)
    have hp' := Nat.totient_pos.mpr ht
    rw [pow_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_totient_le (hm h)) (by positivity))
    rw [← mul_div_assoc, mul_one, ← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left ha (by positivity) (by exact_mod_cast hq)

private noncomputable def inducer (χ : DirichletCharacter ℂ q) : CharIndex :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

private lemma inducer_inj [NeZero q] : Function.Injective (inducer (q := q)) := by
  intro χ ψ he
  apply (equivPrimitiveInducer q (NeZero.ne q)).injective
  suffices ∀ p r : PrimitiveInducer ℂ q, (⟨p.level,p.char⟩ : CharIndex) =
      ⟨r.level,r.char⟩ → p = r from this _ _ he
  rintro ⟨t,ht,χ,hχ⟩ ⟨r,hr,ψ,hψ⟩ h
  cases h
  rfl

open Classical in
private lemma progression_group [NeZero q] {X : ℝ} (hx : 1 ≤ X) (hqX : (q : ℝ) ≤ X / 4)
    (S : Finset CharIndex) (hS : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → inducer χ ∈ S) :
    primeError X q ≤ 2 * Real.sqrt X * Real.log X +
      ∑ i ∈ S with i.1 ∣ q, ‖triangleTwist i.2 X‖ / q.totient := by
  refine ciSup_le fun a ↦ (progression_diff hx hqX a.isUnit).trans (add_le_add_right ?_ _)
  rw [sum_div]
  refine sum_le_sum_of_injOn inducer inducer_inj.injOn ?_ (by intros; exact le_rfl)
    (by intros; positivity)
  intro i hi
  obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨hS χ (mem_erase.mp hχ).1,χ.conductor_dvd_level⟩

private lemma total_group {D : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ Icc 1 D)
    {X : ℝ} (hx : 1 ≤ X) (hDX : (D : ℝ) ≤ X / 4)
    (S : Finset CharIndex) (hs : S ⊆ primitive D)
    (hS : ∀ q ∈ Q, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → inducer χ ∈ S) :
    ∑ q ∈ Q, primeError X q ≤ D * (2 * Real.sqrt X * Real.log X) +
      (∑ i ∈ S, ‖triangleTwist i.2 X‖ / i.1.totient) * (1 + Real.log D) ^ 2 := by
  have h (q : ℕ) (hq : q ∈ Q) := by
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp (hQ hq)).1⟩
    exact progression_group hx ((Nat.cast_le.mpr (mem_Icc.mp (hQ hq)).2).trans hDX) S (hS q hq)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_mul]
  apply add_le_add
  · have hcard : Q.card ≤ D := by simpa using card_le_card hQ
    have hl := Real.log_nonneg hx
    gcongr
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← sum_filter]
  exact multiples hQ (mem_primitive.mp (hs hi)).1.1 _ (norm_nonneg _)

open Classical in
private lemma mean_errors {D : ℕ} (hD : 0 < D) {Q : Finset ℕ} (hQ : Q ⊆ Icc 1 D)
    {X : ℝ} (hx : 4 ≤ X) (hL : 1 ≤ Real.log X) (hDX : (D : ℝ) ≤ X / 4)
    {P E : ℝ} (hp : 0 < P) (he : 0 ≤ E)
    (hsmall : ∀ t : ℕ, [NeZero t] → (∃ q ∈ Q, t ∣ q) → (t : ℝ) ≤ P →
      ∀ χ : DirichletCharacter ℂ t, χ.IsPrimitive → χ ≠ 1 → ‖triangleTwist χ X‖ ≤ E) :
    ∑ q ∈ Q, primeError X q ≤ D * (2 * Real.sqrt X * Real.log X) +
      (E * P + (20 * (D : ℝ) ^ 6 * Real.log X ^ 3 + 16 * X * Real.log X ^ 3 / P)) *
        (1 + Real.log D) ^ 2 := by
  let S := (primitive D).filter fun i ↦ i.2 ≠ 1 ∧ ∃ q ∈ Q, i.1 ∣ q
  have hs : S ⊆ primitive D := filter_subset _ _
  have hS (q : ℕ) (hq : q ∈ Q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
      inducer χ ∈ S := by
    obtain ⟨hq',hle⟩ := mem_Icc.mp (hQ hq)
    have : NeZero q := ⟨Nat.ne_of_gt hq'⟩
    refine mem_filter.mpr ⟨mem_primitive.mpr ⟨⟨Nat.pos_of_ne_zero χ.conductor_ne_zero,
      (Nat.le_of_dvd hq' χ.conductor_dvd_level).trans hle⟩,χ.primitiveCharacter_isPrimitive⟩,
      ?_,q,hq,χ.conductor_dvd_level⟩
    intro h
    change χ.primitiveCharacter = 1 at h
    apply hχ
    exact χ.changeLevel_primitiveCharacter.symm.trans
      ((congrArg (changeLevel χ.conductor_dvd_level) h).trans (changeLevel_one _))
  refine (total_group hQ (by linarith) hDX S hs hS).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) _)
  rw [← sum_filter_add_sum_filter_not S (fun i ↦ (i.1 : ℝ) ≤ P)]
  apply add_le_add
  · refine (sum_fam_le (D := ⌊P⌋₊) _ ?_ (fun i ↦ triangleTwist i.2 X) he ?_).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le hp.le) he)
    · intro i hi
      obtain ⟨h,hi⟩ := mem_filter.mp hi
      obtain ⟨⟨ht,_⟩,hc⟩ := mem_primitive.mp (hs h)
      exact mem_primitive.mpr ⟨⟨ht,(Nat.le_floor_iff hp.le).mpr hi⟩,hc⟩
    · intro i hi
      obtain ⟨h,hi⟩ := mem_filter.mp hi
      obtain ⟨⟨ht,_⟩,hc⟩ := mem_primitive.mp (hs h)
      have : NeZero i.1 := ⟨ht.ne'⟩
      obtain ⟨hn,hd⟩ := (mem_filter.mp h).2
      exact hsmall _ hd hi _ hc hn
  · exact large_character_mean hD _ (fun _ hi ↦ mem_primitive.mp (hs (mem_filter.mp hi).1))
      (fun _ hi ↦ (mem_filter.mp (mem_filter.mp hi).1).2.1) hp
      (fun _ hi ↦ le_of_not_ge (mem_filter.mp hi).2) hx hL

private lemma mean_scale {D A : ℕ} {X L P : ℝ} (hx : 4 ≤ X)
    (hD : 0 < D) (hDX : (D : ℝ) ≤ X ^ (1 / 25 : ℝ)) (hL : 160 ≤ L)
    (hl : Real.log X = L) (hP : P = L ^ (A + 6)) (hp : P ≤ X ^ (1 / 4 : ℝ)) :
    D * (2 * Real.sqrt X * L) +
      (X / (P * P) * P + (20 * (D : ℝ) ^ 6 * L ^ 3 + 16 * X * L ^ 3 / P)) *
        (1 + Real.log D) ^ 2 ≤ X / L ^ A := by
  have hx' : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hl' : 0 < L := by linarith
  have hp' : 0 < P := hP.symm ▸ pow_pos hl' _
  have hd1 : D * Real.sqrt X ≤ X / P := by
    rw [le_div_iff₀ hp', Real.sqrt_eq_rpow]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hDX (by positivity)) hp
      hp'.le (by positivity)).trans ?_
    rw [← Real.rpow_add hx', ← Real.rpow_add hx']
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1:ℝ)/25+1/2+1/4 ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hd6 : (D : ℝ) ^ 6 ≤ X / P := by
    rw [le_div_iff₀ hp']
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hDX 6) hp hp'.le (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_add hx']
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1:ℝ)/25*(6:ℕ)+1/4 ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hd := Real.log_natCast_nonneg D
  have hlog : 1 + Real.log D ≤ 2 * L := by
    have h := Real.log_le_log (by positivity) hDX
    rw [Real.log_rpow hx', hl] at h
    linarith
  calc
    _ ≤ 2 * (X / P) * L +
        (X / P + (20 * (X / P) * L ^ 3 + 16 * X * L ^ 3 / P)) * (2 * L) ^ 2 := by
      rw [show D * (2 * Real.sqrt X * L) = 2 * (D * Real.sqrt X) * L by ring,
        show X / (P * P) * P = X / P by field_simp]
      gcongr
    _ = X / P * (2 * L + 4 * L ^ 2 + 144 * L ^ 5) := by ring
    _ ≤ X / P * (150 * L ^ 5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : 1 ≤ L := by linarith
      linarith [le_self_pow₀ h1 (by decide : 5 ≠ 0),
        pow_le_pow_right₀ h1 (by decide : 2 ≤ 5)]
    _ ≤ _ := by rw [hP, pow_add]; field_simp; linarith

/-- Fix `W > 0` and natural numbers `A` and `M`. For all sufficiently large `X`, one
can choose a prime `e > max W M` so that the sum of `primeError X q` over any set of
positive moduli `q ≤ X^(1/25)` is at most `X / (log X)^A`, provided each `q` divides
some `W * d` with `d` squarefree and `e ∤ d`. -/
public theorem mean_prime_error (A W M : ℕ) (hW : 0 < W) :
    ∀ᶠ X : ℝ in atTop, ∃ e : ℕ, e.Prime ∧ max W M < e ∧
      ∀ Q : Finset ℕ, Q ⊆ Icc 1 ⌊X ^ (1 / 25 : ℝ)⌋₊ →
        (∀ q ∈ Q, ∃ d : ℕ, Squarefree d ∧ ¬e ∣ d ∧ q ∣ W * d) →
        ∑ q ∈ Q, primeError X q ≤ X / Real.log X ^ A := by
  let B := A + 6
  filter_upwards [eventually_ge_atTop 4, Real.tendsto_log_atTop.eventually_ge_atTop 160,
    (isLittleO_log_rpow_rpow_atTop (B : ℝ) (by norm_num : (0:ℝ) < 1/4)).bound zero_lt_one,
    small_character_savings (B + B) B W M hW] with X hx hL hp hsmall
  obtain ⟨e,he,hem,hs⟩ := hsmall
  refine ⟨e,he,hem,?_⟩
  intro Q hQ hd
  let D := ⌊X ^ (1 / 25 : ℝ)⌋₊
  let P := Real.log X ^ B
  have hx' : 0 < X := by linarith
  have hl : 1 ≤ Real.log X := by linarith
  have hp' : 0 < P := pow_pos (by linarith) _
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos (zero_lt_one.trans_le hl) B),
    one_mul, abs_of_pos (Real.rpow_pos_of_pos hx' _)] at hp
  have hD : 0 < D := Nat.floor_pos.mpr (Real.one_le_rpow (by linarith) (by norm_num))
  have hDX : (D : ℝ) ≤ X ^ (1 / 25 : ℝ) := Nat.floor_le (by positivity)
  have hDX' : (D : ℝ) ≤ X / 4 := by
    have h4 : 4 ≤ X ^ (1 / 4 : ℝ) := le_trans
      (le_trans (by linarith : 4 ≤ Real.log X) (le_self_pow₀ hl (show B ≠ 0 by unfold B; omega))) hp
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    refine (mul_le_mul hDX h4 (by norm_num) (by positivity)).trans ?_
    rw [← Real.rpow_add hx']
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
      (by norm_num : (1:ℝ)/25+1/4 ≤ 1)).trans_eq (Real.rpow_one _)
  refine le_trans (mean_errors hD hQ hx hl hDX' hp' (show 0 ≤ X / (P * P) by positivity) ?_)
    (mean_scale hx hD hDX hL rfl rfl hp)
  rintro t ht ⟨q,hq,htq⟩ htP χ hc hn
  obtain ⟨d,hd',he',hdiv⟩ := hd q hq
  simpa only [triangleTwist, P, pow_add] using hs d t hd' he' (htq.trans hdiv) htP χ hc hn

private lemma primeError_nonneg {X : ℝ} (hq : 0 < q) : 0 ≤ primeError X q := by
  have : NeZero q := ⟨hq.ne'⟩
  have hb := Set.finite_range (fun u : (ZMod q)ˣ ↦
    |primeProgression X u.val - triangleMass X / q.totient|)
  exact (abs_nonneg _).trans (le_ciSup hb.bddAbove 1)

/-- The number of representatives in `[0,N)` of one class modulo a positive `q`
differs from `N/q` by at most one. This is the `ZMod` form of
`MetaMathlibExt.SmoothPrimePairsEH.residue_count`. -/
public lemma residue_count [NeZero q] (N : ℕ) (a : ZMod q) :
    |(#{n ∈ range N | a = ↑(n : ℕ)} : ℝ) - N / (q : ℝ)| ≤ 1 := by
  have h (n : ℕ) : a = (n : ZMod q) ↔ n ≡ a.val [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, eq_comm]
  simpa only [MetaMathlibExt.SmoothPrimePairsEH.residue, sum_boole, h] using
    MetaMathlibExt.SmoothPrimePairsEH.residue_count (NeZero.pos q) a.val N

private lemma trivial_error {X : ℝ} (hx : 1 ≤ X) (hq : 0 < q) (hqX : (q : ℝ) ≤ X) :
    primeError X q ≤ 5 * X * Real.log X * (q.divisors.card / (q : ℝ)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq' : (0 : ℝ) < q := by positivity
  have ht := Nat.totient_pos.mpr hq
  have ht' : (0 : ℝ) < q.totient := by positivity
  have hL := Real.log_nonneg hx
  let N := ⌊X⌋₊ + 1
  have hN : (N : ℝ) ≤ 2 * X := by
    unfold N
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ X)]
  have hm : 0 ≤ triangleMass X := sum_nonneg fun _ hn ↦ (term_bounds hx hn).1
  have hm' : triangleMass X ≤ 2 * X * Real.log X := by
    refine (sum_le_sum (s := range N) fun n hn ↦ (term_bounds hx hn).2).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    gcongr
  refine ciSup_le fun a ↦ ?_
  have hc := (abs_le.mp (residue_count N a.val)).2
  have hb : (#{n ∈ range N | a.val = ↑(n : ℕ)} : ℝ) ≤ 3 * X / q.totient := by
    calc
      _ ≤ (N : ℝ) / q + 1 := by linarith
      _ ≤ 3 * X / q := by rw [← le_sub_iff_add_le, div_sub_one hq'.ne',
          div_le_div_iff_of_pos_right hq']; linarith
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) ht' (by exact_mod_cast Nat.totient_le q)
  have hp : 0 ≤ primeProgression X a.val := by
    refine sum_nonneg fun n _ ↦ ?_
    split
    · exact (primeWeight_bounds hx n).1
    exact le_rfl
  have hp' : primeProgression X a.val ≤ 3 * X / q.totient * Real.log X := by
    rw [primeProgression, ← sum_filter]
    refine (sum_le_sum fun n _ ↦ (primeWeight_bounds hx n).2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb hL
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hp, abs_of_nonneg (div_nonneg hm ht'.le)]
  refine (add_le_add hp' (div_le_div_of_nonneg_right hm' ht'.le)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (inv_totient_le hq)
    (show 0 ≤ 5 * X * Real.log X by positivity))

private lemma weighted_trivial (j : ℕ) {Q : Finset ℕ} {X : ℝ} (hx : 1 ≤ X)
    (hQ : Q ⊆ Icc 1 ⌊X⌋₊) (hL : 5 ≤ Real.log X) :
    ∑ q ∈ Q, (q.divisors.card : ℝ) ^ j * primeError X q ≤
      X * Real.log X ^ (2 * 2 ^ (j + 1) + 2) := by
  have hl : 0 < Real.log X := by linarith
  have hx' : 0 ≤ X := by linarith
  have hh : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hx
  have hn := Real.log_natCast_nonneg ⌊X⌋₊
  have hlog : 1 + Real.log ⌊X⌋₊ ≤ Real.log X ^ 2 := by
    nlinarith [Real.log_le_log (by positivity) (Nat.floor_le hx')]
  calc
    _ ≤ 5 * X * Real.log X * ∑ q ∈ Q, (q.divisors.card : ℝ) ^ (j+1) / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨h,h'⟩ := mem_Icc.mp (hQ hq)
      refine (mul_le_mul_of_nonneg_left (trivial_error hx h
        ((Nat.le_floor_iff hx').mp h')) (by positivity : 0 ≤ (q.divisors.card : ℝ) ^ j)).trans_eq ?_
      rw [pow_succ]
      ring
    _ ≤ 5 * X * Real.log X * (1 + Real.log ⌊X⌋₊) ^ (2 ^ (j + 1) : ℕ) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hQ
        (by intros; positivity)).trans (sum_divisor_pow_div_le _ _)) (by positivity)
    _ ≤ Real.log X * X * Real.log X * (Real.log X ^ 2) ^ (2 ^ (j + 1) : ℕ) := by gcongr
    _ = _ := by rw [pow_add, pow_mul]; ring

/-- Fix natural numbers `A, j, W, M` with `W > 0`. For every sufficiently large `X`, there
exists a prime `e > max W M` such that for every finite set `Q` of moduli `1 ≤ q ≤ X^(1/25)`,
each dividing some `W * d` with `d` squarefree and `e ∤ d`, the sum over `Q` of
`τ(q)^j * primeError X q` is at most `X / (log X)^A`. Here `τ(q)` counts the divisors of `q`. -/
public theorem weighted_prime_error (A j W M : ℕ) (hW : 0 < W) :
    ∀ᶠ X : ℝ in atTop, ∃ e : ℕ, e.Prime ∧ max W M < e ∧
      ∀ Q : Finset ℕ, Q ⊆ Icc 1 ⌊X ^ (1 / 25 : ℝ)⌋₊ →
        (∀ q ∈ Q, ∃ d : ℕ, Squarefree d ∧ ¬e ∣ d ∧ q ∣ W * d) →
        ∑ q ∈ Q, (q.divisors.card : ℝ) ^ j * primeError X q ≤ X / Real.log X ^ A := by
  let B := 2 * 2 ^ (j * 2 + 1) + 2
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 5,
    mean_prime_error (A * 2 + B) W M hW] with X hx hL h
  obtain ⟨e,he,hem,hs⟩ := h
  refine ⟨e,he,hem,?_⟩
  intro Q hQ hd
  have hq : Q ⊆ Icc 1 ⌊X⌋₊ := hQ.trans (Icc_subset_Icc le_rfl (Nat.floor_mono
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/25 ≤ 1)).trans_eq
      (Real.rpow_one _))))
  have hn (q : ℕ) (hq' : q ∈ Q) : 0 ≤ primeError X q :=
    primeError_nonneg (mem_Icc.mp (hQ hq')).1
  let f (q : ℕ) := Real.sqrt (primeError X q)
  let g (q : ℕ) := (q.divisors.card : ℝ) ^ j
  have hf (q : ℕ) (h : q ∈ Q) : f q ^ 2 = primeError X q := Real.sq_sqrt (hn q h)
  have hl : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (∑ q ∈ Q, g q * f q * f q) ^ 2 := by
      congr 1
      exact sum_congr rfl fun q h ↦ by rw [mul_assoc, ← sq, hf q h]
    _ ≤ (∑ q ∈ Q, (g q * f q) ^ 2) * ∑ q ∈ Q, f q ^ 2 :=
      sum_mul_sq_le_sq_mul_sq Q (fun q ↦ g q * f q) f
    _ ≤ X * Real.log X ^ B * (X / Real.log X ^ (A * 2 + B)) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · refine le_trans (le_of_eq ?_) (weighted_trivial (j * 2) hx hq hL)
        exact sum_congr rfl fun q h ↦ by rw [mul_pow, hf q h, pow_mul]
      exact (sum_congr rfl hf).trans_le (hs Q hQ hd)
    _ = _ := by rw [pow_add _ (A * 2) B, pow_mul _ A 2]; field_simp

end MathlibExt.NumberTheory.PrimeClusters
