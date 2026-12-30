/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import MathlibExt.NumberTheory.GcdSumMoments.High.AlternatingTail
import MathlibExt.NumberTheory.GcdSumMoments.High.DyadicBlocks
import MathlibExt.NumberTheory.GcdSumMoments.High.Shift
import MathlibExt.NumberTheory.KusminLandau
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hardy–Littlewood bound for the Riemann zeta function

Short shifts and a second-difference estimate bound exponential sums in the alternating
Dirichlet series. Summation by parts gives a bound for the weighted sums. Absorbing the
logarithmic factor into an arbitrary positive power yields `hardyLittlewoodUpperBound_holds`, which
bounds the infimal growth exponent on the critical line by `1/6`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LindelofHypothesisWanted

noncomputable section

open scoped ComplexConjugate Topology

/-- The point `1/2 + it` on the critical line. -/
def criticalLinePoint (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (t : ℂ)

/-- A nonnegative exponent `θ` is admitted when every positive `ε` has one
positive constant, chosen before `t`, giving the global pointwise bound. -/
def IsAdmissibleExponent (θ : ℝ) : Prop :=
  0 ≤ θ ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ,
          ‖riemannZeta (criticalLinePoint t)‖ ≤
            C * Real.rpow (1 + |t|) (θ + ε)

/-- The infimal nonnegative pointwise-growth exponent `μ_ζ`. -/
noncomputable def lindelofPointwiseGrowthExponent : ENNReal :=
  sInf {x : ENNReal |
    ∃ θ : ℝ, IsAdmissibleExponent θ ∧ x = ENNReal.ofReal θ}

/-- The constant `C₆₂ₐ = μ_ζ` of the catalogue Optimization Constants in Mathematics. -/
noncomputable abbrev C62a : ENNReal :=
  lindelofPointwiseGrowthExponent

/-- The Hardy–Littlewood upper bound `C₆₂ₐ ≤ 1/6`. -/
def hardyLittlewoodUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (1 / 6 : ℝ)


private theorem criticalLinePoint_re (t : ℝ) : (criticalLinePoint t).re = 1 / 2 := by
  simp [criticalLinePoint, Complex.mul_re]

private theorem criticalLinePoint_ne_one (t : ℝ) : criticalLinePoint t ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  rw [criticalLinePoint_re, Complex.one_re] at hr
  norm_num at hr

private theorem continuous_norm_zeta_criticalLine :
    Continuous fun t : ℝ => ‖riemannZeta (criticalLinePoint t)‖ := by
  have hp : Continuous criticalLinePoint := by
    unfold criticalLinePoint
    fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    ((differentiableAt_riemannZeta (criticalLinePoint_ne_one t)).continuousAt.comp
      hp.continuousAt).norm

/-- An eventual bound by `|t| ^ (θ + ε)` for every `ε > 0` makes `θ` admissible. -/
private theorem isAdmissibleExponent_of_eventual_bound {θ : ℝ} (hθ : 0 ≤ θ)
    (hζ : ∀ ε : ℝ, 0 < ε → ∃ C T : ℝ, ∀ t : ℝ, T ≤ |t| →
      ‖riemannZeta (criticalLinePoint t)‖ ≤ C * |t| ^ (θ + ε)) :
    IsAdmissibleExponent θ := by
  refine ⟨hθ, fun ε hε => ?_⟩
  obtain ⟨C, T, hlarge⟩ := hζ ε hε
  let R := max T 1
  have hR : 1 ≤ R := le_max_right _ _
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (neg_le_self hR₀)) continuous_norm_zeta_criticalLine.continuousOn
  let K := max 1 (max C ‖riemannZeta (criticalLinePoint t₀)‖)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hexp : 0 ≤ θ + ε := add_nonneg hθ hε.le
  refine ⟨K, zero_lt_one.trans_le hK, fun t => ?_⟩
  by_cases ht : R ≤ |t|
  · calc
      ‖riemannZeta (criticalLinePoint t)‖ ≤ C * |t| ^ (θ + ε) :=
        hlarge t ((le_max_left _ _).trans ht)
      _ ≤ K * |t| ^ (θ + ε) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
      _ ≤ K * (1 + |t|) ^ (θ + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hexp) hK₀
  · have hnorm : 1 ≤ (1 + |t|) ^ (θ + ε) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) hexp
    calc
      ‖riemannZeta (criticalLinePoint t)‖ ≤ ‖riemannZeta (criticalLinePoint t₀)‖ :=
        hmax (abs_le.mp (le_of_not_ge ht))
      _ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      _ ≤ K * (1 + |t|) ^ (θ + ε) := le_mul_of_one_le_right hK₀ hnorm

private def circlePhase (x : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

private theorem norm_circlePhase (x : ℝ) : ‖circlePhase x‖ = 1 := by
  rw [circlePhase, mul_comm, Complex.norm_exp_I_mul_ofReal]

/-- Let `a ≤ b`, let `k` be an integer and `δ > 0`. If the increments `f (i + 1) - f i` for
`a ≤ i ≤ b` are nondecreasing and lie in `[k + δ, k + 1 - δ]`, then the sum of `exp (2πi f(i))` over
`a ≤ i ≤ b` has norm at most `3 / δ + 1`. -/
private theorem norm_phase_sum_Icc_of_gap (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (k : ℤ) {δ : ℝ}
    (hδ : 0 < δ)
    (hd : ∀ i ∈ Finset.Icc a b, f (i + 1) - f i - k ∈ Set.Icc δ (1 - δ))
    (hmon : MonotoneOn (fun i => f (i + 1) - f i) (Set.Icc a b)) :
    ‖∑ i ∈ Finset.Icc a b, circlePhase (f i)‖ ≤ 3 / δ + 1 := by
  have hδ' : δ ≤ 1 / 2 := by
    have h := hd a (Finset.left_mem_Icc.mpr hab)
    linarith [h.1, h.2]
  let g (j : ℕ) := f (a + j) - k * j
  have hg (j : ℕ) : g (j + 1) - g j = f (a + j + 1) - f (a + j) - k := by
    simp only [g, Nat.cast_add, Nat.cast_one, ← add_assoc]
    ring
  have h := Real.kusmin_landau (N := b - a) (a := g) hδ hδ'
    (fun i hi j hj hij => by
      simp only [Set.mem_Iio] at hi hj
      simp only [hg]
      exact sub_le_sub_right (hmon ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)) _)
    (fun j hj => by rw [hg]; exact hd _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have he (j : ℕ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (g j : ℂ)) =
      circlePhase (f (a + j)) := by
    rw [circlePhase, ← mul_one (Complex.exp _),
      ← Complex.exp_int_mul_two_pi_mul_I (k * j), ← Complex.exp_add]
    dsimp only [g]
    push_cast
    ring_nf
  have hcot : Real.cot (Real.pi * δ / 2) ≤ 1 / δ := by
    have hs := Real.mul_le_sin (show 0 ≤ Real.pi * δ / 2 by positivity)
      (by nlinarith [Real.pi_pos])
    rw [show 2 / Real.pi * (Real.pi * δ / 2) = δ by field_simp] at hs
    rw [Real.cot_eq_cos_div_sin]
    exact div_le_div₀ zero_le_one (Real.cos_le_one _) hδ hs
  simp only [he] at h
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show b + 1 - a = b - a + 1 by omega]
  linarith [h.trans hcot, one_div_pos.mpr hδ, show 3 / δ = 3 * (1 / δ) by ring]

-- The increment is assigned to an integer cell, with the near-integer part at its left.
private theorem norm_phase_sum_of_increment_bounds (f : ℕ → ℝ) (n : ℕ) {lam Λ δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ)
    (hstep : ∀ i j : ℕ, i ≤ j → j ≤ n →
      lam * ((j : ℝ) - i) ≤ (f (j + 1) - f j) - (f (i + 1) - f i) ∧
        (f (j + 1) - f j) - (f (i + 1) - f i) ≤ Λ * ((j : ℝ) - i)) :
    ‖∑ i ∈ Finset.range (n + 1), circlePhase (f i)‖ ≤
      (Λ * n + 2) * (2 * δ / lam + 1 + (3 / δ + 1)) := by
  classical
  let d (i : ℕ) := f (i + 1) - f i
  let cell (i : ℕ) := ⌊d i + δ⌋
  let cells := Finset.Icc (cell 0) (cell n)
  let fiber (k : ℤ) := (Finset.range (n + 1)).filter (fun i => cell i = k)
  have hm (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : d i ≤ d j := by
    have h : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
    linarith [mul_nonneg hlam.le h, (hstep i j hij hj).1]
  have hmaps (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : cell i ∈ cells := by
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (add_le_add_left (hm 0 i (Nat.zero_le i) hin) _),
        Int.floor_mono (add_le_add_left (hm i n hin le_rfl) _)⟩
  have hcard : (cells.card : ℝ) ≤ Λ * n + 2 := by
    have hcn : cell 0 ≤ cell n :=
      Int.floor_mono (add_le_add_left (hm 0 n (Nat.zero_le n) le_rfl) _)
    have hfloor₀ := Int.lt_floor_add_one (d 0 + δ)
    have hfloorn := Int.floor_le (d n + δ)
    change (d 0 + δ) < ((cell 0 : ℤ) : ℝ) + 1 at hfloor₀
    change ((cell n : ℤ) : ℝ) ≤ d n + δ at hfloorn
    have hd := (hstep 0 n (Nat.zero_le n) le_rfl).2
    change d n - d 0 ≤ Λ * ((n : ℝ) - (0 : ℕ)) at hd
    dsimp [cells]
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    simpa using (show (cell n : ℝ) + 1 - (cell 0 : ℝ) ≤ Λ * n + 2 by
      push_cast at hd
      linarith)
  have hcell (i : ℕ) (k : ℤ) (hi : cell i = k) : (k : ℝ) - δ ≤ d i ∧ d i < k + 1 - δ := by
    have hleft := Int.floor_le (d i + δ)
    have hright := Int.lt_floor_add_one (d i + δ)
    change ((cell i : ℤ) : ℝ) ≤ d i + δ at hleft
    change d i + δ < ((cell i : ℤ) : ℝ) + 1 at hright
    rw [hi] at hleft hright
    constructor <;> linarith
  have hfiber (k : ℤ) :
      ‖∑ i ∈ fiber k, circlePhase (f i)‖ ≤ 2 * δ / lam + 1 + (3 / δ + 1) := by
    let good := (fiber k).filter (fun i => (k : ℝ) + δ ≤ d i)
    let bad := (fiber k).filter (fun i => ¬ (k : ℝ) + δ ≤ d i)
    have hg (i : ℕ) (hi : i ∈ good) :
        i ≤ n ∧ d i - k ∈ Set.Icc δ (1 - δ) := by
      have ⟨hf, hg⟩ := Finset.mem_filter.mp hi
      have ⟨hr, hfk⟩ := Finset.mem_filter.mp hf
      exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hr),
        ⟨by linarith, by linarith [(hcell i k hfk).2]⟩⟩
    have hb (i : ℕ) (hi : i ∈ bad) :
        i ≤ n ∧ (k : ℝ) - δ ≤ d i ∧ d i < k + δ := by
      have ⟨hf, hb⟩ := Finset.mem_filter.mp hi
      have ⟨hr, hfk⟩ := Finset.mem_filter.mp hf
      exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hr),
        (hcell i k hfk).1, lt_of_not_ge hb⟩
    have hbad : (bad.card : ℝ) ≤ 2 * δ / lam + 1 := by
      rcases bad.eq_empty_or_nonempty with he | hne
      · rw [he, Finset.card_empty, Nat.cast_zero]
        positivity
      let a := bad.min' hne
      let b := bad.max' hne
      have ha := Finset.min'_mem bad hne
      have hb' := Finset.max'_mem bad hne
      have hab := Finset.min'_le bad b hb'
      have hdiam := (hstep a b hab (hb b hb').1).1
      change lam * ((b : ℝ) - a) ≤ d b - d a at hdiam
      have hreal : (b : ℝ) - a ≤ 2 * δ / lam := by
        rw [le_div_iff₀ hlam]
        nlinarith [(hb b hb').2.2, (hb a ha).2.1]
      have hsub : bad ⊆ Finset.Icc a b := fun i hi => Finset.mem_Icc.mpr
        ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
      calc
        _ ≤ ((Finset.Icc a b).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (b : ℝ) - a + 1 := by
          rw [Nat.card_Icc, Nat.cast_sub (by omega : a ≤ b + 1)]
          push_cast
          ring
        _ ≤ _ := by linarith
    have hgood : ‖∑ i ∈ good, circlePhase (f i)‖ ≤ 3 / δ + 1 := by
      rcases good.eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sum_empty, norm_zero]
        positivity
      let a := good.min' hne
      let b := good.max' hne
      have ha := Finset.min'_mem good hne
      have hb' := Finset.max'_mem good hne
      have hab := Finset.min'_le good b hb'
      have hbn := (hg b hb').1
      have he : good = Finset.Icc a b := by
        ext i
        constructor
        · intro hi
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
        · intro hi
          obtain ⟨hai, hib⟩ := Finset.mem_Icc.mp hi
          have hin := hib.trans hbn
          have haf : cell a = k := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have hbf : cell b = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
          have hcell' : cell i = k := by
            refine le_antisymm ?_ ?_
            · rw [← hbf]
              exact Int.floor_mono (add_le_add_left (hm i b hib hbn) _)
            · rw [← haf]
              exact Int.floor_mono (add_le_add_left (hm a i hai hin) _)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcell'⟩,
              by have := (hg a ha).2.1; linarith [hm a i hai hin]⟩
      rw [he]
      exact norm_phase_sum_Icc_of_gap f hab k hδ
        (fun i hi => (hg i (he.symm ▸ hi)).2)
        (fun i _ j hj hij => hm i j hij (hj.2.trans hbn))
    have hbad' : ‖∑ i ∈ bad, circlePhase (f i)‖ ≤ 2 * δ / lam + 1 := by
      refine (norm_sum_le _ _).trans ?_
      simpa [norm_circlePhase] using hbad
    rw [← Finset.sum_filter_add_sum_filter_not (fiber k) (fun i => (k : ℝ) + δ ≤ d i)]
    exact (norm_add_le _ _).trans (by linarith)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => circlePhase (f i))]
  calc
    _ ≤ ∑ k ∈ cells, ‖∑ i ∈ fiber k, circlePhase (f i)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ cells, (2 * δ / lam + 1 + (3 / δ + 1)) :=
      Finset.sum_le_sum fun k _ => hfiber k
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem norm_phase_sum_of_second_difference (f : ℕ → ℝ) (m : ℕ) {μ : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hstep : ∀ i j : ℕ, i ≤ j → j < m →
      (μ / 512) * ((j : ℝ) - i) ≤ (f (j + 1) - f j) - (f (i + 1) - f i) ∧
        (f (j + 1) - f j) - (f (i + 1) - f i) ≤ (8 * μ) * ((j : ℝ) - i)) :
    ‖∑ i ∈ Finset.range m, circlePhase (f i)‖ ≤ 10000 * (m * Real.sqrt μ + 1 / Real.sqrt μ) := by
  have hpos : 0 < Real.sqrt μ := Real.sqrt_pos_of_pos hμ
  cases m with
  | zero => simp
  | succ n =>
    have hb := norm_phase_sum_of_increment_bounds f n (lam := μ / 512) (Λ := 8 * μ)
      (δ := Real.sqrt μ) (by positivity) hpos
      (fun i j hij hj => hstep i j hij (Nat.lt_succ_of_le hj))
    refine hb.trans ?_
    let r := Real.sqrt μ
    have hr : 0 < r := hpos
    have hr₁ : r ≤ 1 := by simpa [r] using Real.sqrt_le_sqrt hμ₁
    have hsq : r ^ 2 = μ := Real.sq_sqrt hμ.le
    change ((8 * μ) * n + 2) * (2 * r / (μ / 512) + 1 + (3 / r + 1)) ≤
      10000 * ((n + 1 : ℕ) * r + 1 / r)
    have heq : 2 * r / (μ / 512) = 1024 / r := by
      rw [← hsq]
      field_simp [hr.ne']
      ring
    rw [heq]
    calc
      _ ≤ ((8 * μ) * n + 2) * (1029 / r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        field_simp [hr]
        linarith
      _ = 1029 * (8 * n * r + 2 / r) := by
        rw [← hsq]
        field_simp [hr.ne']
      _ ≤ _ := by
        push_cast
        simp only [div_eq_mul_inv, one_mul]
        nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hr.le, inv_pos.mpr hr]

private theorem circlePhase_sub (x y : ℝ) :
    circlePhase (x - y) = circlePhase x * conj (circlePhase y) := by
  simp only [circlePhase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [mul_sub, Complex.ofReal_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private def logPhase (R x : ℝ) : ℝ := x / 2 - R * Real.log x

private def logIncrement (R x : ℝ) : ℝ :=
  1 / 2 - R * (Real.log (x + 1) - Real.log x)

private theorem logPhase_step (R x : ℝ) : logPhase R (x + 1) - logPhase R x = logIncrement R x := by
  unfold logPhase logIncrement
  ring

private theorem hasDerivAt_logIncrement (R : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logIncrement R) (R / (x * (x + 1))) x := by
  have h₁ : HasDerivAt (fun y : ℝ => Real.log (y + 1)) (x + 1)⁻¹ x := by
    exact (Real.hasDerivAt_log (by positivity : x + 1 ≠ 0)).comp_add_const x 1
  have h₂ := Real.hasDerivAt_log hx.ne'
  have hd := (hasDerivAt_const x (1 / 2 : ℝ)).sub ((h₁.sub h₂).const_mul R)
  change HasDerivAt (logIncrement R) (0 - R * ((x + 1)⁻¹ - x⁻¹)) x at hd
  have he : 0 - R * ((x + 1)⁻¹ - x⁻¹) = R / (x * (x + 1)) := by
    field_simp [hx.ne', show x + 1 ≠ 0 by positivity]
    ring
  rwa [he] at hd

private theorem difference_bounds {F D : ℝ → ℝ} {a b l L : ℝ}
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (D x) x)
    (hD : ∀ x ∈ Set.Icc a b, l ≤ D x ∧ D x ≤ L)
    {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
    l * (y - x) ≤ F y - F x ∧ F y - F x ≤ L * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy'
  · simp
  have hs : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx hy
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F D hxy'
    (fun z hz => (hF z (hs hz)).continuousAt.continuousWithinAt)
    (fun z hz => hF z (hs (Set.Ioo_subset_Icc_self hz)))
  obtain ⟨hl, hL⟩ := hD c (hs (Set.Ioo_subset_Icc_self hc))
  rw [he] at hl hL
  exact ⟨(le_div_iff₀ (sub_pos.mpr hxy')).1 hl, (div_le_iff₀ (sub_pos.mpr hxy')).1 hL⟩

private theorem logIncrement_deriv_bounds {R N x : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hx : N ≤ x) (hx' : x ≤ 2 * N) :
    (R / N ^ 2) / 256 ≤ R / (x * (x + 1)) ∧
      R / (x * (x + 1)) ≤ 8 * (R / N ^ 2) := by
  have hN₀ : 0 < N := by linarith
  have hx₀ : 0 < x := hN₀.trans_le hx
  have hlo : N ^ 2 ≤ x * (x + 1) := by
    rw [sq]
    gcongr; linarith
  have hhi : x * (x + 1) ≤ 256 * N ^ 2 := by
    calc
      _ ≤ (3 * N) * (3 * N) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith [sq_nonneg N]
  constructor
  · rw [div_div, mul_comm (N ^ 2)]
    exact div_le_div_of_nonneg_left hR (by positivity) hhi
  · calc
      _ ≤ R / N ^ 2 := div_le_div_of_nonneg_left hR (by positivity) hlo
      _ ≤ _ := by nlinarith [div_nonneg hR (sq_nonneg N)]

private theorem logIncrement_correlation_deriv_bounds {R N x h : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hx : N ≤ x) (hx' : x + h ≤ 3 * N) (hh : 0 < h) :
    (R * h / N ^ 3) / 256 ≤ R / (x * (x + 1)) - R / ((x + h) * (x + h + 1)) ∧
      R / (x * (x + 1)) - R / ((x + h) * (x + h + 1)) ≤ 8 * (R * h / N ^ 3) := by
  have hN₀ : 0 < N := by linarith
  have hx₀ : 0 < x := hN₀.trans_le hx
  let D := x * (x + 1) * ((x + h) * (x + h + 1))
  have hD : 0 < D := by dsimp [D]; positivity
  have he :
      R / (x * (x + 1)) - R / ((x + h) * (x + h + 1)) =
        (R * h) * (2 * x + h + 1) / D := by
    dsimp [D]
    field_simp [hx₀.ne', show x + 1 ≠ 0 by positivity, show x + h ≠ 0 by positivity,
      show x + h + 1 ≠ 0 by positivity]
    ring
  have hlo : N ^ 4 ≤ D := by
    change N ^ 4 ≤ x * (x + 1) * ((x + h) * (x + h + 1))
    rw [show N ^ 4 = N * N * (N * N) by ring]
    gcongr <;> linarith
  have hhi : D ≤ (4 * N) ^ 4 := by
    change x * (x + 1) * ((x + h) * (x + h + 1)) ≤ (4 * N) ^ 4
    rw [show (4 * N) ^ 4 = (4 * N) * (4 * N) * ((4 * N) * (4 * N)) by ring]
    gcongr <;> linarith
  rw [he]
  constructor
  · calc
      _ = (R * h) * N / (4 * N) ^ 4 := by field_simp [hN₀.ne']; ring
      _ ≤ (R * h) * N / D :=
        div_le_div_of_nonneg_left (by positivity) hD hhi
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ (R * h) * (8 * N) / D := by gcongr; linarith
      _ ≤ (R * h) * (8 * N) / N ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = _ := by field_simp [hN₀.ne']

private theorem sum_inverse_sqrt_le (H : ℕ) :
    ∑ d ∈ Finset.Icc 1 H, 1 / Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ H + 1),
      Finset.Ico_add_one_right_eq_Icc]
    have hstep : 1 / Real.sqrt ((H + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((H + 1 : ℕ) : ℝ) - Real.sqrt (H : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [Real.sq_sqrt (show 0 ≤ (H : ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (H : ℝ) + 1 by positivity),
        sq_nonneg (Real.sqrt ((H : ℝ) + 1) - Real.sqrt (H : ℝ))]
    linarith

private def shiftedLogPhase (R : ℝ) (N d i : ℕ) : ℝ :=
  logPhase R ((N : ℝ) + i) - logPhase R ((N : ℝ) + i + d)

private theorem shiftedLogPhase_step (R : ℝ) (N d i : ℕ) :
    shiftedLogPhase R N d (i + 1) - shiftedLogPhase R N d i =
      logIncrement R ((N : ℝ) + i) - logIncrement R ((N : ℝ) + i + d) := by
  rw [← logPhase_step, ← logPhase_step]
  unfold shiftedLogPhase
  push_cast
  ring_nf

private theorem norm_logPhase_correlation {R μ : ℝ} {N n d : ℕ} (hR : 0 < R)
    (hN : 1 ≤ N) (hn : n ≤ N) (hd : d ≤ N) (hd₀ : 0 < d)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hscale : μ / 2 ≤ R * d / (N : ℝ) ^ 3) (hscale' : R * d / (N : ℝ) ^ 3 ≤ μ) :
    ‖∑ i ∈ Finset.range n, circlePhase (shiftedLogPhase R N d i)‖ ≤
      10000 * (n * Real.sqrt μ + 1 / Real.sqrt μ) := by
  apply norm_phase_sum_of_second_difference _ _ hμ hμ₁
  intro i j hij hjn
  simp only [shiftedLogPhase_step]
  have hh : 0 < (d : ℝ) := by exact_mod_cast hd₀
  let F (x : ℝ) := logIncrement R x - logIncrement R (x + d)
  let D (x : ℝ) := R / (x * (x + 1)) - R / ((x + d) * (x + d + 1))
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hjn.le.trans hn
  have hd' : (d : ℝ) ≤ N := by exact_mod_cast hd
  have hD (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) ((N : ℝ) + j)) : HasDerivAt F (D x) x := by
    have hx₀ : 0 < x := by linarith [hx.1]
    exact (hasDerivAt_logIncrement R hx₀).sub
      ((hasDerivAt_logIncrement R (show 0 < x + d by positivity)).comp_add_const x d)
  have hlo (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) ((N : ℝ) + j)) :
      μ / 512 ≤ D x ∧ D x ≤ 8 * μ := by
    have hb := logIncrement_correlation_deriv_bounds hR.le hN₁ hx.1
      (show x + d ≤ 3 * N by linarith [hx.2]) hh
    change (R * d / (N : ℝ) ^ 3) / 256 ≤ D x ∧ D x ≤ 8 * (R * d / (N : ℝ) ^ 3) at hb
    constructor <;> linarith [hb.1, hb.2, hscale, hscale']
  have hb := difference_bounds hD hlo (show (N : ℝ) ≤ (N : ℝ) + i by simp) le_rfl
    (show (N : ℝ) + i ≤ (N : ℝ) + j by gcongr)
  simpa only [F, add_sub_add_left_eq_sub] using hb

private theorem norm_logPhase_sums_medium {u : ℝ} (hu : 1 ≤ u) {N n : ℕ}
    (huN : u ≤ N) (hNu : (N : ℝ) ≤ u ^ 2) (hn : n ≤ N) :
    ‖∑ i ∈ Finset.range n, circlePhase (logPhase (u ^ 3) ((N : ℝ) + i))‖ ≤
      350 * Real.sqrt ((N : ℝ) * u) := by
  let H := ⌊(N : ℝ) / u⌋₊
  have hu₀ : 0 < u := by linarith
  have hN₁ : 1 ≤ (N : ℝ) := hu.trans huN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hH : 1 ≤ H := Nat.le_floor (by rwa [Nat.cast_one, le_div_iff₀ hu₀, one_mul])
  have hH₁ : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hH₀ : 0 < (H : ℝ) := by positivity
  have hHtop : (H : ℝ) * u ≤ N := (le_div_iff₀ hu₀).1 (Nat.floor_le (by positivity))
  have hHbot : (N : ℝ) ≤ 2 * H * u := by
    have hb : (N : ℝ) / u < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl := (div_lt_iff₀ hu₀).1 hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hH₁) hu₀.le]
  have hHN : H ≤ N := by
    exact_mod_cast (show (H : ℝ) ≤ N by
      nlinarith [mul_nonneg hH₀.le (sub_nonneg.mpr hu)])
  have hfac : 1 / 2 ≤ u * H / (N : ℝ) ∧ u * H / (N : ℝ) ≤ 1 := by
    constructor
    · rw [le_div_iff₀ hN₀]
      linarith
    · rw [div_le_one hN₀]
      rwa [mul_comm]
  let V (d : ℕ) := 10000 * u * (1 + Real.sqrt (H : ℝ) / Real.sqrt (d : ℝ))
  have hcor (k m : ℕ) (hk : k ∈ Finset.Ico 1 H) (hm : m ≤ N) :
      ‖∑ i ∈ Finset.range m, circlePhase (shiftedLogPhase (u ^ 3) N k i)‖ ≤ V k := by
    obtain ⟨hk₁, hkH⟩ := Finset.mem_Ico.mp hk
    let d := (k : ℝ)
    have hd₀ : 0 < d := by dsimp [d]; exact_mod_cast hk₁
    have hdH : d ≤ H := by dsimp [d]; exact_mod_cast hkH.le
    let μ := (u / (N : ℝ)) ^ 2 * (d / (H : ℝ))
    have hμ : 0 < μ := by dsimp [μ]; positivity
    have hμ₁ : μ ≤ 1 := by
      dsimp [μ]
      exact (mul_le_mul_of_nonneg_left ((div_le_one hH₀).2 hdH) (sq_nonneg _)).trans
        (by simpa using pow_le_one₀ (div_nonneg hu₀.le hN₀.le) ((div_le_one hN₀).2 huN) (n := 2))
    have hscaled : u ^ 3 * d / (N : ℝ) ^ 3 = μ * (u * H / (N : ℝ)) := by
      dsimp [μ]
      field_simp [hN₀.ne', hH₀.ne']
    have hl : μ / 2 ≤ u ^ 3 * d / (N : ℝ) ^ 3 := by
      rw [hscaled]
      linarith [mul_le_mul_of_nonneg_left hfac.1 hμ.le]
    have hr : u ^ 3 * d / (N : ℝ) ^ 3 ≤ μ := by
      rw [hscaled]
      simpa using mul_le_mul_of_nonneg_left hfac.2 hμ.le
    refine (norm_logPhase_correlation (by positivity : 0 < u ^ 3)
      (by exact_mod_cast hN₁) hm (hkH.le.trans hHN) hk₁ hμ hμ₁ hl hr).trans ?_
    have hds : 0 < Real.sqrt d := Real.sqrt_pos_of_pos hd₀
    have hHs : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos_of_pos hH₀
    have hroot : Real.sqrt μ = u / (N : ℝ) * (Real.sqrt d / Real.sqrt (H : ℝ)) := by
      dsimp [μ]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_div hd₀.le]
    have hmain : (m : ℝ) * Real.sqrt μ ≤ u := by
      rw [hroot]
      calc
        _ ≤ (N : ℝ) * (u / (N : ℝ) * 1) := by
          gcongr
          exact (div_le_one hHs).2 (Real.sqrt_le_sqrt hdH)
        _ = _ := by field_simp [hN₀.ne']
    have hinv : 1 / Real.sqrt μ ≤ u * (Real.sqrt (H : ℝ) / Real.sqrt d) := by
      rw [hroot]
      calc
        _ = ((N : ℝ) / u) * (Real.sqrt (H : ℝ) / Real.sqrt d) := by
          field_simp [hu₀.ne', hN₀.ne', hds.ne', hHs.ne']
        _ ≤ _ := by
          gcongr
          exact (div_le_iff₀ hu₀).2 (by simpa [pow_two] using hNu)
    dsimp only [V]
    rw [mul_assoc, mul_add u, mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add hmain hinv) (by norm_num)
  have hvSum : (∑ d ∈ Finset.Icc 1 H, V d) ≤ 30000 * u * H := by
    have hcard : (Finset.Icc 1 H).card = H := by simp [Nat.card_Icc]
    have hinv := sum_inverse_sqrt_le H
    calc
      _ = 10000 * u * (H + Real.sqrt (H : ℝ) *
          ∑ d ∈ Finset.Icc 1 H, 1 / Real.sqrt (d : ℝ)) := by
        simp only [V, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hcard,
          nsmul_eq_mul, mul_one]
        rw [Finset.mul_sum (s := Finset.Icc 1 H) (a := Real.sqrt (H : ℝ))]
        simp only [mul_one_div]
      _ ≤ 10000 * u * (H + Real.sqrt (H : ℝ) * (2 * Real.sqrt (H : ℝ))) := by
        gcongr
      _ = _ := by
        rw [show Real.sqrt (H : ℝ) * (2 * Real.sqrt (H : ℝ)) =
          2 * Real.sqrt (H : ℝ) ^ 2 by ring, Real.sq_sqrt hH₀.le]
        ring
  let z (m : ℕ) := circlePhase (logPhase (u ^ 3) m)
  let r (d : ℕ) := ‖∑ m ∈ Finset.Ico N (N + n - d), z m * conj (z (m + d))‖
  have hr₀ : r 0 ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    simpa [z, norm_circlePhase] using hnr
  have hr (d : ℕ) (hd : d ∈ Finset.Ico 1 H) : r d ≤ V d := by
    have h := hcor d (N + n - d - N) hd (by omega)
    simpa only [r, z, Finset.sum_Ico_eq_sum_range, shiftedLogPhase, circlePhase_sub,
      Nat.cast_add] using h
  have hsum : ∑ d ∈ Finset.range H, r d ≤ N + 30000 * u * H := by
    rw [← Finset.sum_range_add_sum_Ico r hH, Finset.sum_range_one]
    exact add_le_add hr₀ (((Finset.sum_le_sum hr).trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.Ico_subset_Icc_self fun _ _ _ => by dsimp [V]; positivity)).trans hvSum)
  have hS : ‖∑ m ∈ Finset.Ico N (N + n), z m‖ ^ 2 * H ≤ 4 * N * ∑ d ∈ Finset.range H, r d :=
    MetaMathlibExt.norm_sum_Ico_sq_mul_le_correlations (by omega) hH hHN z
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hS
  simp only [z, Nat.cast_add] at hS
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply le_of_mul_le_mul_right (hS.trans ?_) hH₀
  calc
    _ ≤ 4 * (N : ℝ) * (2 * H * u + 30000 * u * H) := by
      have := hsum.trans (add_le_add_left hHbot _)
      gcongr
    _ ≤ _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hH₀.le hN₀.le) hu₀.le]

private theorem norm_logPhase_sums_large {u : ℝ} (hu : 1 ≤ u) {N n : ℕ}
    (huN : u ^ 2 ≤ N) (hNu : (N : ℝ) ≤ 32 * u ^ 3) (hn : n ≤ N) :
    ‖∑ i ∈ Finset.range n, circlePhase (logPhase (u ^ 3) ((N : ℝ) + i))‖ ≤
      70000 * Real.sqrt ((N : ℝ) * u) := by
  have hu₀ : 0 < u := by linarith
  have hN₁ : 1 ≤ (N : ℝ) := (one_le_pow₀ hu).trans huN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
  let μ := u ^ 3 / (N : ℝ) ^ 2
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμ₁ : μ ≤ 1 := by
    dsimp [μ]
    apply (div_le_one (by positivity)).2
    calc
      _ ≤ (u ^ 2) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hu (pow_nonneg hu₀.le 3)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) huN 2
  let f (i : ℕ) := logPhase (u ^ 3) ((N : ℝ) + i)
  have hS := norm_phase_sum_of_second_difference f n hμ hμ₁ (by
    intro i j hij hjn
    have hj : (j : ℝ) ≤ N := by exact_mod_cast hjn.le.trans hn
    have hi : (i : ℝ) ≤ j := by exact_mod_cast hij
    have he (k : ℕ) : f (k + 1) - f k = logIncrement (u ^ 3) ((N : ℝ) + k) := by
      simpa [f, Nat.cast_add, ← add_assoc] using logPhase_step (u ^ 3) ((N : ℝ) + k)
    rw [he i, he j]
    have hD (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) (2 * N)) :
        HasDerivAt (logIncrement (u ^ 3)) (u ^ 3 / (x * (x + 1))) x :=
      hasDerivAt_logIncrement _ (hN₀.trans_le hx.1)
    have hB (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) (2 * N)) :
        μ / 512 ≤ u ^ 3 / (x * (x + 1)) ∧ u ^ 3 / (x * (x + 1)) ≤ 8 * μ := by
      have hb := logIncrement_deriv_bounds (pow_nonneg hu₀.le 3) hN₁ hx.1 hx.2
      have hl : μ / 256 ≤ u ^ 3 / (x * (x + 1)) := hb.1
      exact ⟨by linarith, hb.2⟩
    have hb := difference_bounds hD hB (show (N : ℝ) ≤ (N : ℝ) + i by simp)
      (show (N : ℝ) + j ≤ 2 * N by linarith) (show (N : ℝ) + i ≤ (N : ℝ) + j by linarith)
    simpa only [add_sub_add_left_eq_sub] using hb)
  refine hS.trans ?_
  let w := Real.sqrt μ
  let b := Real.sqrt ((N : ℝ) * u)
  have hw : 0 < w := Real.sqrt_pos_of_pos hμ
  have hb : 0 < b := by dsimp [b]; positivity
  have hwsq : w ^ 2 = μ := Real.sq_sqrt hμ.le
  have hbsq : b ^ 2 = (N : ℝ) * u := Real.sq_sqrt (by positivity)
  have hterm : (n : ℝ) * w ≤ b := by
    apply (mul_le_mul_of_nonneg_right hnr hw.le).trans
    apply (sq_le_sq₀ (by positivity) hb.le).mp
    rw [mul_pow, hwsq, hbsq]
    dsimp [μ]
    rw [mul_comm ((N : ℝ) ^ 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN₀.ne')]
    nlinarith [mul_le_mul_of_nonneg_right huN hu₀.le]
  have hinv : 1 / w ≤ 6 * b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, hwsq, mul_pow, hbsq]
    rw [show 1 ^ 2 / μ = (N : ℝ) ^ 2 / u ^ 3 by simp [μ]]
    calc
      _ ≤ 32 * (N : ℝ) := by
        rw [div_le_iff₀ (by positivity : 0 < u ^ 3)]
        nlinarith [mul_le_mul_of_nonneg_right hNu hN₀.le]
      _ ≤ _ := by nlinarith [mul_nonneg hN₀.le (sub_nonneg.mpr hu)]
  change 10000 * ((n : ℝ) * w + 1 / w) ≤ 70000 * b
  linarith

private theorem norm_logPhase_sums {u : ℝ} (hu : 1 ≤ u) {N n : ℕ}
    (hN : 1 ≤ N) (hn : n ≤ N) (hNu : (N : ℝ) ≤ 32 * u ^ 3) :
    ‖∑ i ∈ Finset.range n, circlePhase (logPhase (u ^ 3) ((N : ℝ) + i))‖ ≤
      70000 * Real.sqrt ((N : ℝ) * u) := by
  by_cases hs : (N : ℝ) ≤ u
  · calc
      _ ≤ ∑ i ∈ Finset.range n, ‖circlePhase (logPhase (u ^ 3) ((N : ℝ) + i))‖ := norm_sum_le _ _
      _ = (n : ℝ) := by simp [norm_circlePhase]
      _ ≤ N := by exact_mod_cast hn
      _ ≤ Real.sqrt ((N : ℝ) * u) := by
        apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (by positivity), sq]
        exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg ((N : ℝ) * u)]
  · by_cases hm : (N : ℝ) ≤ u ^ 2
    · exact (norm_logPhase_sums_medium hu (le_of_not_ge hs) hm hn).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    · exact norm_logPhase_sums_large hu (le_of_not_ge hm) hNu hn

private theorem alternating_term_eq_circlePhase (R : ℝ) (n : ℕ) :
    (-1 : ℂ) ^ n * Complex.exp (-(Real.log n : ℂ) * Complex.I * (2 * Real.pi * R : ℝ)) =
      circlePhase (logPhase R n) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add, circlePhase, logPhase]
  congr 1
  push_cast
  ring

/-- Let `u ≥ 1` and suppose `2 ^ i ≤ 32 * u ^ 3` for every `i < k`. With `s = 1 / 2 + 2πu³i`, the
sum of `(-1) ^ n * n ^ (-s)` over `1 ≤ n < 2 ^ k` has norm at most `k * (70000 * √u)`: each of its
`k` dyadic blocks has norm at most `70000 * √u`. -/
private theorem norm_dyadic_alternating_sum {u : ℝ} (hu : 1 ≤ u) (k : ℕ)
    (hk : ∀ i < k, (2 : ℝ) ^ i ≤ 32 * u ^ 3) :
    ‖∑ n ∈ Finset.Ico 1 (2 ^ k), LSeries.term (fun m => (-1 : ℂ) ^ m)
      ((1 / 2 : ℝ) + (2 * Real.pi * u ^ 3 : ℝ) * Complex.I) n‖ ≤ k * (70000 * Real.sqrt u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hM : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hM₀ : 0 < ((2 ^ k : ℕ) : ℝ) := by positivity
    obtain ⟨N, hN, hblock⟩ := MetaMathlibExt.exists_alternating_partial_sum hM
      (Nat.pow_le_pow_right two_pos k.le_succ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (2 * Real.pi * u ^ 3)
    have hNk : N - 2 ^ k ≤ 2 ^ k := by have := (Finset.mem_Icc.mp hN).2; omega
    have hs := norm_logPhase_sums hu hM hNk (by exact_mod_cast hk k k.lt_succ_self)
    simp only [alternating_term_eq_circlePhase, Finset.sum_Ico_eq_sum_range _ _ N,
      Nat.cast_add] at hblock
    have hb := hblock.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [Real.rpow_neg hM₀.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hM₀.le, mul_left_comm,
      inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.2 hM₀)] at hb
    rw [← Finset.sum_Ico_consecutive _ hM (Nat.pow_le_pow_right two_pos k.le_succ)]
    refine (norm_add_le _ _).trans ((add_le_add
      (ih fun i hi => hk i (hi.trans k.lt_succ_self)) hb).trans_eq ?_)
    push_cast
    ring

private theorem norm_zeta_at_pos_height {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 2 * Real.pi ≤ t →
      ‖riemannZeta (criticalLinePoint t)‖ ≤ C * t ^ (1 / 6 + ε) := by
  obtain ⟨A, hA, hzeta⟩ := MetaMathlibExt.exists_alternating_zeta_truncation
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := (4 : ℝ) ^ ε / (ε * Real.log 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨4 * (A + 70000 * (K + 1)), fun t ht => ?_⟩
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have ht₁ : 1 ≤ t := hpi.trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  let R := t / (2 * Real.pi)
  have hR₁ : 1 ≤ R := (le_div_iff₀ (by positivity)).2 (by simpa using ht)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hRt : R ≤ t := div_le_self ht₀.le hpi
  let u := R ^ (1 / 3 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hR₁ (by norm_num)
  have hu3 : u ^ 3 = R := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀.le]
    norm_num
  have htt : 2 * Real.pi * u ^ 3 = t := by rw [hu3]; dsimp [R]; field_simp [Real.pi_pos.ne']
  have hroot : Real.sqrt u ≤ t ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    dsimp [u]
    rw [← Real.rpow_mul hR₀.le]
    norm_num
    exact Real.rpow_le_rpow hR₀.le hRt (by norm_num)
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (show 1 ≤ 4 * t by linarith) one_lt_two
  have hkt : ((k + 1 : ℕ) : ℝ) ≤ (K + 1) * t ^ ε := by
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (show 0 < 4 * t by positivity) ε)
    rw [Real.log_rpow (by positivity), Real.mul_rpow (by norm_num) ht₀.le] at hl
    have hkl := Real.log_le_log (by positivity) hk
    rw [Real.log_pow] at hkl
    have hkK : (k : ℝ) ≤ K * t ^ ε := by
      dsimp only [K]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hkl hε.le]
    push_cast
    linarith [Real.one_le_rpow ht₁ hε.le]
  have hsum := norm_dyadic_alternating_sum hu (k + 1) fun i hi =>
    (pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ hi)).trans
      (hk.trans (by rw [← htt]; nlinarith [Real.pi_le_four, one_le_pow₀ hu (n := 3)]))
  have hz := hzeta (b := 1 / 2) (by norm_num) (by norm_num) ht₀ (M := 2 ^ (k + 1))
    (by exact_mod_cast hk'.le)
  rw [htt] at hsum
  rw [show ((1 / 2 : ℝ) : ℂ) + t * Complex.I = criticalLinePoint t by
    simp [criticalLinePoint, mul_comm]] at hz hsum
  have htwo : (1 / 4 : ℝ) ≤ 2 ^ (1 - 1 / 2 : ℝ) - 1 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    linarith [Real.le_sqrt_of_sq_le (show (5 / 4 : ℝ) ^ 2 ≤ 2 by norm_num)]
  have hmain : ((k + 1 : ℕ) : ℝ) * (70000 * Real.sqrt u) ≤
      70000 * (K + 1) * t ^ (1 / 6 + ε) := by
    calc
      _ ≤ ((K + 1) * t ^ ε) * (70000 * t ^ (1 / 6 : ℝ)) := by gcongr
      _ = _ := by rw [Real.rpow_add ht₀]; ring
  nlinarith [mul_le_mul_of_nonneg_right htwo (norm_nonneg (riemannZeta (criticalLinePoint t))),
    mul_le_mul_of_nonneg_left (Real.one_le_rpow ht₁ (by positivity : 0 ≤ 1 / 6 + ε)) hA.le]

private theorem norm_zeta_criticalLine_neg (t : ℝ) :
    ‖riemannZeta (criticalLinePoint (-t))‖ = ‖riemannZeta (criticalLinePoint t)‖ := by
  have h : criticalLinePoint (-t) = conj (criticalLinePoint t) := by
    simp [criticalLinePoint, Complex.conj_I, map_ofNat]
  rw [h, riemannZeta_conj, Complex.norm_conj]

private theorem hardyLittlewood_admissible : IsAdmissibleExponent (1 / 6) := by
  apply isAdmissibleExponent_of_eventual_bound (by norm_num)
  intro ε hε
  obtain ⟨C, hC⟩ := norm_zeta_at_pos_height hε
  refine ⟨C, 2 * Real.pi, fun t ht => ?_⟩
  have hb := hC |t| ht
  have he : ‖riemannZeta (criticalLinePoint |t|)‖ = ‖riemannZeta (criticalLinePoint t)‖ := by
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h, norm_zeta_criticalLine_neg]
  rwa [he] at hb

/--
The statement that `C62a ≤ ENNReal.ofReal (1 / 6)` (`hardyLittlewoodUpperBound`).

Harper (2020, §2; quoted from the seminar text, p. 8) writes that "long ago Hardy and Littlewood
proved the bound" with exponent `1/6 + ε`; the catalogue Optimization Constants in Mathematics lists
`1/6` as the Hardy–Littlewood bound for its constant C₆₂ₐ.

Source: A. J. Harper, The Riemann zeta function in short intervals [after Najnudel, and Arguin,
Belius, Bourgade, Radziwiłł and Soundararajan], Séminaire Bourbaki, exposé 1161, Astérisque 422
(2020), 391–414, https://doi.org/10.24033/ast.1140 (quoted from the seminar text, no 1159, March
2019, https://www.bourbaki.fr/TEXTES/Exp1159-Harper.pdf); Optimization Constants in Mathematics
(crowdsourced repository teorth/optimizationproblems), constant C₆₂ₐ, `constants/62a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, https://github.com/teorth/optimizationproblems, known
upper bounds.
-/
public theorem hardyLittlewoodUpperBound_holds : hardyLittlewoodUpperBound := by
  exact sInf_le ⟨1 / 6, hardyLittlewood_admissible, rfl⟩

end

end MathlibExt.NumberTheory.LindelofHypothesisWanted
