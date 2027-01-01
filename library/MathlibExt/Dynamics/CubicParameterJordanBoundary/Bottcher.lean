/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Basin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# Local coordinates near zero
-/

@[expose] public section

/-!
## Boettcher coordinates with a parameter

For a family of maps `w ↦ w ^ d * exp (h p w)` with `2 ≤ d` and `h` holomorphic and bounded on a
forward-invariant open set `S` of pairs `(p, w)`, the function
`w * exp (∑ d ^ (-(n + 1)) * h p (G ^ n w))` conjugates the map to `w ↦ w ^ d`. It is holomorphic
along every holomorphic curve in `S`.
-/

section

open Set Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The map `w ↦ w ^ d * exp (h p w)`. -/
noncomputable def bMap (d : ℕ) (h : ℂ → ℂ → ℂ) (p w : ℂ) : ℂ := w ^ d * Complex.exp (h p w)

/- The logarithmic correction of the Boettcher coordinate. -/
noncomputable def bLog (d : ℕ) (h : ℂ → ℂ → ℂ) (p w : ℂ) : ℂ :=
  ∑' n : ℕ, (1 / (d : ℂ)) ^ (n + 1) * h p ((bMap d h p)^[n] w)

/- The Boettcher coordinate of `bMap d h p` at `0`. -/
noncomputable def bCoord (d : ℕ) (h : ℂ → ℂ → ℂ) (p w : ℂ) : ℂ := w * Complex.exp (bLog d h p w)

/- A forward-invariant open set of pairs on which `h` is holomorphic and bounded by `M`. -/
structure IsBDomain (d : ℕ) (h : ℂ → ℂ → ℂ) (S : Set (ℂ × ℂ)) (M : ℝ) : Prop where
  two_le : 2 ≤ d
  isOpen : IsOpen S
  inv : ∀ p, MapsTo (bMap d h p) {w | (p, w) ∈ S} {w | (p, w) ∈ S}
  bound : ∀ p w, (p, w) ∈ S → ‖h p w‖ ≤ M
  diff : DifferentiableOn ℂ (Function.uncurry h) S

variable {d : ℕ} {h : ℂ → ℂ → ℂ} {S : Set (ℂ × ℂ)} {M : ℝ}

/- A functional equation on a forward-invariant set persists under iteration. -/
theorem iterate_on {s : Set ℂ} {f g φ : ℂ → ℂ} (hf : MapsTo f s s)
    (hφ : ∀ w ∈ s, φ (f w) = g (φ w)) {z : ℂ} (hz : z ∈ s) (n : ℕ) :
    φ (f^[n] z) = g^[n] (φ z) := by
  have hs : Function.Semiconj (fun w : s => φ w) (hf.restrict f s s) g :=
    fun w => hφ w w.property
  have he := (hs.iterate_right n).eq ⟨z, hz⟩
  dsimp only at he
  rw [hf.coe_iterate_restrict] at he
  exact he

namespace IsBDomain

theorem norm_term_le (H : IsBDomain d h S M) {p w : ℂ} (hw : (p, w) ∈ S) (n : ℕ) :
    ‖(1 / (d : ℂ)) ^ (n + 1) * h p ((bMap d h p)^[n] w)‖ ≤ (1 / 2) ^ (n + 1) * M := by
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast H.two_le
  rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
  refine mul_le_mul ?_ (H.bound _ _ ((H.inv _).iterate n hw)) (norm_nonneg _) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le two_pos hd) _

theorem summable_bound (M : ℝ) : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1) * M :=
  ((summable_nat_add_iff 1).2 summable_geometric_two).mul_right M

theorem tsum_bound (M : ℝ) : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) * M = M := by
  rw [tsum_mul_right]
  have h2 := summable_geometric_two.sum_add_tsum_nat_add 1
  rw [tsum_geometric_two] at h2
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero] at h2
  have h3 : ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) = 1 := by linarith
  rw [h3, one_mul]

theorem summable_term (H : IsBDomain d h S M) {p w : ℂ} (hw : (p, w) ∈ S) :
    Summable fun n : ℕ => (1 / (d : ℂ)) ^ (n + 1) * h p ((bMap d h p)^[n] w) :=
  Summable.of_norm_bounded (summable_bound M) (H.norm_term_le hw)

theorem norm_bLog_le (H : IsBDomain d h S M) {p w : ℂ} (hw : (p, w) ∈ S) :
    ‖bLog d h p w‖ ≤ M := by
  rw [← tsum_bound M]
  exact tsum_of_norm_bounded (summable_bound M).hasSum (H.norm_term_le hw)

/- The functional equation of the Boettcher coordinate. -/
theorem bCoord_bMap (H : IsBDomain d h S M) {p w : ℂ} (hw : (p, w) ∈ S) :
    bCoord d h p (bMap d h p w) = bCoord d h p w ^ d := by
  have hd : (d : ℂ) ≠ 0 := by have := H.two_le; exact_mod_cast (by omega : d ≠ 0)
  have h1 : (d : ℂ) * bLog d h p w = h p w + bLog d h p (bMap d h p w) := by
    unfold bLog
    rw [(H.summable_term hw).tsum_eq_zero_add, mul_add]
    congr 1
    · simp only [zero_add, pow_one, Function.iterate_zero, id]
      field_simp
    · rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [Function.iterate_succ_apply, pow_succ (1 / (d : ℂ)) (n + 1)]
      field_simp
  unfold bCoord
  rw [mul_pow, ← Complex.exp_nat_mul, h1, Complex.exp_add, ← mul_assoc]
  rfl

theorem bCoord_iterate (H : IsBDomain d h S M) {p w : ℂ} (hw : (p, w) ∈ S) (n : ℕ) :
    bCoord d h p ((bMap d h p)^[n] w) = bCoord d h p w ^ d ^ n := by
  have he := iterate_on (φ := bCoord d h p) (g := fun z => z ^ d) (H.inv p)
    (fun _ hz => H.bCoord_bMap hz) hw n
  rwa [pow_iterate] at he

theorem differentiableOn_iterate (H : IsBDomain d h S M) {V : Set ℂ} {a w : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a V) (hw : DifferentiableOn ℂ w V)
    (hm : ∀ t ∈ V, (a t, w t) ∈ S) (n : ℕ) :
    DifferentiableOn ℂ (fun t => (bMap d h (a t))^[n] (w t)) V := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have h1 : DifferentiableOn ℂ (fun t => h (a t) ((bMap d h (a t))^[n] (w t))) V :=
      H.diff.comp (ha.prodMk ih) fun t ht => (H.inv _).iterate n (hm t ht)
    exact (ih.pow d).mul h1.cexp

theorem differentiableOn_bLog (H : IsBDomain d h S M) {V : Set ℂ} (hV : IsOpen V) {a w : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a V) (hw : DifferentiableOn ℂ w V)
    (hm : ∀ t ∈ V, (a t, w t) ∈ S) : DifferentiableOn ℂ (fun t => bLog d h (a t) (w t)) V := by
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_bound M) (fun n => ?_) hV
    fun n t ht => H.norm_term_le (hm t ht) n
  exact (H.diff.comp (ha.prodMk (H.differentiableOn_iterate ha hw hm n))
    fun t ht => (H.inv _).iterate n (hm t ht)).const_mul _

/- The Boettcher coordinate is holomorphic along holomorphic curves. -/
theorem differentiableOn_bCoord (H : IsBDomain d h S M) {V : Set ℂ} (hV : IsOpen V) {a w : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a V) (hw : DifferentiableOn ℂ w V)
    (hm : ∀ t ∈ V, (a t, w t) ∈ S) : DifferentiableOn ℂ (fun t => bCoord d h (a t) (w t)) V :=
  hw.mul (H.differentiableOn_bLog hV ha hw hm).cexp

theorem continuousOn_bCoord (H : IsBDomain d h S M) :
    ContinuousOn (Function.uncurry (bCoord d h)) S := by
  have hit : ∀ n : ℕ, ContinuousOn (fun q : ℂ × ℂ => (bMap d h q.1)^[n] q.2) S := by
    intro n
    induction n with
    | zero => simpa using continuousOn_snd
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      have h1 : ContinuousOn (fun q : ℂ × ℂ => h q.1 ((bMap d h q.1)^[n] q.2)) S :=
        H.diff.continuousOn.comp (continuousOn_fst.prodMk ih) fun q hq => (H.inv _).iterate n hq
      exact (ih.pow d).mul h1.cexp
  refine continuousOn_snd.mul (ContinuousOn.cexp ?_)
  refine continuousOn_tsum (fun n => ?_) (summable_bound M) fun n q hq => H.norm_term_le hq n
  exact continuousOn_const.mul (H.diff.continuousOn.comp (continuousOn_fst.prodMk (hit n))
    fun q hq => (H.inv _).iterate n hq)

end IsBDomain

theorem IsBDomain.norm_bCoord_le (H : IsBDomain d h S M) {p w : ℂ} (hw : (p, w) ∈ S) :
    ‖bCoord d h p w‖ ≤ ‖w‖ * Real.exp M := by
  rw [bCoord, norm_mul, Complex.norm_exp]
  gcongr
  exact (Complex.re_le_norm _).trans (H.norm_bLog_le hw)

theorem IsBDomain.le_norm_bCoord (H : IsBDomain d h S M) {p w : ℂ} (hw : (p, w) ∈ S) :
    ‖w‖ * Real.exp (-M) ≤ ‖bCoord d h p w‖ := by
  rw [bCoord, norm_mul, Complex.norm_exp]
  gcongr
  exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (H.norm_bLog_le hw))

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Boettcher coordinates of the cubic family at `0` and at infinity
-/

section

open Set Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- In the coordinate `w = lam * z`, the cubic map is `w ^ 2 * (1 + w / lam ^ 2)`. -/
noncomputable def hZero (lam w : ℂ) : ℂ := Complex.log (1 + w / lam ^ 2)

/- In the coordinate `u = 1 / z`, the cubic map is `u ^ 3 / (1 + lam * u)`. -/
noncomputable def hInf (lam u : ℂ) : ℂ := -Complex.log (1 + lam * u)

/- The domain of the Boettcher coordinate at `0`. -/
def domZero : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ ‖q.2‖ < 1 / 2 ∧ ‖q.2 / q.1 ^ 2‖ < 1 / 2}

/- The domain of the Boettcher coordinate at infinity. -/
def domInf : Set (ℂ × ℂ) := {q | ‖q.2‖ < 1 / 2 ∧ ‖q.1 * q.2‖ < 1 / 2}

private theorem one_add_mem_slitPlane {u : ℂ} (hu : ‖u‖ < 1 / 2) : 1 + u ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (by linarith)

private theorem norm_log_le {u : ℂ} (hu : ‖u‖ < 1 / 2) : ‖Complex.log (1 + u)‖ ≤ 1 := by
  have := Complex.norm_log_one_add_half_le_self (z := u) hu.le
  linarith

private theorem exp_log_one_add {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    Complex.exp (Complex.log (1 + u)) = 1 + u :=
  Complex.exp_log (Complex.slitPlane_ne_zero (one_add_mem_slitPlane hu))

theorem bMap_hZero {lam z : ℂ} (h : (lam, lam * z) ∈ domZero) :
    bMap 2 hZero lam (lam * z) = lam * cub lam z := by
  obtain ⟨h0, -, h2⟩ := h
  simp only at h0 h2
  rw [bMap, hZero, exp_log_one_add h2, cub]
  field_simp

theorem bMap_hInf {lam z : ℂ} (hz : z ≠ 0) (h : (lam, z⁻¹) ∈ domInf) :
    bMap 3 hInf lam z⁻¹ = (cub lam z)⁻¹ := by
  obtain ⟨-, h2⟩ := h
  simp only at h2
  have h3 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane h2)
  rw [bMap, hInf, Complex.exp_neg, exp_log_one_add h2]
  have h4 : cub lam z = z ^ 3 * (1 + lam * z⁻¹) := by unfold cub; field_simp; ring
  rw [h4, mul_inv, inv_pow]

theorem isBDomain_zero : IsBDomain 2 hZero domZero 1 where
  two_le := le_rfl
  isOpen := by
    have h1 : IsOpen {q : ℂ × ℂ | q.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
    have h2 : IsOpen {q : ℂ × ℂ | ‖q.2‖ < 1 / 2} :=
      isOpen_lt continuous_snd.norm continuous_const
    have h3 : ContinuousOn (fun q : ℂ × ℂ => ‖q.2 / q.1 ^ 2‖) {q : ℂ × ℂ | q.1 ≠ 0} :=
      (continuousOn_snd.div (continuousOn_fst.pow 2) fun q hq => pow_ne_zero 2 hq).norm
    have h4 := h3.isOpen_inter_preimage h1 (isOpen_Iio (a := (1 : ℝ) / 2))
    convert h2.inter h4 using 1
    ext q
    simp only [domZero, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio]
    tauto
  inv := by
    rintro p w ⟨h0, h1, h2⟩
    simp only at h0 h1 h2
    have h3 : ‖bMap 2 hZero p w‖ ≤ ‖w‖ * (3 / 4) := by
      rw [bMap, hZero, exp_log_one_add h2, norm_mul, norm_pow, pow_two, mul_assoc]
      have h5 : ‖1 + w / p ^ 2‖ ≤ 3 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]; linarith
      have h6 : ‖w‖ * ‖1 + w / p ^ 2‖ ≤ 1 / 2 * (3 / 2) :=
        mul_le_mul h1.le h5 (norm_nonneg _) (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    refine ⟨h0, ?_, ?_⟩
    · have := norm_nonneg w
      simp only; linarith
    · simp only
      rw [norm_div] at h2 ⊢
      refine lt_of_le_of_lt ?_ h2
      gcongr
      have := norm_nonneg w
      linarith
  bound := by
    rintro p w ⟨-, -, h2⟩
    exact norm_log_le h2
  diff := by
    have h1 : DifferentiableOn ℂ (fun q : ℂ × ℂ => 1 + q.2 / q.1 ^ 2) domZero :=
      fun q hq => by
        have h2 : q.1 ^ 2 ≠ 0 := pow_ne_zero 2 hq.1
        have h3 : DifferentiableAt ℂ (fun q : ℂ × ℂ => (q.1 ^ 2)⁻¹) q :=
          (differentiableAt_inv h2).comp q (differentiableAt_fst.pow 2)
        simp only [div_eq_mul_inv]
        exact ((differentiableAt_const 1).add
          (differentiableAt_snd.mul h3)).differentiableWithinAt
    exact h1.clog fun q (hq : q ∈ domZero) => one_add_mem_slitPlane hq.2.2

theorem isBDomain_inf : IsBDomain 3 hInf domInf 1 where
  two_le := by norm_num
  isOpen := (isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_lt (continuous_fst.mul continuous_snd).norm continuous_const)
  inv := by
    rintro p w ⟨h1, h2⟩
    simp only at h1 h2
    have h5 : 1 / 2 ≤ ‖1 + p * w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(p * w))
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    have h3 : ‖bMap 3 hInf p w‖ ≤ ‖w‖ := by
      rw [bMap, hInf, Complex.exp_neg, exp_log_one_add h2, norm_mul, norm_pow, norm_inv]
      have h6 : ‖1 + p * w‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      have h7 : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg w]
      calc ‖w‖ ^ 3 * ‖1 + p * w‖⁻¹ = ‖w‖ * (‖w‖ ^ 2 * ‖1 + p * w‖⁻¹) := by ring
        _ ≤ ‖w‖ * (1 / 4 * 2) := by gcongr
        _ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    refine ⟨lt_of_le_of_lt h3 h1, lt_of_le_of_lt ?_ h2⟩
    simp only [norm_mul]
    gcongr
  bound := by
    rintro p w ⟨-, h2⟩
    rw [hInf, norm_neg]; exact norm_log_le h2
  diff := by
    have h1 : DifferentiableOn ℂ (fun q : ℂ × ℂ => 1 + q.1 * q.2) domInf :=
      (differentiableOn_const 1).add (differentiableOn_fst.mul differentiableOn_snd)
    exact (h1.clog fun q (hq : q ∈ domInf) => one_add_mem_slitPlane hq.2).neg

/- The Boettcher coordinate at `0`, near `0`. -/
noncomputable def phiZero (lam z : ℂ) : ℂ := bCoord 2 hZero lam (lam * z)

theorem phiZero_cub {lam z : ℂ} (h : (lam, lam * z) ∈ domZero) :
    phiZero lam (cub lam z) = phiZero lam z ^ 2 := by
  rw [phiZero, ← bMap_hZero h, isBDomain_zero.bCoord_bMap h]; rfl

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The inverse Boettcher coordinate at `0` and its largest disc
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- `ψ` is the inverse Boettcher coordinate of `cub lam` at `0` on the disc of radius `r`,
normalized by `ψ'(0) = lam⁻¹`. -/
structure IsInvCoord (lam : ℂ) (r : ℝ) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (ball 0 r)
  zero : ψ 0 = 0
  deriv_zero : deriv ψ 0 = lam⁻¹
  conj : ∀ ζ ∈ ball (0 : ℂ) r, cub lam (ψ ζ) = ψ (ζ ^ 2)

theorem hasDerivAt_cub (lam z : ℂ) : HasDerivAt (cub lam) (z * (3 * z + 2 * lam)) z := by
  have h1 := ((hasDerivAt_pow 2 z).const_mul lam).add (hasDerivAt_pow 3 z)
  refine h1.congr_deriv ?_
  push_cast; ring

theorem deriv_cub (lam z : ℂ) : deriv (cub lam) z = z * (3 * z + 2 * lam) :=
  (hasDerivAt_cub lam z).deriv

theorem deriv_cub_eq_zero_iff {lam z : ℂ} : deriv (cub lam) z = 0 ↔ z = 0 ∨ z = crit lam := by
  rw [deriv_cub, mul_eq_zero]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · unfold crit; linear_combination h / 3
  · rw [h]; unfold crit; ring

theorem sq_mem_ball {r : ℝ} (hr : r ≤ 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    ζ ^ 2 ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hζ ⊢
  rw [norm_pow]; nlinarith [norm_nonneg ζ]

theorem pow_pow_mem_ball {d : ℕ} (hd : d ≠ 0) {r : ℝ} (hr : r ≤ 1) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) r) (n : ℕ) : ζ ^ d ^ n ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hζ ⊢
  rw [norm_pow]
  exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg ζ) (hζ.le.trans hr) (pow_ne_zero n hd)) hζ

theorem isPreconnected_punctured_ball (r : ℝ) :
    IsPreconnected {ζ : ℂ | ζ ∈ ball (0 : ℂ) r ∧ ζ ≠ 0} := by
  have h : {ζ : ℂ | ζ ∈ ball (0 : ℂ) r ∧ ζ ≠ 0} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext ζ
    simp only [mem_ofPred_eq, mem_ball_zero_iff, mem_image, mem_prod, mem_Ioo, mem_univ, and_true,
      Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨‖ζ‖, Complex.arg ζ, ⟨norm_pos_iff.2 h2, h1⟩, Complex.norm_mul_exp_arg_mul_I ζ⟩
    · rintro ⟨a, b, ⟨ha, har⟩, rfl⟩
      refine ⟨?_, mul_ne_zero (by exact_mod_cast ha.ne') (Complex.exp_ne_zero _)⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha]
      exact har
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

namespace IsInvCoord

variable {lam : ℂ} {r : ℝ} {ψ : ℂ → ℂ}

theorem mono (h : IsInvCoord lam r ψ) {s : ℝ} (hs : s ≤ r) : IsInvCoord lam s ψ :=
  ⟨h.diff.mono (ball_subset_ball hs), h.zero, h.deriv_zero,
    fun ζ hζ => h.conj ζ (ball_subset_ball hs hζ)⟩

theorem hasDerivAt (h : IsInvCoord lam r ψ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    HasDerivAt ψ (deriv ψ ζ) ζ :=
  ((h.diff ζ hζ).differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt

theorem iterate (h : IsInvCoord lam r ψ) (hr : r ≤ 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) (n : ℕ) :
    (cub lam)^[n] (ψ ζ) = ψ (ζ ^ 2 ^ n) := by
  have hs : MapsTo (fun z : ℂ => z ^ 2) (ball 0 r) (ball 0 r) := fun _ hz => sq_mem_ball hr hz
  have he := iterate_on (φ := ψ) (g := cub lam) hs (fun z hz => (h.conj z hz).symm) hζ n
  rw [pow_iterate] at he
  exact he.symm

theorem deriv_conj (h : IsInvCoord lam r ψ) (hr : r ≤ 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) r) :
    deriv (cub lam) (ψ ζ) * deriv ψ ζ = deriv ψ (ζ ^ 2) * (2 * ζ) := by
  have h1 : HasDerivAt (fun x => cub lam (ψ x)) (deriv (cub lam) (ψ ζ) * deriv ψ ζ) ζ :=
    ((differentiable_cub lam _).hasDerivAt).comp ζ (h.hasDerivAt hζ)
  have h2 : HasDerivAt (fun x => ψ (x ^ 2)) (deriv ψ (ζ ^ 2) * (2 * ζ)) ζ := by
    have h3 : HasDerivAt (fun x : ℂ => x ^ 2) (2 * ζ) ζ := by simpa using hasDerivAt_pow 2 ζ
    exact HasDerivAt.comp (h₂ := ψ) (h := fun x : ℂ => x ^ 2) ζ
      (h.hasDerivAt (sq_mem_ball hr hζ)) h3
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ball.mem_nhds hζ] with x hx using h.conj x hx

theorem deriv_ne_zero (h : IsInvCoord lam r ψ) (hlam : lam ≠ 0) (hr : r ≤ 1) (hr0 : 0 < r) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) r) : deriv ψ ζ ≠ 0 := by
  -- near `0` the derivative does not vanish; pull back by squaring
  have hc : ContinuousAt (deriv ψ) 0 :=
    ((h.diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr0))).deriv).continuousAt
  have h0 : deriv ψ 0 ≠ 0 := by rw [h.deriv_zero]; exact inv_ne_zero hlam
  have hlim : Tendsto (fun n : ℕ => ζ ^ 2 ^ n) atTop (𝓝 0) := by
    have h1 : ‖ζ‖ < 1 := by rw [mem_ball_zero_iff] at hζ; linarith
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨n, hn⟩ := (hlim.eventually (hc.eventually_ne h0)).exists
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · exact h0
  have key : ∀ k, k ≤ n → deriv ψ (ζ ^ 2 ^ (n - k)) ≠ 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hn
    | succ k ih =>
      intro hk h4
      have h5 := h.deriv_conj hr (pow_pow_mem_ball two_ne_zero hr hζ (n - (k + 1)))
      rw [h4, mul_zero, ← pow_mul, ← pow_succ, show n - (k + 1) + 1 = n - k by omega] at h5
      exact mul_ne_zero (ih (by omega)) (mul_ne_zero two_ne_zero (pow_ne_zero _ hζ0)) h5.symm
  simpa using key n le_rfl

theorem ne_crit (h : IsInvCoord lam r ψ) (hlam : lam ≠ 0) (hr : r ≤ 1) (hr0 : 0 < r) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) r) (hζ0 : ζ ≠ 0) : ψ ζ ≠ 0 ∧ ψ ζ ≠ crit lam := by
  have h1 := h.deriv_conj hr hζ
  have h2 : deriv ψ (ζ ^ 2) * (2 * ζ) ≠ 0 :=
    mul_ne_zero (h.deriv_ne_zero hlam hr hr0 (sq_mem_ball hr hζ)) (mul_ne_zero two_ne_zero hζ0)
  have h3 : deriv (cub lam) (ψ ζ) ≠ 0 := by
    intro h4; rw [h4, zero_mul] at h1; exact h2 h1.symm
  rwa [Ne, deriv_cub_eq_zero_iff, not_or] at h3

theorem mem_basin (h : IsInvCoord lam r ψ) (hr : r ≤ 1) (hr0 : 0 < r) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) r) : ψ ζ ∈ basin lam := by
  have h1 : ‖ζ‖ < 1 := by rw [mem_ball_zero_iff] at hζ; linarith
  have hlim : Tendsto (fun n : ℕ => ζ ^ 2 ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hc : ContinuousAt ψ 0 := (h.hasDerivAt (mem_ball_self hr0)).continuousAt
  have h2 := hc.tendsto.comp hlim
  rw [h.zero] at h2
  exact h2.congr fun n => (h.iterate hr hζ n).symm

/- The inverse coordinate is injective on its disc. -/
theorem injOn (h : IsInvCoord lam r ψ) (hlam : lam ≠ 0) (hr : r ≤ 1) (hr0 : 0 < r) :
    InjOn ψ (ball 0 r) := by
  -- local injectivity at `0`
  obtain ⟨δ, hδ, hδr, hinj⟩ : ∃ δ, 0 < δ ∧ δ ≤ r ∧ InjOn ψ (ball 0 δ) := by
    have h1 : HasStrictDerivAt ψ (deriv ψ 0) 0 :=
      (h.diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr0))).hasStrictDerivAt
    let e := (h1.hasStrictFDerivAt_equiv
      (h.deriv_ne_zero hlam hr hr0 (mem_ball_self hr0))).toOpenPartialHomeomorph ψ
    have he : e.source ∈ 𝓝 (0 : ℂ) := e.open_source.mem_nhds
      (h1.hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1 he
    exact ⟨min δ r, lt_min hδ hr0, min_le_right _ _,
      e.injOn.mono ((ball_subset_ball (min_le_left _ _)).trans hs)⟩
  -- `ψ ζ = ψ (-ζ)` never happens for `ζ ≠ 0`
  have hneg : ∀ ζ ∈ ball (0 : ℂ) r, ζ ≠ 0 → ψ ζ ≠ ψ (-ζ) := by
    set A : Set ℂ := {ζ | ζ ∈ ball (0 : ℂ) r ∧ ζ ≠ 0} with hA
    have hAc : IsPreconnected A := isPreconnected_punctured_ball r
    have hAo : IsOpen A := isOpen_ball.inter isOpen_ne
    have hnegb : ∀ ζ ∈ ball (0 : ℂ) r, -ζ ∈ ball (0 : ℂ) r := fun ζ hζ => by simpa using hζ
    have hcn : ∀ ζ ∈ A, ContinuousAt (fun x => ψ (-x)) ζ := fun ζ hζ =>
      ContinuousAt.comp (g := ψ) (f := fun x : ℂ => -x)
        (h.hasDerivAt (hnegb ζ hζ.1)).continuousAt continuous_neg.continuousAt
    have hop1 : IsOpen {ζ | ζ ∈ A ∧ ψ ζ ≠ ψ (-ζ)} := by
      rw [isOpen_iff_mem_nhds]
      rintro ζ ⟨hζ, hne⟩
      have h2 : ∀ᶠ x in 𝓝 ζ, ψ x ≠ ψ (-x) :=
        ((h.hasDerivAt hζ.1).continuousAt.prodMk (hcn ζ hζ)).eventually
          ((isClosed_diagonal (X := ℂ)).isOpen_compl.mem_nhds hne)
      filter_upwards [hAo.mem_nhds hζ, h2] with x hx hx'
      exact ⟨hx, hx'⟩
    have hop2 : IsOpen {ζ | ζ ∈ A ∧ ψ ζ = ψ (-ζ)} := by
      rw [isOpen_iff_mem_nhds]
      rintro ζ ⟨hζ, he⟩
      have hd : deriv (cub lam) (ψ ζ) ≠ 0 := by
        rw [Ne, deriv_cub_eq_zero_iff, not_or]
        exact h.ne_crit hlam hr hr0 hζ.1 hζ.2
      have h1 : HasStrictDerivAt (cub lam) (deriv (cub lam) (ψ ζ)) (ψ ζ) :=
        ((differentiable_cub lam).analyticAt _).hasStrictDerivAt
      let e := (h1.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph (cub lam)
      have he1 : e.source ∈ 𝓝 (ψ ζ) := e.open_source.mem_nhds
        (h1.hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source
      have he2 : e.source ∈ 𝓝 (ψ (-ζ)) := he ▸ he1
      filter_upwards [hAo.mem_nhds hζ, (h.hasDerivAt hζ.1).continuousAt.preimage_mem_nhds he1,
        (hcn ζ hζ).preimage_mem_nhds he2] with x hx hx1 hx2
      refine ⟨hx, e.injOn hx1 hx2 ?_⟩
      change cub lam (ψ x) = cub lam (ψ (-x))
      rw [h.conj _ hx.1, h.conj _ (hnegb x hx.1), neg_sq]
    have hsub : A ⊆ {ζ | ζ ∈ A ∧ ψ ζ ≠ ψ (-ζ)} := by
      refine hAc.subset_left_of_subset_union hop1 hop2 ?_ ?_ ?_
      · rw [Set.disjoint_left]
        rintro x ⟨-, h1⟩ ⟨-, h2⟩
        exact h1 h2
      · intro x hx
        by_cases hxe : ψ x = ψ (-x)
        · exact Or.inr ⟨hx, hxe⟩
        · exact Or.inl ⟨hx, hxe⟩
      · have hm : ((δ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) δ := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          linarith
        have hne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by linarith : δ / 2 ≠ 0)
        have hmA : ((δ / 2 : ℝ) : ℂ) ∈ A := ⟨ball_subset_ball hδr hm, hne⟩
        refine ⟨_, hmA, hmA, fun he => hne ?_⟩
        have h1 := hinj hm (by simpa using hm) he
        exact self_eq_neg.1 h1
    exact fun ζ hζ hζ0 => (hsub ⟨hζ, hζ0⟩).2
  have hsq : ∀ n : ℕ, ∀ ζ₁ ∈ ball (0 : ℂ) r, ∀ ζ₂ ∈ ball (0 : ℂ) r, ψ ζ₁ = ψ ζ₂ →
      ζ₁ ^ 2 ^ n = ζ₂ ^ 2 ^ n → ζ₁ = ζ₂ := by
    intro n
    induction n with
    | zero => intro ζ₁ _ ζ₂ _ _ h2; simpa using h2
    | succ n ih =>
      intro ζ₁ h₁ ζ₂ h₂ he hp
      have h3 : ζ₁ ^ 2 = ζ₂ ^ 2 := by
        refine ih _ (sq_mem_ball hr h₁) _ (sq_mem_ball hr h₂) ?_ ?_
        · rw [← h.conj _ h₁, ← h.conj _ h₂, he]
        · rw [← pow_mul, ← pow_mul, ← pow_succ', hp]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exact h4
      · by_cases h5 : ζ₂ = 0
        · rw [h4, h5, neg_zero]
        · exact absurd (by rw [← he, h4]) (hneg ζ₂ h₂ h5)
  intro ζ₁ h₁ ζ₂ h₂ he
  have hlim : ∀ ζ ∈ ball (0 : ℂ) r, ∀ᶠ n : ℕ in atTop, ζ ^ 2 ^ n ∈ ball (0 : ℂ) δ := by
    intro ζ hζ
    have h1 : ‖ζ‖ < 1 := by rw [mem_ball_zero_iff] at hζ; linarith
    exact ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (ball_mem_nhds _ hδ)
  obtain ⟨n, hn₁, hn₂⟩ := ((hlim ζ₁ h₁).and (hlim ζ₂ h₂)).exists
  refine hsq n ζ₁ h₁ ζ₂ h₂ he (hinj hn₁ hn₂ ?_)
  rw [← h.iterate hr h₁, ← h.iterate hr h₂, he]

end IsInvCoord

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Local existence and uniqueness of the inverse Boettcher coordinate at `0`
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The points of the `z`-plane at which `phiZero lam` is given by the product formula. -/
def nearZero (lam : ℂ) : Set ℂ := {z | (lam, lam * z) ∈ domZero}

theorem isOpen_nearZero (lam : ℂ) : IsOpen (nearZero lam) :=
  isBDomain_zero.isOpen.preimage (by fun_prop : Continuous fun z : ℂ => (lam, lam * z))

theorem zero_mem_nearZero {lam : ℂ} (h : lam ≠ 0) : (0 : ℂ) ∈ nearZero lam := by
  refine ⟨h, ?_, ?_⟩ <;> simp

theorem differentiableOn_phiZero (lam : ℂ) : DifferentiableOn ℂ (phiZero lam) (nearZero lam) :=
  isBDomain_zero.differentiableOn_bCoord (isOpen_nearZero lam) (a := fun _ => lam)
    (w := fun z => lam * z) (differentiableOn_const _) (by fun_prop) fun _ hz => hz

@[simp] theorem phiZero_zero (lam : ℂ) : phiZero lam 0 = 0 := by simp [phiZero, bCoord]

theorem bLog_hZero_zero (lam : ℂ) : bLog 2 hZero lam 0 = 0 := by
  have h1 : ∀ n : ℕ, (bMap 2 hZero lam)^[n] 0 = 0 := fun n =>
    Function.iterate_fixed (by simp [bMap]) n
  simp [bLog, h1, hZero]

theorem hasDerivAt_phiZero {lam : ℂ} (h : lam ≠ 0) : HasDerivAt (phiZero lam) lam 0 := by
  have h1 : DifferentiableOn ℂ (fun z => bLog 2 hZero lam (lam * z)) (nearZero lam) :=
    isBDomain_zero.differentiableOn_bLog (isOpen_nearZero lam) (a := fun _ => lam)
      (w := fun z => lam * z) (differentiableOn_const _) (by fun_prop) fun _ hz => hz
  have h2 := ((h1 0 (zero_mem_nearZero h)).differentiableAt
    ((isOpen_nearZero lam).mem_nhds (zero_mem_nearZero h))).hasDerivAt.cexp
  have h3 : HasDerivAt (fun z : ℂ => lam * z) lam 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul lam
  refine (h3.mul h2).congr_deriv ?_
  simp [bLog_hZero_zero]

/- The inverse Boettcher coordinate inverts `phiZero` near `0`. -/
theorem IsInvCoord.phiZero_comp {lam : ℂ} (hlam : lam ≠ 0) {r : ℝ} (hr0 : 0 < r) {ψ : ℂ → ℂ}
    (h : IsInvCoord lam r ψ) : ∀ᶠ ζ in 𝓝 (0 : ℂ), phiZero lam (ψ ζ) = ζ := by
  have hψ : HasDerivAt ψ lam⁻¹ 0 := h.deriv_zero ▸ h.hasDerivAt (mem_ball_self hr0)
  have hψan : AnalyticAt ℂ ψ 0 := h.diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr0))
  set g : ℂ → ℂ := fun ζ => phiZero lam (ψ ζ) with hg
  have hφan : AnalyticAt ℂ (phiZero lam) (ψ 0) := by
    rw [h.zero]
    exact (differentiableOn_phiZero lam).analyticAt
      ((isOpen_nearZero lam).mem_nhds (zero_mem_nearZero hlam))
  have hgan : AnalyticAt ℂ g 0 := hφan.comp hψan
  have hg0 : g 0 = 0 := by simp [hg, h.zero]
  have hgd : HasDerivAt g 1 0 := by
    have h1 : HasDerivAt (phiZero lam) lam (ψ 0) := by rw [h.zero]; exact hasDerivAt_phiZero hlam
    have h2 := h1.comp (0 : ℂ) hψ
    rwa [mul_inv_cancel₀ hlam] at h2
  -- the quotient `u = g ζ / ζ`
  set u : ℂ → ℂ := dslope g 0 with hu
  have huan : AnalyticAt ℂ u 0 := by
    obtain ⟨p, hp⟩ := hgan
    exact ⟨_, hp.dslope_fslope⟩
  have hu0 : u 0 = 1 := by rw [hu, dslope_same]; exact hgd.deriv
  have hgu : ∀ ζ, g ζ = ζ * u ζ := fun ζ => by
    have := sub_smul_dslope g 0 ζ
    rw [hg0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  -- a logarithm of `u`
  set v : ℂ → ℂ := fun ζ => Complex.log (u ζ) with hv
  have hv0 : v 0 = 0 := by simp [hv, hu0]
  have huc : ContinuousAt u 0 := huan.continuousAt
  have hvc : ContinuousAt v 0 := huc.clog (by rw [hu0]; exact Complex.one_mem_slitPlane)
  have hconj : ∀ᶠ ζ in 𝓝 (0 : ℂ), g (ζ ^ 2) = g ζ ^ 2 := by
    have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ψ ζ ∈ nearZero lam :=
      hψ.continuousAt.eventually ((isOpen_nearZero lam).mem_nhds (by
        rw [h.zero]; exact zero_mem_nearZero hlam))
    filter_upwards [h1, ball_mem_nhds (0 : ℂ) hr0] with ζ h2 h3
    rw [hg]; simp only
    rw [← h.conj ζ h3, phiZero_cub h2]
  have husq : ∀ᶠ ζ in 𝓝 (0 : ℂ), u (ζ ^ 2) = u ζ ^ 2 := by
    filter_upwards [hconj] with ζ h1
    rcases eq_or_ne ζ 0 with rfl | h0
    · simp [hu0]
    · rw [hgu, hgu, mul_pow] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 h0) h1
  have hvsq : ∀ᶠ ζ in 𝓝 (0 : ℂ), v (ζ ^ 2) = 2 * v ζ := by
    have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖v ζ‖ < 1 := by
      have := hvc.norm.eventually (isOpen_Iio.mem_nhds (show ‖v 0‖ ∈ Iio (1 : ℝ) by simp [hv0]))
      exact this
    have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), u ζ ≠ 0 := huc.eventually_ne (by rw [hu0]; exact one_ne_zero)
    filter_upwards [husq, h1, h2] with ζ h3 h4 h5
    simp only [hv] at h4 ⊢
    rw [h3]
    have h6 : u ζ ^ 2 = Complex.exp (2 * Complex.log (u ζ)) := by
      rw [two_mul, Complex.exp_add, Complex.exp_log h5]; ring
    have h7 := (Complex.abs_im_le_norm (Complex.log (u ζ))).trans_lt h4
    rw [abs_lt] at h7
    rw [h6, Complex.log_exp]
    · simp; linarith [Real.pi_gt_three]
    · simp; linarith [Real.pi_gt_three]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hvsq
  have hv00 : ∀ ζ ∈ ball (0 : ℂ) (min δ 1), v ζ = 0 := by
    intro ζ hζ
    have h1 : ∀ n : ℕ, v (ζ ^ 2 ^ n) = 2 ^ n * v ζ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_mul, hball _ (ball_subset_ball (min_le_left _ _)
          (pow_pow_mem_ball two_ne_zero (min_le_right _ _) hζ n)), ih]; ring
    have h2 : Tendsto (fun n : ℕ => v (ζ ^ 2 ^ n)) atTop (𝓝 0) := by
      have h3 : ‖ζ‖ < 1 := by
        rw [mem_ball_zero_iff] at hζ; exact hζ.trans_le (min_le_right _ _)
      have h4 := hvc.tendsto.comp ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h3).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      rwa [hv0] at h4
    have h5 : ∀ n : ℕ, ‖v ζ‖ ≤ ‖v (ζ ^ 2 ^ n)‖ := fun n => by
      rw [h1, norm_mul, norm_pow, Complex.norm_ofNat]
      have := one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)
      nlinarith [norm_nonneg (v ζ)]
    have h6 := ge_of_tendsto' h2.norm h5
    rw [norm_zero] at h6
    exact norm_le_zero_iff.1 h6
  have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), u ζ ≠ 0 := huc.eventually_ne (by rw [hu0]; exact one_ne_zero)
  filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hδ one_pos), h2] with ζ h3 h4
  have h5 := hv00 ζ h3
  have h6 : u ζ = 1 := by rw [← Complex.exp_log h4]; simp only [hv] at h5; rw [h5, Complex.exp_zero]
  change g ζ = ζ
  rw [hgu, h6, mul_one]

/- Two inverse Boettcher coordinates on the same disc agree. -/
theorem IsInvCoord.eqOn {lam : ℂ} (hlam : lam ≠ 0) {r : ℝ} (hr0 : 0 < r) {ψ₁ ψ₂ : ℂ → ℂ}
    (h₁ : IsInvCoord lam r ψ₁) (h₂ : IsInvCoord lam r ψ₂) : EqOn ψ₁ ψ₂ (ball 0 r) := by
  have hstrict : HasStrictDerivAt (phiZero lam) lam 0 := by
    have h1 := ((differentiableOn_phiZero lam).analyticAt
      ((isOpen_nearZero lam).mem_nhds (zero_mem_nearZero hlam))).hasStrictDerivAt
    rwa [(hasDerivAt_phiZero hlam).deriv] at h1
  let e := (hstrict.hasStrictFDerivAt_equiv hlam).toOpenPartialHomeomorph (phiZero lam)
  have he : e.source ∈ 𝓝 (0 : ℂ) := e.open_source.mem_nhds
    (hstrict.hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source
  have hc₁ := (h₁.hasDerivAt (mem_ball_self hr0)).continuousAt
  have hc₂ := (h₂.hasDerivAt (mem_ball_self hr0)).continuousAt
  have hev : ψ₁ =ᶠ[𝓝 0] ψ₂ := by
    filter_upwards [h₁.phiZero_comp hlam hr0, h₂.phiZero_comp hlam hr0,
      hc₁.eventually (by rw [h₁.zero]; exact he), hc₂.eventually (by rw [h₂.zero]; exact he)]
      with ζ a1 a2 a3 a4
    exact e.injOn a3 a4 (a1.trans a2.symm)
  exact (h₁.diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (h₂.diff.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hr0) hev

/- Local existence of the inverse Boettcher coordinate. -/
theorem exists_isInvCoord {lam : ℂ} (hlam : lam ≠ 0) :
    ∃ r ψ, 0 < r ∧ r < 1 ∧ IsInvCoord lam r ψ := by
  have hstrict : HasStrictDerivAt (phiZero lam) lam 0 := by
    have h1 := ((differentiableOn_phiZero lam).analyticAt
      ((isOpen_nearZero lam).mem_nhds (zero_mem_nearZero hlam))).hasStrictDerivAt
    rwa [(hasDerivAt_phiZero hlam).deriv] at h1
  let e := (hstrict.hasStrictFDerivAt_equiv hlam).toOpenPartialHomeomorph (phiZero lam)
  have he : e.source ∈ 𝓝 (0 : ℂ) := e.open_source.mem_nhds
    (hstrict.hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source
  -- a forward-invariant disc in the source
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem he
    ((isOpen_nearZero lam).mem_nhds (zero_mem_nearZero hlam)))
    ((isOpen_trap.preimage (Continuous.prodMk_right lam)).mem_nhds (zero_mem_trap lam)))
  have hinv : ∀ z ∈ ball (0 : ℂ) ε, cub lam z ∈ ball (0 : ℂ) ε := fun z hz => by
    have h1 := norm_cub_le_of_mem_trap (lam := lam) (hsub hz).2
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [norm_nonneg z]
  have hO : IsOpen (ball (0 : ℂ) ε) := isOpen_ball
  have hd : DifferentiableOn ℂ (phiZero lam) (ball 0 ε) :=
    (differentiableOn_phiZero lam).mono fun z hz => (hsub hz).1.2
  have hinj : InjOn (phiZero lam) (ball 0 ε) := e.injOn.mono fun z hz => (hsub hz).1.1
  have himg := Complex.isOpen_image_of_injOn hO hd hinj
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 himg 0 ⟨0, mem_ball_self hε, phiZero_zero lam⟩
  set ψ := Function.invFunOn (phiZero lam) (ball 0 ε) with hψ
  have hψm : ∀ ζ ∈ ball (0 : ℂ) r, ψ ζ ∈ ball (0 : ℂ) ε ∧ phiZero lam (ψ ζ) = ζ := fun ζ hζ =>
    ⟨Function.invFunOn_mem (hrs hζ), Function.invFunOn_eq (hrs hζ)⟩
  have hψl : ∀ z ∈ ball (0 : ℂ) ε, ψ (phiZero lam z) = z := fun z hz =>
    hinj.leftInvOn_invFunOn hz
  have hr' : 0 < min r (1 / 2) := lt_min hr (by norm_num)
  refine ⟨min r (1 / 2), ψ, hr', (min_le_right _ _).trans_lt (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    obtain ⟨h1, h2⟩ := hψm ζ (ball_subset_ball (min_le_left _ _) hζ)
    have h3 := Complex.hasDerivAt_invFunOn hO hd hinj h1
    rw [h2] at h3
    exact h3.differentiableAt.differentiableWithinAt
  · simpa using hψl 0 (mem_ball_self hε)
  · have h3 := Complex.hasDerivAt_invFunOn hO hd hinj (mem_ball_self hε)
    rw [phiZero_zero, (hasDerivAt_phiZero hlam).deriv] at h3
    exact h3.deriv
  · intro ζ hζ
    obtain ⟨h1, h2⟩ := hψm ζ (ball_subset_ball (min_le_left _ _) hζ)
    rw [← hψl _ (hinv _ h1), phiZero_cub (hsub h1).1.2, h2]

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
