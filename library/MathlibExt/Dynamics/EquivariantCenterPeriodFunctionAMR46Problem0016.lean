/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periods of an equivariant center

The minimal period decreases strictly for nested orbits in the period annulus of
`ż = i z + (z z̄) ^ n z ^ (k + 1)` with positive integers `n` and `k`. The proof uses a
first integral to order the orbits and a comparison of the inverse branches of the
oscillator's energy coordinate to order their periods.

See A. Gasull and D. Rojas, Monotonous period function for equivariant differential
equations with homogeneous nonlinearities, Mediterr. J. Math. 22 (2025), article 112,
arXiv:2411.12408, Theorem A.


## Attribution
arXiv:2012.02524, Problem 16. UnsolvedMath record UM-04700016 (`AMR-046-0016`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
Theorem A also gives the limits `2π` at the center and `2(k + n)π/(k + 2n)` at the boundary of the period annulus (Gasull–Rojas, Theorem A; the Lean theorem proves strict monotonicity).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

/-- The vector field `F(z) = i z + (z z̄) ^ n z ^ (k + 1)` on `ℂ`. -/
noncomputable def field (n k : ℕ) (z : ℂ) : ℂ :=
  Complex.I * z + (z * starRingEnd ℂ z) ^ n * z ^ (k + 1)

/-- `x` is a solution of `ż = F(z)` defined for all real times. -/
def IsSolution (n k : ℕ) (x : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt x (field n k (x t)) t

/-- `z` lies on a periodic orbit of minimal period `T`: a solution through `z` at time `0` returns
to `z` at time `T > 0` and not before. -/
def HasPeriod (n k : ℕ) (z : ℂ) (T : ℝ) : Prop :=
  0 < T ∧ ∃ x, IsSolution n k x ∧ x 0 = z ∧ x T = z ∧ ∀ s ∈ Set.Ioo 0 T, x s ≠ z

/-- The orbit of `z`: the points of the solutions through `z`. -/
def orbit (n k : ℕ) (z : ℂ) : Set ℂ :=
  {w | ∃ x, IsSolution n k x ∧ x 0 = z ∧ ∃ t, x t = w}

/-- The period annulus of the center `0`: the points other than `0` in the connected component of
`0` in the set made of `0` and the points on periodic orbits. -/
noncomputable def periodAnnulus (n k : ℕ) : Set ℂ :=
  connectedComponentIn {z | z = 0 ∨ ∃ T, HasPeriod n k z T} 0 \ {0}

/-- Gasull's question, with a positive answer: for all positive integers `n, k` the period function
of the period annulus of the origin of `ż = i z + (z z̄) ^ n z ^ (k + 1)` is monotonically
decreasing: if the orbit of `z₁` lies inside the orbit of `z₂` (in the component of its complement
containing the center), then the period of `z₂` is smaller than that of `z₁`. -/
def periodFunctionDecreasing : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → ∀ (z₁ z₂ : ℂ) (T₁ T₂ : ℝ), z₁ ∈ periodAnnulus n k →
    z₂ ∈ periodAnnulus n k → z₁ ∈ connectedComponentIn (orbit n k z₂)ᶜ 0 →
      HasPeriod n k z₁ T₁ → HasPeriod n k z₂ T₂ → T₂ < T₁

open Complex Set
open scoped ComplexConjugate Topology

private noncomputable def wave (n k : ℕ) (z : ℂ) : ℂ :=
  (normSq z : ℂ) ^ n * z ^ k

private lemma wave_continuous (n k : ℕ) : Continuous (wave n k) := by
  unfold wave
  fun_prop

private lemma field_eq (n k : ℕ) (z : ℂ) :
    field n k z = (I + wave n k z) * z := by
  change I * z + (z * conj z) ^ n * z ^ (k + 1) = _
  rw [Complex.mul_conj, pow_succ, wave]
  ring

private lemma re_part {x : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hx : HasDerivAt x v t) : HasDerivAt (fun s => (x s).re) v.re t := by
  simpa only [reCLM_apply, Function.comp_apply] using! reCLM.hasFDerivAt.comp_hasDerivAt t hx

private lemma im_part {x : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hx : HasDerivAt x v t) : HasDerivAt (fun s => (x s).im) v.im t := by
  simpa only [imCLM_apply, Function.comp_apply] using! imCLM.hasFDerivAt.comp_hasDerivAt t hx

private lemma hasDerivAt_normSq_mul {x : ℝ → ℂ} {a : ℂ} {t : ℝ}
    (hx : HasDerivAt x (a * x t) t) :
    HasDerivAt (fun s => normSq (x s)) (2 * a.re * normSq (x t)) t := by
  convert ((re_part hx).fun_pow 2).add ((im_part hx).fun_pow 2) using 1
  · funext s
    simp [Complex.normSq, Pi.add_apply, pow_two]
  · simp [normSq, Complex.mul_re, Complex.mul_im]
    ring

private lemma hasDerivAt_pow_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {x : ℝ → A} {a : A} {t : ℝ} (hx : HasDerivAt x (a * x t) t) (m : ℕ) :
    HasDerivAt (fun s => x s ^ m) (m * a * x t ^ m) t := by
  convert hx.fun_pow m using 1
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one, pow_succ]
    ring

private lemma solution_linear {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x)
    (t : ℝ) : HasDerivAt x ((I + wave n k (x t)) * x t) t := by
  simpa only [field_eq] using hx t

private lemma wave_deriv {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x)
    (t : ℝ) :
    HasDerivAt (fun s => wave n k (x s))
      ((↑((2 * (n : ℝ) + k) * (wave n k (x t)).re) +
        ↑((k : ℝ) * (1 + (wave n k (x t)).im)) * I) * wave n k (x t)) t := by
  have hn := (hasDerivAt_pow_mul (hasDerivAt_normSq_mul (solution_linear hx t)) n).ofReal_comp
  have hk := hasDerivAt_pow_mul (solution_linear hx t) k
  convert hn.mul hk using 1
  · funext s
    simp only [wave, Pi.mul_apply, ofReal_pow]
  · generalize hw : wave n k (x t) = w at *
    have hform : I + w = (w.re : ℂ) + ↑(1 + w.im) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hform]
    push_cast
    simp only [add_re, ofReal_re, mul_re, one_re, I_re, mul_zero, add_im, one_im, ofReal_im,
      add_zero, I_im, mul_one, sub_self]
    rw [← hw]
    unfold wave
    ring

private lemma same_of_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t, HasDerivAt f 0 t) (a b : ℝ) : f a = f b := by
  have heq := isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := f b)) (fun t _ => by rw [(hf t).deriv, deriv_const])
    (mem_univ b) rfl
  exact heq (mem_univ a)

private lemma primitive_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun s => ∫ u in a..s, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma complex_solution_eq {f c : ℝ → ℂ} (hc : Continuous c)
    (hf : ∀ t, HasDerivAt f (c t * f t) t) (a t : ℝ) :
    f t = Complex.exp (∫ s in a..t, c s) * f a := by
  let P : ℝ → ℂ := fun t => ∫ s in a..t, c s
  have hprod (s : ℝ) :
      HasDerivAt (fun u => Complex.exp (-P u) * f u) 0 s := by
    convert ((primitive_deriv hc a s).neg.cexp.mul (hf s)) using 1
    ring
  have h := same_of_deriv_zero hprod t a
  have ha : P a = 0 := intervalIntegral.integral_same
  rw [ha, neg_zero, Complex.exp_zero, one_mul] at h
  calc
    f t = Complex.exp (P t) * (Complex.exp (-P t) * f t) := by
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = _ := by rw [h]

private noncomputable def height (n k : ℕ) (z : ℂ) : ℝ :=
  (k : ℝ) + 2 * ((n : ℝ) + k) * (wave n k z).im

private lemma height_deriv {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x)
    (t : ℝ) :
    HasDerivAt (fun s => height n k (x s))
      ((2 * ((n : ℝ) + k) * (wave n k (x t)).re) * height n k (x t)) t := by
  let w := wave n k (x t)
  have hi : ((↑((2 * (n : ℝ) + k) * w.re) +
        ↑((k : ℝ) * (1 + w.im)) * I) * w).im =
      w.re * height n k (x t) := by
    have he : height n k (x t) = (k : ℝ) + 2 * ((n : ℝ) + k) * w.im := rfl
    rw [he]
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re]
    ring
  have h := im_part (wave_deriv hx t)
  change HasDerivAt _ ((↑((2 * (n : ℝ) + k) * w.re) +
        ↑((k : ℝ) * (1 + w.im)) * I) * w).im t at h
  rw [hi] at h
  convert (h.const_mul (2 * ((n : ℝ) + k))).const_add (k : ℝ) using 1
  · rfl
  · exact mul_assoc _ _ _

private lemma real_solution_eq {f c : ℝ → ℝ} (hc : Continuous c)
    (hf : ∀ t, HasDerivAt f (c t * f t) t) (a t : ℝ) :
    f t = Real.exp (∫ s in a..t, c s) * f a := by
  let P : ℝ → ℝ := fun t => ∫ s in a..t, c s
  have hprod (s : ℝ) :
      HasDerivAt (fun u => Real.exp (-P u) * f u) 0 s := by
    convert ((primitive_deriv hc a s).neg.exp.mul (hf s)) using 1
    ring
  have h := same_of_deriv_zero hprod t a
  have ha : P a = 0 := intervalIntegral.integral_same
  rw [ha, neg_zero, Real.exp_zero, one_mul] at h
  calc
    f t = Real.exp (P t) * (Real.exp (-P t) * f t) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = _ := by rw [h]

-- At height zero, the real part of the transformed trajectory increases strictly.
private lemma on_height_zero_no_period {n k : ℕ} (hk : 0 < k) {z : ℂ} {T : ℝ}
    (hz : height n k z = 0) (hT : HasPeriod n k z T) : False := by
  rcases hT with ⟨hT, x, hx, hx₀, hxT, _⟩
  have hxcont : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hc : Continuous (fun t => 2 * ((n : ℝ) + k) * (wave n k (x t)).re) :=
    continuous_const.mul (continuous_re.comp ((wave_continuous n k).comp hxcont))
  have hh (t : ℝ) : height n k (x t) = 0 := by
    rw [real_solution_eq hc (height_deriv hx) 0 t, hx₀, hz, mul_zero]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < 2 * ((n : ℝ) + k) := by positivity
  have hderiv (t : ℝ) : 0 < deriv (fun s => (wave n k (x s)).re) t := by
    rw [(re_part (wave_deriv hx t)).deriv]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add]
    have hv : -1 < (wave n k (x t)).im ∧ (wave n k (x t)).im < 0 := by
      have hv' := hh t
      unfold height at hv'
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (le_of_lt hk')]
    have hneg : (k : ℝ) * (1 + (wave n k (x t)).im) * (wave n k (x t)).im < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hk' (by linarith)) hv.2
    linarith [mul_nonneg (show 0 ≤ 2 * (n : ℝ) + k by positivity)
      (sq_nonneg (wave n k (x t)).re)]
  have hlt := strictMono_of_deriv_pos hderiv hT
  rw [hx₀, hxT] at hlt
  exact (lt_irrefl _) hlt

private lemma height_pos_of_mem_annulus {n k : ℕ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ periodAnnulus n k) : 0 < height n k z := by
  let A := {w : ℂ | w = 0 ∨ ∃ T, HasPeriod n k w T}
  have h₀ : 0 ∈ connectedComponentIn A 0 :=
    mem_connectedComponentIn (Or.inl rfl)
  have hheight₀ : height n k 0 = k := by
    simp [height, wave, zero_pow (Nat.ne_of_gt hk)]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  by_contra! hle
  have hc : Continuous (height n k) :=
    continuous_const.add (continuous_const.mul (continuous_im.comp (wave_continuous n k)))
  obtain ⟨w, hw, he⟩ := isPreconnected_connectedComponentIn.intermediate_value hz.1 h₀
    hc.continuousOn ⟨hle, by rw [hheight₀]; exact hk'.le⟩
  rcases connectedComponentIn_subset A 0 hw with he₀ | ⟨T, hT⟩
  · exact hk'.ne' (hheight₀.symm.trans (he₀ ▸ he))
  · exact on_height_zero_no_period hk he hT

-- The oscillator coordinate maps the positive half-line onto the whole real line.
private noncomputable def energyCoordinate (q s : ℝ) : ℝ :=
  s - s ^ (-q)

private lemma energyCoordinate_strictMono {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (energyCoordinate q) (Ioi 0) := by
  intro a ha b hb hab
  have hp : b ^ (-q) < a ^ (-q) :=
    Real.rpow_lt_rpow_of_neg ha hab (neg_lt_zero.mpr hq)
  unfold energyCoordinate
  linarith

private lemma energyCoordinate_surj {q : ℝ} (hq : 0 < q) (u : ℝ) :
    ∃ s : ℝ, 0 < s ∧ energyCoordinate q s = u := by
  let a : ℝ := (1 + max (-u) 0) ^ (-q)⁻¹
  let b : ℝ := 1 + max u 0
  have ha' : 0 < 1 + max (-u) 0 := by positivity
  have ha : 0 < a := Real.rpow_pos_of_pos ha' _
  have ha₁ : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [le_max_right (-u) 0]) (inv_nonpos.mpr (neg_nonpos.mpr hq.le))
  have hb₁ : 1 ≤ b := by dsimp [b]; linarith [le_max_right u 0]
  have haeb : a ≤ b := ha₁.trans hb₁
  have hu' : a ^ (-q) = 1 + max (-u) 0 := by
    dsimp [a]
    rw [← Real.rpow_mul ha'.le, inv_mul_cancel₀ (neg_ne_zero.mpr hq.ne'), Real.rpow_one]
  have he₁ : energyCoordinate q a ≤ u := by
    unfold energyCoordinate
    rw [hu']
    linarith [le_max_left (-u) 0]
  have he₂ : u ≤ energyCoordinate q b := by
    unfold energyCoordinate
    have hp : b ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb₁ (neg_nonpos.mpr hq.le)
    dsimp [b] at hp ⊢
    linarith [le_max_left u 0]
  have hcon : ContinuousOn (energyCoordinate q) (Icc a b) := by
    apply continuousOn_id.sub
    intro s hs
    exact (Real.hasDerivAt_rpow_const (p := -q)
      (Or.inl (ha.trans_le hs.1).ne')).continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ :=
    intermediate_value_Icc haeb hcon (show u ∈ Icc _ _ from ⟨he₁, he₂⟩)
  exact ⟨s, ha.trans_le hs.1, he⟩

private noncomputable def radiusProfile (q : ℝ) (hq : 0 < q) (u : ℝ) : ℝ :=
  (energyCoordinate_surj hq u).choose

private lemma radiusProfile_pos {q : ℝ} (hq : 0 < q) (u : ℝ) :
    0 < radiusProfile q hq u :=
  (energyCoordinate_surj hq u).choose_spec.1

private lemma energyCoordinate_profile {q : ℝ} (hq : 0 < q) (u : ℝ) :
    energyCoordinate q (radiusProfile q hq u) = u :=
  (energyCoordinate_surj hq u).choose_spec.2

private lemma radiusProfile_eq {q : ℝ} (hq : 0 < q) {s u : ℝ}
    (hs : 0 < s) (he : energyCoordinate q s = u) : radiusProfile q hq u = s :=
  (energyCoordinate_strictMono hq).injOn (radiusProfile_pos hq u) hs
    ((energyCoordinate_profile hq u).trans he.symm)

private lemma radiusProfile_strictMono {q : ℝ} (hq : 0 < q) :
    StrictMono (radiusProfile q hq) := by
  intro a b hab
  by_contra! h
  have h' := (energyCoordinate_strictMono hq).monotoneOn
    (radiusProfile_pos hq b) (radiusProfile_pos hq a) h
  rw [energyCoordinate_profile, energyCoordinate_profile] at h'
  exact hab.not_ge h'

private lemma radiusProfile_continuous {q : ℝ} (hq : 0 < q) :
    Continuous (radiusProfile q hq) := by
  have hsurj : Function.Surjective
      (fun u : ℝ => (⟨radiusProfile q hq u, radiusProfile_pos hq u⟩ : Ioi (0 : ℝ))) := by
    intro s
    use energyCoordinate q s
    exact Subtype.ext (radiusProfile_eq hq s.property rfl)
  let e : ℝ ≃o Ioi (0 : ℝ) :=
    StrictMono.orderIsoOfSurjective
      (f := fun u => ⟨radiusProfile q hq u, radiusProfile_pos hq u⟩)
      (radiusProfile_strictMono hq) hsurj
  exact continuous_subtype_val.comp e.continuous

private noncomputable def inverseSpeed (q s : ℝ) : ℝ :=
  (1 + q * s ^ (-q - 1))⁻¹

private lemma radiusProfile_deriv {q : ℝ} (hq : 0 < q) (u : ℝ) :
    HasDerivAt (radiusProfile q hq) (inverseSpeed q (radiusProfile q hq u)) u := by
  let s := radiusProfile q hq u
  have hs : 0 < s := radiusProfile_pos hq u
  have hd : HasDerivAt (energyCoordinate q) (1 + q * s ^ (-q - 1)) s := by
    convert (hasDerivAt_id s).sub
      (Real.hasDerivAt_rpow_const (p := -q) (Or.inl hs.ne')) using 1
    · rfl
    · ring
  exact HasDerivAt.of_local_left_inverse (radiusProfile_continuous hq).continuousAt
    hd (ne_of_gt (by positivity)) (Filter.Eventually.of_forall (energyCoordinate_profile hq))

private noncomputable def flowPrimitive (n k : ℕ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in 0..t, I + wave n k (x u)

private lemma flowPrimitive_deriv {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x) (t : ℝ) :
    HasDerivAt (flowPrimitive n k x) (I + wave n k (x t)) t :=
  primitive_deriv (continuous_const.add ((wave_continuous n k).comp
    (continuous_iff_continuousAt.mpr fun u => (hx u).continuousAt))) 0 t

private lemma solution_eq_exp {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x) (t : ℝ) :
    x t = Complex.exp (flowPrimitive n k x t) * x 0 :=
  complex_solution_eq (continuous_const.add ((wave_continuous n k).comp
    (continuous_iff_continuousAt.mpr fun u => (hx u).continuousAt))) (solution_linear hx) 0 t

private noncomputable def phase (n k : ℕ) (x : ℝ → ℂ) (t : ℝ) : ℝ :=
  arg (x 0) + (flowPrimitive n k x t).im

private lemma phase_deriv {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x) (t : ℝ) :
    HasDerivAt (phase n k x) (1 + (wave n k (x t)).im) t := by
  have h := (im_part (flowPrimitive_deriv hx t)).const_add (arg (x 0))
  rw [Complex.add_im, Complex.I_im] at h
  exact h

private noncomputable def direction (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

private lemma solution_polar {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x) (t : ℝ) :
    x t = (‖x t‖ : ℂ) * direction (phase n k x t) := by
  have hn : ‖x t‖ = Real.exp (flowPrimitive n k x t).re * ‖x 0‖ := by
    rw [solution_eq_exp hx t, norm_mul, Complex.norm_exp]
  have he (w : ℂ) : Complex.exp w =
      (Real.exp w.re : ℂ) * direction w.im := by
    rw [direction, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have harg : (‖x 0‖ : ℂ) * direction (arg (x 0)) = x 0 :=
    Complex.norm_mul_exp_arg_mul_I _
  calc
    x t = Complex.exp (flowPrimitive n k x t) * x 0 := solution_eq_exp hx t
    _ = (Real.exp (flowPrimitive n k x t).re : ℂ) * direction (flowPrimitive n k x t).im *
        ((‖x 0‖ : ℂ) * direction (arg (x 0))) := by rw [he, harg]
    _ = (‖x t‖ : ℂ) * direction (phase n k x t) := by
      rw [hn, phase]
      unfold direction
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
      ring

private lemma height_flow {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x) (t : ℝ) :
    height n k (x t) =
      Real.exp (2 * ((n : ℝ) + k) * (flowPrimitive n k x t).re) * height n k (x 0) := by
  let d : ℝ := 2 * ((n : ℝ) + k)
  let P : ℝ → ℝ := fun t => d * (flowPrimitive n k x t).re
  have hP (s : ℝ) : HasDerivAt P (d * (wave n k (x s)).re) s := by
    simpa only [Complex.add_re, Complex.I_re, zero_add] using
      (re_part (flowPrimitive_deriv hx s)).const_mul d
  have hcont : Continuous (fun s => d * (wave n k (x s)).re) :=
    continuous_const.mul (continuous_re.comp ((wave_continuous n k).comp
      (continuous_iff_continuousAt.mpr fun u => (hx u).continuousAt)))
  have heq : (∫ s in 0..t, d * (wave n k (x s)).re) = P t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hP s)
      (hcont.intervalIntegrable _ _)]
    simp [P, flowPrimitive]
  rw [real_solution_eq hcont (height_deriv hx) 0 t, heq]

private noncomputable def level (n k : ℕ) (z : ℂ) : ℝ :=
  ‖z‖ ^ (2 * (n + k)) / height n k z

-- The numerator and denominator of the level acquire the same factor along a solution.
private lemma level_flow {n k : ℕ} {x : ℝ → ℂ} (hx : IsSolution n k x) (t : ℝ) :
    level n k (x t) = level n k (x 0) := by
  have hn : ‖x t‖ = Real.exp (flowPrimitive n k x t).re * ‖x 0‖ := by
    rw [solution_eq_exp hx t, norm_mul, Complex.norm_exp]
  have hd : (Real.exp (flowPrimitive n k x t).re) ^ (2 * (n + k)) =
      Real.exp (2 * ((n : ℝ) + k) * (flowPrimitive n k x t).re) := by
    rw [← Real.exp_nat_mul]
    push_cast
    rfl
  unfold level
  rw [height_flow hx t, hn, mul_pow, hd, mul_div_mul_left _ _ (Real.exp_pos _).ne']

private lemma phase_strictMono {n k : ℕ} (hk : 0 < k) {x : ℝ → ℂ} (hx : IsSolution n k x)
    (h : 0 < height n k (x 0)) : StrictMono (phase n k x) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(phase_deriv hx t).deriv]
  have hh : 0 < height n k (x t) := by
    rw [height_flow hx t]
    exact mul_pos (Real.exp_pos _) h
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold height at hh
  by_contra! hneg
  nlinarith [mul_nonneg (show 0 ≤ 2 * ((n : ℝ) + k) by positivity)
    (show 0 ≤ -(1 + (wave n k (x t)).im) by linarith)]

private lemma strictMonoOn_positive_of_deriv {f d : ℝ → ℝ}
    (hf : ∀ x > 0, HasDerivAt f (d x) x) (hd : ∀ x > 0, 0 < d x) :
    StrictMonoOn f (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  rw [(hf x hx).deriv]
  exact hd x hx

private lemma mul_id_deriv (a x : ℝ) : HasDerivAt (fun t => a * t) a x := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul a

private lemma tanh_deriv (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := (Real.cosh_pos x).ne'
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have he : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [he]
  convert hd using 1
  rw [← sq (Real.cosh x), ← sq (Real.sinh x), Real.cosh_sq_sub_sinh_sq]
  field_simp [hc]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

private lemma tanh_strictMono : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(tanh_deriv x).deriv]
  linarith [Real.tanh_sq_lt_one x]

private lemma sinh_cosh_gt {x : ℝ} (hx : 0 < x) : x < Real.sinh x * Real.cosh x := by
  let f : ℝ → ℝ := fun x => Real.sinh x * Real.cosh x - x
  have hd (x : ℝ) : HasDerivAt f (Real.cosh x * Real.cosh x +
      Real.sinh x * Real.sinh x - 1) x :=
    ((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).sub (hasDerivAt_id x)
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    rw [(hd x).deriv]
    have := Real.cosh_sq_sub_sinh_sq x
    nlinarith [sq_pos_of_ne_zero (Real.sinh_pos_iff.mpr hx).ne']
  have hh := hm (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx
  simpa [f] using hh

private lemma sinh_ratio_strictAnti {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    StrictAntiOn (fun u => Real.sinh (q * u) / Real.sinh u) (Ioi 0) := by
  let f : ℝ → ℝ := fun u => u * (Real.cosh u / Real.sinh u)
  have hm : StrictMonoOn f (Ioi 0) := by
    apply strictMonoOn_positive_of_deriv (d := fun u =>
      Real.cosh u / Real.sinh u - u / Real.sinh u ^ 2)
    · intro u hu
      have h := (Real.sinh_pos_iff.mpr hu).ne'
      convert (hasDerivAt_id u).mul
        ((Real.hasDerivAt_cosh u).div (Real.hasDerivAt_sinh u) h) using 1
      · rfl
      · dsimp
        field_simp
        nlinarith [Real.cosh_sq_sub_sinh_sq u]
    · intro u hu
      have h := Real.sinh_pos_iff.mpr hu
      field_simp
      nlinarith [sinh_cosh_gt hu]
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · have hcf : Continuous (fun u => Real.sinh (q * u)) :=
      Real.continuous_sinh.comp (continuous_const.mul continuous_id)
    exact hcf.continuousOn.div Real.continuous_sinh.continuousOn
      (fun _ h => (Real.sinh_pos_iff.mpr h).ne')
  · rw [interior_Ioi]
    intro u hu
    have hu' : 0 < u := hu
    have hsu := Real.sinh_pos_iff.mpr hu'
    have hqu := mul_pos hq hu'
    have hsqu := Real.sinh_pos_iff.mpr hqu
    have hl := hm hqu hu (by nlinarith)
    have hN : (q * Real.cosh (q * u)) * Real.sinh u <
        Real.sinh (q * u) * Real.cosh u := by
      change q * u * (Real.cosh (q * u) / Real.sinh (q * u)) <
        u * (Real.cosh u / Real.sinh u) at hl
      simp only [← mul_div_assoc] at hl
      rw [div_lt_div_iff₀ hsqu hsu] at hl
      apply (mul_lt_mul_iff_of_pos_left hu').mp
      nlinarith only [hl]
    have hder : HasDerivAt (fun u => Real.sinh (q * u) / Real.sinh u)
        ((Real.cosh (q * u) * q * Real.sinh u - Real.sinh (q * u) * Real.cosh u) /
          Real.sinh u ^ 2) u :=
      ((Real.hasDerivAt_sinh (q * u)).comp u (mul_id_deriv q u)).div
        (Real.hasDerivAt_sinh u) hsu.ne'
    rw [hder.deriv, mul_comm (Real.cosh (q * u)) q]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hN) (sq_pos_of_pos hsu)

private lemma sinh_ratio_lt {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {u : ℝ} (hu : 0 < u) :
    Real.sinh (q * u) < q * Real.sinh u := by
  let g : ℝ → ℝ := fun u => q * Real.sinh u - Real.sinh (q * u)
  have hd (u : ℝ) : HasDerivAt g (q * Real.cosh u - Real.cosh (q * u) * q) u :=
    ((Real.hasDerivAt_sinh u).const_mul q).sub
      ((Real.hasDerivAt_sinh (q * u)).comp u (mul_id_deriv q u))
  have hm : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro u hu
    rw [(hd u).deriv, mul_comm (Real.cosh (q * u)), ← mul_sub]
    exact mul_pos hq (sub_pos.mpr
      (Real.cosh_strictMonoOn (mul_nonneg hq.le (le_of_lt hu)) (le_of_lt hu) (by
        exact mul_lt_of_lt_one_left hu hq₁)))
  have hh := hm (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu
  simpa [g, sub_pos] using hh

private noncomputable def branchDifference (q u : ℝ) : ℝ :=
  Real.tanh u - q * Real.tanh (q * u)

private noncomputable def branchDenom (q u : ℝ) : ℝ :=
  (1 + q) ^ 2 - branchDifference q u ^ 2

private lemma branchDifference_bounds {q u : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hu : 0 < u) : 0 < branchDifference q u ∧ branchDifference q u < 1 := by
  have hv : 0 < Real.tanh (q * u) := by
    rw [← Real.tanh_zero]
    exact tanh_strictMono (mul_pos hq hu)
  have hvy := tanh_strictMono (show q * u < u by nlinarith)
  have hqv : q * Real.tanh (q * u) < Real.tanh (q * u) := by nlinarith
  unfold branchDifference
  constructor <;> linarith [Real.tanh_lt_one u, mul_pos hq hv]

private lemma branchDenom_lower {q u : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hu : 0 < u) :
    2 * q ≤ branchDenom q u := by
  obtain ⟨hL, hR⟩ := branchDifference_bounds hq hq₁ hu
  have := mul_nonneg (sub_nonneg.mpr hR.le) (show 0 ≤ 1 + branchDifference q u by linarith)
  unfold branchDenom
  nlinarith [sq_nonneg q]

-- The logarithm of the positive factor in the comparison of the inverse branches.
private noncomputable def comparisonLog (q u : ℝ) : ℝ :=
  ((1 - q) / (1 + q)) * (Real.log (Real.cosh (q * u)) - Real.log (Real.cosh u)) +
  Real.log (Real.sinh ((1 + q) * u)) - 2 * Real.log (Real.cosh (q * u)) -
  Real.log (branchDenom q u)

private lemma comparisonLog_strictMono {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    StrictMonoOn (comparisonLog q) (Ioi 0) := by
  let a := (1 - q) / (1 + q)
  have ha : 0 < a := div_pos (sub_pos.mpr hq₁) (by positivity)
  let d := fun u => a * (q * Real.tanh (q * u) - Real.tanh u) +
    (1 + q) * (Real.cosh ((1 + q) * u) / Real.sinh ((1 + q) * u)) -
    2 * q * Real.tanh (q * u) +
    2 * branchDifference q u *
      (1 - Real.tanh u ^ 2 - q ^ 2 * (1 - Real.tanh (q * u) ^ 2)) / branchDenom q u
  apply strictMonoOn_positive_of_deriv (d := d)
  · intro u hu
    have hs := Real.sinh_pos_iff.mpr (show 0 < (1 + q) * u by positivity)
    have hD : 0 < branchDenom q u := (by positivity : 0 < 2 * q).trans_le
      (branchDenom_lower hq hq₁ hu)
    have hcosh (b : ℝ) : HasDerivAt (fun u => Real.log (Real.cosh (b * u)))
        (b * Real.tanh (b * u)) u := by
      convert (((Real.hasDerivAt_cosh (b * u)).comp u
        (mul_id_deriv b u)).log (Real.cosh_pos _).ne') using 1
      · rfl
      · rw [Real.tanh_eq_sinh_div_cosh]
        change b * (Real.sinh (b * u) / Real.cosh (b * u)) =
          Real.sinh (b * u) * b / Real.cosh (b * u)
        ring
    have hcosh₁ : HasDerivAt (fun u => Real.log (Real.cosh u)) (Real.tanh u) u := by
      simpa only [one_mul] using hcosh 1
    have hSinh : HasDerivAt (fun u => Real.log (Real.sinh ((1 + q) * u)))
        (Real.cosh ((1 + q) * u) * (1 + q) / Real.sinh ((1 + q) * u)) u :=
      ((Real.hasDerivAt_sinh ((1 + q) * u)).comp u
        (mul_id_deriv (1 + q) u)).log hs.ne'
    have hE (v : ℝ) :
        HasDerivAt (branchDifference q)
          (1 - Real.tanh v ^ 2 - q ^ 2 * (1 - Real.tanh (q * v) ^ 2)) v := by
      convert (tanh_deriv v).sub (((tanh_deriv (q * v)).comp v
        (mul_id_deriv q v)).const_mul q) using 1
      · rfl
      · ring
    have hDen : HasDerivAt (branchDenom q)
        (-(2 * branchDifference q u *
          (1 - Real.tanh u ^ 2 - q ^ 2 * (1 - Real.tanh (q * u) ^ 2)))) u := by
      convert ((hE u).fun_pow 2).const_sub ((1 + q) ^ 2) using 1
      · rfl
      · simp
    convert ((((hcosh q).sub hcosh₁).const_mul a).add hSinh).sub
      ((hcosh q).const_mul 2) |>.sub (hDen.log hD.ne') using 1
    · rfl
    · dsimp only [d]
      ring
  · intro u hu
    let y := Real.tanh u
    let v := Real.tanh (q * u)
    have hy : y < 1 := Real.tanh_lt_one u
    have hv : 0 < v := by
      dsimp [v]
      rw [← Real.tanh_zero]
      exact tanh_strictMono (mul_pos hq hu)
    have hv₁ : v < 1 := Real.tanh_lt_one _
    have hyv : 0 ≤ 1 - y ^ 2 := sub_nonneg.mpr (Real.tanh_sq_lt_one u).le
    have hvv : 0 ≤ 1 - v ^ 2 := sub_nonneg.mpr (Real.tanh_sq_lt_one _).le
    obtain ⟨hE₀, hE₁⟩ := branchDifference_bounds hq hq₁ hu
    have hD := branchDenom_lower hq hq₁ hu
    have hD₀ : 0 < branchDenom q u := (by positivity : 0 < 2 * q).trans_le hD
    have h₁ : 2 * branchDifference q u * q ≤ branchDenom q u := by
      calc
        _ ≤ 2 * 1 * q := by gcongr
        _ ≤ _ := by simpa using hD
    have h₂ : -(q * (1 - v ^ 2)) ≤
        2 * branchDifference q u * (1 - y ^ 2 - q ^ 2 * (1 - v ^ 2)) /
          branchDenom q u := by
      apply (le_div_iff₀ hD₀).mpr
      have h := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hq.le hvv)
      have hh := mul_nonneg (show 0 ≤ 2 * branchDifference q u by positivity) hyv
      linarith only [h, hh]
    have h₃ : -(2 * q * (1 - v)) ≤ -(q * (1 - v ^ 2)) := by
      have h := mul_nonneg hq.le (sq_nonneg (1 - v))
      linarith only [h]
    have h₄ : 1 ≤ Real.cosh ((1 + q) * u) / Real.sinh ((1 + q) * u) :=
      (le_div_iff₀ (Real.sinh_pos_iff.mpr (by positivity))).mpr (by
        simpa using (Real.sinh_lt_cosh (x := (1 + q) * u)).le)
    have ha' : (1 - q) - a = q * a := by dsimp [a]; field_simp; ring
    have hpos : 0 < q * a * (1 + v) := by positivity
    have hy' := mul_le_mul_of_nonneg_left hy.le ha.le
    have hc := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1 + q by positivity)
    change 0 < a * (q * v - y) +
      (1 + q) * (Real.cosh ((1 + q) * u) / Real.sinh ((1 + q) * u)) -
      2 * q * v + 2 * branchDifference q u *
        (1 - y ^ 2 - q ^ 2 * (1 - v ^ 2)) / branchDenom q u
    linarith only [ha', hpos, hy', hc, h₃.trans h₂]

private noncomputable def comparisonFactor (q u : ℝ) : ℝ :=
  1 - Real.sinh (q * (2 * u)) / (q * Real.sinh (2 * u))

private lemma comparisonFactor_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {u : ℝ}
    (hu : 0 < u) : 0 < comparisonFactor q u := by
  unfold comparisonFactor
  apply sub_pos.mpr
  exact (div_lt_one (mul_pos hq (Real.sinh_pos_iff.mpr (by positivity)))).mpr
    (sinh_ratio_lt hq hq₁ (by positivity))

private lemma comparisonFactor_strictMono {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    StrictMonoOn (comparisonFactor q) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < 2 * a := mul_pos (by norm_num) ha
  have hb' : 0 < 2 * b := mul_pos (by norm_num) hb
  have h := sinh_ratio_strictAnti hq hq₁ ha' hb' (by linarith : 2 * a < 2 * b)
  unfold comparisonFactor
  simpa only [div_div, mul_comm (Real.sinh (2 * a)), mul_comm (Real.sinh (2 * b))] using
    sub_lt_sub_left (div_lt_div_of_pos_right h hq) 1

private noncomputable def exponentRatio (n k : ℕ) : ℝ :=
  (k : ℝ) / (2 * (n : ℝ) + k)

private lemma exponentRatio_pos {n k : ℕ} (hk : 0 < k) : 0 < exponentRatio n k := by
  unfold exponentRatio
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  positivity

private lemma exponentRatio_lt_one {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    exponentRatio n k < 1 := by
  unfold exponentRatio
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  exact (div_lt_one (by positivity)).mpr (by linarith)

private noncomputable def scaledRadius (n k : ℕ) (z : ℂ) : ℝ :=
  (height n k z / (k : ℝ)) ^ (-(1 + exponentRatio n k)⁻¹)

private noncomputable def amplitude (n k : ℕ) (z : ℂ) : ℝ :=
  ((k : ℝ) * level n k z) ^ (1 + exponentRatio n k)⁻¹ *
    ((1 + exponentRatio n k) / exponentRatio n k)

private lemma scaledRadius_pos {n k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < height n k z) :
    0 < scaledRadius n k z := by
  unfold scaledRadius
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  positivity

private lemma amplitude_pos {n k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ≠ 0)
    (hh : 0 < height n k z) : 0 < amplitude n k z := by
  unfold amplitude level
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq := exponentRatio_pos (n := n) hk
  have := norm_pos_iff.mpr hz
  positivity

private lemma amplitude_eq_scaled {n k : ℕ} (hk : 0 < k) {z : ℂ}
    (hh : 0 < height n k z) :
    amplitude n k z = scaledRadius n k z * ‖z‖ ^ (2 * n + k) *
      ((1 + exponentRatio n k) / exponentRatio n k) := by
  let q := exponentRatio n k
  let p : ℝ := 2 * (n : ℝ) + k
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < p := by dsimp [p]; positivity
  have h₁ : ((2 * (n + k) : ℕ) : ℝ) * (1 + q)⁻¹ = (2 * n + k : ℕ) := by
    push_cast
    change (2 * ((n : ℝ) + k)) * (1 + (k : ℝ) / p)⁻¹ = p
    field_simp [hp.ne', show 0 < p + (k : ℝ) by positivity]
    dsimp [p]
    ring
  unfold amplitude level scaledRadius
  have hfac : (k : ℝ) * (‖z‖ ^ (2 * (n + k)) / height n k z) =
      ‖z‖ ^ (2 * (n + k)) * (height n k z / k)⁻¹ := by
    field_simp
  have hpow : (‖z‖ ^ (2 * (n + k))) ^ ((1 + q)⁻¹) = ‖z‖ ^ (2 * n + k) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg z), h₁, Real.rpow_natCast]
  rw [hfac, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_eq_inv_rpow]
  change (‖z‖ ^ (2 * (n + k))) ^ ((1 + q)⁻¹) * _ * _ = _
  rw [hpow, mul_comm (‖z‖ ^ (2 * n + k))]

private lemma radius_power {n k : ℕ} (hk : 0 < k) {z : ℂ} (hh : 0 < height n k z) :
    scaledRadius n k z ^ (-exponentRatio n k - 1) = height n k z / (k : ℝ) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq := exponentRatio_pos (n := n) hk
  unfold scaledRadius
  have he : -(1 + exponentRatio n k)⁻¹ * (-exponentRatio n k - 1) = 1 := by
    field_simp [show 0 < 1 + exponentRatio n k by positivity]
    ring
  rw [← Real.rpow_mul (by positivity), he, Real.rpow_one]

private lemma height_normalized {n k : ℕ} (hk : 0 < k) (z : ℂ) :
    height n k z / (k : ℝ) =
      1 + ((1 + exponentRatio n k) / exponentRatio n k) * (wave n k z).im := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < 2 * (n : ℝ) + k := by positivity
  unfold height exponentRatio
  field_simp [hk'.ne', hp.ne']
  ring

private lemma direction_pow (a : ℝ) (k : ℕ) :
    direction a ^ k = direction ((k : ℝ) * a) := by
  unfold direction
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private lemma wave_im_polar (n k : ℕ) {z : ℂ} {θ : ℝ}
    (hz : z = (‖z‖ : ℂ) * direction θ) :
    (wave n k z).im = ‖z‖ ^ (2 * n + k) * Real.sin ((k : ℝ) * θ) := by
  have hpow : z ^ k = ((‖z‖ : ℂ) * direction θ) ^ k := congrArg (· ^ k) hz
  unfold wave
  rw [normSq_eq_norm_sq, hpow, mul_pow, direction_pow, Complex.ofReal_pow, ← pow_mul,
    ← mul_assoc, ← pow_add]
  rw [← Complex.ofReal_pow]
  rw [direction, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

private lemma energy_polar {n k : ℕ} (hk : 0 < k) {z : ℂ} (hh : 0 < height n k z)
    {θ : ℝ} (hθ : z = (‖z‖ : ℂ) * direction θ) :
    energyCoordinate (exponentRatio n k) (scaledRadius n k z) =
      -(amplitude n k z) * Real.sin ((k : ℝ) * θ) := by
  have hs := scaledRadius_pos hk hh
  have hp := Real.rpow_add hs (-exponentRatio n k - 1) 1
  rw [show -exponentRatio n k - 1 + 1 = -exponentRatio n k by ring,
    radius_power hk hh, Real.rpow_one] at hp
  rw [energyCoordinate, hp, height_normalized hk, wave_im_polar n k hθ,
    amplitude_eq_scaled hk hh]
  ring

private lemma inverseSpeed_polar {n k : ℕ} (hk : 0 < k) {z : ℂ} (hh : 0 < height n k z) :
    (1 + exponentRatio n k) * inverseSpeed (exponentRatio n k) (scaledRadius n k z) *
      (1 + (wave n k z).im) = 1 := by
  let q := exponentRatio n k
  have hq := exponentRatio_pos (n := n) hk
  have h₁ : 0 < 1 + q * (height n k z / (k : ℝ)) := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    positivity
  unfold inverseSpeed
  rw [radius_power hk hh]
  change (1 + q) * (1 + q * (height n k z / k))⁻¹ * (1 + (wave n k z).im) = 1
  have he : (1 + q) * (1 + (wave n k z).im) = 1 + q * (height n k z / k) := by
    rw [height_normalized hk]
    change (1 + q) * (1 + (wave n k z).im) =
      1 + q * (1 + ((1 + q) / q) * (wave n k z).im)
    have hmul : q * ((1 + q) / q) = 1 + q := by
      rw [mul_comm, div_mul_cancel₀ _ (show q ≠ 0 from hq.ne')]
    rw [mul_add q, mul_one, ← mul_assoc q, hmul]
    ring
  rw [mul_right_comm, he, mul_inv_cancel₀ h₁.ne']

private lemma direction_eq_iff (a b : ℝ) :
    direction a = direction b ↔ ∃ m : ℤ, a = b + m * (2 * Real.pi) := by
  rw [direction, direction, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, h⟩
    refine ⟨m, ?_⟩
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im h
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    ring

private lemma eq_of_level_and_direction {n k : ℕ} (hk : 0 < k)
    {z w : ℂ} (hz : 0 < height n k z) (hw : 0 < height n k w)
    (hL : level n k z = level n k w) {a b : ℝ}
    (ha : z = (‖z‖ : ℂ) * direction a) (hb : w = (‖w‖ : ℂ) * direction b)
    (hab : direction a = direction b) : z = w := by
  have hamp : amplitude n k z = amplitude n k w := by simp only [amplitude, hL]
  have hsin : Real.sin ((k : ℝ) * a) = Real.sin ((k : ℝ) * b) := by
    have he : (direction a ^ k).im = (direction b ^ k).im :=
      congrArg (fun u : ℂ => (u ^ k).im) hab
    rw [direction_pow, direction_pow] at he
    simpa only [direction, Complex.exp_ofReal_mul_I_im] using he
  have he : energyCoordinate (exponentRatio n k) (scaledRadius n k z) =
      energyCoordinate (exponentRatio n k) (scaledRadius n k w) := by
    rw [energy_polar hk hz ha, energy_polar hk hw hb, hamp, hsin]
  have hs := (energyCoordinate_strictMono (exponentRatio_pos hk)).injOn
    (scaledRadius_pos hk hz) (scaledRadius_pos hk hw) he
  have hq := exponentRatio_pos (n := n) hk
  rw [amplitude_eq_scaled hk hz, amplitude_eq_scaled hk hw, hs] at hamp
  have hp := mul_left_cancel₀ (scaledRadius_pos hk hw).ne'
    (mul_right_cancel₀ (ne_of_gt (show 0 < (1 + exponentRatio n k) / exponentRatio n k by
      positivity)) hamp)
  have hr := (pow_left_inj₀ (norm_nonneg z) (norm_nonneg w)
    (show 2 * n + k ≠ 0 by omega)).mp hp
  calc
    z = (‖z‖ : ℂ) * direction a := ha
    _ = (‖w‖ : ℂ) * direction b := by rw [hr, hab]
    _ = w := hb.symm

private lemma phase_period {n k : ℕ} (hk : 0 < k)
    {z : ℂ} {T : ℝ} {x : ℝ → ℂ} (hx : IsSolution n k x) (hz : z ≠ 0)
    (hh : 0 < height n k z) (hT : 0 < T) (h₀ : x 0 = z) (h₁ : x T = z)
    (hmin : ∀ t ∈ Ioo 0 T, x t ≠ z) :
    phase n k x T = phase n k x 0 + 2 * Real.pi := by
  let a := phase n k x
  have hp : 0 < 2 * Real.pi := by positivity
  have hmono : StrictMono a := phase_strictMono hk hx (h₀.symm ▸ hh)
  have hd : direction (a T) = direction (a 0) := by
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
    apply mul_left_cancel₀ hne
    have ht := solution_polar hx T
    have h0 := solution_polar hx 0
    conv at ht => lhs; rw [h₁]
    conv at ht => rhs; arg 1; rw [h₁]
    conv at h0 => lhs; rw [h₀]
    conv at h0 => rhs; arg 1; rw [h₀]
    exact ht.symm.trans h0
  obtain ⟨m, hm⟩ := (direction_eq_iff _ _).mp hd
  have hm₀ : (0 : ℝ) < m := by
    have hs : a 0 < a T := hmono hT
    change a T = a 0 + (m : ℝ) * (2 * Real.pi) at hm
    rw [hm, lt_add_iff_pos_right] at hs
    exact pos_of_mul_pos_left hs hp.le
  have hm₁ : (1 : ℝ) ≤ m := by
    exact_mod_cast (show (1 : ℤ) ≤ m by exact Int.add_one_le_iff.mpr (by exact_mod_cast hm₀))
  have hhi : a 0 + 2 * Real.pi ≤ a T := by
    rw [hm]
    nlinarith [mul_le_mul_of_nonneg_right hm₁ hp.le]
  have hc : Continuous a :=
    continuous_iff_continuousAt.mpr fun t => (phase_deriv hx t).continuousAt
  obtain ⟨t, ht, hθ⟩ := intermediate_value_Icc hT.le hc.continuousOn
    (show a 0 + 2 * Real.pi ∈ Icc (a 0) (a T) from ⟨by linarith, hhi⟩)
  have hd' : direction (a t) = direction (a 0) := by
    apply (direction_eq_iff _ _).mpr
    use 1
    simpa only [Int.cast_one, one_mul] using hθ
  have htpos : 0 < t := by
    by_contra! htneg
    exact hp.not_ge (by linarith [hmono.monotone htneg, hθ])
  have hh₀ : 0 < height n k (x 0) := h₀.symm ▸ hh
  have hht : 0 < height n k (x t) := by
    rw [height_flow hx t]
    exact mul_pos (Real.exp_pos _) hh₀
  have hxt := eq_of_level_and_direction hk hht hh₀ (level_flow hx t)
    (solution_polar hx t) (solution_polar hx 0) hd'
  have htT : t = T := by
    by_contra! htne
    exact hmin t ⟨htpos, lt_of_le_of_ne ht.2 htne⟩ (hxt.trans h₀)
  simpa only [htT] using hθ

private lemma orbit_of_same_level {n k : ℕ} (hk : 0 < k)
    {z w : ℂ} {T : ℝ} (hz : z ≠ 0) (hhz : 0 < height n k z)
    (hhw : 0 < height n k w) (hL : level n k w = level n k z)
    (hT : HasPeriod n k z T) : w ∈ orbit n k z := by
  obtain ⟨hT, x, hx, hx₀, hxT, hmin⟩ := hT
  let a := phase n k x
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  have hend : a T = a 0 + P := phase_period hk hx hz hhz hT hx₀ hxT hmin
  let u := arg w - a 0
  let b := a 0 + Int.fract (u / P) * P
  have hb : b ∈ Icc (a 0) (a T) := by
    rw [hend]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Int.fract_nonneg _) hP.le),
      add_le_add_right ((mul_lt_iff_lt_one_left hP).mpr (Int.fract_lt_one _)).le _⟩
  have hdir : direction (arg w) = direction b := by
    apply (direction_eq_iff _ _).mpr
    use ⌊u / P⌋
    change arg w = b + (⌊u / P⌋ : ℝ) * P
    have hf := Int.fract_add_floor (u / P)
    change Int.fract (u / P) + (⌊u / P⌋ : ℝ) = u / P at hf
    dsimp only [b]
    rw [add_assoc, ← add_mul, hf, div_mul_cancel₀ _ hP.ne']
    dsimp only [u]
    ring
  have hc : Continuous a :=
    continuous_iff_continuousAt.mpr fun t => (phase_deriv hx t).continuousAt
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT.le hc.continuousOn hb
  have hht : 0 < height n k (x t) := by
    rw [height_flow hx t, hx₀]
    exact mul_pos (Real.exp_pos _) hhz
  have hLt : level n k w = level n k (x t) := by rw [level_flow hx t, hx₀, hL]
  have hθ : w = (‖w‖ : ℂ) * direction (arg w) := (Complex.norm_mul_exp_arg_mul_I w).symm
  have he := eq_of_level_and_direction hk hhw hht hLt hθ (solution_polar hx t)
    (hdir.trans (congrArg direction ht).symm)
  exact ⟨x, hx, hx₀, t, he.symm⟩

private lemma level_lt_of_inside {n k : ℕ} (hk : 0 < k) {z₁ z₂ : ℂ} {T₂ : ℝ}
    (h₁ : z₁ ∈ periodAnnulus n k) (h₂ : z₂ ∈ periodAnnulus n k)
    (hinside : z₁ ∈ connectedComponentIn (orbit n k z₂)ᶜ 0)
    (hT₂ : HasPeriod n k z₂ T₂) : level n k z₁ < level n k z₂ := by
  have hz₂ : z₂ ≠ 0 := h₂.2
  have hh₁ := height_pos_of_mem_annulus hk h₁
  have hh₂ := height_pos_of_mem_annulus hk h₂
  have hL : 0 < level n k z₂ := by
    unfold level
    have := norm_pos_iff.mpr hz₂
    positivity
  have hh₀ : height n k 0 = k := by simp [height, wave, zero_pow (Nat.ne_of_gt hk)]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let g : ℂ → ℝ := fun w => ‖w‖ ^ (2 * (n + k)) - level n k z₂ * height n k w
  have hg₀ : g 0 < 0 := by
    simp [g, hh₀, zero_pow (show 2 * (n + k) ≠ 0 by omega), mul_pos hL hk']
  have hgcon : Continuous g := by
    apply (continuous_norm.fun_pow _).sub
    exact continuous_const.mul
      (continuous_const.add (continuous_const.mul (continuous_im.comp (wave_continuous n k))))
  have hcenter : 0 ∈ connectedComponentIn (orbit n k z₂)ᶜ 0 := by
    rcases (connectedComponentIn_nonempty_iff.mp ⟨z₁, hinside⟩) with h
    exact mem_connectedComponentIn h
  by_contra! hge
  have hg₁ : 0 ≤ g z₁ := sub_nonneg.mpr ((le_div_iff₀ hh₁).mp hge)
  obtain ⟨w, hw, hwg⟩ := isPreconnected_connectedComponentIn.intermediate_value hcenter hinside
    hgcon.continuousOn ⟨hg₀.le, hg₁⟩
  have hw₀ : w ≠ 0 := by
    intro h
    exact hg₀.ne (h ▸ hwg)
  have hwg' : ‖w‖ ^ (2 * (n + k)) = level n k z₂ * height n k w := sub_eq_zero.mp hwg
  have hhw : 0 < height n k w := by
    apply pos_of_mul_pos_right (a := level n k z₂) _ hL.le
    rw [← hwg']
    have := norm_pos_iff.mpr hw₀
    positivity
  have he : level n k w = level n k z₂ := (div_eq_iff hhw.ne').mpr hwg'
  exact connectedComponentIn_subset _ _ hw (orbit_of_same_level hk hz₂ hh₂ hhw he hT₂)

private lemma amplitude_lt_of_level_lt {n k : ℕ} (hk : 0 < k) {z w : ℂ}
    (hz : 0 ≤ level n k z) (h : level n k z < level n k w) :
    amplitude n k z < amplitude n k w := by
  unfold amplitude
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq := exponentRatio_pos (n := n) hk
  exact mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow (mul_nonneg hk'.le hz) (mul_lt_mul_of_pos_left h hk')
      (by positivity)) (by positivity)

private noncomputable def oscillatorWeight (q : ℝ) (hq : 0 < q) (u : ℝ) : ℝ :=
  inverseSpeed q (radiusProfile q hq u)

private noncomputable def weightedProfile (q : ℝ) (hq : 0 < q) (u : ℝ) : ℝ :=
  u * (radiusProfile q hq u - u) * oscillatorWeight q hq u

-- Half the logarithm of the ratio of the two radii parametrizes the paired branches.
private lemma balance_formula {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {x : ℝ} (hx : 0 < x) :
    let u := (Real.log (radiusProfile q hq x) - Real.log (radiusProfile q hq (-x))) / 2
    weightedProfile q hq x + weightedProfile q hq (-x) =
      2 * q * Real.exp (comparisonLog q u) * Real.tanh u * comparisonFactor q u := by
  let a := radiusProfile q hq x
  let b := radiusProfile q hq (-x)
  let u := (Real.log a - Real.log b) / 2
  let m := Real.exp ((Real.log a + Real.log b) / 2)
  have ha := radiusProfile_pos hq x
  have hb := radiusProfile_pos hq (-x)
  have hm := Real.exp_pos ((Real.log a + Real.log b) / 2)
  have hu : 0 < u := by
    have hba := radiusProfile_strictMono hq (show -x < x by linarith)
    exact div_pos (sub_pos.mpr (Real.log_lt_log hb hba)) (by norm_num)
  have hP : a - a ^ (-q) = x := energyCoordinate_profile hq x
  have hN : b - b ^ (-q) = -x := energyCoordinate_profile hq (-x)
  have hap : a = m * Real.exp u := by
    rw [← Real.exp_add]
    dsimp [m, u]
    rw [show (Real.log a + Real.log b) / 2 + (Real.log a - Real.log b) / 2 = Real.log a by ring,
      Real.exp_log ha]
  have hbp : b = m * Real.exp (-u) := by
    rw [← Real.exp_add]
    dsimp [m, u]
    rw [show (Real.log a + Real.log b) / 2 + -((Real.log a - Real.log b) / 2) = Real.log b by
      ring,
      Real.exp_log hb]
  have hapq : a ^ (-q) = m ^ (-q) * Real.exp (-(q * u)) := by
    rw [hap, Real.mul_rpow hm.le (Real.exp_pos _).le]
    rw [← Real.exp_mul u (-q)]
    congr 2
    ring
  have hbpq : b ^ (-q) = m ^ (-q) * Real.exp (q * u) := by
    rw [hbp, Real.mul_rpow hm.le (Real.exp_pos _).le]
    rw [← Real.exp_mul (-u) (-q)]
    congr 2
    ring
  let c := Real.cosh u
  let d := Real.cosh (q * u)
  let y := Real.tanh u
  let v := Real.tanh (q * u)
  let E := branchDifference q u
  let D := branchDenom q u
  have hc : 0 < c := Real.cosh_pos _
  have hd : 0 < d := Real.cosh_pos _
  have hD : 0 < D :=
    (show 0 < 2 * q by positivity).trans_le (branchDenom_lower hq hq₁ hu)
  have hExP : Real.exp u = c * (1 + y) := by
    dsimp only [c, y]
    rw [← Real.cosh_add_sinh, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hExN : Real.exp (-u) = c * (1 - y) := by
    dsimp only [c, y]
    rw [← Real.cosh_sub_sinh, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hExQp : Real.exp (q * u) = d * (1 + v) := by
    rw [← Real.cosh_add_sinh]
    change _ = Real.cosh (q * u) * (1 + Real.tanh (q * u))
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hExQn : Real.exp (-(q * u)) = d * (1 - v) := by
    rw [← Real.cosh_sub_sinh]
    change _ = Real.cosh (q * u) * (1 - Real.tanh (q * u))
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [hExP] at hap
  rw [hExN] at hbp
  rw [hExQn] at hapq
  rw [hExQp] at hbpq
  have hbalance : m * c = m ^ (-q) * d := by
    linarith only [hP, hN, hap, hbp, hapq, hbpq]
  have hX : x = m * Real.sinh ((1 + q) * u) / d := by
    rw [show (1 + q) * u = u + q * u by ring, Real.sinh_add]
    have hY : c * y = Real.sinh u := by
      dsimp [c, y]
      rw [Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ hc.ne']
    have hV : d * v = Real.sinh (q * u) := by
      dsimp [d, v]
      rw [Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ hd.ne']
    rw [← hY, ← hV]
    apply (eq_div_iff hd.ne').mpr
    linear_combination (hap - hapq - hP + hbalance * (1 - v)) * d
  have hweight (s : ℝ) (hs : 0 < s) :
      inverseSpeed q s = s / (s + q * s ^ (-q)) := by
    rw [inverseSpeed, Real.rpow_sub_one hs.ne']
    have hp : 0 < s + q * s ^ (-q) := by positivity
    field_simp [hs.ne', hp.ne']
  have hE : E = y - q * v := rfl
  have hEp : 0 < 1 + q + E := by
    have := (branchDifference_bounds hq hq₁ hu).1
    change 0 < E at this
    linarith
  have hEn : 0 < 1 + q - E := by
    have := (branchDifference_bounds hq hq₁ hu).2
    change E < 1 at this
    linarith
  have hfa : inverseSpeed q a = (1 + y) / (1 + q + E) := by
    rw [hweight a ha, hapq, hap, ← mul_assoc (m ^ (-q)) d, ← hbalance]
    simp only [← mul_assoc m c]
    have hden : m * c * (1 + y) + q * (m * c * (1 - v)) = m * c * (1 + q + E) := by
      rw [hE]
      ring
    rw [hden, mul_div_mul_left _ _ (mul_pos hm hc).ne']
  have hfb : inverseSpeed q b = (1 - y) / (1 + q - E) := by
    rw [hweight b hb, hbpq, hbp, ← mul_assoc (m ^ (-q)) d, ← hbalance]
    simp only [← mul_assoc m c]
    have hden : m * c * (1 - y) + q * (m * c * (1 + v)) = m * c * (1 + q - E) := by
      rw [hE]
      ring
    rw [hden, mul_div_mul_left _ _ (mul_pos hm hc).ne']
  have hDfac : D = (1 + q + E) * (1 + q - E) := by
    change (1 + q) ^ 2 - E ^ 2 = _
    ring
  have hdiff : a ^ (-q) * inverseSpeed q a - b ^ (-q) * inverseSpeed q b =
      m ^ (-q) * d * (2 * (q * y * (1 - v ^ 2) - v * (1 - y ^ 2))) / D := by
    rw [hapq, hbpq, hfa, hfb, hDfac, hE]
    field_simp [show 1 + q + (y - q * v) ≠ 0 from hEp.ne',
      show 1 + q - (y - q * v) ≠ 0 from hEn.ne']
    ring
  have hth (t : ℝ) : 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hfactor : q * y * (1 - v ^ 2) - v * (1 - y ^ 2) =
      q * y / d ^ 2 * comparisonFactor q u := by
    rw [show 1 - v ^ 2 = 1 / d ^ 2 from hth _, show 1 - y ^ 2 = 1 / c ^ 2 from hth _]
    unfold comparisonFactor
    rw [show q * (2 * u) = 2 * (q * u) by ring, Real.sinh_two_mul, Real.sinh_two_mul]
    rw [show y = Real.sinh u / c from Real.tanh_eq_sinh_div_cosh u,
      show v = Real.sinh (q * u) / d from Real.tanh_eq_sinh_div_cosh (q * u)]
    change q * (Real.sinh u / c) * (1 / d ^ 2) -
      Real.sinh (q * u) / d * (1 / c ^ 2) =
        q * (Real.sinh u / c) / d ^ 2 *
          (1 - 2 * Real.sinh (q * u) * d / (q * (2 * Real.sinh u * c)))
    field_simp [hq.ne', hc.ne', hd.ne', (Real.sinh_pos_iff.mpr hu).ne']
  have hlog : Real.log d - Real.log c = (1 + q) * Real.log m := by
    have h := congrArg Real.log hbalance
    rw [Real.log_mul hm.ne' hc.ne', Real.log_mul (Real.rpow_pos_of_pos hm _).ne' hd.ne',
      Real.log_rpow hm] at h
    linarith only [h]
  have hSinh := Real.sinh_pos_iff.mpr (show 0 < (1 + q) * u by positivity)
  have hlogExp : Real.exp (comparisonLog q u) =
      m * m ^ (-q) * Real.sinh ((1 + q) * u) / (d ^ 2 * D) := by
    change Real.exp (((1 - q) / (1 + q)) * (Real.log d - Real.log c) +
      Real.log (Real.sinh ((1 + q) * u)) - 2 * Real.log d - Real.log D) = _
    rw [hlog, show ((1 - q) / (1 + q)) * ((1 + q) * Real.log m) =
      Real.log m + Real.log m * (-q) by
        field_simp [(show 0 < 1 + q by positivity).ne']; ring]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hm,
      ← Real.rpow_def_of_pos hm, Real.exp_log hSinh, Real.exp_log hD]
    rw [two_mul (Real.log d), Real.exp_add, Real.exp_log hd]
    ring
  change weightedProfile q hq x + weightedProfile q hq (-x) = _
  change x * (a - x) * inverseSpeed q a + (-x) * (b - (-x)) * inverseSpeed q b = _
  rw [show a - x = a ^ (-q) by linarith only [hP],
    show b - (-x) = b ^ (-q) by linarith only [hN]]
  rw [show x * a ^ (-q) * inverseSpeed q a + -x * b ^ (-q) * inverseSpeed q b =
    x * (a ^ (-q) * inverseSpeed q a - b ^ (-q) * inverseSpeed q b) by ring,
    hdiff, hfactor, hlogExp]
  conv_lhs => rw [hX]
  field_simp [hd.ne', hD.ne']
  ring

private lemma balancedProfile_strictMono {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    StrictMonoOn (fun x => weightedProfile q hq x + weightedProfile q hq (-x)) (Ioi 0) := by
  intro x hx y hy hxy
  let u (x : ℝ) := (Real.log (radiusProfile q hq x) - Real.log (radiusProfile q hq (-x))) / 2
  have hu (x : ℝ) (hx : 0 < x) : 0 < u x := by
    dsimp [u]
    have h := Real.log_lt_log (radiusProfile_pos hq (-x))
      (radiusProfile_strictMono hq (show -x < x by linarith))
    linarith
  have huv : u x < u y := by
    have ha := Real.log_lt_log (radiusProfile_pos hq x) (radiusProfile_strictMono hq hxy)
    have hb := Real.log_lt_log (radiusProfile_pos hq (-y))
      (radiusProfile_strictMono hq (show -y < -x by linarith))
    dsimp [u]
    linarith
  change weightedProfile q hq x + weightedProfile q hq (-x) <
    weightedProfile q hq y + weightedProfile q hq (-y)
  rw [balance_formula hq hq₁ hx, balance_formula hq hq₁ hy]
  change 2 * q * Real.exp (comparisonLog q (u x)) * Real.tanh (u x) * comparisonFactor q (u x) <
    2 * q * Real.exp (comparisonLog q (u y)) * Real.tanh (u y) * comparisonFactor q (u y)
  have h₁ := Real.exp_lt_exp.mpr (comparisonLog_strictMono hq hq₁ (hu x hx) (hu y hy) huv)
  have h₂ := tanh_strictMono huv
  have h₃ := comparisonFactor_strictMono hq hq₁ (hu x hx) (hu y hy) huv
  have ht (z : ℝ) (hz : 0 < z) : 0 < Real.tanh z := by
    rw [← Real.tanh_zero]
    exact tanh_strictMono hz
  refine (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₁ (show 0 < 2 * q by positivity))
      (ht _ (hu x hx))) (comparisonFactor_pos hq hq₁ (hu x hx))).trans_le ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₂.le (by positivity)) h₃.le
    (comparisonFactor_pos hq hq₁ (hu x hx)).le
    (mul_nonneg (by positivity) (ht _ (hu y hy)).le)

private lemma oscillatorWeight_deriv {q : ℝ} (hq : 0 < q) (u : ℝ) :
    HasDerivAt (oscillatorWeight q hq)
      (-(1 + q * radiusProfile q hq u ^ (-q - 1))⁻¹ ^ 2 *
        (q * ((-q - 1) * radiusProfile q hq u ^ (-q - 1 - 1) *
          inverseSpeed q (radiusProfile q hq u)))) u := by
  let s := radiusProfile q hq u
  have hs : 0 < s := radiusProfile_pos hq u
  have hd := ((radiusProfile_deriv hq u).rpow_const
    (p := -q - 1) (Or.inl hs.ne')).const_mul q
  have he := (hd.const_add 1).inv (show 1 + q * s ^ (-q - 1) ≠ 0 by positivity)
  convert he using 1
  · rfl
  · rw [inv_pow, div_eq_mul_inv]
    ring

private noncomputable def oscillatorWeightDerivative (q : ℝ) (hq : 0 < q) (u : ℝ) : ℝ :=
  -(1 + q * radiusProfile q hq u ^ (-q - 1))⁻¹ ^ 2 *
    (q * ((-q - 1) * radiusProfile q hq u ^ (-q - 1 - 1) *
      inverseSpeed q (radiusProfile q hq u)))

private lemma oscillatorWeight_continuous {q : ℝ} (hq : 0 < q) :
    Continuous (oscillatorWeight q hq) :=
  continuous_iff_continuousAt.mpr fun u => (oscillatorWeight_deriv hq u).continuousAt

private lemma oscillatorWeightDerivative_continuous {q : ℝ} (hq : 0 < q) :
    Continuous (oscillatorWeightDerivative q hq) := by
  have hpow (r : ℝ) : Continuous (fun u => radiusProfile q hq u ^ r) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((radiusProfile_deriv hq u).rpow_const (Or.inl (radiusProfile_pos hq u).ne')).continuousAt
  unfold oscillatorWeightDerivative
  exact (((continuous_const.add (continuous_const.mul (hpow _))).inv₀
    (fun u => show 1 + q * radiusProfile q hq u ^ (-q - 1) ≠ 0 by
      have := radiusProfile_pos hq u
      positivity)).fun_pow 2).neg.mul
    ((continuous_const.mul ((continuous_const.mul (hpow _)).mul
      (oscillatorWeight_continuous hq))))

private lemma weightedProfile_eq {q : ℝ} (hq : 0 < q) (u : ℝ) :
    (1 + q) * weightedProfile q hq u =
      u * radiusProfile q hq u - u ^ 2 * oscillatorWeight q hq u := by
  let s := radiusProfile q hq u
  have hs : 0 < s := radiusProfile_pos hq u
  have he : u = s - s ^ (-q) := (energyCoordinate_profile hq u).symm
  have hp : 0 < 1 + q * (s ^ (-q) / s) := by positivity
  simp only [weightedProfile, oscillatorWeight, inverseSpeed]
  change (1 + q) * (u * (s - u) * (1 + q * s ^ (-q - 1))⁻¹) =
    u * s - u ^ 2 * (1 + q * s ^ (-q - 1))⁻¹
  rw [Real.rpow_sub_one hs.ne', he]
  field_simp [hp.ne', hs.ne']
  ring

private noncomputable def weightedProfileDerivative (q : ℝ) (hq : 0 < q) (u : ℝ) : ℝ :=
  (radiusProfile q hq u - u * oscillatorWeight q hq u -
    u ^ 2 * oscillatorWeightDerivative q hq u) / (1 + q)

private lemma weightedProfile_deriv {q : ℝ} (hq : 0 < q) (u : ℝ) :
    HasDerivAt (weightedProfile q hq) (weightedProfileDerivative q hq u) u := by
  have hp : 0 < 1 + q := by positivity
  have he (u : ℝ) : weightedProfile q hq u =
      (u * radiusProfile q hq u - u ^ 2 * oscillatorWeight q hq u) / (1 + q) := by
    rw [eq_div_iff hp.ne', mul_comm]
    exact weightedProfile_eq hq u
  rw [show weightedProfile q hq = (fun u =>
    (u * radiusProfile q hq u - u ^ 2 * oscillatorWeight q hq u) / (1 + q)) from funext he]
  have hd := ((hasDerivAt_id u).mul (radiusProfile_deriv hq u)).sub
    (((hasDerivAt_id u).fun_pow 2).mul (oscillatorWeight_deriv hq u))
  convert hd.div_const (1 + q) using 1
  · rfl
  · simp only [weightedProfileDerivative, oscillatorWeightDerivative, oscillatorWeight, id_eq]
    ring

private lemma weightedProfileDerivative_continuous {q : ℝ} (hq : 0 < q) :
    Continuous (weightedProfileDerivative q hq) :=
  ((radiusProfile_continuous hq).sub (continuous_id.mul (oscillatorWeight_continuous hq))
    |>.sub ((continuous_id.fun_pow 2).mul (oscillatorWeightDerivative_continuous hq))).div_const _

private noncomputable def oscillatorAverage (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in 0..2 * Real.pi, f (r * Real.cos t)

private lemma integral_parameter_deriv {F G : ℝ → ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hF : ∀ x, Continuous (F x)) (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hD : ∀ x t, HasDerivAt (F · t) (G x t) x) :
    HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, G r t) r := by
  let μ := MeasureTheory.volume.restrict (Ioc a b)
  have instIntervalMeasure : MeasureTheory.IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hi (x : ℝ) : MeasureTheory.Integrable (F x) μ := by
    have h := ((hF x).intervalIntegrable (μ := MeasureTheory.volume) a b).1
    simpa only [MeasureTheory.IntegrableOn, uIoc_of_le hab] using h
  have hG' : Continuous (G r) := hG.comp (continuous_const.prodMk continuous_id)
  obtain ⟨p, _, hp⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (f := fun p : ℝ × ℝ => ‖G p.1 p.2‖)
      (show (Icc (r - 1) (r + 1) ×ˢ Icc a b).Nonempty from
        ⟨(r, a), ⟨by constructor <;> linarith, le_rfl, hab⟩⟩) hG.norm.continuousOn
  have hb : ∀ᵐ t ∂μ, ∀ x ∈ Ioo (r - 1) (r + 1), ‖G x t‖ ≤ ‖G p.1 p.2‖ := by
    have ht : ∀ᵐ t ∂μ, t ∈ Ioc a b :=
      MeasureTheory.ae_restrict_mem measurableSet_Ioc
    exact ht.mono fun t ht x hx => hp (show (x, t) ∈ _ from
      ⟨⟨hx.1.le, hx.2.le⟩, ⟨ht.1.le, ht.2⟩⟩)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (bound := fun _ => ‖G p.1 p.2‖)
    (Ioo_mem_nhds (by linarith : r - 1 < r) (by linarith : r < r + 1))
    (Filter.Eventually.of_forall fun x => (hF x).aestronglyMeasurable) (hi r)
    hG'.aestronglyMeasurable hb (MeasureTheory.integrable_const _)
    (Filter.Eventually.of_forall fun t x _ => hD x t)).2
  simpa only [intervalIntegral.integral_of_le hab, μ] using h

private lemma oscillatorAverage_deriv {f df : ℝ → ℝ} (h : ∀ x, HasDerivAt f (df x) x)
    (hcont : Continuous df) (r : ℝ) :
    HasDerivAt (oscillatorAverage f)
      (∫ t in 0..2 * Real.pi, Real.cos t * df (r * Real.cos t)) r := by
  have hf := continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)
  refine integral_parameter_deriv
    (F := fun r t => f (r * Real.cos t)) (G := fun r t => Real.cos t * df (r * Real.cos t))
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    (fun r => hf.comp (continuous_const.mul Real.continuous_cos)) ?_ ?_
  · exact (Real.continuous_cos.comp continuous_snd).mul
      (hcont.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)))
  · intro r t
    convert (h (r * Real.cos t)).comp r ((hasDerivAt_id r).mul_const (Real.cos t)) using 1
    · rfl
    · simp [mul_comm]

private lemma oscillatorAverage_pairs {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    oscillatorAverage f r =
      2 * (∫ t in 0..Real.pi / 2, (f (r * Real.cos t) + f (-r * Real.cos t))) := by
  let g : ℝ → ℝ := fun t => f (r * Real.cos t)
  let h : ℝ → ℝ := fun t => g t + g (t + Real.pi)
  have hg : Continuous g := hf.comp (continuous_const.mul Real.continuous_cos)
  have hgs : Continuous (fun t => g (t + Real.pi)) :=
    hg.comp (continuous_id.add continuous_const)
  have he : oscillatorAverage f r = ∫ t in 0..Real.pi, h t := by
    unfold oscillatorAverage h
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hgs.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right]
    simp only [zero_add, ← two_mul]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have heq (t : ℝ) : h t = f (r * Real.cos t) + f (-r * Real.cos t) := by
    simp only [h, g, Real.cos_add_pi, mul_neg, neg_mul]
  have hr (t : ℝ) : h (Real.pi - t) = h t := by
    rw [heq, heq, Real.cos_pi_sub]
    simp only [mul_neg, neg_mul, neg_neg, add_comm]
  have hh : Continuous h := hg.add hgs
  have hrev := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) h Real.pi
  simp_rw [hr, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hrev
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable 0 (Real.pi / 2)) (hh.intervalIntegrable (Real.pi / 2) Real.pi),
    ← hrev, ← two_mul]
  simp_rw [heq]

private lemma weighted_average_deriv_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {r : ℝ} (hr : 0 < r) : 0 < deriv (oscillatorAverage (weightedProfile q hq)) r := by
  let g : ℝ → ℝ := fun x => weightedProfile q hq x + weightedProfile q hq (-x)
  let dg : ℝ → ℝ := fun x =>
    weightedProfileDerivative q hq x - weightedProfileDerivative q hq (-x)
  have hg (x : ℝ) : HasDerivAt g (dg x) x := by
    have h := (weightedProfile_deriv hq x).add
      ((weightedProfile_deriv hq (-x)).comp x (hasDerivAt_id x).neg)
    convert h using 1
    · rfl
    · simp [dg, sub_eq_add_neg]
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hdgc : Continuous dg := (weightedProfileDerivative_continuous hq).sub
    ((weightedProfileDerivative_continuous hq).comp continuous_neg)
  have hEq : oscillatorAverage (weightedProfile q hq) =
      fun r => 2 * ∫ t in 0..Real.pi / 2, g (r * Real.cos t) := by
    funext r
    rw [oscillatorAverage_pairs
      (continuous_iff_continuousAt.mpr fun x => (weightedProfile_deriv hq x).continuousAt)]
    simp only [g, neg_mul]
  have hderiv : HasDerivAt (fun r => ∫ t in 0..Real.pi / 2, g (r * Real.cos t))
      (∫ t in 0..Real.pi / 2, Real.cos t * dg (r * Real.cos t)) r := by
    refine integral_parameter_deriv
      (F := fun r t => g (r * Real.cos t)) (G := fun r t => Real.cos t * dg (r * Real.cos t))
      (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
      (fun r => hgc.comp (continuous_const.mul Real.continuous_cos)) ?_ ?_
    · exact (Real.continuous_cos.comp continuous_snd).mul
        (hdgc.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)))
    · intro r t
      convert (hg (r * Real.cos t)).comp r ((hasDerivAt_id r).mul_const (Real.cos t)) using 1
      · rfl
      · simp [mul_comm]
  rw [hEq, (hderiv.const_mul 2).deriv]
  apply mul_pos (by norm_num)
  have hm : StrictMonoOn g (Ioi 0) := balancedProfile_strictMono hq hq₁
  have hnonneg {x : ℝ} (hx : 0 < x) : 0 ≤ dg x := by
    rw [← (hg x).deriv, ← derivWithin_of_isOpen isOpen_Ioi (show x ∈ Ioi 0 from hx)]
    exact hm.monotoneOn.derivWithin_nonneg
  apply intervalIntegral.integral_pos (by positivity)
    ((Real.continuous_cos.mul (hdgc.comp
      (continuous_const.mul Real.continuous_cos))).continuousOn)
  · intro t ht
    have hc : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    change 0 ≤ Real.cos t * dg (r * Real.cos t)
    rcases hc.eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg h.le (hnonneg (mul_pos hr h))
  · have h₁ : 0 < r / 3 := by positivity
    have h₂ : r / 3 < 2 * r / 3 := by linarith
    have hgd : Differentiable ℝ g := fun x => (hg x).differentiableAt
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope g h₂ hgc.continuousOn hgd.differentiableOn
    have hxpos : 0 < x := h₁.trans hx.1
    have hxr : x < r := hx.2.trans (by linarith)
    have hdx : 0 < dg x := by
      rw [← (hg x).deriv, he]
      exact div_pos (sub_pos.mpr (hm h₁ (h₁.trans h₂) h₂)) (sub_pos.mpr h₂)
    have hz : 0 < x / r := div_pos hxpos hr
    have hz' : x / r < 1 := (div_lt_one hr).mpr hxr
    refine ⟨Real.arccos (x / r),
      ⟨(Real.arccos_pos.mpr hz').le, (Real.arccos_lt_pi_div_two.mpr hz).le⟩, ?_⟩
    change 0 < Real.cos (Real.arccos (x / r)) * dg (r * Real.cos (Real.arccos (x / r)))
    rw [Real.cos_arccos (by linarith) hz'.le, mul_div_cancel₀ _ hr.ne']
    exact mul_pos hz hdx

private lemma oscillatorAverage_strictAnti {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    StrictAntiOn (oscillatorAverage (oscillatorWeight q hq)) (Ioi 0) := by
  let f := oscillatorWeight q hq
  let df := oscillatorWeightDerivative q hq
  let dg := weightedProfileDerivative q hq
  let S := radiusProfile q hq
  have hf : ∀ x, HasDerivAt f (df x) x := oscillatorWeight_deriv hq
  have hT (r : ℝ) := oscillatorAverage_deriv hf (oscillatorWeightDerivative_continuous hq) r
  have hJ (r : ℝ) := oscillatorAverage_deriv (weightedProfile_deriv hq)
    (weightedProfileDerivative_continuous hq) r
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun r _ => (hT r).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro r hr
  change 0 < r at hr
  let D₁ : ℝ → ℝ := fun t => Real.cos t * dg (r * Real.cos t)
  let D₂ : ℝ → ℝ := fun t => Real.cos t * df (r * Real.cos t)
  -- Integrating this derivative around a turn relates the two averages.
  let B : ℝ → ℝ := fun t =>
    Real.sin t * (S (r * Real.cos t) - (r * Real.cos t) * f (r * Real.cos t))
  have hB (t : ℝ) : HasDerivAt B ((1 + q) * D₁ t + r ^ 2 * D₂ t) t := by
    have hc := (Real.hasDerivAt_cos t).const_mul r
    have hs := (radiusProfile_deriv hq (r * Real.cos t)).comp t hc
    have hfc := (hf (r * Real.cos t)).comp t hc
    convert (Real.hasDerivAt_sin t).mul (hs.sub (hc.mul hfc)) using 1
    · rfl
    · have hscale : (1 + q) * D₁ t =
          Real.cos t * (S (r * Real.cos t) - (r * Real.cos t) * f (r * Real.cos t) -
            (r * Real.cos t) ^ 2 * df (r * Real.cos t)) := by
        dsimp only [D₁, dg, weightedProfileDerivative, f, df, S]
        field_simp [(show 0 < 1 + q by positivity).ne']
      rw [hscale]
      change Real.cos t * (S (r * Real.cos t) - (r * Real.cos t) * f (r * Real.cos t) -
          (r * Real.cos t) ^ 2 * df (r * Real.cos t)) + r ^ 2 * D₂ t =
        Real.cos t * (S (r * Real.cos t) - (r * Real.cos t) * f (r * Real.cos t)) +
          Real.sin t * ((f (r * Real.cos t) * (r * -Real.sin t)) -
            ((r * -Real.sin t) * f (r * Real.cos t) +
              (r * Real.cos t) * (df (r * Real.cos t) * (r * -Real.sin t))))
      dsimp only [D₂]
      linear_combination -(r ^ 2 * Real.cos t * df (r * Real.cos t)) *
        Real.sin_sq_add_cos_sq t
  have hc₁ : Continuous D₁ := Real.continuous_cos.mul
    ((weightedProfileDerivative_continuous hq).comp (continuous_const.mul Real.continuous_cos))
  have hc₂ : Continuous D₂ := Real.continuous_cos.mul
    ((oscillatorWeightDerivative_continuous hq).comp (continuous_const.mul Real.continuous_cos))
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2 * Real.pi) (fun t _ => hB t)
    (((hc₁.const_mul (1 + q)).add (hc₂.const_mul (r ^ 2))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((hc₁.const_mul _).intervalIntegrable _ _)
    ((hc₂.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hsum
  simp only [B, Real.sin_zero, Real.sin_two_pi, zero_mul, sub_zero] at hsum
  have hp := weighted_average_deriv_pos hq hq₁ hr
  rw [(hJ r).deriv] at hp
  change 0 < (∫ t in 0..2 * Real.pi, D₁ t) at hp
  rw [(hT r).deriv]
  change (∫ t in 0..2 * Real.pi, D₂ t) < 0
  by_contra! h
  linarith [mul_pos (show 0 < 1 + q by positivity) hp, mul_nonneg (sq_nonneg r) h]

private lemma period_formula {n k : ℕ} (hk : 0 < k) {z : ℂ} {T : ℝ}
    (hz : z ≠ 0) (hh : 0 < height n k z) (hT : HasPeriod n k z T) :
    T = (1 + exponentRatio n k) *
      oscillatorAverage (oscillatorWeight (exponentRatio n k) (exponentRatio_pos hk))
        (amplitude n k z) := by
  obtain ⟨hT, x, hx, hx₀, hxT, hmin⟩ := hT
  let θ := phase n k x
  let q := exponentRatio n k
  have hq : 0 < q := exponentRatio_pos hk
  let r := amplitude n k z
  let f := oscillatorWeight q hq
  let g : ℝ → ℝ := fun a => f (-r * Real.sin a)
  let gk : ℝ → ℝ := fun a => (1 + q) * g ((k : ℝ) * a)
  have hf : Continuous f := oscillatorWeight_continuous hq
  have hg : Continuous g := hf.comp (continuous_const.mul Real.continuous_sin)
  have hgk : Continuous gk := continuous_const.mul
    (hg.comp (continuous_const.mul continuous_id))
  -- The integral of the reciprocal angular speed gives the elapsed time.
  let U : ℝ → ℝ := fun t => ∫ a in θ 0..θ t, gk a
  have hU (t : ℝ) : HasDerivAt U 1 t := by
    have hht : 0 < height n k (x t) := by
      rw [height_flow hx t, hx₀]
      exact mul_pos (Real.exp_pos _) hh
    have hR : amplitude n k (x t) = r := by simp only [amplitude, r, level_flow hx t, hx₀]
    have hE := energy_polar hk hht (solution_polar hx t)
    rw [hR] at hE
    have hprofile := radiusProfile_eq hq (scaledRadius_pos hk hht) hE
    have hComp := (primitive_deriv hgk (θ 0) (θ t)).comp t (phase_deriv hx t)
    have he : gk (θ t) * (1 + (wave n k (x t)).im) = 1 := by
      change (1 + q) * oscillatorWeight q hq (-r * Real.sin ((k : ℝ) * θ t)) *
        (1 + (wave n k (x t)).im) = 1
      unfold oscillatorWeight
      rw [hprofile]
      exact inverseSpeed_polar hk hht
    rw [he] at hComp
    exact hComp
  have hclock := same_of_deriv_zero (f := fun t => U t - t)
    (fun t => by
      have h := (hU t).sub (hasDerivAt_id t)
      rw [sub_self] at h
      exact h) T 0
  have hzero : U 0 = 0 := intervalIntegral.integral_same
  rw [hzero, sub_zero, sub_eq_zero] at hclock
  have hθ : θ T = θ 0 + 2 * Real.pi := phase_period hk hx hz hh hT hx₀ hxT hmin
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hperiod : Function.Periodic g (2 * Real.pi) := by
    intro a
    simp only [g, Real.sin_add_two_pi]
  have horigin : (∫ a in θ 0..θ T, g ((k : ℝ) * a)) = ∫ a in 0..2 * Real.pi, g a := by
    rw [intervalIntegral.integral_comp_mul_left _ hk'.ne', hθ]
    have hper := hperiod.intervalIntegral_add_zsmul_eq (k : ℤ) ((k : ℝ) * θ 0)
      (fun a b => hg.intervalIntegrable a b)
    simp only [zsmul_eq_mul, Int.cast_natCast] at hper
    rw [mul_add, hper, hperiod.intervalIntegral_add_eq ((k : ℝ) * θ 0) 0]
    simp only [zero_add, smul_eq_mul, inv_mul_cancel_left₀ hk'.ne']
  have hshift : (∫ a in 0..2 * Real.pi, g a) = oscillatorAverage f r := by
    let F : ℝ → ℝ := fun a => f (r * Real.cos a)
    have hdef : g = fun a => F (a + Real.pi / 2) := by
      funext a
      simp only [g, F, Real.cos_add_pi_div_two, mul_neg, neg_mul]
    have hp : Function.Periodic F (2 * Real.pi) := by
      intro a
      simp only [F, Real.cos_add_two_pi]
    rw [hdef, intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi),
      hp.intervalIntegral_add_eq (Real.pi / 2) 0, zero_add]
    rfl
  calc
    T = U T := hclock.symm
    _ = (1 + q) * oscillatorAverage f r := by
      unfold U gk
      rw [intervalIntegral.integral_const_mul, horigin, hshift]

/--
Resolved true: Gasull and Rojas (Theorem A) prove that for all positive integers `n` and `k` the
period function of the center at the origin of `ż = i z + a (z z̄)ⁿ z^{k+1}`, `a ≠ 0`, is
monotonically decreasing (here `a = 1`); the decrease is strict, since their proof shows that the
derivative of the period function has no zeros. Source: A. Gasull, Some open problems in low
dimensional dynamical systems, SeMA J. 78 (2021), arXiv:2012.02524, Problem 16; resolution: A.
Gasull and D. Rojas, Monotonous period function for equivariant differential equations with
homogeneous nonlinearities, Mediterr. J. Math. 22 (2025), article 112; arXiv:2411.12408, Theorem A:
the period function of the center at the origin of ż = iz + a(zz̄)ⁿz^{k+1}, with n and k positive
integers and 0 ≠ a ∈ ℂ, is monotonous decreasing; it starts at 2π at the origin and tends to 2(k +
n)π/(k + 2n) at the boundary of the period annulus; proof of Theorem B, Proposition 2.1 and Lemma
3.1: the derivative of the period function has no zeros, https://doi.org/10.1007/s00009-025-02879-2.
-/
public theorem periodFunctionDecreasing_holds : periodFunctionDecreasing
 := by
  intro n k hn hk z₁ z₂ T₁ T₂ h₁ h₂ hin hT₁ hT₂
  have hh₁ := height_pos_of_mem_annulus hk h₁
  have hh₂ := height_pos_of_mem_annulus hk h₂
  have hne₁ : z₁ ≠ 0 := h₁.2
  have hne₂ : z₂ ≠ 0 := h₂.2
  have hL := level_lt_of_inside hk h₁ h₂ hin hT₂
  have hL₀ : 0 ≤ level n k z₁ := by unfold level; positivity
  have ha := amplitude_lt_of_level_lt hk hL₀ hL
  have hq := exponentRatio_pos (n := n) hk
  rw [period_formula hk hne₁ hh₁ hT₁, period_formula hk hne₂ hh₂ hT₂]
  apply mul_lt_mul_of_pos_left _ (show 0 < 1 + exponentRatio n k by positivity)
  exact oscillatorAverage_strictAnti hq (exponentRatio_lt_one hn hk)
    (amplitude_pos hk hne₁ hh₁) (amplitude_pos hk hne₂ hh₂) ha

end MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted
