/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Schwarzian
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber41K
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Transport of the level-1 Schwarzian invariant along `P = 0`

`invariantIt w = (w²⁴ + 6784 w¹² + 4096)/(2 w² (w¹² - 64)²)` is `{τ, w}` for the level-1 period
ratio `τ` as a function of `w` (where `j = (w¹² - 16)³/w¹²`). Along a holomorphic curve
`z ↦ (A z, B z)` in the zero set of Guillera's `P` (away from the singular points listed in
the hypotheses), the certificate `KJ_vanishes_on_P41` and the reparametrization covariance
`KJ_reparam` give `It(A) A'² + {A, z} = It(B) B'² + {B, z}`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex

noncomputable section

open Filter Topology MathlibExt.Analysis.Ramanujan.ReciprocalPi1103 PolyCert

/-- **Chain rule for a monomial list along a complex curve.** If $A' = a$ and $B' = b$ at $z$,
then $\frac{d}{dz} L(A, B) = L_u(A, B)\,a + L_v(A, B)\,b$ at $z$. -/
theorem hasDerivAt_evalM_comp (L : List Mono) {A B : ℂ → ℂ} {a b z : ℂ}
    (hA : HasDerivAt A a z) (hB : HasDerivAt B b z) :
    HasDerivAt (fun x => evalM L (A x) (B x))
      (evalM (dU L) (A z) (B z) * a + evalM (dV L) (A z) (B z) * b) z := by
  induction L with
  | nil => simpa [evalM, dU, dV] using hasDerivAt_const z (0 : ℂ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun x => (c : ℂ) * A x ^ i * B x ^ j)
        ((c : ℂ) * (i * A z ^ (i - 1) * a) * B z ^ j +
          (c : ℂ) * A z ^ i * (j * B z ^ (j - 1) * b)) z :=
      ((hA.pow i).const_mul (c : ℂ)).mul (hB.pow j)
    have hf : (fun x => evalM ((c, i, j) :: L) (A x) (B x)) =
        (fun x => (c : ℂ) * A x ^ i * B x ^ j) + fun x => evalM L (A x) (B x) := by
      funext x; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hU : dU ((c, i, j) :: L) = (c * i, i - 1, j) :: dU L := rfl
    have hV : dV ((c, i, j) :: L) = (c * j, i, j - 1) :: dV L := rfl
    rw [hU, hV, evalM_cons, evalM_cons]
    push_cast
    ring

/-- **The tangent derivation evaluated.** $D f = f_u P_v - f_v P_u$. -/
theorem evalM_Dl {R : Type*} [CommRing R] (f : List Mono) (u v : R) :
    evalM (Dl f) u v = evalM (dU f) u v * P41v u v - evalM (dV f) u v * P41u u v := by
  simp only [Dl, evalM_append, evalM_lmul, evalM_lneg, P41u, P41v]
  ring

/-- **The first tangent jet of `u`.** $D u = P_v$. -/
theorem evalM_jetU1 {R : Type*} [CommRing R] (u v : R) : evalM jetU1 u v = P41v u v := by
  rw [jetU1, evalM_Dl]
  simp [evalM, dU, dV]

/-- **The first tangent jet of `v`.** $D v = -P_u$. -/
theorem evalM_jetV1 {R : Type*} [CommRing R] (u v : R) : evalM jetV1 u v = -P41u u v := by
  rw [jetV1, evalM_Dl]
  simp [evalM, dU, dV]

/- Three derivatives of a coordinate that moves along a field with polynomial jets, at rate `h`:
if `X' = h x₁`, `x₁' = h x₂`, `x₂' = h x₃` on `U`, then the derivatives of `X` are the
reparametrized jets that appear in `KJ_reparam`. -/
private theorem jets_of_rate {U : Set ℂ} (hU : IsOpen U) {h X x1 x2 x3 : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U)
    (hX : ∀ z ∈ U, HasDerivAt X (h z * x1 z) z) (h1 : ∀ z ∈ U, HasDerivAt x1 (h z * x2 z) z)
    (h2 : ∀ z ∈ U, HasDerivAt x2 (h z * x3 z) z) {z : ℂ} (hz : z ∈ U) :
    deriv X z = h z * x1 z ∧
      deriv (deriv X) z = deriv h z * x1 z + h z ^ 2 * x2 z ∧
      deriv (deriv (deriv X)) z = deriv (deriv h) z * x1 z +
        3 * h z * deriv h z * x2 z + h z ^ 3 * x3 z := by
  have hh' : DifferentiableOn ℂ (deriv h) U := hh.deriv hU
  have dh : ∀ w ∈ U, HasDerivAt h (deriv h w) w := fun w hw =>
    ((hh.differentiableAt (hU.mem_nhds hw))).hasDerivAt
  have dh' : ∀ w ∈ U, HasDerivAt (deriv h) (deriv (deriv h) w) w := fun w hw =>
    ((hh'.differentiableAt (hU.mem_nhds hw))).hasDerivAt
  have e1 : ∀ w ∈ U, deriv X w = h w * x1 w := fun w hw => (hX w hw).deriv
  have d2 : ∀ w ∈ U, HasDerivAt (deriv X) (deriv h w * x1 w + h w ^ 2 * x2 w) w := by
    intro w hw
    have := (dh w hw).mul (h1 w hw)
    refine (this.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [hU.mem_nhds hw] with y hy using e1 y hy
  have e2 : ∀ w ∈ U, deriv (deriv X) w = deriv h w * x1 w + h w ^ 2 * x2 w :=
    fun w hw => (d2 w hw).deriv
  refine ⟨e1 z hz, e2 z hz, ?_⟩
  have := ((dh' z hz).mul (h1 z hz)).add (((dh z hz).pow 2).mul (h2 z hz))
  refine ((this.congr_of_eventuallyEq ?_).congr_deriv ?_).deriv
  · filter_upwards [hU.mem_nhds hz] with y hy using e2 y hy
  · simp only [Pi.pow_apply]; push_cast; ring

/-- **The level-1 invariant in Weber's coordinate.**
$\mathrm{It}(w) = (w^{24} + 6784 w^{12} + 4096)/(2 w^2 (w^{12} - 64)^2)$. -/
def invariantIt (w : ℂ) : ℂ := (w ^ 24 + 6784 * w ^ 12 + 4096) / (2 * w ^ 2 * (w ^ 12 - 64) ^ 2)

/-- **Transport of the invariant along `P = 0`.** Let $A, B$ be holomorphic on an open set $U$
with $P(A, B) = 0$, $P_v(A, B) \ne 0$, nonvanishing derivatives, and values avoiding
$w = 0$ and $w^{12} = 64$. Then $\mathrm{It}(A) A'^2 + \{A, z\} = \mathrm{It}(B) B'^2 + \{B, z\}$
on $U$. -/
theorem invariant_transport {U : Set ℂ} (hU : IsOpen U) {A B : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U)
    (hP : ∀ z ∈ U, P41 (A z) (B z) = 0) (hPv : ∀ z ∈ U, P41v (A z) (B z) ≠ 0)
    (hA' : ∀ z ∈ U, deriv A z ≠ 0) (hB' : ∀ z ∈ U, deriv B z ≠ 0)
    (hA0 : ∀ z ∈ U, A z ≠ 0 ∧ A z ^ 12 ≠ 64) (hB0 : ∀ z ∈ U, B z ≠ 0 ∧ B z ^ 12 ≠ 64) :
    ∀ z ∈ U, invariantIt (A z) * deriv A z ^ 2 + schwarzian A z =
      invariantIt (B z) * deriv B z ^ 2 + schwarzian B z := by
  intro z hz
  -- the curve, its tangent jets, and the rate `h` at which it moves along `D`
  set a1 := fun x => evalM jetU1 (A x) (B x) with ha1
  set a2 := fun x => evalM jetU2 (A x) (B x)
  set a3 := fun x => evalM jetU3 (A x) (B x)
  set b1 := fun x => evalM jetV1 (A x) (B x) with hb1
  set b2 := fun x => evalM jetV2 (A x) (B x)
  set b3 := fun x => evalM jetV3 (A x) (B x)
  set h := fun x => deriv A x / P41v (A x) (B x) with hh
  have dA : ∀ w ∈ U, HasDerivAt A (deriv A w) w := fun w hw =>
    (hA.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have dB : ∀ w ∈ U, HasDerivAt B (deriv B w) w := fun w hw =>
    (hB.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  -- differentiating `P(A, B) = 0`
  have tang : ∀ w ∈ U, P41u (A w) (B w) * deriv A w + P41v (A w) (B w) * deriv B w = 0 := by
    intro w hw
    have h1 := hasDerivAt_evalM_comp Pmonos (dA w hw) (dB w hw)
    have h0 : HasDerivAt (fun x => evalM Pmonos (A x) (B x)) 0 w := by
      refine (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hw] with y hy using hP y hy
    exact h1.unique h0
  have eA : ∀ w ∈ U, deriv A w = h w * P41v (A w) (B w) := fun w hw => by
    simp only [hh]; field_simp [hPv w hw]
  have eB : ∀ w ∈ U, deriv B w = h w * -P41u (A w) (B w) := fun w hw => by
    have := tang w hw
    simp only [hh]; field_simp [hPv w hw]; linear_combination this
  -- every polynomial moves at rate `h` along `D`
  have dD : ∀ f : List Mono, ∀ w ∈ U,
      HasDerivAt (fun x => evalM f (A x) (B x)) (h w * evalM (Dl f) (A w) (B w)) w := by
    intro f w hw
    refine (hasDerivAt_evalM_comp f (dA w hw) (dB w hw)).congr_deriv ?_
    rw [eA w hw, eB w hw, evalM_Dl]; ring
  have hdiff : DifferentiableOn ℂ h U := by
    refine (hA.deriv hU).div (fun w hw => ?_) hPv
    exact (hasDerivAt_evalM_comp (dV Pmonos) (dA w hw) (dB w hw)).differentiableAt
      |>.differentiableWithinAt
  have JA := jets_of_rate hU hdiff (X := A) (x1 := a1) (x2 := a2) (x3 := a3)
    (fun w hw => by simpa only [ha1, evalM_jetU1, ← eA w hw] using dA w hw)
    (fun w hw => dD jetU1 w hw) (fun w hw => dD jetU2 w hw) hz
  have JB := jets_of_rate hU hdiff (X := B) (x1 := b1) (x2 := b2) (x3 := b3)
    (fun w hw => by simpa only [hb1, evalM_jetV1, ← eB w hw] using dB w hw)
    (fun w hw => dD jetV1 w hw) (fun w hw => dD jetV2 w hw) hz
  obtain ⟨A1, A2, A3⟩ := JA
  obtain ⟨B1, B2, B3⟩ := JB
  -- the certificate along the curve
  have hK : KJ (A z) (deriv A z) (deriv (deriv A) z) (deriv (deriv (deriv A)) z)
      (B z) (deriv B z) (deriv (deriv B) z) (deriv (deriv (deriv B)) z) = 0 := by
    rw [A1, A2, A3, B1, B2, B3, KJ_reparam, KJ_vanishes_on_P41 _ _ (hP z hz), mul_zero]
  rw [KJ_eq] at hK
  obtain ⟨hA0, hA64⟩ := hA0 z hz
  obtain ⟨hB0, hB64⟩ := hB0 z hz
  have hA64' : A z ^ 12 - 64 ≠ 0 := sub_ne_zero.2 hA64
  have hB64' : B z ^ 12 - 64 ≠ 0 := sub_ne_zero.2 hB64
  have hA1 := hA' z hz
  have hB1 := hB' z hz
  simp only [invariantIt, schwarzian, Nw, Dw] at hK ⊢
  field_simp
  linear_combination hK

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
