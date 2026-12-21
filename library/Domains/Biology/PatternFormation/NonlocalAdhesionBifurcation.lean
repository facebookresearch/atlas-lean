/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal adhesion on a periodic interval

We use periodic lifts to the real line. The signed sensing integral is written as a difference
on the positive half of the sensing interval. The sign of the evolution operator is opposite to
that of the first component of the steady-state residual in (4.2b).
-/

@[expose] public section

noncomputable section

namespace NonlocalAdhesion

open MeasureTheory Set Real

/-- With unit sensing radius, response `h`, one-sided weight `ω` and profile `u`, the signed
adhesion signal is the integral of `(h(u(x+r)) − h(u(x−r))) ω(r)` over `0 ≤ r ≤ 1`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Definition 3.2 and Remark 3.3. -/
def signal (h ω u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, (h (u (x + r)) - h (u (x - r))) * ω r

/-- The diffusion-minus-adhesion flux at strength `α`, for response `h`, one-sided weight `ω`
and density `u`, is `u′ − α u K[u]`, with unit diffusion and sensing radius.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (3.1), Lemma 3.1. -/
def flux (h ω : ℝ → ℝ) (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x - α * u x * signal h ω u x

/-- For period `L`, prescribed mean `b`, strength `α`, response `h`, weight `ω` and profile `u`,
the classical steady-state residual pairs the negative spatial derivative of the flux with the
mean error `(∫₀ᴸ u)/L − b`. Periodicity and regularity are imposed on solutions, not on this map.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.1)–(4.2b). -/
def steadyResidual (L b : ℝ) (h ω : ℝ → ℝ) (α : ℝ) (u : ℝ → ℝ) : (ℝ → ℝ) × ℝ :=
  (fun x => -deriv (flux h ω α u) x, (∫ x in (0 : ℝ)..L, u x) / L - b)

/-- For nonzero period `L`, any mean `b`, response `h`, weight `ω` and strength `α`, the
constant density `b` has zero steady-state residual.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.1) and Lemma 4.2. -/
theorem steadyResidual_const {L : ℝ} (hL : L ≠ 0) (b : ℝ) (h ω : ℝ → ℝ) (α : ℝ) :
    steadyResidual L b h ω α (fun _ => b) = 0 := by
  have hf : flux h ω α (fun _ => b) = fun _ => 0 := by
    funext x
    simp [flux, signal]
  ext <;> simp [steadyResidual, hf, smul_eq_mul, mul_div_cancel_left₀, hL]

/-- For any real reflection coordinate `a`, response `h`, weight `ω` and density `u`, applying
`K` to the reflected density `u(a−x)` gives the negative of the reflected signal.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.6. -/
theorem signal_reflect (h ω u : ℝ → ℝ) (a x : ℝ) :
    signal h ω (fun y => u (a - y)) x = -signal h ω u (a - x) := by
  unfold signal
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [show a - (x + r) = a - x - r by ring, show a - (x - r) = a - x + r by ring]
  ring

/-- For any response `h`, weight `ω`, strength `α`, mean `b`, period `L` and profile `u`,
reflection `x ↦ L−x` reflects the differential component of the residual and preserves its
mean component. In particular, reflection preserves the zero set of the steady operator.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemmas 4.4 and 4.6. -/
theorem steadyResidual_reflect (L b : ℝ) (h ω : ℝ → ℝ) (α : ℝ) (u : ℝ → ℝ) :
    steadyResidual L b h ω α (fun y => u (L - y)) =
      (fun x => (steadyResidual L b h ω α u).1 (L - x), (steadyResidual L b h ω α u).2) := by
  have hf : flux h ω α (fun y => u (L - y)) = -(fun y => flux h ω α u (L - y)) := by
    funext y
    simp only [flux, deriv_comp_const_sub, signal_reflect, Pi.neg_apply]
    ring
  apply Prod.ext
  · funext x
    simp only [steadyResidual, hf, deriv.neg, deriv_comp_const_sub, neg_neg]
  · simp only [steadyResidual, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

private theorem flux_periodic (h ω : ℝ → ℝ) (α : ℝ) {u : ℝ → ℝ} {L : ℝ}
    (hu : Function.Periodic u L) : Function.Periodic (flux h ω α u) L := by
  have he : (fun y => u (y + L)) = u := funext hu
  intro x
  have hd := deriv_comp_add_const u L x
  rw [he] at hd
  have hk : signal h ω u (x + L) = signal h ω u x := by
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [show x + L + r = (x + r) + L by ring, show x + L - r = (x - r) + L by ring,
      hu, hu]
  simp only [flux, hu x, hk, hd]

/-- Conservation of total mass between `s ≤ t`. Each spatial slice on `[s,t]` is continuous and
`L`-periodic, and each time trace is continuous up to both endpoints. A jointly continuous `v`
is the classical time derivative on `(s,t)` and the spatial derivative of the flux on `[s,t]`,
for response `h`, weight `ω` and strength `α`. No evolution outside `[s,t]` is assumed.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 3.1. -/
theorem mass_conservation (h ω : ℝ → ℝ) (α L : ℝ) (u v : ℝ → ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hu : ∀ τ ∈ Icc s t, Continuous (u τ)) (hp : ∀ τ ∈ Icc s t, Function.Periodic (u τ) L)
    (hut : ∀ x, ContinuousOn (fun τ => u τ x) (Icc s t)) (hv : Continuous v.uncurry)
    (ht : ∀ τ ∈ Ioo s t, ∀ x, HasDerivAt (fun z => u z x) (v τ x) τ)
    (hx : ∀ τ ∈ Icc s t, ∀ x, HasDerivAt (flux h ω α (u τ)) (v τ x) x) :
    (∫ x in (0 : ℝ)..L, u t x) = ∫ x in (0 : ℝ)..L, u s x := by
  have h₁ (x : ℝ) : (∫ τ in s..t, v τ x) = u t x - u s x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hut x) (fun τ hτ => ht τ hτ x)
      ((hv.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have h₂ (τ : ℝ) (hτ : τ ∈ Icc s t) : (∫ x in (0 : ℝ)..L, v τ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hx τ hτ x)
      ((hv.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    exact sub_eq_zero.mpr (by simpa using flux_periodic h ω α (hp τ hτ) 0)
  have hi : IntegrableOn v.uncurry (uIoc s t ×ˢ uIoc 0 L) :=
    (hv.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub ((hu t ⟨hst, le_rfl⟩).intervalIntegrable _ _)
    ((hu s ⟨le_rfl, hst⟩).intervalIntegrable _ _)]
  simp_rw [← h₁]
  rw [← intervalIntegral_intervalIntegral_swap hi]
  calc
    _ = ∫ _ in s..t, (0 : ℝ) := intervalIntegral.integral_congr fun τ hτ =>
      h₂ τ (uIcc_of_le hst ▸ hτ)
    _ = 0 := by simp

/-- The one-sided sine moment at angular wavenumber `q` is `∫₀¹ sin(qr) ω(r) dr`.
The periodic mode with index `n` has `q = 2πn/L`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (3.4). -/
def sineMoment (ω : ℝ → ℝ) (q : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, sin (q * r) * ω r

/-- The operator `v ↦ v″ − α b h′(b) (K₀[v])′` at background `b` and strength `α`, where `K₀`
uses the identity response and one-sided weight `ω`. This formula uses Lean's totalized `deriv`:
it does not assert that the nonlinear evolution is differentiable for arbitrary `h` or `ω`.
In the source's periodic model, with `h ∈ C²` and `ω ∈ L¹ ∩ L∞(0,1)` under (H1)–(H4) and
(K1)–(K5), it is the spatial part of the PDE linearization on regular perturbations.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.1, (4.3), (4.11) and Remark 4.10. -/
def linearEvolution (h ω : ℝ → ℝ) (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv v) x - α * b * deriv h b * deriv (signal id ω v) x

/-- For the identity adhesion response, the derivative in amplitude of the nonlinear flux
 divergence at `u = b + εv`, evaluated at `ε = 0`, is the spatial linear evolution of `v`.
 At the evaluation point `x`, the perturbation `v`, its derivative and its signed signal must
 be differentiable. The kernel, strength and background are otherwise arbitrary.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.2b)–(4.4), at the homogeneous state. -/
theorem linearEvolution_hasDerivAt (ω v : ℝ → ℝ) (b α x : ℝ)
    (hv : DifferentiableAt ℝ v x) (hv' : DifferentiableAt ℝ (deriv v) x)
    (hk : DifferentiableAt ℝ (signal id ω v) x) :
    HasDerivAt (fun ε => deriv (flux id ω α (fun y => b + ε * v y)) x)
      (linearEvolution id ω α b v x) 0 := by
  let K := signal id ω v
  have hs (ε y : ℝ) : signal id ω (fun z => b + ε * v z) y = ε * K y := by
    change (∫ r in (0 : ℝ)..1, _) = ε * ∫ r in (0 : ℝ)..1, (v (y+r) - v (y-r)) * ω r
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [id_eq]
    ring
  have hf (ε : ℝ) : flux id ω α (fun y => b + ε * v y) = fun y =>
      ε * (deriv v y - α * b * K y) - ε^2 * (α * v y * K y) := by
    funext y
    simp only [flux, deriv_const_add, deriv_const_mul_field, hs]
    ring
  have hA : HasDerivAt (fun y => deriv v y - α * b * K y) (linearEvolution id ω α b v x) x := by
    simpa only [Pi.sub_def, linearEvolution, deriv_id, mul_one, K] using
      hv'.hasDerivAt.sub (hk.hasDerivAt.const_mul (α * b))
  let B := fun y => α * v y * K y
  have hB : DifferentiableAt ℝ B x := (hv.const_mul α).mul hk
  have he (ε : ℝ) : deriv (flux id ω α (fun y => b + ε * v y)) x =
      ε * linearEvolution id ω α b v x - ε^2 * deriv B x := by
    rw [hf]
    exact ((hA.const_mul ε).sub (hB.hasDerivAt.const_mul (ε^2))).deriv
  simp_rw [he]
  simpa [Pi.sub_def] using (((hasDerivAt_id' (0 : ℝ)).mul_const (linearEvolution id ω α b v x)).sub
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (deriv B x)))

private theorem signal_cos (ω : ℝ → ℝ) (q : ℝ) :
    signal id ω (fun y => cos (q * y)) = fun x => (-2 * sineMoment ω q) * sin (q * x) := by
  funext x
  unfold signal sineMoment
  calc
    _ = ∫ r in (0 : ℝ)..1, (-2 * sin (q * x)) * (sin (q * r) * ω r) := by
      apply intervalIntegral.integral_congr
      intro r _
      simp only [id_eq, mul_add, mul_sub, cos_add, cos_sub]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

private theorem signal_sin (ω : ℝ → ℝ) (q : ℝ) :
    signal id ω (fun y => sin (q * y)) = fun x => (2 * sineMoment ω q) * cos (q * x) := by
  funext x
  unfold signal sineMoment
  calc
    _ = ∫ r in (0 : ℝ)..1, (2 * cos (q * x)) * (sin (q * r) * ω r) := by
      apply intervalIntegral.integral_congr
      intro r _
      simp only [id_eq, mul_add, mul_sub, sin_add, sin_sub]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

private theorem cos_deriv (q x : ℝ) :
    HasDerivAt (fun y => cos (q * y)) (-q * sin (q * x)) x := by
  convert ((hasDerivAt_id' x).const_mul q).cos using 1; ring

private theorem sin_deriv (q x : ℝ) :
    HasDerivAt (fun y => sin (q * y)) (q * cos (q * x)) x := by
  convert ((hasDerivAt_id' x).const_mul q).sin using 1; ring

/-- For any response `h`, one-sided weight `ω`, background `b`, strength `α` and wavenumber `q`,
`linearEvolution` multiplies both cosine and sine by `q (2 α b h′(b) M(q) − q)`, including `q = 0`.
This is an operator identity without regularity or mode separation assumptions. Its interpretation
as a PDE growth rate is for periodic modes in the source's model with a `C²` response and an
integrable, essentially bounded weight, not a differentiability claim for arbitrary responses.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 3.11, (4.11) and Remark 4.10. -/
theorem mode_dispersion (h ω : ℝ → ℝ) (b α q x : ℝ) :
    let rate := q * (2 * α * b * deriv h b * sineMoment ω q - q)
    linearEvolution h ω α b (fun y => cos (q * y)) x = rate * cos (q * x) ∧
      linearEvolution h ω α b (fun y => sin (q * y)) x = rate * sin (q * x) := by
  have hc := funext fun y => (cos_deriv q y).deriv
  have hs := funext fun y => (sin_deriv q y).deriv
  constructor
  · simp only [linearEvolution, hc, signal_cos, ((sin_deriv q x).const_mul (-q)).deriv,
      ((sin_deriv q x).const_mul (-2 * sineMoment ω q)).deriv]
    ring
  · simp only [linearEvolution, hs, signal_sin, ((cos_deriv q x).const_mul q).deriv,
      ((cos_deriv q x).const_mul (2 * sineMoment ω q)).deriv]
    ring

/-- For periodic mode `n` at period `L` and mean `b`, the critical strength is
`nπ/(b h′(b) L Mₙ)`, with `Mₙ` the moment at `2πn/L`. Division is totalized; the neutral-mode
interpretation requires the nonvanishing conditions of `neutral_mode_iff`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.7, (4.10). -/
def criticalStrength (h ω : ℝ → ℝ) (L b : ℝ) (n : ℕ) : ℝ :=
  (n * π) / (b * deriv h b * L * sineMoment ω (2 * π * n / L))

/-- For `L > 0`, `n > 0`, `b ≠ 0`, `h′(b) ≠ 0` and a nonzero sine moment at `q=2πn/L`, the
cosine mode is neutral identically in space exactly at `α = nπ/(b h′(b) L Mₙ)`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.7 and Remark 4.10. -/
theorem neutral_mode_iff (h ω : ℝ → ℝ) {L b : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (hb : b ≠ 0) (hd : deriv h b ≠ 0) (hM : sineMoment ω (2 * π * n / L) ≠ 0) (α : ℝ) :
    (∀ x, linearEvolution h ω α b (fun y => cos ((2 * π * n / L) * y)) x = 0) ↔
      α = criticalStrength h ω L b n := by
  let q := 2 * π * n / L
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have hfactor : (q * (2 * α * b * deriv h b * sineMoment ω q - q) = 0) ↔
      α = criticalStrength h ω L b n := by
    rw [mul_eq_zero, or_iff_right hq, sub_eq_zero, criticalStrength]
    change 2 * α * b * deriv h b * sineMoment ω q = 2 * π * n / L ↔ _
    rw [eq_div_iff hL.ne', eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hd) hL.ne') hM)]
    dsimp only [q]
    constructor <;> intro he <;> linarith only [he]
  constructor
  · intro hz
    have hh := hz 0
    rw [(mode_dispersion h ω b α q 0).1] at hh
    exact hfactor.mp (by simpa using hh)
  · intro he x
    rw [(mode_dispersion h ω b α q x).1, hfactor.mpr he, zero_mul]

/-- Weighted cosine coordinates for real even periodic `H²` profiles: sequences `a` with
`∑ aⱼ² < ∞`, with the `ℓ²` norm; the unweighted coefficient at frequency `qⱼ` is
`aⱼ/(1+qⱼ²)`. Constant and positive-frequency modes are both included.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.7), §4.3 and §5.1; Fourier coordinates. -/
abbrev EvenCoordinates := lp (fun _ : ℕ => ℝ) 2

/-- For period `L > 0` and positive tile frequency `d`, reconstruct an even `L/d`-periodic
profile by the cosine series `∑ aⱼ cos(qⱼ x)/(1+qⱼ²)`, `qⱼ = 2πdj/L`. The formula is totalized
outside this parameter range. In these coordinates the sequence norm gives the `H²` topology.
Sources: Buttenschön and Hillen, arXiv:2001.00286, §4.3 and §5.1; Fourier coordinates. -/
def cosineProfile (L : ℝ) (d : ℕ) (a : EvenCoordinates) (x : ℝ) : ℝ :=
  ∑' j : ℕ, let q := 2 * π * d * j / L; a j / (1 + q ^ 2) * cos (q * x)

/-- A single weighted coefficient `a` at index `j` reconstructs the cosine of frequency
`q = 2πdj/L` with amplitude `a/(1+q²)`, also for the constant mode `j = 0`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, §4.3; derived here in Fourier coordinates. -/
theorem cosineProfile_single (L : ℝ) (d j : ℕ) (a x : ℝ) :
    let q := 2 * π * d * j / L
    cosineProfile L d (lp.single 2 j a) x = a / (1 + q ^ 2) * cos (q * x) := by
  unfold cosineProfile
  rw [tsum_eq_single j (fun k hk => by simp [hk])]
  simp

/-- In period `L` and symmetry class `d`, a coefficient pair `(α,a)` solves the steady problem
at mean `b`, response `h` and weight `ω` when its reconstructed profile is `C²` and the
fixed-mean steady residual vanishes.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.1)–(4.2) and (5.2). -/
def IsSolution (L b : ℝ) (h ω : ℝ → ℝ) (d : ℕ) (z : ℝ × EvenCoordinates) : Prop :=
  let u := cosineProfile L d z.2
  ContDiff ℝ 2 u ∧ steadyResidual L b h ω z.1 u = 0

/-- For period `L`, mean `b`, response `h` and weight `ω` in cosine class `d`, a local curve
through strength `a` and constant density `b` is continuous for `|s| < δ`, `δ > 0`, consists of
solutions nontrivial for `s ≠ 0`, and contains every nearby nontrivial solution. Its profile
derivative at zero has physical amplitude `a` in the cosine mode of frequency `2πdj/L`.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Theorem 4.13 and (4.16)–(4.17). -/
def LocalCurve (L b : ℝ) (h ω : ℝ → ℝ) (d j : ℕ) (a δ : ℝ)
    (γ : ℝ → ℝ × EvenCoordinates) : Prop :=
  let base : EvenCoordinates := lp.single 2 0 b
  let q := 2 * π * d * j / L
  0 < δ ∧ ContinuousOn γ (Ioo (-δ) δ) ∧ γ 0 = (a, base) ∧
    HasDerivAt (fun s => (γ s).2) (lp.single 2 j (a * (1 + q ^ 2))) 0 ∧
    (∀ s ∈ Ioo (-δ) δ, IsSolution L b h ω d (γ s) ∧ (s ≠ 0 → (γ s).2 ≠ base)) ∧
    ∃ ε > 0, ∀ z ∈ Metric.ball (a, base) ε, IsSolution L b h ω d z →
      z.2 ≠ base → z ∈ γ '' Ioo (-δ) δ

/-- A `C²` profile whose derivative vanishes simply at the left boundaries of the `2n` equal
tiles in `[0,L]`, with `sign · (−1)ʲ · u′ > 0` on the interior of tile `j`. The two spiky classes
use `sign = ±1` for positive `L` and `n`. For `n = 0` only the `C²` requirement remains.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Definitions 5.4 and 5.6. -/
def Spiky (L : ℝ) (n : ℕ) (sign : ℝ) (u : ℝ → ℝ) : Prop :=
  let z (j : ℕ) : ℝ := j * L / (2 * n)
  ContDiff ℝ 2 u ∧ ∀ j < 2 * n, deriv u (z j) = 0 ∧ deriv (deriv u) (z j) ≠ 0 ∧
    ∀ x ∈ Ioo (z j) (z (j + 1)), 0 < sign * (-1) ^ j * deriv u x

end NonlocalAdhesion
