/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.PlanarFloquet
public import MathlibExt.Analysis.Fourier.PeriodicRealProduct
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-!
# Generalized predator–prey cycles

We order scale functions as `(βs, β₁, β₂, βm)` and elasticities as `(sx, gx, gy, my)`.
The normalized image of a cycle is constant, but its phase variation is not its zero velocity:
the phase variation is the original velocity divided componentwise by the orbit densities.
-/

@[expose] public section

namespace GeneralizedPredatorPrey

open Matrix
open Polynomial (X C)

/-- The three real rate laws `S(X)`, `G(X,Y)` and `M(Y)` are prey production, transfer from
prey to predators, and predator mortality. The vector field is `(S - G, G - M)`.

Sources: C. Kuehn and T. Gross, *Nonlocal Generalized Models of Predator-Prey Systems*,
arXiv:1105.3662, (17). -/
structure Rates where
  production : ℝ → ℝ
  predation : ℝ × ℝ → ℝ
  mortality : ℝ → ℝ

/-- At reference densities `(u,v)`, the four scales are `S(u)/u, G(u,v)/u, G(u,v)/v, M(v)/v`.
The model uses positive densities; Lean's division is total even at zero.

Sources: Kuehn and Gross, arXiv:1105.3662, (20). -/
noncomputable def Rates.scale (r : Rates) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![r.production p.1 / p.1, r.predation p / p.1, r.predation p / p.2, r.mortality p.2 / p.2]

/-- At `(u,v)`, the elasticities are `u S'/S, u G_X/G, v G_Y/G, v M'/M`, with the
rates and derivatives evaluated at their reference arguments. The model uses nonzero reference
rates and differentiability there; `deriv`, `fderiv` and division are totalized in Lean.

Sources: Kuehn and Gross, arXiv:1105.3662, §3 following (21). -/
noncomputable def Rates.elasticity (r : Rates) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![p.1 * deriv r.production p.1 / r.production p.1,
    p.1 * fderiv ℝ r.predation p (1, 0) / r.predation p,
    p.2 * fderiv ℝ r.predation p (0, 1) / r.predation p,
    p.2 * deriv r.mortality p.2 / r.mortality p.2]

/-- A reference state has positive densities and nonzero values of each of the three rates.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, denominators in (18)–(20). -/
structure Rates.Admissible (r : Rates) (p : ℝ × ℝ) : Prop where
  prey_pos : 0 < p.1
  predator_pos : 0 < p.2
  production_ne : r.production p.1 ≠ 0
  predation_ne : r.predation p ≠ 0
  mortality_ne : r.mortality p.2 ≠ 0

/-- The rates `S`, `G`, `M` are differentiable at `u`, `(u,v)`, `v`, respectively.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, linearization of (21). -/
structure Rates.Regular (r : Rates) (p : ℝ × ℝ) : Prop where
  production_diff : DifferentiableAt ℝ r.production p.1
  predation_diff : DifferentiableAt ℝ r.predation p
  mortality_diff : DifferentiableAt ℝ r.mortality p.2

/-- A path `(u(t),v(t))` solves the predator–prey equations when
`u' = S(u) - G(u,v)` and `v' = G(u,v) - M(v)` at every time.

Sources: Kuehn and Gross, arXiv:1105.3662, (17). -/
def Rates.IsOrbit (r : Rates) (p : ℝ → ℝ × ℝ) : Prop := ∀ t,
  HasDerivAt (fun τ ↦ (p τ).1) (r.production (p t).1 - r.predation (p t)) t ∧
  HasDerivAt (fun τ ↦ (p τ).2) (r.predation (p t) - r.mortality (p t).2) t

/-- At reference `p=(u,v)` and relative densities `z=(x,y)`, put `s=S(xu)/S(u)`,
`g=G(xu,yv)/G(u,v)`, `m=M(yv)/M(v)`. The relative vector field is
`(βs(s-x)-β₁(g-x), β₂(g-y)-βm(m-y))`; division at zero is totalized.

Sources: Kuehn and Gross, arXiv:1105.3662, (19)–(21). -/
noncomputable def Rates.normalizedField (r : Rates) (p z : ℝ × ℝ) : Fin 2 → ℝ :=
  let b := r.scale p
  let s := r.production (z.1 * p.1) / r.production p.1
  let g := r.predation (z.1 * p.1, z.2 * p.2) / r.predation p
  let m := r.mortality (z.2 * p.2) / r.mortality p.2
  ![b 0 * (s - z.1) - b 1 * (g - z.1), b 2 * (g - z.2) - b 3 * (m - z.2)]

/-- The two relative densities have the normalized field as their derivative at `t`,
and the reference orbit has relative densities `(1,1)`.

* `p` solves (17).
* `q` solves the same equations (17).
* Both components of `p(t)` are positive.
* `S`, `G`, and `M` are nonzero at their respective reference arguments at `t`.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, (18)–(21). -/
theorem normalized_orbit {r : Rates} {p q : ℝ → ℝ × ℝ} (hp : r.IsOrbit p) (hq : r.IsOrbit q)
    (t : ℝ) (ha : r.Admissible (p t)) :
    HasDerivAt (fun τ ↦ ![(q τ).1 / (p τ).1, (q τ).2 / (p τ).2])
      (r.normalizedField (p t) ((q t).1 / (p t).1, (q t).2 / (p t).2)) t ∧
    ((p t).1 / (p t).1, (p t).2 / (p t).2) = ((1, 1) : ℝ × ℝ) := by
  obtain ⟨hx, hy, hs, hg, hm⟩ := ha
  have hu := hx.ne'
  have hv := hy.ne'
  refine ⟨hasDerivAt_pi.mpr (fun i ↦ ?_), by simp [hu, hv]⟩
  fin_cases i
  · apply ((hq t).1.fun_div (hp t).1 hu).congr_deriv
    simp [Rates.normalizedField, Rates.scale, hu, hv]
    field_simp
    ring
  · apply ((hq t).2.fun_div (hp t).2 hv).congr_deriv
    simp [Rates.normalizedField, Rates.scale, hu, hv]
    field_simp
    ring

/-- For scales `b=(βs,β₁,β₂,βm)`, elasticities `e=(sx,gx,gy,my)`, and relative velocities
`a=βs-β₁, c=β₂-βm`, the moduli derivatives in scale order are
`βs a(sx-1), β₁(a gx-a+c gy), β₂(c gy-c+a gx), βm c(my-1)`.

Sources: Kuehn and Gross, arXiv:1105.3662, Theorem 4.2, (24). -/
def moduliField (b e : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := b 0 - b 1
  let c := b 2 - b 3
  ![b 0 * a * (e 0 - 1), b 1 * (a * e 1 - a + c * e 2),
    b 2 * (c * e 2 - c + a * e 1), b 3 * c * (e 3 - 1)]

private theorem linear_pair (L : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ) :
    L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  rw [show (x, y) = x • ((1, 0) : ℝ × ℝ) + y • (0, 1) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The elasticities are the four derivatives at one of the normalized rates: first `s` in
its prey argument, then `g` in each coordinate with the other coordinate fixed at one, and
finally `m` in its predator argument.

* `S`, `G`, and `M` are differentiable at their reference arguments at `p=(u,v)`.

The biological normalization uses nonzero reference rates; the identities hold for total division.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, (19) and the definitions following (21). -/
theorem elasticity_hasDerivAt {r : Rates} {p : ℝ × ℝ} (hd : r.Regular p) :
    HasDerivAt (fun x ↦ r.production (x * p.1) / r.production p.1) (r.elasticity p 0) 1 ∧
    HasDerivAt (fun x ↦ r.predation (x * p.1, p.2) / r.predation p) (r.elasticity p 1) 1 ∧
    HasDerivAt (fun y ↦ r.predation (p.1, y * p.2) / r.predation p) (r.elasticity p 2) 1 ∧
    HasDerivAt (fun y ↦ r.mortality (y * p.2) / r.mortality p.2) (r.elasticity p 3) 1 := by
  have du := (hasDerivAt_id' (𝕜 := ℝ) 1).mul_const p.1
  have dv := (hasDerivAt_id' (𝕜 := ℝ) 1).mul_const p.2
  simp only [one_mul] at du dv
  have ds := hd.production_diff.hasDerivAt.comp_of_eq 1 du (by simp)
  have dm := hd.mortality_diff.hasDerivAt.comp_of_eq 1 dv (by simp)
  have dx := hd.predation_diff.hasFDerivAt.comp_hasDerivAt_of_eq 1
    (du.prodMk (hasDerivAt_const 1 p.2)) (by simp)
  have dy := hd.predation_diff.hasFDerivAt.comp_hasDerivAt_of_eq 1
    ((hasDerivAt_const 1 p.1).prodMk dv) (by simp)
  refine ⟨(ds.div_const _).congr_deriv ?_, (dx.div_const _).congr_deriv ?_,
    (dy.div_const _).congr_deriv ?_, (dm.div_const _).congr_deriv ?_⟩
  · simp [Rates.elasticity, mul_comm]
  · rw [linear_pair _ p.1 0]
    simp [Rates.elasticity]
  · rw [linear_pair _ 0 p.2]
    simp [Rates.elasticity]
  · simp [Rates.elasticity, mul_comm]

/-- The four scale ratios have derivative given by the moduli field (24) at `t`.

* The reference path `p` solves (17).
* At `p(t)` both densities are positive and all three reference rates are nonzero.
* `S` at the prey density, `G` at the density pair, and `M` at the predator density are
  differentiable.

Sources: Kuehn and Gross, arXiv:1105.3662, Theorem 4.2, (24). -/
theorem scale_hasDerivAt {r : Rates} {p : ℝ → ℝ × ℝ} (hp : r.IsOrbit p) (t : ℝ)
    (ha : r.Admissible (p t)) (hd : r.Regular (p t)) :
    HasDerivAt (fun τ ↦ r.scale (p τ)) (moduliField (r.scale (p t)) (r.elasticity (p t))) t := by
  obtain ⟨hx, hy, hs, hg, hm⟩ := ha
  have hu := hx.ne'
  have hv := hy.ne'
  obtain ⟨du, dv⟩ := hp t
  have dS := hd.production_diff.hasDerivAt.comp t du
  have dM := hd.mortality_diff.hasDerivAt.comp t dv
  have dG := hd.predation_diff.hasFDerivAt.comp_hasDerivAt t (du.prodMk dv)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (dS.fun_div du hu).congr_deriv
    dsimp [moduliField, Rates.scale, Rates.elasticity, Function.comp_def]
    field_simp
  · apply (dG.fun_div du hu).congr_deriv
    dsimp [moduliField, Rates.scale, Rates.elasticity, Function.comp_def]
    rw [linear_pair]
    field_simp
    ring
  · apply (dG.fun_div dv hv).congr_deriv
    dsimp [moduliField, Rates.scale, Rates.elasticity, Function.comp_def]
    rw [linear_pair]
    field_simp
    ring
  · apply (dM.fun_div dv hv).congr_deriv
    dsimp [moduliField, Rates.scale, Rates.elasticity, Function.comp_def]
    field_simp

/-- No nonconstant `T`-periodic orbit can realize `e` with positive densities and nonzero,
differentiable rates along it, under the following hypothesis.

* The moduli equations for `e` have no `T`-periodic solution whose four scales are nonzero at
  every time and which has a prey or predator gain–loss imbalance at some time.

The four scale ratios on an admissible orbit never vanish. Balanced constant scales solve the
moduli equations for any elasticities but cannot yield a cycle.

Sources: Kuehn and Gross, arXiv:1105.3662, Corollary 4.3; admissible-scale refinement derived here.
-/
theorem no_orbit_of_no_periodic_scales {T : ℝ} {e : ℝ → Fin 4 → ℝ}
    (h : ¬ ∃ b : ℝ → Fin 4 → ℝ, Function.Periodic b T ∧ (∀ t i, b t i ≠ 0) ∧
      (∀ t, HasDerivAt b (moduliField (b t) (e t)) t) ∧
      ∃ t, b t 0 ≠ b t 1 ∨ b t 2 ≠ b t 3) :
    ¬ ∃ (r : Rates) (p : ℝ → ℝ × ℝ), r.IsOrbit p ∧ Function.Periodic p T ∧
      (∃ t, p t ≠ p 0) ∧ ∀ t, r.Admissible (p t) ∧ r.Regular (p t) ∧ r.elasticity (p t) = e t := by
  rintro ⟨r, p, hp, hT, ⟨s, hs⟩, hr⟩
  apply h
  refine ⟨fun t ↦ r.scale (p t), fun t ↦ congrArg r.scale (hT t), ?_, fun t ↦ ?_, ?_⟩
  · intro t i
    have hA := (hr t).1
    fin_cases i
    · exact div_ne_zero hA.production_ne hA.prey_pos.ne'
    · exact div_ne_zero hA.predation_ne hA.prey_pos.ne'
    · exact div_ne_zero hA.predation_ne hA.predator_pos.ne'
    · exact div_ne_zero hA.mortality_ne hA.predator_pos.ne'
  · rw [← (hr t).2.2]
    exact scale_hasDerivAt hp t (hr t).1 (hr t).2.1
  · by_contra! hall
    have hz (t : ℝ) : HasDerivAt p 0 t := by
      obtain ⟨hx, hy⟩ := hall t
      have hu := (hr t).1.prey_pos.ne'
      have hv := (hr t).1.predator_pos.ne'
      simp [Rates.scale, hu, hv] at hx hy
      change HasDerivAt p ((0, 0) : ℝ × ℝ) t
      simpa [hx, hy] using (hp t).1.prodMk (hp t).2
    exact hs (is_const_of_deriv_eq_zero (fun t ↦ (hz t).differentiableAt)
      (fun t ↦ (hz t).deriv) s 0)

/-- The linearization of the normalized field at unit densities has diagonal entries
`βs(sx-1)-β₁(gx-1), β₂(gy-1)-βm(my-1)` and off-diagonal entries `-β₁ gy, β₂ gx`.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, derived by differentiating (21). -/
def jacobian (b e : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b 0 * (e 0 - 1) - b 1 * (e 1 - 1), -b 1 * e 2;
    b 2 * e 1, b 2 * (e 2 - 1) - b 3 * (e 3 - 1)]

/-- Along the line through the normalized state `(1,1)` at any velocity `(a,c)`, the
normalized field has derivative `J (a,c)`.

* The three rates are differentiable at their reference arguments at `p`.

Model interpretation uses nonzero denominators; the identity holds even for totalized division.

Sources: Kuehn and Gross, arXiv:1105.3662, §3, derivative of (21). -/
theorem normalizedField_direction {r : Rates} {p : ℝ × ℝ}
    (hd : r.Regular p) (a c : ℝ) :
    HasDerivAt (fun h : ℝ ↦ r.normalizedField p (1 + h * a, 1 + h * c))
      ((jacobian (r.scale p) (r.elasticity p)).mulVec ![a, c]) 0 := by
  have dx := ((hasDerivAt_id' (𝕜 := ℝ) 0).mul_const a).const_add 1
  have dy := ((hasDerivAt_id' (𝕜 := ℝ) 0).mul_const c).const_add 1
  simp only [one_mul] at dx dy
  have hS := hd.production_diff.hasDerivAt.comp_of_eq 0 (dx.mul_const p.1) (by simp)
  have hM := hd.mortality_diff.hasDerivAt.comp_of_eq 0 (dy.mul_const p.2) (by simp)
  have hG := hd.predation_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((dx.mul_const p.1).prodMk (dy.mul_const p.2)) (by simp)
  let b := r.scale p
  have ds := hS.div_const (r.production p.1)
  have dg := hG.div_const (r.predation p)
  have dm := hM.div_const (r.mortality p.2)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (((ds.sub dx).const_mul (b 0)).sub ((dg.sub dx).const_mul (b 1))).congr_deriv
    rw [linear_pair _ (a * p.1) (c * p.2)]
    simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, Rates.scale, Rates.elasticity,
      div_eq_mul_inv]
    ring
  · apply (((dg.sub dy).const_mul (b 2)).sub ((dm.sub dy).const_mul (b 3))).congr_deriv
    rw [linear_pair _ (a * p.1) (c * p.2)]
    simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, Rates.scale, Rates.elasticity,
      div_eq_mul_inv]
    ring

/-- The relative phase velocity is `(βs-β₁, β₂-βm)`. For a positive-density orbit of (17),
these differences equal `(u'/u,v'/v)` by the definitions of the four scales.

Sources: Kuehn and Gross, arXiv:1105.3662, §2.2 and (17)–(20); phase coordinates derived here. -/
def phaseVelocity (b : Fin 4 → ℝ) : Fin 2 → ℝ := ![b 0 - b 1, b 2 - b 3]

/-- There is a principal fundamental matrix of the normalized linearization whose
characteristic polynomial after one period is `(X-1)(X-exp(∫₀ᵀ H(t) dt))`, where
`H=βs(sx-1)-β₁(gx-1)+β₂(gy-1)-βm(my-1)`. The second root may equal one.

* `p` solves (17).
* `p` is `T`-periodic.
* At every time the densities are positive and all three rates are nonzero.
* The three rates are differentiable at their reference arguments at every time.
* The relative velocity `(βs-β₁, β₂-βm)` at zero is nonzero.
* The normalized Jacobian is continuous in time.

Sources: Kuehn and Gross, arXiv:1105.3662, §2.2 and §3, (21)–(22). -/
theorem floquet_charpoly {r : Rates} {p : ℝ → ℝ × ℝ} {T : ℝ} (hp : r.IsOrbit p)
    (hper : Function.Periodic p T) (ha : ∀ t, r.Admissible (p t)) (hd : ∀ t, r.Regular (p t))
    (hn : phaseVelocity (r.scale (p 0)) ≠ 0)
    (hA : Continuous (fun t ↦ jacobian (r.scale (p t)) (r.elasticity (p t)))) :
    let b := fun t ↦ r.scale (p t)
    let e := fun t ↦ r.elasticity (p t)
    ∃ Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Φ 0 = 1 ∧
      (∀ t, HasDerivAt Φ (jacobian (b t) (e t) * Φ t) t) ∧
      (Φ T).charpoly = (X - 1) * (X - C (Real.exp (∫ t in 0..T,
        b t 0 * (e t 0 - 1) - b t 1 * (e t 1 - 1) + b t 2 * (e t 2 - 1)
          - b t 3 * (e t 3 - 1)))) := by
  intro b e
  let v := fun t ↦ phaseVelocity (b t)
  have hv (t : ℝ) : HasDerivAt v ((jacobian (b t) (e t)).mulVec (v t)) t := by
    have hb := hasDerivAt_pi.mp (scale_hasDerivAt hp t (ha t) (hd t))
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · apply ((hb 0).sub (hb 1)).congr_deriv
      simp [v, phaseVelocity, moduliField, jacobian, b, e, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
    · apply ((hb 2).sub (hb 3)).congr_deriv
      simp [v, phaseVelocity, moduliField, jacobian, b, e, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
  have hr : p T = p 0 := by simpa using hper 0
  obtain ⟨Φ, h0, hΦ, hc⟩ := PlanarFloquet.exists_fundamental_charpoly hA hn
    (congrArg (fun z ↦ phaseVelocity (r.scale z)) hr) hv
  refine ⟨Φ, h0, hΦ, hc.trans ?_⟩
  congr 4
  apply intervalIntegral.integral_congr
  intro t _
  simp [jacobian, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

open PeriodicRealFourier

local notation "ℱ" => fun {T : ℝ} (h : 0 < T) (f : ℝ → ℝ) ↦
  AddCircle.fourierCoeffOn h (fun t ↦ (f t : ℂ))
local infixr:72 " ⋆ " => fun (f g : ℤ → ℂ) (k : ℤ) ↦ ∑' j : ℤ, f j * g (k - j)

private theorem coeff_mul {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (pf : Function.Periodic f T) (pg : Function.Periodic g T) :
    ℱ hT (f * g) = ℱ hT f ⋆ ℱ hT g := funext fun k ↦ (hasSum_product hT hf hg pf pg k).tsum_eq.symm

/-- At each integer `k`, multiply each scale coefficient by `2πik/T`. The result is the
corresponding right hand side of (24) with products replaced by discrete convolutions and one
replaced by the unit impulse. The mortality elasticity is `my`, from the derivative of `M`.

* `T > 0`.
* All four scale functions `b` are `T`-periodic.
* All four elasticity functions `e` are continuous and `T`-periodic.
* The four scales have derivatives given by the moduli equations (24) at every time.

Sources: Kuehn and Gross, arXiv:1105.3662, Theorem 4.2 and Proposition 6.1, (24) and (36);
the mortality row is transformed directly from (24). -/
theorem fourier_moduli {T : ℝ} (hT : 0 < T) (b e : Fin 4 → ℝ → ℝ)
    (ce : ∀ i, Continuous (e i))
    (pb : ∀ i, Function.Periodic (b i) T) (pe : ∀ i, Function.Periodic (e i) T)
    (hb : ∀ i t, HasDerivAt (b i) (moduliField (fun j ↦ b j t) (fun j ↦ e j t) i) t)
    (i : Fin 4) (k : ℤ) :
    let B := fun j ↦ ℱ hT (b j)
    let E := fun j ↦ ℱ hT (e j)
    let a := B 0 - B 1
    let c := B 2 - B 3
    let δ := Pi.single (0 : ℤ) (1 : ℂ)
    (2 * Real.pi * Complex.I * k / T) * B i k =
      ![(B 0 ⋆ a) ⋆ (E 0 - δ), B 1 ⋆ ((a ⋆ E 1) - a + (c ⋆ E 2)),
        B 2 ⋆ ((c ⋆ E 2) - c + (a ⋆ E 1)), (B 3 ⋆ c) ⋆ (E 3 - δ)] i k := by
  dsimp only
  have cb (j : Fin 4) : Continuous (b j) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hb j t).continuousAt
  let a := b 0 - b 1
  let c := b 2 - b 3
  let q : Fin 4 → ℝ → ℝ := ![b 0 * a * (e 0 - 1), b 1 * (a * e 1 - a + c * e 2),
    b 2 * (c * e 2 - c + a * e 1), b 3 * c * (e 3 - 1)]
  have ht (j : Fin 4) (t : ℝ) : HasDerivAt (b j) (q j t) t := by
    fin_cases j <;> exact hb _ t
  have cq : Continuous (q i) := by fin_cases i <;> dsimp [q, a, c] <;> fun_prop
  rw [← coeff_derivative hT (pb i) (ht i) cq k]
  let R (f : ℝ → ℝ) (F : ℤ → ℂ) := Continuous f ∧ Function.Periodic f T ∧ ℱ hT f = F
  have mulR {f g F G} (x : R f F) (y : R g G) : R (f * g) (F ⋆ G) := by
    refine ⟨x.1.mul y.1, x.2.1.mul y.2.1, ?_⟩
    rw [coeff_mul hT x.1 y.1 x.2.1 y.2.1, x.2.2, y.2.2]
  have subR {f g F G} (x : R f F) (y : R g G) : R (f - g) (F - G) := by
    refine ⟨x.1.sub y.1, fun t ↦ congrArg₂ (· - ·) (x.2.1 t) (y.2.1 t), ?_⟩
    rw [coeff_sub hT x.1 y.1, x.2.2, y.2.2]
  have addR {f g F G} (x : R f F) (y : R g G) : R (f + g) (F + G) := by
    refine ⟨x.1.add y.1, x.2.1.add y.2.1, ?_⟩
    rw [coeff_add hT x.1 y.1, x.2.2, y.2.2]
  have rb (j) : R (b j) (ℱ hT (b j)) := ⟨cb j, pb j, rfl⟩
  have re (j) : R (e j) (ℱ hT (e j)) := ⟨ce j, pe j, rfl⟩
  let _ : Fact (0 < T - 0) := ⟨sub_pos.mpr hT⟩
  have one : R 1 (Pi.single 0 1) :=
    ⟨continuous_const, fun _ ↦ rfl, fourierCoeff_const (T := T - 0) (1 : ℂ)⟩
  have ra := subR (rb 0) (rb 1)
  have rc := subR (rb 2) (rb 3)
  fin_cases i
  · exact congrFun (mulR (mulR (rb 0) ra) (subR (re 0) one)).2.2 k
  · exact congrFun (mulR (rb 1) (addR (subR (mulR ra (re 1)) ra) (mulR rc (re 2)))).2.2 k
  · exact congrFun (mulR (rb 2) (addR (subR (mulR rc (re 2)) rc) (mulR ra (re 1)))).2.2 k
  · exact congrFun (mulR (mulR (rb 3) rc) (subR (re 3) one)).2.2 k

/-- The scale–elasticity correlation `C` is the real part of the zero-frequency convolution of
`β̂` and `ê-δ₀`. For continuous periodic signals the convolution converges. This is the
mean of the product `β(e-1)`, not a covariance of two centered signals.

* `T > 0`; the coefficients use the interval `[0,T]` and normalization `1/T`.

Sources: Kuehn and Gross, arXiv:1105.3662, Theorem 7.1, (39). -/
noncomputable def alignment {T : ℝ} (hT : 0 < T) (b e : ℝ → ℝ) : ℝ :=
  ((ℱ hT b ⋆ (ℱ hT e - Pi.single 0 1)) 0).re

/-- The alignment equals the mean of `b(e-1)`. It is also the zero-mode product
`Re b̂₀ (Re ê₀-1)` plus twice the sum of `Re b̂ₖ Re êₖ + Im b̂ₖ Im êₖ` over positive frequencies.

* `T > 0`.
* The real scale `b` is continuous and `T`-periodic.
* The real elasticity `e` is continuous and `T`-periodic.

Sources: Kuehn and Gross, arXiv:1105.3662, Theorem 7.1 and Proposition 7.2, (39)–(41). -/
theorem alignment_formulas {T : ℝ} (hT : 0 < T) {b e : ℝ → ℝ} (hb : Continuous b)
    (he : Continuous e) (pb : Function.Periodic b T) (pe : Function.Periodic e T) :
    alignment hT b e = T⁻¹ * (∫ t in 0..T, b t * (e t - 1)) ∧
    alignment hT b e = (ℱ hT b 0).re * ((ℱ hT e 0).re - 1) + 2 * ∑' k : ℕ+,
      ((ℱ hT b k).re * (ℱ hT e k).re + (ℱ hT b k).im * (ℱ hT e k).im) := by
  have he' : Continuous (e - 1) := he.sub continuous_const
  have pe' : Function.Periodic (e - 1) T := fun t ↦ by simp [pe t]
  have h1 : ℱ hT (e - 1) = ℱ hT e - Pi.single 0 1 := by
    rw [coeff_sub hT he (g := 1) continuous_const]
    let _ : Fact (0 < T - 0) := ⟨sub_pos.mpr hT⟩
    exact congrArg (fun a : ℤ → ℂ ↦ ℱ hT e - a) (fourierCoeff_const (T := T - 0) (1 : ℂ))
  have hav : alignment hT b e = T⁻¹ * (∫ t in 0..T, b t * (e t - 1)) := by
    unfold alignment
    rw [← h1, ← coeff_mul hT hb he' pb pe', coeff_zero, Complex.ofReal_re]
    rfl
  refine ⟨hav, hav.trans ?_⟩
  have h := mean_product hT hb he' pb pe'
  rw [h1] at h
  have hk (k : ℕ+) : (k : ℤ) ≠ 0 := by exact_mod_cast k.ne_zero
  simpa [Pi.single_apply, hk, Ne.symm (hk _)] using h

/-- The principal monodromy has characteristic polynomial `(X-1)(X-λ)` with
`λ=exp(T(C₁-C₂))`. Its transverse multiplier has modulus below one exactly when the predation
alignment `C₂` exceeds the production alignment `C₁`.

* `T > 0`.
* The reference path solves (17).
* The reference path is `T`-periodic.
* Both densities are positive and all three reference rates are nonzero at every time.
* All three rates are differentiable at their reference arguments at every time.
* The relative phase velocity at time zero is nonzero.
* All four elasticities are continuous along the orbit.
* The predator elasticities satisfy `gy = my = 1` along the whole orbit.

Sources: Kuehn and Gross, arXiv:1105.3662, (22), Theorem 7.1, (39). -/
theorem floquet_stability {T : ℝ} (hT : 0 < T) {r : Rates} {p : ℝ → ℝ × ℝ}
    (hp : r.IsOrbit p) (pp : Function.Periodic p T) (ha : ∀ t, r.Admissible (p t))
    (hd : ∀ t, r.Regular (p t)) (hn : phaseVelocity (r.scale (p 0)) ≠ 0)
    (ce : ∀ i, Continuous (fun t ↦ r.elasticity (p t) i))
    (hlin : ∀ t, r.elasticity (p t) 2 = 1 ∧ r.elasticity (p t) 3 = 1) :
    let b := fun i t ↦ r.scale (p t) i
    let e := fun i t ↦ r.elasticity (p t) i
    let c₁ := alignment hT (b 0) (e 0)
    let c₂ := alignment hT (b 1) (e 1)
    let μ := Real.exp (T * (c₁ - c₂))
    (∃ Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Φ 0 = 1 ∧
      (∀ t, HasDerivAt Φ (jacobian (r.scale (p t)) (r.elasticity (p t)) * Φ t) t) ∧
      (Φ T).charpoly = (X - 1) * (X - C μ)) ∧ (|μ| < 1 ↔ c₂ > c₁) := by
  intro b e c₁ c₂ μ
  have cb (i : Fin 4) : Continuous (b i) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_pi.mp (scale_hasDerivAt hp t (ha t) (hd t)) i).continuousAt
  have pb (i : Fin 4) : Function.Periodic (b i) T := fun t ↦ congrArg (fun z ↦ r.scale z i) (pp t)
  have pe (i : Fin 4) : Function.Periodic (e i) T :=
    fun t ↦ congrArg (fun z ↦ r.elasticity z i) (pp t)
  have ja : Continuous (fun t ↦ jacobian (r.scale (p t)) (r.elasticity (p t))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j
    · exact ((cb 0).mul ((ce 0).sub continuous_const)).sub
        ((cb 1).mul ((ce 1).sub continuous_const))
    · exact (cb 1).neg.mul (ce 2)
    · exact (cb 2).mul (ce 1)
    · exact ((cb 2).mul ((ce 2).sub continuous_const)).sub
        ((cb 3).mul ((ce 3).sub continuous_const))
  obtain ⟨Φ, h0, hΦ, hχ⟩ := floquet_charpoly hp pp ha hd hn ja
  refine ⟨⟨Φ, h0, hΦ, ?_⟩, ?_⟩
  · rw [hχ]
    have hc₁ := (alignment_formulas hT (cb 0) (ce 0) (pb 0) (pe 0)).1
    have hc₂ := (alignment_formulas hT (cb 1) (ce 1) (pb 1) (pe 1)).1
    have hint (i : Fin 4) : IntervalIntegrable (fun t ↦ b i t * (e i t - 1))
        MeasureTheory.volume 0 T :=
      ((cb i).mul ((ce i).sub continuous_const)).intervalIntegrable 0 T
    have heq : (∫ t in 0..T, b 0 t * (e 0 t - 1) - b 1 t * (e 1 t - 1)
        + b 2 t * (e 2 t - 1) - b 3 t * (e 3 t - 1)) = T * (c₁ - c₂) := by
      have he₂ (t : ℝ) : e 2 t = 1 := (hlin t).1
      have he₃ (t : ℝ) : e 3 t = 1 := (hlin t).2
      simp only [he₂, he₃, sub_self, mul_zero, add_zero, sub_zero]
      rw [intervalIntegral.integral_sub (hint 0) (hint 1)]
      dsimp only [c₁, c₂]
      rw [hc₁, hc₂]
      field_simp
      rfl
    exact congrArg (fun z ↦ (X - 1) * (X - C (Real.exp z))) heq
  · dsimp only [μ]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    constructor
    · intro h
      by_contra! h'
      exact h.not_ge (mul_nonneg hT.le (sub_nonneg.mpr h'))
    · exact fun h ↦ mul_neg_of_pos_of_neg hT (sub_neg.mpr h)

end GeneralizedPredatorPrey
