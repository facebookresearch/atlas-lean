/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIS
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.LinearAlgebra.Matrix.HurwitzBlockTriangular
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# Approximate aggregation of the primary–opportunistic coinfection model

The aggregated SIS field describes the slow dynamics on the fast equilibrium plane. Assume that
$r,m,\delta>0$, that $0<a_V<a_U<1$, and that $\lambda,\beta_U,\beta_V,\gamma,\mu_U,\mu_V$ and all
competition coefficients are nonnegative. If a nonnegative reduced equilibrium `e` has positive
infected population and a Hurwitz Jacobian, then for every `η > 0` and all sufficiently small
`ε > 0` there is a nonnegative, locally asymptotically stable full equilibrium within distance
`η` of `liftState p e`.

## References

* [M. Marvá, E. Venturino and R. Bravo de la Parra, *A time scales approach to coinfection
  by opportunistic diseases* (§2, equations (5)–(7))][marva2014coinfection]
* [M. Marvá, E. Venturino and R. Bravo de la Parra, *A Time Scales Approach to Coinfection
  by Opportunistic Diseases* (§2.4, equations (4)–(8))][marva2015coinfection]
-/

@[expose] public section

namespace WantedExt.Biology.CoinfectionAggregationWanted

open Filter
open scoped Topology

/-- Parameters of the primary–opportunistic coinfection model; competition indices
`0`, `1`, `2` denote `S`, `U`, `V`, respectively. The fields are the real numbers $r$, $m$,
$a_U$, $a_V$, $\beta_U$, $\beta_V$, $\gamma$, $\mu_U$, $\mu_V$, $\lambda$ (`transmission`) and
$\delta$, and the $3 \times 3$ real matrix $c$. -/
structure Parameters where
  r : ℝ
  m : ℝ
  aU : ℝ
  aV : ℝ
  βU : ℝ
  βV : ℝ
  γ : ℝ
  μU : ℝ
  μV : ℝ
  transmission : ℝ
  δ : ℝ
  c : Matrix (Fin 3) (Fin 3) ℝ

/-- The limiting fraction of primary-infected hosts that are coinfected:
$\nu^* = 0$ if $\lambda \le \delta$, and $\nu^* = 1 - \delta/\lambda$ otherwise, where $\lambda$ is
`transmission`. -/
noncomputable def fastFraction (p : Parameters) : ℝ :=
  if p.transmission ≤ p.δ then 0 else 1 - p.δ / p.transmission

/-- The demographic and primary-infection terms in compartment order `(S, U, V)`. At
$x = (S, U, V)$ its components are
$rS + a_U r U + a_V r V - mS - (c_{SS} S + c_{SU} U + c_{SV} V) S - \beta_U S U - \beta_V S V +
\gamma U$, $-mU - (c_{US} S + c_{UU} U + c_{UV} V) U + \beta_U S U + \beta_V S V - \gamma U -
\mu_U U$ and $-mV - (c_{VS} S + c_{VU} U + c_{VV} V) V - \mu_V V$, where
$c_{XY}$ is the entry of $c$ at the indices of $X$ and $Y$ (`0`, `1`, `2` for `S`, `U`, `V`). -/
def slowField (p : Parameters) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let S := x 0
  let U := x 1
  let V := x 2
  ![p.r * S + p.aU * p.r * U + p.aV * p.r * V - p.m * S -
      (p.c 0 0 * S + p.c 0 1 * U + p.c 0 2 * V) * S -
      p.βU * S * U - p.βV * S * V + p.γ * U,
    -p.m * U - (p.c 1 0 * S + p.c 1 1 * U + p.c 1 2 * V) * U +
      p.βU * S * U + p.βV * S * V - p.γ * U - p.μU * U,
    -p.m * V - (p.c 2 0 * S + p.c 2 1 * U + p.c 2 2 * V) * V - p.μV * V]

/-- The full vector field on fast time `τ`; its biological domain has `U + V > 0`. At
$x = (S, U, V)$, with $g$ = `slowField` at $x$ and $f = \lambda U V/(U + V) - \delta V$, where
$\lambda$ is `transmission` and the quotient is $0$ when $U + V = 0$, its components are
$\varepsilon g_S$, $-f + \varepsilon g_U$ and $f + \varepsilon g_V$. -/
noncomputable def fullField (p : Parameters) (ε : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let g := slowField p x
  let f := p.transmission * x 1 * x 2 / (x 1 + x 2) - p.δ * x 2
  ![ε * g 0, -f + ε * g 1, f + ε * g 2]

/-- The seven coefficients of the demographic primary-disease SIS reduction: the real numbers
$\bar a$ (`a`), $\bar c_{SI}$ (`cSI`), $\bar c_{IS}$ (`cIS`), $\bar c_{II}$ (`cII`),
$\bar\beta$ (`β`), $\bar\gamma$ (`γ`) and $\bar\mu$ (`μ`). -/
structure AveragedCoefficients where
  a : ℝ
  cSI : ℝ
  cIS : ℝ
  cII : ℝ
  β : ℝ
  γ : ℝ
  μ : ℝ

/-- Averaging over primary-only and coinfected hosts at the fast equilibrium. With
$\nu = \nu^*$ = `fastFraction`, the coefficients are $\bar a = (1 - \nu) a_U + \nu a_V$,
$\bar c_{SI} = (1 - \nu) c_{SU} + \nu c_{SV}$, $\bar c_{IS} = (1 - \nu) c_{US} + \nu c_{VS}$,
$\bar c_{II} = (1 - \nu)^2 c_{UU} + (1 - \nu) \nu (c_{UV} + c_{VU}) + \nu^2 c_{VV}$,
$\bar\beta = (1 - \nu) \beta_U + \nu \beta_V$, $\bar\gamma = (1 - \nu) \gamma$ and
$\bar\mu = (1 - \nu) \mu_U + \nu \mu_V$, where $c_{XY}$ is the entry of $c$ at the indices of $X$
and $Y$ (`0`, `1`, `2` for `S`, `U`, `V`). -/
noncomputable def averagedCoefficients (p : Parameters) : AveragedCoefficients :=
  let ν := fastFraction p
  { a := (1 - ν) * p.aU + ν * p.aV
    cSI := (1 - ν) * p.c 0 1 + ν * p.c 0 2
    cIS := (1 - ν) * p.c 1 0 + ν * p.c 2 0
    cII := (1 - ν) ^ 2 * p.c 1 1 +
      (1 - ν) * ν * (p.c 1 2 + p.c 2 1) + ν ^ 2 * p.c 2 2
    β := (1 - ν) * p.βU + ν * p.βV
    γ := (1 - ν) * p.γ
    μ := (1 - ν) * p.μU + ν * p.μV }

/-- The aggregated demographic SIS equations for `(S, I)` on slow time `t = ετ`. With the
coefficients $\bar a$, $\bar c_{SI}$, $\bar c_{IS}$, $\bar c_{II}$, $\bar\beta$, $\bar\gamma$
and $\bar\mu$ of `averagedCoefficients`, its components at $x = (S, I)$ are
$rS + \bar a r I - mS - (c_{SS} S + \bar c_{SI} I) S - \bar\beta S I + \bar\gamma I$ and
$-mI - (\bar c_{IS} S + \bar c_{II} I) I + \bar\beta S I - \bar\gamma I - \bar\mu I$, where
$c_{SS}$ is the entry of $c$ at the index `0` of `S`. -/
noncomputable def reducedField (p : Parameters) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let q := averagedCoefficients p
  let S := x 0
  let I := x 1
  ![p.r * S + q.a * p.r * I - p.m * S -
      (p.c 0 0 * S + q.cSI * I) * S - q.β * S * I + q.γ * I,
    -p.m * I - (q.cIS * S + q.cII * I) * I +
      q.β * S * I - q.γ * I - q.μ * I]

/-- The total primary-infected population is `I = U + V`. -/
def aggregate (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0, x 1 + x 2]

/-- Lifting `(S, I)` to the attracting fast equilibrium: the map
$(S, I) \mapsto (S, (1 - \nu^*) I, \nu^* I)$, where $\nu^*$ is `fastFraction`. -/
noncomputable def liftState (p : Parameters) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![x 0, (1 - fastFraction p) * x 1, fastFraction p * x 1]

/-- Local asymptotic stability for an autonomous field: equilibrium, global forward
existence from a neighborhood, Lyapunov stability of every forward solution, and attraction
of every forward solution from a neighborhood. -/
def IsAsymptoticallyStable (n : ℕ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (e : Fin n → ℝ) : Prop :=
  f e = 0 ∧
  (∃ ρ > 0, ∀ y : Fin n → ℝ, dist y e < ρ →
    ∃ z : ℝ → Fin n → ℝ, z 0 = y ∧
      ∀ t, 0 ≤ t → HasDerivAt z (f (z t)) t) ∧
  (∀ η > 0, ∃ ρ > 0, ∀ z : ℝ → Fin n → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt z (f (z t)) t) → dist (z 0) e < ρ →
      ∀ t, 0 ≤ t → dist (z t) e < η) ∧
  (∃ ρ > 0, ∀ z : ℝ → Fin n → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt z (f (z t)) t) → dist (z 0) e < ρ →
      Tendsto z atTop (𝓝 e))

end WantedExt.Biology.CoinfectionAggregationWanted

end

namespace WantedExt.Biology.CoinfectionAggregationWanted

open Filter
open scoped Topology Matrix

private abbrev State (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem aggregate_full (p : Parameters) (ε : ℝ) (x : State 3) :
    aggregate (fullField p ε x) = ε • aggregate (slowField p x) := by
  funext i
  fin_cases i <;> simp [aggregate, fullField]
  ring

private theorem aggregate_lift (p : Parameters) (x : State 2) :
    aggregate (slowField p (liftState p x)) = reducedField p x := by
  funext i
  fin_cases i <;>
    simp [aggregate, slowField, liftState, reducedField, averagedCoefficients] <;> ring

private theorem fast_balance (p : Parameters) (hδ : 0 < p.δ) :
    (p.transmission * (1 - fastFraction p) - p.δ) * fastFraction p = 0 := by
  unfold fastFraction
  split_ifs with h
  · ring
  · have hrate : p.transmission ≠ 0 := (hδ.trans (lt_of_not_ge h)).ne'
    field_simp [hrate]
    ring

private theorem fast_lift (p : Parameters) (hδ : 0 < p.δ) (x : State 2) (_hx : 0 < x 1) :
    fullField p 0 (liftState p x) = 0 := by
  have hf : p.transmission * ((1 - fastFraction p) * x 1) * (fastFraction p * x 1) /
      ((1 - fastFraction p) * x 1 + fastFraction p * x 1) - p.δ * (fastFraction p * x 1) = 0 := by
    rw [show (1 - fastFraction p) * x 1 + fastFraction p * x 1 = x 1 by ring]
    field_simp [_hx.ne']
    linear_combination x 1 * fast_balance p hδ
  funext i
  fin_cases i <;> simp [fullField, liftState, hf]

private theorem slow_time (p : Parameters) (ε : ℝ) (z : ℝ → State 3) (hε : 0 < ε)
    (hz : ∀ τ, 0 ≤ τ → HasDerivAt z (fullField p ε (z τ)) τ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => aggregate (z (s / ε))) (aggregate (slowField p (z (t / ε)))) t := by
  have h := (hz _ (div_nonneg ht hε.le)).scomp t ((hasDerivAt_id t).div_const ε)
  rw [hasDerivAt_pi] at h ⊢
  intro i
  fin_cases i
  · simpa [aggregate, fullField, smul_eq_mul, hε.ne', mul_assoc] using h 0
  · apply ((h 1).add (h 2)).congr_deriv
    simp [aggregate, fullField, smul_eq_mul]
    field_simp
    ring

private noncomputable abbrev lin {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : State n →L[ℝ] State m :=
  (Matrix.toLin' M).toContinuousLinearMap

private theorem lin_mul {n m k : ℕ} (L : Matrix (Fin k) (Fin m) ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    lin (L * M) = lin L ∘L lin M := by
  ext v i
  change (Matrix.toLin' (L * M) v) i = _
  rw [Matrix.toLin'_mul]
  rfl

private theorem lin_injective {m n : ℕ} {L M : Matrix (Fin m) (Fin n) ℝ}
    (h : lin L = lin M) : L = M :=
  Matrix.toLin'.injective (congrArg ContinuousLinearMap.toLinearMap h)

-- The physical state with total I and displacement w from the fast plane.
private def phys (ν : ℝ) : Mat 3 := !![1, 0, 0; 0, 1 - ν, -1; 0, ν, 1]
private def coords (ν : ℝ) : Mat 3 := !![1, 0, 0; 0, 1, 1; 0, -ν, 1 - ν]
private def plane : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
private def firstTwo : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
private def times (ε : ℝ) : Mat 3 := Matrix.diagonal ![ε, ε, 1]

private theorem coords_phys (ν : ℝ) : coords ν * phys ν = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coords, phys, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private theorem phys_coords (ν : ℝ) : phys ν * coords ν = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coords, phys, Matrix.mul_apply, Fin.sum_univ_three]

private theorem phys_plane (p : Parameters) (x : State 2) :
    lin (phys (fastFraction p)) (lin plane x) = liftState p x := by
  funext i
  fin_cases i <;> simp [lin, phys, plane, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two, liftState]

private noncomputable def slow (p : Parameters) (z : State 3) : State 3 :=
  lin (coords (fastFraction p)) (slowField p (lin (phys (fastFraction p)) z))

private noncomputable def slope (p : Parameters) (z : State 3) : ℝ :=
  p.transmission - p.δ - 2 * p.transmission * fastFraction p - p.transmission * z 2 / z 1

-- Removing the two slow row factors leaves a regular system of equilibrium equations.
private noncomputable def residual (p : Parameters) (u : ℝ × State 3) : State 3 :=
  ![slow p u.2 0, slow p u.2 1, u.2 2 * slope p u.2 + u.1 * slow p u.2 2]

private theorem slow_smooth (p : Parameters) : ContDiff ℝ 1 (slow p) := by
  have h : ContDiff ℝ 1 (slowField p) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [slowField] <;> fun_prop
  exact (lin (coords _)).contDiff.comp (h.comp (lin (phys _)).contDiff)

private theorem residual_smooth (p : Parameters) (u : ℝ × State 3) (hu : u.2 1 ≠ 0) :
    ContDiffAt ℝ 1 (residual p) u := by
  have hs := slow_smooth p
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [residual, slope] <;> fun_prop (disch := assumption)

private theorem plane_apply (x : State 2) : lin plane x = ![x 0, x 1, 0] := by
  ext i
  fin_cases i <;> simp [lin, plane, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem phys_apply (ν : ℝ) (z : State 3) :
    lin (phys ν) z = ![z 0, (1 - ν) * z 1 - z 2, ν * z 1 + z 2] := by
  ext i
  fin_cases i <;> simp [lin, phys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

private theorem coords_apply (ν : ℝ) (z : State 3) :
    lin (coords ν) z = ![z 0, z 1 + z 2, -ν * z 1 + (1 - ν) * z 2] := by
  ext i
  fin_cases i <;> simp [lin, coords, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem times_apply (ε : ℝ) (z : State 3) :
    lin (times ε) z = ![ε * z 0, ε * z 1, z 2] := by
  ext i
  fin_cases i <;> simp [lin, times, Matrix.mulVec_diagonal]

private theorem phys_coords_apply (ν : ℝ) (x : State 3) : lin (phys ν) (lin (coords ν) x) = x := by
  change (lin (phys ν) ∘L lin (coords ν)) x = x
  rw [← lin_mul, phys_coords]
  simp [lin]

private theorem coords_phys_apply (ν : ℝ) (z : State 3) : lin (coords ν) (lin (phys ν) z) = z := by
  change (lin (coords ν) ∘L lin (phys ν)) z = z
  rw [← lin_mul, coords_phys]
  simp [lin]

private theorem fast_term (p : Parameters) (hδ : 0 < p.δ) (z : State 3) (hI : z 1 ≠ 0) :
    let x := lin (phys (fastFraction p)) z
    p.transmission * x 1 * x 2 / (x 1 + x 2) - p.δ * x 2 = z 2 * slope p z := by
  dsimp only
  rw [phys_apply]
  dsimp [slope]
  rw [show (1 - fastFraction p) * z 1 - z 2 + (fastFraction p * z 1 + z 2) = z 1 by ring]
  field_simp [hI]
  linear_combination (z 1)^2 * fast_balance p hδ

private theorem field_coords (p : Parameters) (hδ : 0 < p.δ) (ε : ℝ) (z : State 3) (hI : z 1 ≠ 0) :
    fullField p ε (lin (phys (fastFraction p)) z) =
      lin (phys (fastFraction p)) (lin (times ε) (residual p (ε, z))) := by
  rw [← phys_coords_apply (fastFraction p) (fullField p ε (lin (phys (fastFraction p)) z))]
  apply congrArg
  simp only [fullField, fast_term p hδ z hI, residual, slow, coords_apply, times_apply]
  funext i
  fin_cases i <;> simp <;> ring

private theorem reduced_plane (p : Parameters) (ε : ℝ) (x : State 2) :
    lin firstTwo (residual p (ε, lin plane x)) = reducedField p x := by
  have hf (w : State 3) : lin firstTwo w = ![w 0, w 1] := by
    ext i
    fin_cases i <;> simp [lin, firstTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [← aggregate_lift, hf]
  simp only [residual, slow, coords_apply, phys_plane]
  funext i
  fin_cases i <;> simp [aggregate]

-- Matrix of the state derivative, before multiplying the first two rows by ε.
private noncomputable def jac (p : Parameters) (u : ℝ × State 3) : Mat 3 :=
  LinearMap.toMatrix' (((fderiv ℝ (residual p) u) ∘L
    ContinuousLinearMap.inr ℝ ℝ (State 3)).toLinearMap)

private theorem lin_jac (p : Parameters) (u : ℝ × State 3) : lin (jac p u) =
    fderiv ℝ (residual p) u ∘L ContinuousLinearMap.inr ℝ ℝ (State 3) := by
  dsimp only [lin, jac]
  rw [Matrix.toLin'_toMatrix']
  rfl

private theorem jac_spec (p : Parameters) (ε : ℝ) (z : State 3) (hI : z 1 ≠ 0) :
    HasFDerivAt (fun x => residual p (ε, x)) (lin (jac p (ε, z))) z := by
  rw [lin_jac]
  exact ((residual_smooth p (ε, z) hI).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right ε z)

private theorem jac_cont (p : Parameters) (u : ℝ × State 3) (hu : u.2 1 ≠ 0) :
    ContinuousAt (jac p) u := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [jac, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact (continuous_apply i).continuousAt.comp
    (((residual_smooth p u hu).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)

private theorem jac_block (p : Parameters) (ε : ℝ) (e : State 2) (A : Mat 2) (hI : 0 < e 1)
    (hA : HasFDerivAt (reducedField p) (lin A) e) :
    firstTwo * jac p (ε, lin plane e) * plane = A := by
  have h := (lin firstTwo).hasFDerivAt.comp e ((jac_spec p ε (lin plane e)
    (by simpa [plane_apply] using hI.ne')).comp e (lin plane).hasFDerivAt)
  apply lin_injective
  rw [lin_mul, lin_mul]
  exact (h.congr_of_eventuallyEq <| .of_forall fun x => (reduced_plane p ε x).symm).unique hA

private noncomputable def loss (p : Parameters) (z : State 3) : ℝ :=
  let x := lin (phys (fastFraction p)) z
  p.m + (p.c 2 0 * x 0 + p.c 2 1 * x 1 + p.c 2 2 * x 2) + p.μV

private theorem last_factor (p : Parameters) (ε : ℝ) (h : ε = 0 ∨ fastFraction p = 0)
    (z : State 3) :
    residual p (ε, z) 2 = z 2 * (slope p z - ε * loss p z) := by
  rcases h with rfl | h
  · simp [residual]
  · simp [residual, slow, coords_apply, slowField, loss, phys_apply, h]
    ring

private theorem jac_last (p : Parameters) (ε : ℝ) (e : State 2) (hI : 0 < e 1)
    (h : ε = 0 ∨ fastFraction p = 0) (j : Fin 3) :
    jac p (ε, lin plane e) 2 j =
      (slope p (lin plane e) - ε * loss p (lin plane e)) * ((Pi.single j 1 : State 3) 2) := by
  let z := lin plane e
  let b (w : State 3) := slope p w - ε * loss p w
  have hz : z 1 ≠ 0 := by simpa [z, plane_apply] using hI.ne'
  have hzero : z 2 = 0 := by simp [z, plane_apply]
  have hb : DifferentiableAt ℝ b z := by
    dsimp only [b, slope, loss]
    fun_prop (disch := assumption)
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) z).mul hb.hasFDerivAt
  have hr := (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) (residual p (ε, z))).comp z
    (jac_spec p ε z hz)
  have he := (hr.congr_of_eventuallyEq <| .of_forall fun w => (last_factor p ε h w).symm).unique hd
  have hval := congrArg (fun L : State 3 →L[ℝ] ℝ => L (Pi.single j 1)) he
  change jac p (ε, z) 2 j = b z * _
  simpa [lin, hzero, smul_eq_mul] using hval

private def tr₂ (B : Mat 3) := B 0 0 + B 1 1
private def det₂ (B : Mat 3) := B 0 0 * B 1 1 - B 0 1 * B 1 0
private def mixed (B : Mat 3) := B 2 2 * tr₂ B - B 0 2 * B 2 0 - B 1 2 * B 2 1

private theorem block_signs {B : Mat 3} {A : Mat 2} (heq : firstTwo * B * plane = A)
    (hA : A.IsHurwitz) : tr₂ B < 0 ∧ 0 < det₂ B := by
  obtain ⟨ht, hd⟩ :=
    (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos A).mp hA
  subst A
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three,
    firstTwo, plane] at ht hd
  simpa [tr₂, det₂] using And.intro ht hd

private theorem det_of_last {B : Mat 3} (h₀ : B 2 0 = 0) (h₁ : B 2 1 = 0) :
    B.det = B 2 2 * det₂ B := by
  simp [Matrix.det_fin_three, det₂, h₀, h₁]
  ring

private theorem scaled_coeff (ε : ℝ) (B : Mat 3) :
    let J := times ε * B
    J.charpoly.coeff 2 = -(ε * tr₂ B + B 2 2) ∧
    J.charpoly.coeff 1 = ε * (ε * det₂ B + mixed B) ∧
    J.charpoly.coeff 0 = -ε ^ 2 * B.det := by
  obtain ⟨h₂, h₁, h₀⟩ := Matrix.charpoly_coeff_fin_three (times ε * B)
  dsimp only
  rw [h₂, h₁, h₀]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [times, tr₂, det₂, mixed, Matrix.diagonal_mul,
    Matrix.trace_fin_three, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three] <;>
    dsimp <;> ring

-- Divide the three strict cubic inequalities by their positive powers of ε before taking ε → 0.
private theorem scaled_hurwitz_near {B : Mat 3} (h₀ : B 2 0 = 0) (h₁ : B 2 1 = 0)
    (hk : B 2 2 < 0) (ht : tr₂ B < 0) (hd : 0 < det₂ B) :
    ∀ᶠ u : ℝ × Mat 3 in 𝓝 (0, B), 0 < u.1 → (times u.1 * u.2).IsHurwitz := by
  let a (u : ℝ × Mat 3) := -(u.1 * tr₂ u.2 + u.2 2 2)
  let b (u : ℝ × Mat 3) := u.1 * det₂ u.2 + mixed u.2
  have ha : Continuous a := by unfold a tr₂; fun_prop
  have hb : Continuous b := by unfold b det₂ mixed tr₂; fun_prop
  have hc : Continuous (fun u : ℝ × Mat 3 => u.2.det) := by fun_prop
  have hx : 0 < a (0, B) := by simpa [a] using hk
  have hy : B.det < 0 := by rw [det_of_last h₀ h₁]; exact mul_neg_of_neg_of_pos hk hd
  have hz : 0 < a (0, B) * b (0, B) + (0 : ℝ) * B.det := by
    simpa [b, mixed, h₀, h₁] using mul_pos hx (mul_pos_of_neg_of_neg hk ht)
  have hs : ContinuousAt (fun u : ℝ × Mat 3 => a u * b u + u.1 * u.2.det) (0, B) :=
    ((ha.mul hb).add (continuous_fst.mul hc)).continuousAt
  filter_upwards [continuousAt_const.eventually_lt ha.continuousAt hx,
    hc.continuousAt.eventually_lt continuousAt_const hy, continuousAt_const.eventually_lt hs hz]
    with u hpos hdet hineq hε
  rw [Matrix.isHurwitz_iff_charpoly_coeff_fin_three]
  obtain ⟨h2, h1, h0⟩ := scaled_coeff u.1 u.2
  rw [h2, h0, h1]
  have hd' : u.2.det < 0 := hdet
  refine ⟨hpos, mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos hε)) hd', ?_⟩
  change 0 < a u * b u + u.1 * u.2.det at hineq
  change -u.1 ^ 2 * u.2.det < a u * (u.1 * b u)
  nlinarith only [mul_pos hε hineq]

private theorem stable_of_hurwitz {f : State 3 → State 3} {E : State 3} {J : Mat 3}
    (he : f E = 0) (hd : HasFDerivAt f (lin J) E) (hJ : J.IsHurwitz)
    (hc : ContDiffAt ℝ 1 f E) : IsAsymptoticallyStable 3 f E := by
  obtain ⟨r, C, a, hr, hC, ha, h⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt he hd hJ hc
  refine ⟨he, ⟨r, hr, fun y hy => (h y (by simpa [dist_eq_norm] using hy)).1⟩, ?_, ?_⟩
  · intro η hη
    refine ⟨min r (η / C), lt_min hr (div_pos hη hC), ?_⟩
    intro z hz hz₀ t ht
    rw [dist_eq_norm, lt_min_iff] at hz₀
    rw [dist_eq_norm]
    have hb := (h _ hz₀.1).2 z hz rfl t ht
    have hexp : Real.exp (-(a * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le ht))
    calc
      _ ≤ _ := hb
      _ ≤ C * 1 * ‖z 0 - E‖ := by gcongr
      _ < η := by simpa [mul_comm] using (lt_div_iff₀ hC).mp hz₀.2
  · refine ⟨r, hr, ?_⟩
    intro z hz hz₀
    rw [dist_eq_norm] at hz₀
    have hdcy := (h _ hz₀).2 z hz rfl
    have htend : Tendsto (fun t : ℝ => C * Real.exp (-(a * t)) * ‖z 0 - E‖) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop ha)).const_mul C).mul_const ‖z 0 - E‖
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [htend.eventually_lt_const hη, eventually_ge_atTop (0 : ℝ)] with t hh ht
    rw [dist_eq_norm]
    exact (hdcy t ht).trans_lt hh

private theorem stable_branch (p : Parameters) (hδ : 0 < p.δ) (ε : ℝ) (z : State 3)
    (hI : z 1 ≠ 0) (hz : residual p (ε, z) = 0) (hJ : (times ε * jac p (ε, z)).IsHurwitz) :
    IsAsymptoticallyStable 3 (fullField p ε) (lin (phys (fastFraction p)) z) := by
  let P := phys (fastFraction p)
  let Q := coords (fastFraction p)
  let E := lin P z
  let J := times ε * jac p (ε, z)
  have hQE : lin Q E = z := coords_phys_apply ..
  have hEq : fullField p ε =ᶠ[𝓝 E]
      fun x => lin P (lin (times ε) (residual p (ε, lin Q x))) := by
    have hu : ContinuousAt (fun x => lin Q x 1) E := by fun_prop
    filter_upwards [hu.eventually_ne (by simpa [hQE] using hI)] with x hx
    simpa only [P, Q, phys_coords_apply] using field_coords p hδ ε (lin Q x) hx
  have he : fullField p ε E = 0 := by simp [hEq.self_of_nhds, hQE, hz]
  have hc : ContDiffAt ℝ 1 (fullField p ε) E := by
    apply ContDiffAt.congr_of_eventuallyEq _ hEq
    have hs : ContDiffAt ℝ 1 (residual p) (ε, lin Q E) := by rw [hQE]; exact residual_smooth p _ hI
    exact (lin P).contDiff.contDiffAt.comp E ((lin (times ε)).contDiff.contDiffAt.comp E
      (hs.comp E (contDiffAt_const.prodMk (lin Q).contDiff.contDiffAt)))
  have hd : HasFDerivAt (fullField p ε) (lin (P * J * Q)) E := by
    apply HasFDerivAt.congr_of_eventuallyEq _ hEq
    have hd₀ : HasFDerivAt (fun y => residual p (ε, y)) (lin (jac p (ε, z))) (lin Q E) := by
      rw [hQE]; exact jac_spec p ε z hI
    rw [show P * J * Q = P * (times ε * (jac p (ε, z) * Q)) by simp [J, Matrix.mul_assoc],
      lin_mul, lin_mul, lin_mul]
    exact
      (lin P).hasFDerivAt.comp E
        ((lin (times ε)).hasFDerivAt.comp E (hd₀.comp E (lin Q).hasFDerivAt))
  have hchar : (P * J * Q).charpoly = J.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, coords_phys, Matrix.one_mul]
  apply stable_of_hurwitz he hd _ hc
  intro μ hμ
  apply hJ μ
  rwa [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hchar,
    ← Matrix.charpoly_map, ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ

private theorem invertible_lin {B : Mat 3} (hB : B.det ≠ 0) : (lin B).IsInvertible := by
  let iu := ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)).invertible
  exact ⟨(B.toLinearEquiv' iu).toContinuousLinearEquiv, rfl⟩

private theorem zero_on_plane (p : Parameters) (ε : ℝ) (e : State 2) (he : reducedField p e = 0)
    (h : ε = 0 ∨ fastFraction p = 0) : residual p (ε, lin plane e) = 0 := by
  have hh := (reduced_plane p ε e).trans he
  funext i
  fin_cases i
  · simpa [lin, firstTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hh 0
  · simpa [lin, firstTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hh 1
  · simp [last_factor p ε h, plane_apply]

private theorem implicit_branch (p : Parameters) (e : State 2) (hI : 0 < e 1)
    (he : reducedField p e = 0) (hd : (jac p (0, lin plane e)).det ≠ 0) :
    ∃ Z : ℝ → State 3, Tendsto Z (𝓝 0) (𝓝 (lin plane e)) ∧
      ∀ᶠ ε in 𝓝 0, residual p (ε, Z ε) = 0 := by
  let z := lin plane e
  have hc := residual_smooth p (0, z) (by simpa [z, plane_apply] using hI.ne')
  have hs := hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hi := invertible_lin hd
  rw [lin_jac] at hi
  have hzero : residual p (0, z) = 0 := zero_on_plane p 0 e he (Or.inl rfl)
  exact ⟨_, hs.tendsto_implicitFunctionOfProdDomain hi, by
    simpa only [hzero] using hs.eventually_apply_implicitFunctionOfProdDomain hi⟩

private def Nearby (p : Parameters) (e : State 2) (η ε : ℝ) : Prop :=
  ∃ E : State 3, (∀ i, 0 ≤ E i) ∧ 0 < E 1 + E 2 ∧ dist E (liftState p e) < η ∧
    IsAsymptoticallyStable 3 (fullField p ε) E

-- Below and at the threshold the whole boundary plane is invariant.
private theorem boundary_nearby (p : Parameters) (hle : p.transmission ≤ p.δ) (hδ : 0 < p.δ)
    (hm : 0 < p.m) (hμ : 0 ≤ p.μV) (hc : ∀ i j, 0 ≤ p.c i j) (e : State 2) (A : Mat 2)
    (hS : 0 ≤ e 0) (hI : 0 < e 1) (he : reducedField p e = 0)
    (ha : HasFDerivAt (reducedField p) (lin A) e) (hA : A.IsHurwitz)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) : Nearby p e η ε := by
  let z := lin plane e
  let B := jac p (ε, z)
  have hν : fastFraction p = 0 := ite_eq_left hle
  have hlast := jac_last p ε e hI (Or.inr hν)
  have h₀ : B 2 0 = 0 := by simpa [B, z, Pi.single_apply] using hlast 0
  have h₁ : B 2 1 = 0 := by simpa [B, z, Pi.single_apply] using hlast 1
  have hlos : 0 < loss p z := by
    unfold loss z
    rw [phys_plane]
    simp [liftState, hν]
    have h₀ := mul_nonneg (hc 2 0) hS
    have h₁ := mul_nonneg (hc 2 1) hI.le
    linarith
  have hk : B 2 2 < 0 := by
    have hh := hlast 2
    change jac p (ε, z) 2 2 < 0
    rw [show jac p (ε, z) 2 2 = slope p z - ε * loss p z by simpa [z, Pi.single_apply] using hh]
    have hs : slope p z = p.transmission - p.δ := by simp [slope, z, plane_apply, hν]
    rw [hs]
    linarith [mul_pos hε hlos]
  obtain ⟨ht, hd⟩ := block_signs (jac_block p ε e A hI ha) hA
  change tr₂ B < 0 at ht
  change 0 < det₂ B at hd
  have hJ : (times ε * B).IsHurwitz := by
    apply Matrix.isHurwitz_transpose_iff.mp
    apply Matrix.isHurwitz_of_col_two_eq_zero
    · simp [times, Matrix.diagonal_mul, h₀]
    · simp [times, Matrix.diagonal_mul, h₁]
    · simpa [times, Matrix.diagonal_mul] using hk
    · simpa [times, Matrix.diagonal_mul, tr₂, mul_add] using mul_neg_of_pos_of_neg hε ht
    · simpa [times, Matrix.diagonal_mul, det₂] using show
        0 < (ε * B 0 0) * (ε * B 1 1) - (ε * B 1 0) * (ε * B 0 1) by
          convert mul_pos (sq_pos_of_pos hε) hd using 1
          unfold det₂
          ring
  have hs := stable_branch p hδ ε z (by simpa [z, plane_apply] using hI.ne')
    (zero_on_plane p ε e he (Or.inr hν)) hJ
  rw [show lin (phys (fastFraction p)) z = liftState p e from phys_plane ..] at hs
  refine ⟨liftState p e, ?_, ?_, by simpa using hη, hs⟩
  · intro i
    fin_cases i <;> simp [liftState, hν, hS, hI.le]
  · simpa [liftState, hν] using hI

-- Above the threshold the lifted equilibrium is in the interior.
private theorem endemic_interior (p : Parameters) (hr : 0 < p.r) (haV : 0 < p.aV)
    (haVU : p.aV < p.aU) (hγ : 0 ≤ p.γ) (hδ : 0 < p.δ) (hlt : p.δ < p.transmission)
    (e : State 2) (hS : 0 ≤ e 0) (hI : 0 < e 1) (he : reducedField p e = 0) :
    ∀ i, 0 < liftState p e i := by
  have hν : fastFraction p = 1 - p.δ / p.transmission := ite_eq_right hlt.not_ge
  have hν₀ : 0 < fastFraction p := by
    rw [hν]
    exact sub_pos.mpr ((div_lt_one (hδ.trans hlt)).mpr hlt)
  have hν₁ : 0 < 1 - fastFraction p := by rw [hν, sub_sub_cancel]; exact div_pos hδ (hδ.trans hlt)
  have ha : 0 < (averagedCoefficients p).a :=
    add_pos (mul_pos hν₁ (haV.trans haVU)) (mul_pos hν₀ haV)
  have hrec : 0 ≤ (averagedCoefficients p).γ := mul_nonneg hν₁.le hγ
  have hs : 0 < e 0 := by
    apply lt_of_le_of_ne hS
    intro h
    have hh := congrFun he 0
    simp [reducedField, ← h] at hh
    linarith [mul_pos (mul_pos ha hr) hI, mul_nonneg hrec hI.le]
  intro i
  fin_cases i <;> simp [liftState, hs, mul_pos hν₁ hI, mul_pos hν₀ hI]

private theorem endemic_nearby (p : Parameters) (hδ : 0 < p.δ) (hlt : p.δ < p.transmission)
    (e : State 2) (A : Mat 2) (hI : 0 < e 1) (he : reducedField p e = 0)
    (ha : HasFDerivAt (reducedField p) (lin A) e) (hA : A.IsHurwitz)
    (hi : ∀ i, 0 < liftState p e i) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ε → Nearby p e η ε := by
  let z := lin plane e
  let B := jac p (0, z)
  have hz : z 1 ≠ 0 := by simpa [z, plane_apply] using hI.ne'
  have hlast := jac_last p 0 e hI (Or.inl rfl)
  have h₀ : B 2 0 = 0 := by simpa [B, z, Pi.single_apply] using hlast 0
  have h₁ : B 2 1 = 0 := by simpa [B, z, Pi.single_apply] using hlast 1
  have hk : B 2 2 < 0 := by
    have hh : B 2 2 = slope p z := by simpa [B, z, Pi.single_apply] using hlast 2
    rw [hh]
    have hrate := (hδ.trans hlt).ne'
    have hs : slope p z = p.δ - p.transmission := by
      simp [slope, z, plane_apply, fastFraction, hlt.not_ge]
      field_simp [hrate]
      ring
    linarith
  obtain ⟨ht, hd⟩ := block_signs (jac_block p 0 e A hI ha) hA
  -- At ε = 0 the state derivative is block triangular, with nonzero fast eigenvalue.
  have hdet : B.det ≠ 0 := by rw [det_of_last h₀ h₁]; exact mul_ne_zero hk.ne hd.ne'
  obtain ⟨Z, hZ, hroot⟩ := implicit_branch p e hI he hdet
  have hpair := tendsto_id.prodMk_nhds hZ
  have hB := (jac_cont p (0, z) hz).tendsto.comp hpair
  have hH := (tendsto_id.prodMk_nhds hB).eventually (scaled_hurwitz_near h₀ h₁ hk ht hd)
  let E (ε : ℝ) := lin (phys (fastFraction p)) (Z ε)
  have hE : Tendsto E (𝓝 0) (𝓝 (liftState p e)) := by
    rw [← phys_plane p e]; exact (lin (phys _)).continuous.continuousAt.tendsto.comp hZ
  have hpos : ∀ᶠ ε in 𝓝 0, ∀ i, 0 < E ε i := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((continuous_apply i).continuousAt.tendsto.comp hE).eventually_const_lt (hi i)
  have hIz := ((continuous_apply (1 : Fin 3)).continuousAt.tendsto.comp hZ).eventually_ne hz
  filter_upwards [hroot, hH, hIz, hpos, Metric.tendsto_nhds.mp hE η hη] with ε hR hH hn hp hh hε
  exact ⟨E ε, fun i => (hp i).le, add_pos (hp 1) (hp 2), hh, stable_branch p hδ ε _ hn hR (hH hε)⟩

set_option linter.unusedVariables false in
/-- Approximate aggregation of the primary–opportunistic coinfection model of Marvá,
Venturino and Bravo de la Parra, *A time scales approach to coinfection by opportunistic
diseases*, arXiv:1403.3517 (2014), Section 2,
https://doi.org/10.48550/arXiv.1403.3517; published in Journal of Applied Mathematics 2015,
https://doi.org/10.1155/2015/275485.

The fast subsystem is the existing closed-population `SIS.IsSolution` with transmission
`λ`, recovery `δ`, and population `I`. Positive initial coinfection tends to `ν* I`,
including the threshold `λ = δ`. Summing the full equations eliminates the fast transfers;
substitution at the fast equilibrium gives all seven averaged coefficients and the
same demographic SIS form on `t = ετ`.

Every nonnegative reduced equilibrium with positive infected population and a Hurwitz
Jacobian lifts to nearby nonnegative asymptotically stable full equilibria for sufficiently
small positive `ε`. The positive-population restriction makes frequency-dependent
transmission well-defined; the rate signs and fertility ordering specify the biological
parameter domain. The Hurwitz condition expresses hyperbolic asymptotic stability for the
polynomial reduced field. Nearness is quantified for every positive tolerance, and stability
includes forward solution existence. -/
@[nolint unusedArguments] public theorem approximate_aggregation (p : Parameters)
    (hr : 0 < p.r) (hm : 0 < p.m)
    (haV : 0 < p.aV) (haVU : p.aV < p.aU) (haU : p.aU < 1)
    (htransmission : 0 ≤ p.transmission) (hδ : 0 < p.δ)
    (hβU : 0 ≤ p.βU) (hβV : 0 ≤ p.βV) (hγ : 0 ≤ p.γ)
    (hμU : 0 ≤ p.μU) (hμV : 0 ≤ p.μV) (hc : ∀ i j, 0 ≤ p.c i j) :
    (∀ (I : ℝ) (U V : ℝ → ℝ), 0 < I →
      MathlibExt.Biology.Epidemiology.SIS.IsSolution p.transmission p.δ I U V →
      U 0 + V 0 = I → 0 ≤ U 0 → 0 < V 0 →
      (∀ τ, 0 ≤ τ → U τ + V τ = I ∧
        HasDerivAt V (p.transmission * (I - V τ) * V τ / I - p.δ * V τ) τ) ∧
      Tendsto V atTop (𝓝 (fastFraction p * I))) ∧
    (∀ (ε : ℝ) (x : Fin 3 → ℝ),
      aggregate (fullField p ε x) = ε • aggregate (slowField p x)) ∧
    (∀ (ε : ℝ) (z : ℝ → Fin 3 → ℝ), 0 < ε →
      (∀ τ, 0 ≤ τ → HasDerivAt z (fullField p ε (z τ)) τ) →
      ∀ t, 0 ≤ t → HasDerivAt (fun s => aggregate (z (s / ε)))
        (aggregate (slowField p (z (t / ε)))) t) ∧
    (∀ x : Fin 2 → ℝ, 0 < x 1 →
      fullField p 0 (liftState p x) = 0 ∧
      aggregate (slowField p (liftState p x)) = reducedField p x) ∧
    (∀ (e : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ e 0 → 0 < e 1 → reducedField p e = 0 →
      HasFDerivAt (reducedField p)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) e →
      A.IsHurwitz →
      ∀ η > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ E : Fin 3 → ℝ, (∀ i, 0 ≤ E i) ∧ 0 < E 1 + E 2 ∧
          dist E (liftState p e) < η ∧ IsAsymptoticallyStable 3 (fullField p ε) E) := by
  refine ⟨?_, aggregate_full p, slow_time p,
    fun x hx => ⟨fast_lift p hδ x hx, aggregate_lift p x⟩, ?_⟩
  · intro I U V hI h htotal _ hV
    constructor
    · intro τ hτ
      have hsum := (h.total_eq hτ).trans htotal
      refine ⟨hsum, ?_⟩
      rw [← show U τ = I - V τ by linarith]
      exact h.hasDerivAt_infected τ hτ
    · by_cases hle : p.transmission ≤ p.δ
      · simpa [fastFraction, hle] using h.tendsto_infected_zero htransmission hδ hle hI htotal hV.le
      · simpa [fastFraction, hle, mul_comm] using
          h.tendsto_infected_endemic hδ.le (lt_of_not_ge hle) hI htotal hV
  · intro e A hS hI he ha hA η hη
    by_cases hle : p.transmission ≤ p.δ
    · exact ⟨1, zero_lt_one, fun ε hε _ =>
        boundary_nearby p hle hδ hm hμV hc e A hS hI he ha hA η ε hη hε⟩
    · have hlt := lt_of_not_ge hle
      have hi := endemic_interior p hr haV haVU hγ hδ hlt e hS hI he
      have hh := endemic_nearby p hδ hlt e A hI he ha hA hi η hη
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hh
      refine ⟨r, hr, fun ε hε hεr => hball ?_ hε⟩
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using hεr

end WantedExt.Biology.CoinfectionAggregationWanted
