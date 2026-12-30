/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.FluxFractionGrowthBalance
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balance equations for flux-fraction growth at a KKT point

The balance equations concern stationary points with complementary slackness for the density and
protein nonnegativity constraints, without imposing a reactant nonnegativity constraint.
-/

public section

namespace WantedExt.Biology.FluxFractionGrowthBalanceWanted

open Matrix

open Classical in
/-- **Balance equations at a KKT point of flux-fraction growth optimization.** Let $M$ be a
mass-fraction matrix of a finite network, with protein row $a$, ribosome $r$, and transports in
`transport` (not containing $r$). The remaining reactions are enzymes. Only $M_{ar}$ is positive
in the protein row and all other entries there vanish. The column sums $\gamma_j$ vanish for the
ribosome and enzymes and are nonzero for transports. Fix a positive density $\rho$, an environment
$x$ and a turnover-time function $\tau(c,x)$. Write $t(g)=\tau(\rho Mg,x)$,
$b=M_{ar}f_r$ and $\mu(g)=M_{ar}g_r/(g\cdot t(g))$ (the growth quotient of the formulation).

Suppose $f$ lies in an open set $U$ where $t$ is continuously differentiable, all $t_j$ are
nonzero and $g\cdot t(g)\ne0$, and suppose $\mu(f)\ne0$ and $b\ne0$. For multipliers
$\lambda\in\mathbb R$ and $\theta\in\mathbb R^J$, assume $\gamma\cdot f=1$, $f\odot t(f)\ge0$
(entrywise), $\theta_j f_j t_j(f)=0$ for every $j$, and stationarity at $f$ of
$L(g)=\mu(g)+\lambda(\gamma\cdot g-1)+\theta\cdot(g\odot t(g))$. The nonnegativity
hypothesis records primal feasibility; the identities also hold without it. Partial derivatives
are Fréchet derivatives applied to the coordinate unit vectors. With $E_{ij}=\partial_j t_i(f)$,
$E_j$ its $j$-th column, $q=f\cdot(Ef)$ and $\mu=\mu(f)$:

1. $\partial_j\mu=(\mu/b)(M_{aj}-\mu t_j(f)-\mu f\cdot E_j)$ for every $j$;
2. $(\partial_j\mu+\lambda\gamma_j)f_j=0$ for every $j$;
3. $\lambda=-\sum_j f_j\partial_j\mu=(\mu^2/b)q$;
4. $(M_{ar}-\mu t_r(f)-\mu f\cdot E_r)f_r=0$, $(t_e(f)+f\cdot E_e)f_e=0$ for enzymes $e$, and
   $(t_s(f)+f\cdot E_s-q\gamma_s)f_s=0$ for transports $s$.

Source: H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher,
*Mathematical properties of optimal fluxes in cellular reaction networks at balanced growth*,
PLoS Computational Biology 19 (2023) e1011156, https://doi.org/10.1371/journal.pcbi.1011156,
"Growth analysis", Eqs. (22)–(24); "Growth optimality", Eqs. (25)–(29);
Methods, Eqs. (49)–(59) (not read; unverified). -/
theorem balanceEquations_at_kkt {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (a : I) (r : J) (transport : Set J)
    (ρ : ℝ) (x : X) (hρ : 0 < ρ) (hprotein : ∀ j, j ≠ r → M a j = 0)
    (hribosome : 0 < M a r) (hr_not_transport : r ∉ transport) (hγr : columnSums M r = 0)
    (hγe : ∀ j, j ≠ r → j ∉ transport → columnSums M j = 0)
    (hγs : ∀ j ∈ transport, columnSums M j ≠ 0) (U : Set (J → ℝ)) (hU : IsOpen U)
    (f : J → ℝ) (hf : f ∈ U) (lam : ℝ) (θ : J → ℝ) :
    let model := fluxFractionFormulationOfGrowthBalanceAnalysis M τ
      (fun c y => ∀ j, τ c y j ≠ 0) a r transport ρ x hρ hprotein hribosome
      hr_not_transport hγr hγe hγs (fun _ h => h)
    let t := model.2.2.2.1
    let μ := model.2.2.2.2.2.1
    let γ := columnSums M
    let b := M a r * f r
    let E : Matrix J J ℝ := fun i j => fderiv ℝ t f (Pi.single j 1) i
    let p := fun j => fderiv ℝ μ f (Pi.single j 1)
    let q := f ⬝ᵥ (E *ᵥ f)
    ContDiffOn ℝ 1 t U → (∀ g ∈ U, ∀ j, t g j ≠ 0) → (∀ g ∈ U, g ⬝ᵥ t g ≠ 0) →
      μ f ≠ 0 → b ≠ 0 → γ ⬝ᵥ f = 1 → 0 ≤ f * t f →
      (∀ j, fderiv ℝ (fun g => μ g + lam * (γ ⬝ᵥ g - 1) + θ ⬝ᵥ (g * t g)) f (Pi.single j 1) = 0) →
      (∀ j, θ j * f j * t f j = 0) →
      (∀ j, p j = μ f / b * (M a j - μ f * t f j - μ f * (f ᵥ* E) j)) ∧
      (∀ j, (p j + lam * γ j) * f j = 0) ∧
      (lam = -(∑ j, f j * p j) ∧ lam = μ f ^ 2 / b * q) ∧
      (M a r - μ f * t f r - μ f * (f ᵥ* E) r) * f r = 0 ∧
      (∀ j, j ≠ r → j ∉ transport → (t f j + (f ᵥ* E) j) * f j = 0) ∧
      (∀ j ∈ transport, (t f j + (f ᵥ* E) j - q * γ j) * f j = 0) := by
  intro model t μ γ b E p q ht ht₀ hd₀ hμ₀ hb₀ hγ _hfeas hstat hslack
  let d := fun g => g ⬝ᵥ t g
  have hd : d f ≠ 0 := hd₀ f hf
  have ht' := (ht.differentiableOn_one f hf).differentiableAt (hU.mem_nhds hf)
  let π : J → (J → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let e : J → J → ℝ := fun j => Pi.single j 1
  let W : (J → ℝ) → (J → ℝ) →L[ℝ] ℝ := fun w =>
    ∑ i, w i • (f i • (π i).comp (fderiv ℝ t f) + t f i • π i)
  have hW (w : J → ℝ) : HasFDerivAt (fun g => w ⬝ᵥ (g * t g)) (W w) f :=
    HasFDerivAt.fun_sum fun i _ => ((hasFDerivAt_apply i f).fun_mul
      ((hasFDerivAt_apply i (t f)).comp f ht'.hasFDerivAt)).const_mul (w i)
  have hWe (w : J → ℝ) (j : J) :
      W w (e j) = w j * t f j + (w * f) ⬝ᵥ E.col j := by
    simp only [W, sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      mul_add, ← mul_assoc, Finset.sum_add_distrib]
    change (w * f) ⬝ᵥ E.col j + (fun i => w i * t f i) ⬝ᵥ e j = _
    rw [dotProduct_single_one, add_comm]
  have hd' : HasFDerivAt d (W 1) f := by
    simpa only [d, dotProduct, Pi.mul_apply, Pi.one_apply, one_mul] using hW 1
  have hde (j : J) : W 1 (e j) = t f j + (f ᵥ* E) j := by
    simpa only [Pi.one_apply, one_mul, one_mul_eq_id, Matrix.vecMul_apply] using hWe 1 j
  let B := M a r • π r
  have hB : HasFDerivAt (fun g => M a r * g r) B f :=
    (hasFDerivAt_apply r f).const_mul (M a r)
  have hBe (j : J) : B (e j) = M a j := by
    change M a r * (Pi.single j 1 : J → ℝ) r = M a j
    by_cases hj : j = r
    · subst j
      simp
    · rw [Pi.single_eq_of_ne (Ne.symm hj), mul_zero, hprotein j hj]
  have hμeq : μ f = b / d f := rfl
  have hμd : μ f * d f = b := hμeq ▸ div_mul_cancel₀ b hd
  have hμ' : HasFDerivAt μ
      (b • (ContinuousLinearMap.toSpanSingleton ℝ (-(d f ^ 2)⁻¹)).comp (W 1) + (d f)⁻¹ • B) f := by
    change HasFDerivAt (fun g => M a r * g r / d g) _ f
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      hB.fun_mul ((hasFDerivAt_inv hd).comp f hd')
  have hp (j : J) : p j = μ f / b * (M a j - μ f * t f j - μ f * (f ᵥ* E) j) := by
    change fderiv ℝ μ f (e j) = _
    rw [hμ'.fderiv]
    change b * (W 1 (e j) * -(d f ^ 2)⁻¹) + (d f)⁻¹ * B (e j) = _
    rw [hBe, hde, hμeq]
    field_simp [hd, hb₀]
    ring
  let G : (J → ℝ) →L[ℝ] ℝ := ∑ i, γ i • π i
  have hG : HasFDerivAt (fun g => γ ⬝ᵥ g) G f :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i f).const_mul (γ i)
  have hGe (j : J) : G (e j) = γ j := by
    simp only [G, sum_apply, smul_apply, smul_eq_mul]
    exact dotProduct_single_one γ j
  have hθf : θ * f = 0 := by
    funext i
    exact (mul_eq_zero.mp (hslack i)).resolve_right (ht₀ f hf i)
  have hbal (j : J) : (p j + lam * γ j) * f j = 0 := by
    have hj := hstat j
    rw [(hμ'.fun_add ((hG.sub_const 1).const_mul lam) |>.fun_add (hW θ)).fderiv,
      add_apply, add_apply, smul_apply, ← hμ'.fderiv] at hj
    change p j + lam * G (e j) + W θ (e j) = 0 at hj
    rw [hGe, hWe, hθf, zero_dotProduct, add_zero] at hj
    calc
      (p j + lam * γ j) * f j = -(θ j * f j * t f j) := by linear_combination f j * hj
      _ = 0 := by rw [hslack, neg_zero]
  have hsum : (p ⬝ᵥ f) + lam = 0 := by
    have h : (p + lam • γ) ⬝ᵥ f = 0 := Finset.sum_eq_zero fun j _ => hbal j
    simpa only [add_dotProduct, smul_dotProduct, hγ, smul_eq_mul, mul_one] using h
  have hlam : lam = -(∑ j, f j * p j) := by
    rw [dotProduct_comm] at hsum
    change (∑ j, f j * p j) + lam = 0 at hsum
    linarith only [hsum]
  have hmass : f ⬝ᵥ M a = b := by
    rw [dotProduct, Finset.sum_eq_single r (fun j _ hj => by rw [hprotein j hj, mul_zero])]
    · exact mul_comm _ _
    · simp
  have hcancel : f ⬝ᵥ M a - μ f * (f ⬝ᵥ t f) = 0 := by
    rw [hmass, hμd, sub_self]
  have hlam' : lam = μ f ^ 2 / b * q := calc
    lam = -(f ⬝ᵥ p) := hlam
    _ = -(f ⬝ᵥ ((μ f / b) • (M a - μ f • t f - μ f • (f ᵥ* E)))) := by
      congr 2
      funext j
      exact hp j
    _ = μ f ^ 2 / b * q := by
      rw [dotProduct_smul, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        dotProduct_comm f (f ᵥ* E), ← dotProduct_mulVec, smul_eq_mul, smul_eq_mul, hcancel]
      change -(μ f / b * (0 - μ f * q)) = _
      ring
  have hnormalized (j : J) :
      (M a j - μ f * t f j - μ f * (f ᵥ* E) j + μ f * q * γ j) * f j = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (div_ne_zero hμ₀ hb₀)
    calc
      _ = (p j + lam * γ j) * f j := by rw [hp, hlam']; ring
      _ = 0 := hbal j
  have hother (j : J) (hj : j ≠ r) : (t f j + (f ᵥ* E) j - q * γ j) * f j = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (neg_ne_zero.mpr hμ₀)
    linear_combination hnormalized j - f j * hprotein j hj
  refine ⟨hp, hbal, ⟨hlam, hlam'⟩, ?_, ?_, ?_⟩
  · simpa only [γ, hγr, mul_zero, add_zero] using hnormalized r
  · intro j hj hje
    simpa only [γ, hγe j hj hje, mul_zero, sub_zero] using hother j hj
  · exact fun j hj => hother j (fun h => hr_not_transport (h ▸ hj))

end WantedExt.Biology.FluxFractionGrowthBalanceWanted
