/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EpidemicPopulationGameEDM.Model
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.Calculus.DotProductGradient
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-!
# The SIRS epidemic population game with a dynamic payoff mechanism: convergence

`convergence_of_isSolution` is the convergence part of
`Domains.Biology.Epidemiology.EpidemicPopulationGameEDM.convergence_to_optimal_endemic_equilibrium`
for one solution: (GASb), (GASc), the limits of `(I, R, x)` and of `𝓑`, the distance of `q` to
`𝔔*`, and the eventual bound on the average reward `x ⬝ᵥ r`.

## Implementation notes

The proof follows the source's Appendix A. Along a solution the Lyapunov function `L` has a
derivative within `[0, ∞)` of at most `-(𝒫(x, p) + X² + (ω / γ) Y²)`, with `X = 𝓑 I - η (𝓑 - σ)` and
`Y = 𝓑 R - (1 - η) (𝓑 - σ)`, and by (10d) at most `-(𝒫(x, p̄) + X² + (ω / γ) Y²)` with the
normalized payoff `p̄ = p / √(1 + q²)`, which stays bounded; this is where the dissipation
function is used only on bounded sets of payoffs. The sublevel bound of `L` keeps `I` away from
`0` and bounds `I` and `R`. `tendsto_zero_of_dissipation` gives `X → 0`, `Y → 0` and
`𝒫(x, p̄) → 0`. Compactness of the normalized payoffs and barrier arguments keep `q` bounded.
Since `q̇ = υ² (β* - 𝓑) + ε₁` with `ε₁ → 0`, the rate `𝓑` comes arbitrarily close to `β*` at
arbitrarily large times; a cluster point at such times lies in `𝔼*`, so `L → 0`, and then every
cluster point lies in the zero set `𝔼*` of `L`. The validity condition on `ρ*` in Case II is not
used.

## References

* N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*,
  Automatica 153 (2023), 111016; arXiv:2201.10529, Theorem 1 and Appendix A.
-/

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGameEDM

open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel
open MathlibExt.Analysis.ODE.BarrierDissipation
open MathlibExt.Biology.Epidemiology.SEIRVital
open Domains.Biology.Epidemiology.EpidemicPopulationGamePBR
  (Parameters)

/-! ### The standing hypotheses -/

variable {n : ℕ} [NeZero n] {D : Data n}
  {T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ}
  {S P : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {I R q : ℝ → ℝ} {x : ℝ → Fin n → ℝ} {Tbar : ℝ}

-- The state `(I, R, x, q)` at time `t`.
private def traj (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) : ℝ × ℝ × (Fin n → ℝ) × ℝ :=
  (I t, R t, x t, q t)

-- `X = 𝓑 I - η (𝓑 - σ)` along the solution.
private noncomputable def Xf (D : Data n) (I : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  D.β ⬝ᵥ x t * I t - D.η * (D.β ⬝ᵥ x t - D.σ)

-- `Y = 𝓑 R - (1 - η) (𝓑 - σ)` along the solution.
private noncomputable def Yf (D : Data n) (R : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  D.β ⬝ᵥ x t * R t - (1 - D.η) * (D.β ⬝ᵥ x t - D.σ)

-- The part `ε₁ = G - υ² (β* - 𝓑)` of the planner's rate that vanishes at the endemic state.
private noncomputable def εf (D : Data n) (I R : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  D.toParameters.plannerRate (I t) (R t) (D.β ⬝ᵥ x t) - D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x t)

-- The coefficients of the normalized payoff `p / √(1 + q²) = a β + b (r* - c)`.
private noncomputable def af (q : ℝ → ℝ) (t : ℝ) : ℝ := q t / √(1 + q t ^ 2)

private noncomputable def bf (q : ℝ → ℝ) (t : ℝ) : ℝ := 1 / √(1 + q t ^ 2)

private theorem af_sq_add_bf_sq (q : ℝ → ℝ) (t : ℝ) : af q t ^ 2 + bf q t ^ 2 = 1 := by
  have h0 : 0 < 1 + q t ^ 2 := by positivity
  simp only [af, bf, div_pow, Real.sq_sqrt h0.le]
  field_simp
  ring

private theorem bf_pos (q : ℝ → ℝ) (t : ℝ) : 0 < bf q t := by
  simp only [bf]; positivity

private theorem af_eq (q : ℝ → ℝ) (t : ℝ) : af q t = sin (arctan (q t)) := by
  rw [sin_arctan]; rfl

private theorem bf_eq (q : ℝ → ℝ) (t : ℝ) : bf q t = cos (arctan (q t)) := by
  rw [cos_arctan]; rfl

private theorem abs_le_one_of_sq_add_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : |a| ≤ 1 ∧ |b| ≤ 1 :=
  ⟨(sq_le_one_iff_abs_le_one a).1 (by nlinarith [sq_nonneg b]),
    (sq_le_one_iff_abs_le_one b).1 (by nlinarith [sq_nonneg a])⟩

omit [NeZero n] in
-- A combination `a v + b w` with `|a|, |b| ≤ 1` has norm at most `‖v‖ + ‖w‖`.
private theorem norm_smul_add_smul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (v w : Fin n → ℝ) :
    ‖a • v + b • w‖ ≤ ‖v‖ + ‖w‖ :=
  calc ‖a • v + b • w‖ ≤ ‖a • v‖ + ‖b • w‖ := norm_add_le _ _
    _ = |a| * ‖v‖ + |b| * ‖w‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖v‖ + 1 * ‖w‖ := by gcongr
    _ = ‖v‖ + ‖w‖ := by ring

private theorem one_le_sqrt_one_add_sq (y : ℝ) : 1 ≤ √(1 + y ^ 2) := by
  rw [Real.one_le_sqrt]; nlinarith [sq_nonneg y]

-- The payoff is `√(1 + q²)` times the normalized payoff `a β + b (r* - c)`.
private theorem payoff_eq_smul (D : Data n) (q : ℝ → ℝ) (t : ℝ) :
    D.payoff (q t) = √(1 + q t ^ 2) • (af q t • D.β + bf q t • (D.rstar - D.c)) := by
  have hr0 : √(1 + q t ^ 2) ≠ 0 := (zero_lt_one.trans_le (one_le_sqrt_one_add_sq (q t))).ne'
  rw [D.payoff_eq, smul_add, smul_smul, smul_smul]
  simp only [af, bf]
  rw [mul_div_cancel₀ _ hr0, mul_one_div_cancel hr0, one_smul]

-- The dissipation rate `g = 𝒫(x, p̄) + X² + (ω / γ) Y²` of the Lyapunov function, at the
-- normalized payoff `p̄ = p / √(1 + q²)`.
private noncomputable def gf (D : Data n) (P : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  P (x t, af q t • D.β + bf q t • (D.rstar - D.c)) + Xf D I x t ^ 2 +
    D.ω / D.γ * Yf D R x t ^ 2

-- `ζ₁* ≥ 0`.
private theorem qUpper_nonneg {D : Data n} (hD : D.IsAdmissible) : 0 ≤ D.qUpper := by
  unfold Data.qUpper
  split_ifs
  · exact div_nonneg hD.ρ_pos.le (by linarith [(D.betaStar_mem_Ioo hD).2])
  · exact le_rfl

-- `ζ₂* ≥ 0`.
private theorem qLower_nonneg {D : Data n} (hD : D.IsAdmissible) : 0 ≤ D.qLower := by
  unfold Data.qLower
  split_ifs
  · exact div_nonneg hD.ρ_pos.le (by linarith [(D.betaStar_mem_Ioo hD).1])
  · exact le_rfl

-- `r* ⬝ᵥ x* = c*`: the stationary reward pays the cost differential on the support of `x*`.
private theorem rstar_dotProduct_xstar {D : Data n} (hD : D.IsAdmissible) :
    D.rstar ⬝ᵥ D.xstar = D.cstar := by
  have e : D.rstar ⬝ᵥ D.xstar = D.ctilde ⬝ᵥ D.xstar := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Data.rstar]
    split_ifs with hi
    · rw [hi, mul_zero, mul_zero]
    · rfl
  rw [e, D.ctilde_dotProduct_xstar hD]

-- The standing hypotheses of the convergence theorem.
structure Standing (D : Data n) (T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (S P : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ) (Tbar : ℝ) :
    Prop where
  hD : D.IsAdmissible
  hσ : 0 < D.σ
  hγ : 0 < D.γ
  hω : 0 < D.ω
  hσβ : D.σ < D.β 0
  hυ : 0 < D.υ
  hT : ∀ y ∈ simplex n, ∀ p i j, 0 ≤ T y p i j ∧ T y p i j ≤ Tbar
  hNS : IsNashStationary T
  hS : IsDeltaPassive T S P
  h10d : ∀ y ∈ simplex n, ∀ p, ∀ α : ℝ, 1 ≤ α → P (y, p) ≤ P (y, α • p)
  sol : IsSolution D T I R q x
  hI0 : 0 < I 0

namespace Standing

variable (h : Standing D T S P I R q x Tbar)
include h

theorem x_mem {t : ℝ} (ht : 0 ≤ t) : x t ∈ simplex n := h.sol.mem_simplex t ht

theorem B_mem {t : ℝ} (ht : 0 ≤ t) : D.β 0 ≤ D.β ⬝ᵥ x t ∧ D.β ⬝ᵥ x t ≤ D.β ⊤ :=
  D.dotProduct_mem_Icc h.hD.strictMono_β (h.x_mem ht)

theorem B_pos {t : ℝ} (ht : 0 ≤ t) : 0 < D.β ⬝ᵥ x t := by
  linarith [(h.B_mem ht).1, h.hσβ, h.hσ]

theorem B_gt {t : ℝ} (ht : 0 ≤ t) : D.σ < D.β ⬝ᵥ x t := by
  linarith [(h.B_mem ht).1, h.hσβ]

theorem hη : 0 < D.η := div_pos h.hω (by linarith [h.hω, h.hγ])

theorem hη1 : D.η < 1 := by
  rw [Data.η, div_lt_one (by linarith [h.hω, h.hγ])]; linarith [h.hγ]

theorem B_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => D.β ⬝ᵥ x τ) (D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t)))
      (Ici 0) t :=
  Real.hasDerivWithinAt_dotProduct D.β (h.sol.population t ht)

theorem continuousOn_I : ContinuousOn I (Ici 0) := fun t ht =>
  (h.sol.infected t ht).continuousWithinAt

theorem continuousOn_R : ContinuousOn R (Ici 0) := fun t ht =>
  (h.sol.recovered t ht).continuousWithinAt

theorem continuousOn_q : ContinuousOn q (Ici 0) := fun t ht =>
  (h.sol.planner t ht).continuousWithinAt

theorem continuousOn_x : ContinuousOn x (Ici 0) := fun t ht =>
  (h.sol.population t ht).continuousWithinAt

theorem continuousOn_B : ContinuousOn (fun t => D.β ⬝ᵥ x t) (Ici 0) := fun _ ht =>
  (h.B_deriv ht).continuousWithinAt

theorem I_pos {t : ℝ} (ht : 0 ≤ t) : 0 < I t :=
  pos_of_hasDerivWithinAt_eq_mul (g := fun τ => D.β ⬝ᵥ x τ * (1 - I τ - R τ) - D.σ)
    ((h.continuousOn_B.mul ((continuousOn_const.sub h.continuousOn_I).sub
      h.continuousOn_R)).sub continuousOn_const) (fun τ hτ => h.sol.infected τ hτ) h.hI0 ht

theorem V_le {t : ℝ} (ht : 0 ≤ t) (k : Fin n) :
    |meanDynamic T (x t) (D.payoff (q t)) k| ≤ n * Tbar := by
  have := abs_meanDynamic_le (h.x_mem ht)
    (fun i j => (h.hT _ (h.x_mem ht) (D.payoff (q t)) i j).1)
    (fun i j => (h.hT _ (h.x_mem ht) (D.payoff (q t)) i j).2) k
  simpa using this

-- The derivative of the Lyapunov function along the solution.
theorem hasDerivWithinAt_W {t : ℝ} (ht : 0 ≤ t) :
    ∃ w, HasDerivWithinAt (fun τ => D.lyapunov S (I τ, R τ, x τ, q τ)) w (Ici 0) t ∧
      w ≤ -P (x t, D.payoff (q t)) - (D.β ⬝ᵥ x t * I t - D.η * (D.β ⬝ᵥ x t - D.σ)) ^ 2 -
        D.ω / D.γ * (D.β ⬝ᵥ x t * R t - (1 - D.η) * (D.β ⬝ᵥ x t - D.σ)) ^ 2 := by
  obtain ⟨Dt, hDt, hineq⟩ := h.hS.exists_hasFDerivWithinAt (x t) (h.x_mem ht) (D.payoff (q t))
  set V := meanDynamic T (x t) (D.payoff (q t)) with hV
  set G := D.toParameters.plannerRate (I t) (R t) (D.β ⬝ᵥ x t) with hG
  have hp : HasDerivWithinAt (fun τ => D.payoff (q τ)) (G • D.β) (Ici 0) t := by
    have := (((h.sol.planner t ht).smul_const D.β).add_const D.rstar).sub_const D.c
    simpa [Data.payoff] using this
  have hc : HasDerivWithinAt (fun τ => (x τ, D.payoff (q τ))) (V, G • D.β) (Ici 0) t :=
    (h.sol.population t ht).prodMk hp
  have hmaps : MapsTo (fun τ => (x τ, D.payoff (q τ))) (Ici 0) (simplex n ×ˢ univ) :=
    fun τ hτ => ⟨h.x_mem hτ, mem_univ _⟩
  have hS' := hDt.comp_hasDerivWithinAt t hc hmaps
  have hI' : HasDerivWithinAt I ((D.β ⬝ᵥ x t * (1 - I t - R t) - D.toParameters.σ) * I t)
      (Ici 0) t := by
    rw [D.toParameters_σ]; exact h.sol.infected t ht
  have hR' : HasDerivWithinAt R (D.toParameters.γ * I t - D.toParameters.ω * R t) (Ici 0) t := by
    rw [D.toParameters_ω]; exact h.sol.recovered t ht
  have hBσ : D.toParameters.σ < D.β ⬝ᵥ x t := by rw [D.toParameters_σ]; exact h.B_gt ht
  have hE := EpidemicPopulationGamePBR.hasDerivWithinAt_epgStorage (P := D.toParameters) hI' hR'
    (h.B_deriv ht) (h.I_pos ht)
    (h.B_pos ht) hBσ h.hγ (by rw [D.toParameters_ω]; exact h.hω) one_ne_zero
  refine ⟨_, hS'.add hE, ?_⟩
  have h1 := hineq (G • D.β)
  have h2 : (G • D.β) ⬝ᵥ V = G * (D.β ⬝ᵥ V) := by rw [smul_dotProduct, smul_eq_mul]
  have hκ : D.toParameters.κ = 1 := rfl
  have hγ' : D.toParameters.γ = D.γ := rfl
  rw [D.toParameters_η, D.toParameters_σ, D.toParameters_ω, hκ, hγ', div_one] at *
  rw [h2] at h1
  simp only [← hG]
  linarith

theorem exists_deriv_W : ∃ w : ℝ → ℝ, ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun τ => D.lyapunov S (traj I R q x τ)) (w t) (Ici 0) t ∧
      w t ≤ -gf D P I R q x t := by
  classical
  refine ⟨fun t => if ht : 0 ≤ t then (h.hasDerivWithinAt_W ht).choose else 0, fun t ht => ?_⟩
  obtain ⟨hd, hle⟩ := (h.hasDerivWithinAt_W ht).choose_spec
  simp only [dite_eq_left ht]
  -- by (10d), the dissipation at the normalized payoff is at most the dissipation at the payoff
  have h10 := h.h10d _ (h.x_mem ht) (af q t • D.β + bf q t • (D.rstar - D.c)) _
    (one_le_sqrt_one_add_sq (q t))
  rw [← payoff_eq_smul] at h10
  exact ⟨hd, by simp only [gf, Xf, Yf]; linarith⟩

theorem gf_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gf D P I R q x t := by
  have h1 := h.hS.dissipation_nonneg _ (h.x_mem ht) (af q t • D.β + bf q t • (D.rstar - D.c))
  have h2 : 0 ≤ D.ω / D.γ * Yf D R x t ^ 2 :=
    mul_nonneg (div_nonneg h.hω.le h.hγ.le) (sq_nonneg _)
  have h3 := sq_nonneg (Xf D I x t)
  simp only [gf]
  linarith

theorem W_le {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hc : ∀ τ ∈ Icc s t, c ≤ gf D P I R q x τ) :
    D.lyapunov S (traj I R q x t) ≤ D.lyapunov S (traj I R q x s) - c * (t - s) := by
  obtain ⟨w, hw⟩ := h.exists_deriv_W
  exact le_sub_of_deriv_le hs hst (fun τ hτ => (hw τ hτ).1)
    (fun τ hτ => by linarith [(hw τ (hs.trans hτ.1)).2, hc τ hτ])

theorem antitoneOn_W : AntitoneOn (fun t => D.lyapunov S (traj I R q x t)) (Ici 0) := by
  intro s hs t ht hst
  have := h.W_le (c := 0) hs hst (fun τ hτ => h.gf_nonneg (hs.trans hτ.1))
  simpa using this

theorem W_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.lyapunov S (traj I R q x t) := by
  have h1 := h.hS.storage_nonneg _ (h.x_mem ht) (D.payoff (q t))
  have h2 := D.epgStorage_nonneg (R := R t) h.hγ h.hω (h.I_pos ht) (h.B_gt ht) (h.B_pos ht)
  simp only [traj, Data.lyapunov]
  linarith

-- The sublevel bound of the Lyapunov function bounds `I` away from `0` and bounds `I` and `R`.
theorem exists_bounds : ∃ ℓ M : ℝ, 0 < ℓ ∧ ∀ t, 0 ≤ t → ℓ ≤ I t ∧ I t ≤ M ∧ |R t| ≤ M := by
  set C := D.lyapunov S (traj I R q x 0) with hC
  have hC0 : 0 ≤ C := h.W_nonneg le_rfl
  have hη := h.hη
  have hη1 := h.hη1
  have hγ := h.hγ
  have hσβ := h.hσβ
  have hβ0 : 0 < D.β 0 := by linarith [h.hσ]
  have hβt : D.β 0 ≤ D.β ⊤ := h.hD.strictMono_β.monotone le_top
  set amin := D.η * (D.β 0 - D.σ) with hamin_def
  set amax := D.η * (D.β ⊤ - D.σ) with hamax_def
  have hamin : 0 < amin := mul_pos hη (by linarith)
  set ℓ := amin / D.β ⊤ * Real.exp (-1 - C / amin) with hℓ
  set M := max (2 * (C + amax) / D.β 0) ((√(2 * D.γ * C) + D.β ⊤) / D.β 0) with hM
  refine ⟨ℓ, M, mul_pos (div_pos hamin (by linarith)) (Real.exp_pos _), fun t ht => ?_⟩
  have hW : D.lyapunov S (traj I R q x t) ≤ C :=
    h.antitoneOn_W (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  obtain ⟨hB0, hBt⟩ := h.B_mem ht
  have hBσ := h.B_gt ht
  have hBpos := h.B_pos ht
  have hIt := h.I_pos ht
  have hS0 := h.hS.storage_nonneg _ (h.x_mem ht) (D.payoff (q t))
  set B := D.β ⬝ᵥ x t with hB
  set a := D.η * (B - D.σ) with ha_def
  have ha : 0 < a := mul_pos hη (by linarith)
  have hamin_le : amin ≤ a := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have ha_le : a ≤ amax := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have hu : 0 < B * I t := mul_pos hBpos hIt
  -- unfold the Lyapunov function
  have hWeq : D.lyapunov S (traj I R q x t) = S (x t, D.payoff (q t)) +
      (volterra a (B * I t) + 1 / (2 * D.γ) * (B * R t - (1 - D.η) * (B - D.σ)) ^ 2 +
        D.υ ^ 2 / 2 * (B - D.betaStar) ^ 2) := by
    simp only [traj, Data.lyapunov, Parameters.epgStorage, D.toParameters_η, D.toParameters_σ]
    rfl
  rw [hWeq] at hW
  have hY0 : 0 ≤ 1 / (2 * D.γ) * (B * R t - (1 - D.η) * (B - D.σ)) ^ 2 := by positivity
  have hB2 : 0 ≤ D.υ ^ 2 / 2 * (B - D.betaStar) ^ 2 := by positivity
  have hV0 : 0 ≤ volterra a (B * I t) := volterra_nonneg ha hu
  have hV : volterra a (B * I t) ≤ C := by linarith
  have hYC : (B * R t - (1 - D.η) * (B - D.σ)) ^ 2 ≤ 2 * D.γ * C := by
    have h1 : 1 / (2 * D.γ) * (B * R t - (1 - D.η) * (B - D.σ)) ^ 2 ≤ C := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- lower bound
    have h1 := le_of_volterra_le ha hu hV
    have h2 : -1 - C / amin ≤ -(C + a) / a := by
      have e : -(C + a) / a = -1 - C / a := by field_simp; ring
      rw [e]
      have : C / a ≤ C / amin := div_le_div_of_nonneg_left hC0 hamin hamin_le
      linarith
    have h3 : amin * Real.exp (-1 - C / amin) ≤ a * Real.exp (-(C + a) / a) :=
      mul_le_mul hamin_le (Real.exp_le_exp.2 h2) (Real.exp_pos _).le ha.le
    have h4 : amin * Real.exp (-1 - C / amin) ≤ B * I t := h3.trans h1
    calc ℓ = amin * Real.exp (-1 - C / amin) / D.β ⊤ := by rw [hℓ]; ring
      _ ≤ B * I t / D.β ⊤ := div_le_div_of_nonneg_right h4 (by linarith)
      _ ≤ B * I t / B := div_le_div_of_nonneg_left hu.le hBpos hBt
      _ = I t := mul_div_cancel_left₀ _ hBpos.ne'
  · -- upper bound on `I`
    have h1 := le_two_mul_of_volterra_le ha hu hV
    have h2 : I t ≤ 2 * (C + amax) / D.β 0 := by
      rw [le_div_iff₀ hβ0]
      nlinarith
    exact h2.trans (le_max_left _ _)
  · -- bound on `R`
    have h1 : |B * R t - (1 - D.η) * (B - D.σ)| ≤ √(2 * D.γ * C) := Real.abs_le_sqrt hYC
    have h2 : |B * R t| ≤ √(2 * D.γ * C) + D.β ⊤ := by
      have h3 : |(1 - D.η) * (B - D.σ)| ≤ D.β ⊤ := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
        have h6 : (1 - D.η) * (B - D.σ) ≤ 1 * (B - D.σ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith [h.hσ]
      calc |B * R t| = |(B * R t - (1 - D.η) * (B - D.σ)) + (1 - D.η) * (B - D.σ)| := by
            rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h3
    have h4 : |R t| ≤ (√(2 * D.γ * C) + D.β ⊤) / D.β 0 := by
      rw [le_div_iff₀ hβ0]
      rw [abs_mul, abs_of_pos hBpos] at h2
      have h5 : |R t| * D.β 0 ≤ |R t| * B := mul_le_mul_of_nonneg_left hB0 (abs_nonneg _)
      linarith
    exact h4.trans (le_max_right _ _)

-- Bounds on the state, the rates and the quantities `X`, `Y` along the solution.
theorem exists_rate_bounds : ∃ ℓ Mb : ℝ, 0 < ℓ ∧ 0 ≤ Mb ∧ ∀ t, 0 ≤ t →
    ℓ ≤ I t ∧ |I t| ≤ Mb ∧ |R t| ≤ Mb ∧
    |(D.β ⬝ᵥ x t * (1 - I t - R t) - D.σ) * I t| ≤ Mb ∧
    |D.γ * I t - D.ω * R t| ≤ Mb ∧
    |D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))| ≤ Mb ∧
    ‖meanDynamic T (x t) (D.payoff (q t))‖ ≤ Mb ∧
    |Xf D I x t| ≤ Mb ∧ |Yf D R x t| ≤ Mb := by
  obtain ⟨ℓ, M, hℓ, hb⟩ := h.exists_bounds
  -- a continuous function is bounded on the box `[ℓ, M] × [-M, M] × [β 0, β ⊤]`
  have exists_bound_box : ∀ (ℓ M a b : ℝ) {f : ℝ × ℝ × ℝ → ℝ}, Continuous f →
      ∃ C, 0 ≤ C ∧ ∀ u ∈ Icc ℓ M ×ˢ Icc (-M) M ×ˢ Icc a b, |f u| ≤ C := by
    intro ℓ M a b f hf
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨|C|, abs_nonneg _, fun u hu =>
      (by simpa [Real.norm_eq_abs] using hC u hu : |f u| ≤ C).trans (le_abs_self C)⟩
  have hbox : ∀ t, 0 ≤ t →
      (I t, R t, D.β ⬝ᵥ x t) ∈ Icc ℓ M ×ˢ Icc (-M) M ×ˢ Icc (D.β 0) (D.β ⊤) := fun t ht =>
    ⟨⟨(hb t ht).1, (hb t ht).2.1⟩, ⟨(abs_le.1 (hb t ht).2.2).1, (abs_le.1 (hb t ht).2.2).2⟩,
      ⟨(h.B_mem ht).1, (h.B_mem ht).2⟩⟩
  obtain ⟨C1, hC1, h1⟩ := exists_bound_box ℓ M (D.β 0) (D.β ⊤)
    (f := fun u => (u.2.2 * (1 - u.1 - u.2.1) - D.σ) * u.1) (by fun_prop)
  obtain ⟨C2, hC2, h2⟩ := exists_bound_box ℓ M (D.β 0) (D.β ⊤)
    (f := fun u => D.γ * u.1 - D.ω * u.2.1) (by fun_prop)
  obtain ⟨C3, hC3, h3⟩ := exists_bound_box ℓ M (D.β 0) (D.β ⊤)
    (f := fun u => u.2.2 * u.1 - D.η * (u.2.2 - D.σ)) (by fun_prop)
  obtain ⟨C4, hC4, h4⟩ := exists_bound_box ℓ M (D.β 0) (D.β ⊤)
    (f := fun u => u.2.2 * u.2.1 - (1 - D.η) * (u.2.2 - D.σ)) (by fun_prop)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hb 0 le_rfl).2.2
  have hT0 : 0 ≤ Tbar := (h.hT _ (h.x_mem le_rfl) (D.payoff (q 0)) 0 0).1.trans
    (h.hT _ (h.x_mem le_rfl) (D.payoff (q 0)) 0 0).2
  set CV := (n : ℝ) * Tbar with hCV
  have hCV0 : 0 ≤ CV := mul_nonneg (Nat.cast_nonneg _) hT0
  set Cβ := (∑ i, |D.β i|) * CV with hCβ
  have hCβ0 : 0 ≤ Cβ := mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hCV0
  refine ⟨ℓ, M + C1 + C2 + C3 + C4 + CV + Cβ, hℓ, by positivity, fun t ht => ?_⟩
  have hV : ∀ k, |meanDynamic T (x t) (D.payoff (q t)) k| ≤ CV := fun k => h.V_le ht k
  have hVn : ‖meanDynamic T (x t) (D.payoff (q t))‖ ≤ CV :=
    (pi_norm_le_iff_of_nonneg hCV0).2 fun k => by rw [Real.norm_eq_abs]; exact hV k
  have hBV : |D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))| ≤ Cβ := by
    rw [dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hCβ, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV i) (abs_nonneg _)
  have hIabs : |I t| ≤ M := by
    rw [abs_of_pos (h.I_pos ht)]; exact (hb t ht).2.1
  refine ⟨(hb t ht).1, by linarith, by linarith [(hb t ht).2.2], ?_, ?_, by linarith, by linarith,
    ?_, ?_⟩
  · have := h1 _ (hbox t ht); simp only at this; linarith
  · have := h2 _ (hbox t ht); simp only at this; linarith
  · have := h3 _ (hbox t ht); simp only [Xf] at this ⊢; linarith
  · have := h4 _ (hbox t ht); simp only [Yf] at this ⊢; linarith

-- `X = 𝓑 (I - Î)` and `Y = 𝓑 (R - R̂)`.
theorem Xf_eq {t : ℝ} (ht : 0 ≤ t) :
    Xf D I x t = D.β ⬝ᵥ x t * (I t - D.toParameters.Ihat (D.β ⬝ᵥ x t)) := by
  have hB := (h.B_pos ht).ne'
  simp only [Xf, Parameters.Ihat, D.toParameters_η, D.toParameters_σ]
  field_simp

theorem Yf_eq {t : ℝ} (ht : 0 ≤ t) :
    Yf D R x t = D.β ⬝ᵥ x t * (R t - D.toParameters.Rhat (D.β ⬝ᵥ x t)) := by
  have hB := (h.B_pos ht).ne'
  simp only [Yf, Parameters.Rhat, D.toParameters_η, D.toParameters_σ]
  field_simp

-- `ε₁` is controlled by `X` and `Y`.
theorem exists_abs_εf_le : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    |εf D I R x t| ≤ C * (|Xf D I x t| + |Yf D R x t|) := by
  obtain ⟨ℓ, Mb, hℓ, hMb, hb⟩ := h.exists_rate_bounds
  have hη := h.hη
  have hη1 := h.hη1
  have hγ := h.hγ
  have hσβ := h.hσβ
  have hβ0 : 0 < D.β 0 := by linarith [h.hσ]
  set ℓh := D.η * (1 - D.σ / D.β 0) with hℓh
  have hℓh0 : 0 < ℓh := mul_pos hη (by rw [sub_pos, div_lt_one hβ0]; exact hσβ)
  set ℓ' := min ℓ ℓh with hℓ'
  have hℓ'0 : 0 < ℓ' := lt_min hℓ hℓh0
  set C := 1 / D.β 0 * (1 + D.η / ℓ') + (1 + D.η + Mb) / D.γ with hC
  refine ⟨C, by positivity, fun t ht => ?_⟩
  obtain ⟨hℓI, -, hR, -⟩ := hb t ht
  set B := D.β ⬝ᵥ x t with hB
  obtain ⟨hB0, hBt⟩ := h.B_mem ht
  have hBpos : 0 < B := h.B_pos ht
  set Ih := D.toParameters.Ihat B with hIh
  set Rh := D.toParameters.Rhat B with hRh
  have hIh_ge : ℓh ≤ Ih := by
    simp only [hIh, Parameters.Ihat, D.toParameters_η, D.toParameters_σ, hℓh]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    have : D.σ / B ≤ D.σ / D.β 0 := div_le_div_of_nonneg_left h.hσ.le hβ0 hB0
    linarith
  have hX := h.Xf_eq ht
  have hY := h.Yf_eq ht
  rw [← hB] at hX hY
  -- the three terms of `ε₁`
  have he : εf D I R x t = (Ih - I t) + D.η * (Real.log (I t) - Real.log Ih) +
      Yf D R x t / D.γ * (1 - D.η - R t) := by
    simp only [εf, Parameters.plannerRate, D.toParameters_η, hIh]
    rw [hY]
    have hκ : D.toParameters.κ = 1 := rfl
    have hυ : D.toParameters.υ = D.υ := rfl
    have hβb : D.toParameters.βbar = D.betaStar := rfl
    have hγ' : D.toParameters.γ = D.γ := rfl
    rw [hκ, hυ, hβb, hγ', ← hB]
    field_simp
    ring
  have hIX : |Ih - I t| ≤ |Xf D I x t| / D.β 0 := by
    rw [hX, abs_mul, abs_of_pos hBpos, abs_sub_comm, le_div_iff₀ hβ0]
    nlinarith [abs_nonneg (I t - Ih)]
  have hlog : |Real.log (I t) - Real.log Ih| ≤ |Ih - I t| / ℓ' := by
    rw [abs_sub_comm (Ih) (I t)]
    exact Real.abs_log_sub_log_le hℓ'0 ((min_le_left _ _).trans hℓI)
      ((min_le_right _ _).trans hIh_ge)
  have hRt : |1 - D.η - R t| ≤ 1 + D.η + Mb := by
    calc |1 - D.η - R t| ≤ |1 - D.η| + |R t| := abs_sub _ _
      _ ≤ (1 + D.η) + Mb := add_le_add (by rw [abs_le]; constructor <;> linarith) hR
  rw [he]
  calc |(Ih - I t) + D.η * (Real.log (I t) - Real.log Ih) + Yf D R x t / D.γ * (1 - D.η - R t)|
      ≤ |Ih - I t| + D.η * |Real.log (I t) - Real.log Ih| +
          |Yf D R x t| / D.γ * |1 - D.η - R t| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
        · rw [abs_mul, abs_of_pos hη]
        · rw [abs_mul, abs_div, abs_of_pos hγ]
    _ ≤ |Xf D I x t| / D.β 0 + D.η * (|Xf D I x t| / D.β 0 / ℓ') +
          |Yf D R x t| / D.γ * (1 + D.η + Mb) := by
        gcongr
        exact hlog.trans (div_le_div_of_nonneg_right hIX hℓ'0.le)
    _ ≤ C * (|Xf D I x t| + |Yf D R x t|) := by
        have hX0 := abs_nonneg (Xf D I x t)
        have hY0 := abs_nonneg (Yf D R x t)
        have e1 : |Xf D I x t| / D.β 0 + D.η * (|Xf D I x t| / D.β 0 / ℓ') =
            1 / D.β 0 * (1 + D.η / ℓ') * |Xf D I x t| := by field_simp
        have e2 : |Yf D R x t| / D.γ * (1 + D.η + Mb) =
            (1 + D.η + Mb) / D.γ * |Yf D R x t| := by field_simp
        rw [e1, e2, hC]
        have c1 : 0 ≤ 1 / D.β 0 * (1 + D.η / ℓ') := by positivity
        have c2 : 0 ≤ (1 + D.η + Mb) / D.γ := by positivity
        nlinarith

-- The planner's rate is `υ² (β* - 𝓑) + ε₁`.
theorem planner_eq {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt q (D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x t) + εf D I R x t) (Ici 0) t := by
  have := h.sol.planner t ht
  simp only [εf]
  convert this using 1
  ring

-- The planner's rate is bounded.
theorem exists_abs_planner_le : ∃ Mq, 0 ≤ Mq ∧ ∀ t, 0 ≤ t →
    |D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x t) + εf D I R x t| ≤ Mq := by
  obtain ⟨ℓ, Mb, hℓ, hMb, hb⟩ := h.exists_rate_bounds
  obtain ⟨C, hC, hε⟩ := h.exists_abs_εf_le
  refine ⟨D.υ ^ 2 * (|D.betaStar| + |D.β ⊤|) + C * (Mb + Mb), by positivity, fun t ht => ?_⟩
  obtain ⟨hB0, hBt⟩ := h.B_mem ht
  have hBabs : |D.β ⬝ᵥ x t| ≤ |D.β ⊤| := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le (D.β ⊤), le_abs_self (D.β ⊤),
      h.B_pos ht]
  have h1 : |D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x t)| ≤ D.υ ^ 2 * (|D.betaStar| + |D.β ⊤|) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl hBabs))
      (sq_nonneg _)
  have h2 : |εf D I R x t| ≤ C * (Mb + Mb) :=
    (hε t ht).trans (mul_le_mul_of_nonneg_left (add_le_add (hb t ht).2.2.2.2.2.2.2.1
      (hb t ht).2.2.2.2.2.2.2.2) hC)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

-- The dissipation rate grows at most linearly.
theorem exists_gf_lipschitz : ∃ Mg, ∀ s t, 0 ≤ s → s ≤ t →
    gf D P I R q x t - gf D P I R q x s ≤ Mg * (t - s) := by
  obtain ⟨ℓ, Mb, hℓ, hMb, hb⟩ := h.exists_rate_bounds
  obtain ⟨Mq, hMq, hq⟩ := h.exists_abs_planner_le
  set Rn := ‖D.β‖ + ‖D.rstar - D.c‖ with hRn
  have hRn0 : 0 ≤ Rn := add_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨K, hK⟩ := h.hS.lipschitzOnWith Rn
  have hη := h.hη
  have hη1 := h.hη1
  -- derivatives of `X` and `Y`
  have hXd : ∀ t, 0 ≤ t → HasDerivWithinAt (Xf D I x)
      (D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t)) * I t +
        D.β ⬝ᵥ x t * ((D.β ⬝ᵥ x t * (1 - I t - R t) - D.σ) * I t) -
        D.η * D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))) (Ici 0) t := fun t ht => by
    have := ((h.B_deriv ht).mul (h.sol.infected t ht)).sub
      (((h.B_deriv ht).sub_const D.σ).const_mul D.η)
    convert this using 1
    ext τ
    simp [Xf]
  have hYd : ∀ t, 0 ≤ t → HasDerivWithinAt (Yf D R x)
      (D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t)) * R t +
        D.β ⬝ᵥ x t * (D.γ * I t - D.ω * R t) -
        (1 - D.η) * D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))) (Ici 0) t := fun t ht => by
    have := ((h.B_deriv ht).mul (h.sol.recovered t ht)).sub
      (((h.B_deriv ht).sub_const D.σ).const_mul (1 - D.η))
    convert this using 1
    ext τ
    simp [Yf]
  set Bt := |D.β ⊤| with hBt
  have hBabs : ∀ t, 0 ≤ t → |D.β ⬝ᵥ x t| ≤ Bt := fun t ht => by
    obtain ⟨hB0, hBt'⟩ := h.B_mem ht
    rw [abs_le]; constructor <;> linarith [neg_abs_le (D.β ⊤), le_abs_self (D.β ⊤),
      h.B_pos ht]
  set MX := Mb * Mb + Bt * Mb + D.η * Mb with hMX
  set MY := Mb * Mb + Bt * Mb + (1 - D.η) * Mb with hMY
  have hXb : ∀ t, 0 ≤ t → ‖D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t)) * I t +
        D.β ⬝ᵥ x t * ((D.β ⬝ᵥ x t * (1 - I t - R t) - D.σ) * I t) -
        D.η * D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))‖ ≤ MX := fun t ht => by
    obtain ⟨-, hI, -, hIr, -, hBV, -, -, -⟩ := hb t ht
    rw [Real.norm_eq_abs]
    calc _ ≤ |D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t)) * I t| +
          |D.β ⬝ᵥ x t * ((D.β ⬝ᵥ x t * (1 - I t - R t) - D.σ) * I t)| +
          |D.η * D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ Mb * Mb + Bt * Mb + D.η * Mb := by
          rw [abs_mul (D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))) (I t),
            abs_mul (D.β ⬝ᵥ x t) _, abs_mul D.η _, abs_of_pos hη]
          gcongr
          · exact hBabs t ht
  have hYb : ∀ t, 0 ≤ t → ‖D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t)) * R t +
        D.β ⬝ᵥ x t * (D.γ * I t - D.ω * R t) -
        (1 - D.η) * D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))‖ ≤ MY := fun t ht => by
    obtain ⟨-, -, hR, -, hRr, hBV, -, -, -⟩ := hb t ht
    rw [Real.norm_eq_abs]
    calc _ ≤ |D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t)) * R t| +
          |D.β ⬝ᵥ x t * (D.γ * I t - D.ω * R t)| +
          |(1 - D.η) * D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ Mb * Mb + Bt * Mb + (1 - D.η) * Mb := by
          rw [abs_mul (D.β ⬝ᵥ meanDynamic T (x t) (D.payoff (q t))) (R t),
            abs_mul (D.β ⬝ᵥ x t) _, abs_mul (1 - D.η) _,
            abs_of_pos (by linarith : (0 : ℝ) < 1 - D.η)]
          gcongr
          · exact hBabs t ht
  -- the normalized payoff `p̄ = sin (arctan q) β + cos (arctan q) (r* - c)` moves at speed at
  -- most `Mq (‖β‖ + ‖r* - c‖)`
  set pn : ℝ → Fin n → ℝ := fun τ => af q τ • D.β + bf q τ • (D.rstar - D.c) with hpn
  set qd : ℝ → ℝ := fun τ => D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x τ) + εf D I R x τ with hqd
  have hpd : ∀ τ, 0 ≤ τ → HasDerivWithinAt pn
      ((cos (arctan (q τ)) * (1 / (1 + q τ ^ 2) * qd τ)) • D.β +
        (-sin (arctan (q τ)) * (1 / (1 + q τ ^ 2) * qd τ)) • (D.rstar - D.c)) (Ici 0) τ := by
    intro τ hτ
    have ha := (Real.hasDerivAt_arctan (q τ)).comp_hasDerivWithinAt τ (h.planner_eq hτ)
    have hs1 := (Real.hasDerivAt_sin (arctan (q τ))).comp_hasDerivWithinAt τ ha
    have hc1 := (Real.hasDerivAt_cos (arctan (q τ))).comp_hasDerivWithinAt τ ha
    have e : pn = fun τ => sin (arctan (q τ)) • D.β + cos (arctan (q τ)) • (D.rstar - D.c) := by
      funext τ; simp only [hpn, af_eq, bf_eq]
    rw [e]
    exact (hs1.smul_const D.β).add (hc1.smul_const (D.rstar - D.c))
  have hpdb : ∀ τ, 0 ≤ τ → ‖(cos (arctan (q τ)) * (1 / (1 + q τ ^ 2) * qd τ)) • D.β +
      (-sin (arctan (q τ)) * (1 / (1 + q τ ^ 2) * qd τ)) • (D.rstar - D.c)‖ ≤ Mq * Rn := by
    intro τ hτ
    have hk0 : 0 < 1 / (1 + q τ ^ 2) := by positivity
    have hk1 : 1 / (1 + q τ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (q τ)]
    have hqd : |qd τ| ≤ Mq := hq τ hτ
    have hcoef : ∀ c : ℝ, |c| ≤ 1 → |c * (1 / (1 + q τ ^ 2) * qd τ)| ≤ Mq := fun c hc => by
      rw [abs_mul, abs_mul, abs_of_pos hk0]
      calc |c| * (1 / (1 + q τ ^ 2) * |qd τ|) ≤ 1 * (1 * Mq) := by gcongr
        _ = Mq := by ring
    calc _ ≤ ‖(cos (arctan (q τ)) * (1 / (1 + q τ ^ 2) * qd τ)) • D.β‖ +
          ‖(-sin (arctan (q τ)) * (1 / (1 + q τ ^ 2) * qd τ)) • (D.rstar - D.c)‖ := norm_add_le _ _
      _ ≤ Mq * ‖D.β‖ + Mq * ‖D.rstar - D.c‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
          · exact hcoef _ (abs_cos_le_one _)
          · exact hcoef _ (by rw [abs_neg]; exact abs_sin_le_one _)
      _ = Mq * Rn := by ring
  have hpnb : ∀ τ, ‖pn τ‖ ≤ Rn := fun τ => by
    rw [hpn]
    exact norm_smul_add_smul_le (by rw [af_eq]; exact abs_sin_le_one _)
      (by rw [bf_eq]; exact abs_cos_le_one _) _ _
  refine ⟨K * (Mb + Mq * Rn) + 2 * Mb * MX + D.ω / D.γ * (2 * Mb * MY),
    fun s t hs hst => ?_⟩
  have ht : 0 ≤ t := hs.trans hst
  -- the dissipation term
  have hxl : ‖x t - x s‖ ≤ Mb * (t - s) :=
    norm_sub_le_of_deriv (fun τ hτ => h.sol.population τ hτ)
      (fun τ hτ => (hb τ hτ).2.2.2.2.2.2.1) hs hst
  have hpl : ‖pn t - pn s‖ ≤ Mq * Rn * (t - s) := norm_sub_le_of_deriv hpd hpdb hs hst
  have hP : P (x t, pn t) - P (x s, pn s) ≤ K * (Mb + Mq * Rn) * (t - s) := by
    have h1 := hK.dist_le_mul (x t, pn t) ⟨h.x_mem ht, mem_closedBall_zero_iff.2 (hpnb t)⟩
      (x s, pn s) ⟨h.x_mem hs, mem_closedBall_zero_iff.2 (hpnb s)⟩
    have h2 : dist (x t, pn t) (x s, pn s) ≤ (Mb + Mq * Rn) * (t - s) := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      refine max_le (hxl.trans ?_) (hpl.trans ?_)
      · nlinarith [mul_nonneg (mul_nonneg hMq hRn0) (sub_nonneg.2 hst)]
      · nlinarith [mul_nonneg hMb (sub_nonneg.2 hst)]
    have h3 := le_abs_self (P (x t, pn t) - P (x s, pn s))
    rw [← Real.dist_eq] at h3
    calc _ ≤ _ := h3
      _ ≤ K * dist (x t, pn t) (x s, pn s) := h1
      _ ≤ K * ((Mb + Mq * Rn) * (t - s)) := mul_le_mul_of_nonneg_left h2 K.2
      _ = _ := by ring
  -- the squares
  have hXl : ‖Xf D I x t - Xf D I x s‖ ≤ MX * (t - s) :=
    norm_sub_le_of_deriv hXd hXb hs hst
  have hYl : ‖Yf D R x t - Yf D R x s‖ ≤ MY * (t - s) :=
    norm_sub_le_of_deriv hYd hYb hs hst
  have hsq : ∀ {a b A L : ℝ}, |a| ≤ A → |b| ≤ A → |a - b| ≤ L → a ^ 2 - b ^ 2 ≤ 2 * A * L := by
    intro a b A L ha hb hab
    have e : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [e]
    calc (a - b) * (a + b) ≤ |(a - b) * (a + b)| := le_abs_self _
      _ = |a - b| * |a + b| := abs_mul _ _
      _ ≤ L * (2 * A) := mul_le_mul hab (by linarith [abs_add_le a b]) (abs_nonneg _)
          ((abs_nonneg _).trans hab)
      _ = 2 * A * L := by ring
  have hX2 := hsq (L := MX * (t - s)) (hb t ht).2.2.2.2.2.2.2.1 (hb s hs).2.2.2.2.2.2.2.1
    (by rw [← Real.norm_eq_abs]; exact hXl)
  have hY2 := hsq (L := MY * (t - s)) (hb t ht).2.2.2.2.2.2.2.2 (hb s hs).2.2.2.2.2.2.2.2
    (by rw [← Real.norm_eq_abs]; exact hYl)
  have hωγ : 0 ≤ D.ω / D.γ := div_nonneg h.hω.le h.hγ.le
  have hY2' := mul_le_mul_of_nonneg_left hY2 hωγ
  simp only [gf]
  linarith

-- The dissipation rate tends to `0`.
theorem tendsto_gf : Tendsto (gf D P I R q x) atTop (𝓝 0) := by
  obtain ⟨Mg, hMg⟩ := h.exists_gf_lipschitz
  refine tendsto_zero_of_dissipation (W := fun t => D.lyapunov S (traj I R q x t)) (t₀ := 0)
    (M := Mg) (m := 0) h.antitoneOn_W (fun t ht => h.W_nonneg ht) (fun t ht => h.gf_nonneg ht)
    hMg fun ε hε => ⟨ε, hε, fun s t hs hst hg => h.W_le hs hst hg⟩

theorem tendsto_Xf : Tendsto (Xf D I x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => Xf D I x t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _)
      (eventually_atTop.2 ⟨0, fun t ht => ?_⟩) h.tendsto_gf
    have h2 := h.hS.dissipation_nonneg _ (h.x_mem ht) (af q t • D.β + bf q t • (D.rstar - D.c))
    have h3 := mul_nonneg (div_nonneg h.hω.le h.hγ.le) (sq_nonneg (Yf D R x t))
    simp only [gf]
    linarith
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simpa [Real.sqrt_sq_eq_abs] using h1.sqrt

theorem tendsto_Yf : Tendsto (Yf D R x) atTop (𝓝 0) := by
  have hωγ : 0 < D.ω / D.γ := div_pos h.hω h.hγ
  have h1 : Tendsto (fun t => Yf D R x t ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t => (D.ω / D.γ)⁻¹ * gf D P I R q x t) atTop (𝓝 0) := by
      simpa using h.tendsto_gf.const_mul (D.ω / D.γ)⁻¹
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _)
      (eventually_atTop.2 ⟨0, fun t ht => ?_⟩) h0
    have h2 := h.hS.dissipation_nonneg _ (h.x_mem ht) (af q t • D.β + bf q t • (D.rstar - D.c))
    have h3 := sq_nonneg (Xf D I x t)
    rw [le_inv_mul_iff₀ hωγ]
    simp only [gf]
    linarith
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simpa [Real.sqrt_sq_eq_abs] using h1.sqrt

theorem tendsto_εf : Tendsto (εf D I R x) atTop (𝓝 0) := by
  obtain ⟨C, hC, hε⟩ := h.exists_abs_εf_le
  have h0 : Tendsto (fun t => C * (|Xf D I x t| + |Yf D R x t|)) atTop (𝓝 0) := by
    simpa using ((h.tendsto_Xf.abs).add h.tendsto_Yf.abs).const_mul C
  exact squeeze_zero_norm' (eventually_atTop.2 ⟨0, fun t ht => by
    rw [Real.norm_eq_abs]; exact hε t ht⟩) h0

-- The dissipation at the normalized payoff tends to `0`.
theorem tendsto_P_normalized :
    Tendsto (fun t => P (x t, af q t • D.β + bf q t • (D.rstar - D.c))) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_atTop.2 ⟨0, fun t ht =>
    h.hS.dissipation_nonneg _ (h.x_mem ht) _⟩) (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
    h.tendsto_gf
  have h2 : 0 ≤ D.ω / D.γ * Yf D R x t ^ 2 :=
    mul_nonneg (div_nonneg h.hω.le h.hγ.le) (sq_nonneg _)
  have h3 := sq_nonneg (Xf D I x t)
  simp only [gf]
  linarith

-- Continuity of the dissipation at normalized payoffs.
theorem continuousOn_P_arc (K : Set (ℝ × ℝ)) (hK : ∀ ab ∈ K, ab.1 ^ 2 + ab.2 ^ 2 = 1) :
    ContinuousOn (fun z : (Fin n → ℝ) × ℝ × ℝ => P (z.1, z.2.1 • D.β + z.2.2 • (D.rstar - D.c)))
      (simplex n ×ˢ K) := by
  obtain ⟨Kp, hKp⟩ := h.hS.lipschitzOnWith (‖D.β‖ + ‖D.rstar - D.c‖)
  refine hKp.continuousOn.comp (by fun_prop) (fun z hz => ⟨hz.1, ?_⟩)
  obtain ⟨ha, hb⟩ := abs_le_one_of_sq_add_sq (hK _ hz.2)
  exact mem_closedBall_zero_iff.2 (norm_smul_add_smul_le ha hb _ _)

-- On the arc `{(a, b) | a² + b² = 1, b ≥ 0, b ζ ≤ s a}` of normalized payoffs `a β + b (r* - c)`,
-- a small dissipation forces `g ≥ c - ε` if a zero dissipation forces `g ≥ c`.
theorem exists_delta_arc (ζ s : ℝ) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {c ε : ℝ}
    (hε : 0 < ε) (hzero : ∀ y ∈ simplex n, ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → 0 ≤ b →
      b * ζ ≤ s * a → P (y, a • D.β + b • (D.rstar - D.c)) = 0 → c ≤ g y) :
    ∃ δ > 0, ∀ y ∈ simplex n, ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → 0 ≤ b → b * ζ ≤ s * a →
      P (y, a • D.β + b • (D.rstar - D.c)) < δ → c - ε < g y := by
  set K := {ab : ℝ × ℝ | ab.1 ^ 2 + ab.2 ^ 2 = 1 ∧ 0 ≤ ab.2 ∧ ab.2 * ζ ≤ s * ab.1} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (f := fun ab : ℝ × ℝ => ab.1 ^ 2 + ab.2 ^ 2) (by fun_prop)
        continuous_const).inter ((isClosed_le (f := fun _ : ℝ × ℝ => (0 : ℝ))
          (g := fun ab : ℝ × ℝ => ab.2) continuous_const (by fun_prop)).inter
          (isClosed_le (f := fun ab : ℝ × ℝ => ab.2 * ζ) (g := fun ab : ℝ × ℝ => s * ab.1)
            (by fun_prop) (by fun_prop)))
    · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun ab hab => ?_
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h1 : ab.1 ^ 2 ≤ 1 := by nlinarith [hab.1, sq_nonneg ab.2]
      have h2 : ab.2 ^ 2 ≤ 1 := by nlinarith [hab.1, sq_nonneg ab.1]
      exact max_le ((sq_le_one_iff_abs_le_one _).1 h1) ((sq_le_one_iff_abs_le_one _).1 h2)
  set Z := simplex n ×ˢ K with hZ
  have hZc : IsCompact Z := (isCompact_simplex n).prod hKc
  set f := fun z : (Fin n → ℝ) × ℝ × ℝ => P (z.1, z.2.1 • D.β + z.2.2 • (D.rstar - D.c)) with hf
  have hfc : ContinuousOn f Z := h.continuousOn_P_arc K fun _ hab => hab.1
  set Z' := Z ∩ (fun z : (Fin n → ℝ) × ℝ × ℝ => g z.1) ⁻¹' Iic (c - ε) with hZ'
  have hZ'c : IsCompact Z' := hZc.of_isClosed_subset
    ((hg.comp continuous_fst).continuousOn.preimage_isClosed_of_isClosed hZc.isClosed isClosed_Iic)
    inter_subset_left
  rcases Z'.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun y hy a b hab hb hbζ _ => ?_⟩
    by_contra hle
    push Not at hle
    have hz : ((y, (a, b)) : (Fin n → ℝ) × ℝ × ℝ) ∈ Z' := ⟨⟨hy, hab, hb, hbζ⟩, hle⟩
    rw [he] at hz
    exact hz
  · obtain ⟨z₀, hz₀, hmin⟩ := hZ'c.exists_isMinOn hne (hfc.mono inter_subset_left)
    have hpos : 0 < f z₀ := by
      by_contra hle
      push Not at hle
      obtain ⟨⟨hz1, hab, hb, hbζ⟩, hz2⟩ := hz₀
      have h0 : f z₀ = 0 := le_antisymm hle (h.hS.dissipation_nonneg _ hz1 _)
      have := hzero _ hz1 _ _ hab hb hbζ h0
      have h2 : g z₀.1 ≤ c - ε := hz2
      linarith
    refine ⟨f z₀, hpos, fun y hy a b hab hb hbζ hP => ?_⟩
    by_contra hle
    push Not at hle
    have := isMinOn_iff.1 hmin (y, (a, b)) ⟨⟨hy, hab, hb, hbζ⟩, hle⟩
    simp only [hf] at this hP
    linarith

-- A large planner state pushes the mean transmission rate above `β*`, so `q` stays bounded
-- above.
theorem eventually_q_le : ∀ᶠ t in atTop, q t ≤ D.qUpper + 1 := by
  obtain ⟨βu, hβu, hup⟩ := D.exists_upper_of_mem_bestResponses h.hD
  set ζ := D.qUpper + 1 with hζ
  set ε := (βu - D.betaStar) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ, hδ, hδZ⟩ := h.exists_delta_arc ζ 1 (g := fun y => D.β ⬝ᵥ y)
    (continuous_const.dotProduct continuous_id) (c := βu) hε0 (fun y hy a b hab hb0 hbζ hf0 => by
      have hbr : y ∈ bestResponses (a • D.β + b • (D.rstar - D.c)) :=
        (h.hNS _ hy _).1 ((h.hS.dissipation_eq_zero_iff _ hy _).1 hf0)
      refine hup _ _ hb0 ?_ _ hbr
      rcases eq_or_lt_of_le hb0 with hb | hb
      · rw [← hb] at hab hbζ ⊢
        have ha1 : a ^ 2 = 1 := by linarith
        have ha0 : 0 ≤ a := by linarith
        have : a = 1 := by nlinarith
        rw [this]; simp
      · nlinarith)
  have hc : 0 < D.υ ^ 2 * ε / 2 := by have := h.hυ; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((h.tendsto_P_normalized.eventually (gt_mem_nhds hδ)).and
    (h.tendsto_εf.eventually (gt_mem_nhds hc)))
  refine eventually_le_of_deriv_le (t₀ := max T 0) (L := ζ) hc
    (f' := fun t => D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x t) + εf D I R x t)
    (fun t ht => (h.planner_eq (lt_of_le_of_lt (le_max_right _ _) ht).le).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt (le_max_right _ _) ht)))
    (fun t ht hqt => ?_)
  have ht0 : 0 ≤ t := (lt_of_le_of_lt (le_max_right _ _) ht).le
  obtain ⟨hPt, hεt⟩ := hT t ((le_max_left _ _).trans ht.le)
  have hzK : bf q t * ζ ≤ 1 * af q t := by
    simp only [af, bf, one_mul]
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right hqt (Real.sqrt_nonneg _)
  have hB := hδZ (x t) (h.x_mem ht0) _ _ (af_sq_add_bf_sq q t) (bf_pos q t).le hzK hPt
  have hυ2 : 0 < D.υ ^ 2 := by have := h.hυ; positivity
  have : D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x t) ≤ D.υ ^ 2 * (-ε) :=
    mul_le_mul_of_nonneg_left (by rw [hε] at hB ⊢; linarith) hυ2.le
  linarith

-- A very negative planner state pushes the mean transmission rate below `β*`, so `q` stays
-- bounded below.
theorem eventually_le_q : ∀ᶠ t in atTop, -(D.qLower + 1) ≤ q t := by
  obtain ⟨βl, hβl, hlow⟩ := D.exists_lower_of_mem_bestResponses h.hD
  set ζ := D.qLower + 1 with hζ
  set ε := (D.betaStar - βl) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ, hδ, hδZ⟩ := h.exists_delta_arc ζ (-1) (g := fun y => -(D.β ⬝ᵥ y))
    (continuous_const.dotProduct continuous_id).neg (c := -βl) hε0
    (fun y hy a b hab hb0 hbζ hf0 => by
      have hbr : y ∈ bestResponses ((-(-a)) • D.β + b • (D.rstar - D.c)) := by
        rw [neg_neg]
        exact (h.hNS _ hy _).1 ((h.hS.dissipation_eq_zero_iff _ hy _).1 hf0)
      have := hlow (-a) b hb0 ?_ _ hbr
      · linarith
      rcases eq_or_lt_of_le hb0 with hb | hb
      · rw [← hb] at hab hbζ ⊢
        have ha1 : a ^ 2 = 1 := by linarith
        have ha0 : a ≤ 0 := by linarith
        have : a = -1 := by nlinarith
        rw [this]; simp
      · nlinarith)
  have hc : 0 < D.υ ^ 2 * ε / 2 := by have := h.hυ; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((h.tendsto_P_normalized.eventually (gt_mem_nhds hδ)).and
    (h.tendsto_εf.eventually (lt_mem_nhds (neg_lt_zero.2 hc))))
  refine eventually_ge_of_deriv_ge (t₀ := max T 0) (L := -ζ) hc
    (f' := fun t => D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x t) + εf D I R x t)
    (fun t ht => (h.planner_eq (lt_of_le_of_lt (le_max_right _ _) ht).le).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt (le_max_right _ _) ht)))
    (fun t ht hqt => ?_)
  have ht0 : 0 ≤ t := (lt_of_le_of_lt (le_max_right _ _) ht).le
  obtain ⟨hPt, hεt⟩ := hT t ((le_max_left _ _).trans ht.le)
  have hzK : bf q t * ζ ≤ (-1) * af q t := by
    simp only [af, bf]
    rw [div_mul_eq_mul_div, one_mul, neg_one_mul, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hB := hδZ (x t) (h.x_mem ht0) _ _ (af_sq_add_bf_sq q t) (bf_pos q t).le hzK hPt
  have hυ2 : 0 < D.υ ^ 2 := by have := h.hυ; positivity
  have : D.υ ^ 2 * ε ≤ D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x t) :=
    mul_le_mul_of_nonneg_left (by rw [hε] at hB ⊢; linarith) hυ2.le
  linarith

-- If `𝓑` stayed `ε` away from `β*`, the planner state would leave every bounded set.
theorem frequently_B_near {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, |D.β ⬝ᵥ x t - D.betaStar| < ε := by
  have hυ2 : 0 < D.υ ^ 2 := by have := h.hυ; positivity
  set c := D.υ ^ 2 * ε / 2 with hc
  have hc0 : 0 < c := by positivity
  by_contra hcon
  rw [not_frequently] at hcon
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hcon.and ((h.tendsto_εf.eventually
    (Ioo_mem_nhds (neg_lt_zero.2 hc0) hc0)).and (h.eventually_q_le.and h.eventually_le_q)))
  set T := max T₁ 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  have hTT : ∀ t, T ≤ t → T₁ ≤ t := fun t ht => (le_max_left _ _).trans ht
  have hcont : ∀ t, T ≤ t → ContinuousOn (fun τ => D.β ⬝ᵥ x τ) (Icc T t) := fun t _ =>
    h.continuousOn_B.mono fun τ hτ => hT0.trans hτ.1
  -- the sign of `𝓑 - β*` does not change after `T`
  have hsign : (∀ t, T ≤ t → D.betaStar + ε ≤ D.β ⬝ᵥ x t) ∨
      (∀ t, T ≤ t → D.β ⬝ᵥ x t ≤ D.betaStar - ε) := by
    have hfar : ∀ t, T ≤ t → D.betaStar + ε ≤ D.β ⬝ᵥ x t ∨ D.β ⬝ᵥ x t ≤ D.betaStar - ε :=
      fun t ht => by
        have := (hT₁ t (hTT t ht)).1
        rw [not_lt, le_abs] at this
        rcases this with h1 | h1
        · left; linarith
        · right; linarith
    rcases hfar T le_rfl with hup | hdn
    · left
      intro t ht
      rcases hfar t ht with h1 | h1
      · exact h1
      · exfalso
        obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_Icc' ht (hcont t ht)
          (show D.betaStar ∈ Icc (D.β ⬝ᵥ x t) (D.β ⬝ᵥ x T) from ⟨by linarith, by linarith⟩)
        have := (hT₁ τ (hTT τ hτ.1)).1
        simp only at hτeq
        rw [hτeq, sub_self, abs_zero] at this
        exact this hε
    · right
      intro t ht
      rcases hfar t ht with h1 | h1
      · exfalso
        obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_Icc ht (hcont t ht)
          (show D.betaStar ∈ Icc (D.β ⬝ᵥ x T) (D.β ⬝ᵥ x t) from ⟨by linarith, by linarith⟩)
        have := (hT₁ τ (hTT τ hτ.1)).1
        simp only at hτeq
        rw [hτeq, sub_self, abs_zero] at this
        exact this hε
      · exact h1
  rcases hsign with hup | hdn
  · -- `q` decreases at rate `c`
    set t := T + (|q T| + |D.qLower + 1| + 1) / c with ht
    have hTt : T ≤ t := by
      have : 0 ≤ (|q T| + |D.qLower + 1| + 1) / c := div_nonneg (by positivity) hc0.le
      rw [ht]; linarith
    have hdrop := le_sub_of_deriv_le (f := q) (c := c) hT0 hTt (fun τ hτ => h.planner_eq hτ)
      (fun τ hτ => by
        have h1 := hup τ hτ.1
        have h2 := (hT₁ τ (hTT τ hτ.1)).2.1.2
        have h3 : D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x τ) ≤ D.υ ^ 2 * (-ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hυ2.le
        linarith)
    have e : c * (t - T) = |q T| + |D.qLower + 1| + 1 := by
      rw [ht]; field_simp; ring
    have := (hT₁ t (hTT t hTt)).2.2.2
    linarith [le_abs_self (q T), le_abs_self (D.qLower + 1)]
  · -- `q` increases at rate `c`
    set t := T + (|q T| + |D.qUpper + 1| + 1) / c with ht
    have hTt : T ≤ t := by
      have : 0 ≤ (|q T| + |D.qUpper + 1| + 1) / c := div_nonneg (by positivity) hc0.le
      rw [ht]; linarith
    have hrise := le_sub_of_deriv_le (f := fun τ => -q τ) (c := c) hT0 hTt
      (fun τ hτ => (h.planner_eq hτ).neg)
      (fun τ hτ => by
        have h1 := hdn τ hτ.1
        have h2 := (hT₁ τ (hTT τ hτ.1)).2.1.1
        have h3 : D.υ ^ 2 * ε ≤ D.υ ^ 2 * (D.betaStar - D.β ⬝ᵥ x τ) :=
          mul_le_mul_of_nonneg_left (by linarith) hυ2.le
        linarith)
    have e : c * (t - T) = |q T| + |D.qUpper + 1| + 1 := by
      rw [ht]; field_simp; ring
    have := (hT₁ t (hTT t hTt)).2.2.1
    linarith [neg_abs_le (q T), le_abs_self (D.qUpper + 1)]

-- Continuity of the Lyapunov function at states with `I > 0` and `x` in the simplex, within the
-- states with `x` in the simplex.
theorem tendsto_lyapunov {y : ℝ × ℝ × (Fin n → ℝ) × ℝ} (hy1 : 0 < y.1)
    (hyx : y.2.2.1 ∈ simplex n) :
    Tendsto (D.lyapunov S) (𝓝[{z | z.2.2.1 ∈ simplex n}] y) (𝓝 (D.lyapunov S y)) := by
  obtain ⟨Dy, hDy, -⟩ := h.hS.exists_hasFDerivWithinAt _ hyx (D.payoff y.2.2.2)
  have hx3 : Continuous fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => z.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hq3 : Continuous fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => z.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hBc : Continuous fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => D.β ⬝ᵥ z.2.2.1 :=
    continuous_const.dotProduct hx3
  have hg : Continuous fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => (z.2.2.1, D.payoff z.2.2.2) := by
    refine hx3.prodMk ?_
    simp only [Data.payoff]
    exact ((hq3.smul continuous_const).add continuous_const).sub continuous_const
  have h1 : ContinuousWithinAt (fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => S (z.2.2.1, D.payoff z.2.2.2))
      {z | z.2.2.1 ∈ simplex n} y :=
    ContinuousWithinAt.comp (g := S) (f := fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ =>
      (z.2.2.1, D.payoff z.2.2.2)) hDy.continuousWithinAt hg.continuousWithinAt
      (fun z hz => ⟨hz, mem_univ _⟩)
  have hBy : D.σ < D.β ⬝ᵥ y.2.2.1 :=
    h.hσβ.trans_le (D.dotProduct_mem_Icc h.hD.strictMono_β hyx).1
  have hBy0 : 0 < D.β ⬝ᵥ y.2.2.1 := by linarith [h.hσ]
  have ha0 : D.toParameters.η * (D.β ⬝ᵥ y.2.2.1 - D.toParameters.σ) ≠ 0 := by
    rw [D.toParameters_η, D.toParameters_σ]
    exact (mul_pos h.hη (by linarith)).ne'
  have hu0 : D.β ⬝ᵥ y.2.2.1 * y.1 ≠ 0 := (mul_pos hBy0 hy1).ne'
  have hua : D.β ⬝ᵥ y.2.2.1 * y.1 / (D.toParameters.η * (D.β ⬝ᵥ y.2.2.1 - D.toParameters.σ)) ≠ 0 :=
    div_ne_zero hu0 ha0
  have hu : Continuous fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => D.β ⬝ᵥ z.2.2.1 * z.1 :=
    hBc.mul continuous_fst
  have ha : Continuous fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ =>
      D.toParameters.η * (D.β ⬝ᵥ z.2.2.1 - D.toParameters.σ) :=
    continuous_const.mul (hBc.sub continuous_const)
  have h2 : ContinuousAt (fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ =>
      D.toParameters.epgStorage z.1 z.2.1 (D.β ⬝ᵥ z.2.2.1)) y := by
    simp only [Parameters.epgStorage, volterra]
    refine ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_
    · refine (hu.continuousAt.sub ha.continuousAt).sub (ha.continuousAt.mul ?_)
      exact (hu.continuousAt.div ha.continuousAt ha0).log hua
    · exact (continuous_const.mul (((hBc.mul (continuous_fst.comp continuous_snd)).sub
        (continuous_const.mul (hBc.sub continuous_const))).pow 2)).continuousAt
    · exact (continuous_const.mul ((hBc.sub continuous_const).pow 2)).continuousAt
  exact (h1.add h2.continuousWithinAt).tendsto

-- The trajectory eventually stays in a compact set of states with `I > 0` and `x` in the simplex.
theorem exists_isCompact : ∃ K : Set (ℝ × ℝ × (Fin n → ℝ) × ℝ), IsCompact K ∧
    (∀ z ∈ K, 0 < z.1 ∧ z.2.2.1 ∈ simplex n) ∧ ∀ᶠ t in atTop, traj I R q x t ∈ K := by
  obtain ⟨ℓ, M, hℓ, hb⟩ := h.exists_bounds
  refine ⟨Icc ℓ M ×ˢ Icc (-M) M ×ˢ simplex n ×ˢ Icc (-(D.qLower + 1)) (D.qUpper + 1),
    isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_simplex n).prod isCompact_Icc)),
    fun z hz => ⟨hℓ.trans_le hz.1.1, hz.2.2.1⟩, ?_⟩
  filter_upwards [h.eventually_q_le, h.eventually_le_q, eventually_ge_atTop 0] with t h1 h2 ht
  exact ⟨⟨(hb t ht).1, (hb t ht).2.1⟩, abs_le.1 (hb t ht).2.2, h.x_mem ht, h2, h1⟩

-- There is a cluster point of the trajectory in `𝔼*`, and the Lyapunov function tends to `0`.
theorem exists_mapClusterPt_and_tendsto_W :
    (∃ y ∈ D.equilibriumSet, MapClusterPt y atTop (traj I R q x)) ∧
      Tendsto (fun t => D.lyapunov S (traj I R q x t)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hKmem, hev⟩ := h.exists_isCompact
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  have hex : ∀ k : ℕ, ∃ t, max (k : ℝ) T₀ ≤ t ∧
      |D.β ⬝ᵥ x t - D.betaStar| < 1 / ((k : ℝ) + 1) :=
    fun k => (h.frequently_B_near (by positivity)).forall_exists_of_atTop _
  choose τ hτ using hex
  have hτ0 : ∀ k, 0 ≤ τ k := fun k =>
    (Nat.cast_nonneg k).trans ((le_max_left _ _).trans (hτ k).1)
  have hτK : ∀ k, traj I R q x (τ k) ∈ K := fun k => hT₀ _ ((le_max_right _ _).trans (hτ k).1)
  obtain ⟨y, hyK, φ, hφ, hlim⟩ := hK.tendsto_subseq hτK
  obtain ⟨hy1, hyx⟩ := hKmem y hyK
  have hτφ : Tendsto (τ ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun k => (le_max_left _ _).trans (hτ (φ k)).1)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  -- the components converge
  have hI : Tendsto (fun k => I (τ (φ k))) atTop (𝓝 y.1) := (continuous_fst.tendsto _).comp hlim
  have hR : Tendsto (fun k => R (τ (φ k))) atTop (𝓝 y.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hx : Tendsto (fun k => x (τ (φ k))) atTop (𝓝 y.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hq : Tendsto (fun k => q (τ (φ k))) atTop (𝓝 y.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hB : Tendsto (fun k => D.β ⬝ᵥ x (τ (φ k))) atTop (𝓝 (D.β ⬝ᵥ y.2.2.1)) :=
    ((continuous_const.dotProduct continuous_id).tendsto _).comp hx
  have hB' : Tendsto (fun k => D.β ⬝ᵥ x (τ (φ k))) atTop (𝓝 D.betaStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [norm_norm, Real.norm_eq_abs]
    exact (hτ (φ k)).2.le
  have hyB : D.β ⬝ᵥ y.2.2.1 = D.betaStar := tendsto_nhds_unique hB hB'
  have hβs : 0 < D.betaStar := by linarith [(D.betaStar_mem_Ioo h.hD).1, h.hσβ, h.hσ]
  -- `I* ` and `R*`
  have hXlim : Tendsto (fun k => Xf D I x (τ (φ k))) atTop
      (𝓝 (D.β ⬝ᵥ y.2.2.1 * y.1 - D.η * (D.β ⬝ᵥ y.2.2.1 - D.σ))) :=
    (hB.mul hI).sub ((hB.sub_const _).const_mul _)
  have hX0 := tendsto_nhds_unique hXlim (h.tendsto_Xf.comp hτφ)
  have hYlim : Tendsto (fun k => Yf D R x (τ (φ k))) atTop
      (𝓝 (D.β ⬝ᵥ y.2.2.1 * y.2.1 - (1 - D.η) * (D.β ⬝ᵥ y.2.2.1 - D.σ))) :=
    (hB.mul hR).sub ((hB.sub_const _).const_mul _)
  have hY0 := tendsto_nhds_unique hYlim (h.tendsto_Yf.comp hτφ)
  rw [hyB] at hX0 hY0
  have hyI : y.1 = D.Istar := by
    rw [Data.Istar]; field_simp; linarith
  have hyR : y.2.1 = D.Rstar := by
    rw [Data.Rstar]; field_simp; linarith
  -- the population state is a best response at the limit payoff
  set r := √(1 + y.2.2.2 ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have ha : Tendsto (fun k => af q (τ (φ k))) atTop (𝓝 (y.2.2.2 / r)) :=
    hq.div ((hq.pow 2).const_add 1).sqrt hr0.ne'
  have hb : Tendsto (fun k => bf q (τ (φ k))) atTop (𝓝 (1 / r)) :=
    tendsto_const_nhds.div ((hq.pow 2).const_add 1).sqrt hr0.ne'
  set pinf := (y.2.2.2 / r) • D.β + (1 / r) • (D.rstar - D.c) with hpinf
  have hp : Tendsto (fun k => af q (τ (φ k)) • D.β + bf q (τ (φ k)) • (D.rstar - D.c)) atTop
      (𝓝 pinf) := (ha.smul_const _).add (hb.smul_const _)
  obtain ⟨Kp, hKp⟩ := h.hS.lipschitzOnWith (‖D.β‖ + ‖D.rstar - D.c‖)
  have hpinfn : ‖pinf‖ ≤ ‖D.β‖ + ‖D.rstar - D.c‖ := by
    have hab : (y.2.2.2 / r) ^ 2 + (1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, hr, Real.sq_sqrt (by positivity), ← add_div,
        div_eq_one_iff_eq (by positivity)]
      ring
    obtain ⟨ha, hb⟩ := abs_le_one_of_sq_add_sq hab
    exact norm_smul_add_smul_le ha hb _ _
  have hPlim : Tendsto (fun k => P (x (τ (φ k)),
      af q (τ (φ k)) • D.β + bf q (τ (φ k)) • (D.rstar - D.c))) atTop (𝓝 (P (y.2.2.1, pinf))) :=
    (hKp.continuousOn _ ⟨hyx, mem_closedBall_zero_iff.2 hpinfn⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx.prodMk_nhds hp, Eventually.of_forall fun k =>
        ⟨h.x_mem (hτ0 (φ k)), mem_closedBall_zero_iff.2 (norm_smul_add_smul_le
          (by rw [af_eq]; exact abs_sin_le_one _) (by rw [bf_eq]; exact abs_cos_le_one _) _ _)⟩⟩)
  have hP0 : P (y.2.2.1, pinf) = 0 :=
    tendsto_nhds_unique hPlim (h.tendsto_P_normalized.comp hτφ)
  have hbr : y.2.2.1 ∈ bestResponses (D.payoff y.2.2.2) := by
    have h1 := (h.hNS _ hyx _).1 ((h.hS.dissipation_eq_zero_iff _ hyx _).1 hP0)
    have e : pinf = (1 / r) • D.payoff y.2.2.2 := by
      rw [hpinf, D.payoff_eq, smul_add, smul_smul]
      congr 1
      field_simp
    rw [e, bestResponses_smul (by positivity)] at h1
    exact h1
  obtain ⟨hyx', hyq⟩ := (D.mem_bestResponses_payoff_iff h.hD).1 ⟨hbr, hyB⟩
  have hyE : y ∈ D.equilibriumSet := ⟨hyI, hyR, hyx', hyq⟩
  -- the Lyapunov function along the subsequence tends to `L(y) = 0`
  have hLy : D.lyapunov S y = 0 :=
    (D.lyapunov_eq_zero_iff h.hD h.hσ h.hγ h.hω h.hσβ h.hυ h.hNS h.hS hy1 hyx).2 hyE
  have hW0 : Tendsto (fun k => D.lyapunov S (traj I R q x (τ (φ k)))) atTop (𝓝 0) := by
    rw [← hLy]
    exact (h.tendsto_lyapunov hy1 hyx).comp (tendsto_nhdsWithin_iff.2 ⟨hlim,
      Eventually.of_forall fun k => h.x_mem (hτ0 (φ k))⟩)
  refine ⟨⟨y, hyE, (hlim.mapClusterPt).of_comp hτφ⟩, ?_⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_atTop.2 ⟨0, fun t ht =>
    lt_of_lt_of_le ha (h.W_nonneg ht)⟩, fun a ha => ?_⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hW0.eventually (gt_mem_nhds ha))
  exact eventually_atTop.2 ⟨τ (φ k₀), fun t ht =>
    lt_of_le_of_lt (h.antitoneOn_W (mem_Ici.2 (hτ0 _)) (mem_Ici.2 ((hτ0 _).trans ht)) ht)
      (hk₀ k₀ le_rfl)⟩

-- Every cluster point of the trajectory lies in `𝔼*`.
theorem mem_equilibriumSet_of_mapClusterPt {y : ℝ × ℝ × (Fin n → ℝ) × ℝ}
    (hy : MapClusterPt y atTop (traj I R q x)) : y ∈ D.equilibriumSet := by
  obtain ⟨K, hK, hKmem, hev⟩ := h.exists_isCompact
  obtain ⟨hy1, hyx⟩ := hKmem y (hK.isClosed.mem_of_mapClusterPt hy hev)
  have : (𝓝 y ⊓ map (traj I R q x) atTop).NeBot := hy
  have hmap : map (traj I R q x) atTop ≤ 𝓟 {z | z.2.2.1 ∈ simplex n} := by
    rw [le_principal_iff]
    exact eventually_atTop.2 ⟨0, fun t ht => h.x_mem ht⟩
  have h1 : Tendsto (D.lyapunov S) (𝓝 y ⊓ map (traj I R q x) atTop) (𝓝 (D.lyapunov S y)) :=
    (h.tendsto_lyapunov hy1 hyx).mono_left (le_inf inf_le_left (inf_le_right.trans hmap))
  have h2 : Tendsto (D.lyapunov S) (𝓝 y ⊓ map (traj I R q x) atTop) (𝓝 0) :=
    (tendsto_map'_iff.2 h.exists_mapClusterPt_and_tendsto_W.2).mono_left inf_le_right
  exact (D.lyapunov_eq_zero_iff h.hD h.hσ h.hγ h.hω h.hσβ h.hυ h.hNS h.hS hy1 hyx).1
    (tendsto_nhds_unique h1 h2)

-- The trajectory tends to the equilibrium set.
theorem tendsto_nhdsSet : Tendsto (traj I R q x) atTop (𝓝ˢ D.equilibriumSet) := by
  obtain ⟨K, hK, -, hev⟩ := h.exists_isCompact
  exact hK.tendsto_nhdsSet_of_mapClusterPt hev fun y _ hy => h.mem_equilibriumSet_of_mapClusterPt hy

-- The epidemic and population states converge to `(I*, R*, x*)`.
theorem tendsto_IRx :
    Tendsto (fun t => (I t, R t, x t)) atTop (𝓝 (D.Istar, D.Rstar, D.xstar)) := by
  have hc : Continuous fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => (z.1, z.2.1, z.2.2.1) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  refine tendsto_nhds.2 fun U hU hmem => ?_
  have hV : (fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => (z.1, z.2.1, z.2.2.1)) ⁻¹' U ∈
      𝓝ˢ D.equilibriumSet :=
    (hU.preimage hc).mem_nhdsSet.2 fun z hz => by
      obtain ⟨h1, h2, h3, -⟩ := hz
      change (z.1, z.2.1, z.2.2.1) ∈ U
      rw [h1, h2, h3]
      exact hmem
  exact h.tendsto_nhdsSet hV

-- The planner state approaches `𝔔*`.
theorem tendsto_infDist : Tendsto (fun t => Metric.infDist (q t) D.Qstar) atTop (𝓝 0) := by
  have hc : Continuous fun z : ℝ × ℝ × (Fin n → ℝ) × ℝ => Metric.infDist z.2.2.2 D.Qstar :=
    (Metric.continuous_infDist_pt _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t =>
    lt_of_lt_of_le ha Metric.infDist_nonneg, fun a ha => ?_⟩
  have hV : {z : ℝ × ℝ × (Fin n → ℝ) × ℝ | Metric.infDist z.2.2.2 D.Qstar < a} ∈
      𝓝ˢ D.equilibriumSet :=
    (isOpen_lt hc continuous_const).mem_nhdsSet.2 fun z hz => by
      change Metric.infDist z.2.2.2 D.Qstar < a
      rw [Metric.infDist_zero_of_mem hz.2.2.2]
      exact ha
  exact h.tendsto_nhdsSet hV

-- The mean transmission rate converges to `β*`.
theorem tendsto_B : Tendsto (fun t => D.β ⬝ᵥ x t) atTop (𝓝 D.betaStar) :=
  ((continuous_const.dotProduct continuous_id).tendsto D.xstar).comp
    (((continuous_snd.comp continuous_snd).tendsto _).comp h.tendsto_IRx)

-- For every `ε > 0`, the average reward `x ⬝ᵥ r` is eventually at most `c* + ζ₁* β* + ε`.
theorem eventually_reward_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, x t ⬝ᵥ (q t • D.β + D.rstar) ≤ D.cstar + D.qUpper * D.betaStar + ε := by
  have hqU := qUpper_nonneg h.hD
  have hβs : 0 < D.betaStar := by linarith [(D.betaStar_mem_Ioo h.hD).1, h.hσβ, h.hσ]
  set δ := min 1 (ε / (D.qUpper + D.betaStar + 2)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (D.qUpper + D.betaStar + 2) ≤ ε := by
    have := min_le_right 1 (ε / (D.qUpper + D.betaStar + 2))
    rw [← hδ, le_div_iff₀ (by linarith)] at this
    exact this
  -- `x ⬝ᵥ r* → c*`
  have hxr : Tendsto (fun t => x t ⬝ᵥ D.rstar) atTop (𝓝 D.cstar) := by
    have hc : Continuous fun v : Fin n → ℝ => v ⬝ᵥ D.rstar :=
      continuous_id.dotProduct continuous_const
    have := (hc.tendsto D.xstar).comp
      (((continuous_snd.comp continuous_snd).tendsto _).comp h.tendsto_IRx)
    rw [← rstar_dotProduct_xstar h.hD, dotProduct_comm]
    exact this
  filter_upwards [hxr.eventually (gt_mem_nhds (show D.cstar < D.cstar + δ by linarith)),
    h.tendsto_B.eventually (gt_mem_nhds (show D.betaStar < D.betaStar + δ by linarith)),
    h.tendsto_infDist.eventually (gt_mem_nhds hδ0), eventually_ge_atTop 0] with t h1 h2 h3 ht
  -- `q ≤ ζ₁* + δ`
  have hq : q t ≤ D.qUpper + δ := by
    have hqL := qLower_nonneg h.hD
    have hne : D.Qstar.Nonempty := ⟨0, show (0 : ℝ) ∈ Icc (-D.qLower) D.qUpper from
      ⟨by linarith, hqU⟩⟩
    obtain ⟨y, hy, hyd⟩ := (Metric.infDist_lt_iff hne).1 h3
    have := hy.2
    rw [Real.dist_eq] at hyd
    linarith [le_abs_self (q t - y)]
  have hB0 := h.B_pos ht
  have e : x t ⬝ᵥ (q t • D.β + D.rstar) = q t * (D.β ⬝ᵥ x t) + x t ⬝ᵥ D.rstar := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  rw [e]
  have h4 : q t * (D.β ⬝ᵥ x t) ≤ (D.qUpper + δ) * (D.β ⬝ᵥ x t) :=
    mul_le_mul_of_nonneg_right hq hB0.le
  have h5 : (D.qUpper + δ) * (D.β ⬝ᵥ x t) ≤ (D.qUpper + δ) * (D.betaStar + δ) :=
    mul_le_mul_of_nonneg_left h2.le (by linarith)
  nlinarith

end Standing

end Domains.Biology.Epidemiology.EpidemicPopulationGameEDM

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGameEDM

open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel

variable {n : ℕ} [NeZero n]

/-- **Convergence of each solution of the SIRS epidemic population game with dynamic payoffs.**
Let the data of the game be admissible, with `σ, γ, ω, υ > 0` and `σ < β 0`, and let the revision
protocol `T` take values in `[0, T̄]` on the simplex, be Nash stationary, be `δ`-passive with
storage function `S` and dissipation function `P`, and satisfy (10d). Every solution
(`IsSolution`) with `I(0) > 0` has a cluster point in `𝔼*` as `t → ∞`, all of its cluster points
lie in `𝔼*`, `(I, R, x)(t) → (I*, R*, x*)`, `dist(q(t), 𝔔*) → 0` and `𝓑(t) → β*`, and for every
`ε > 0`, eventually `x(t) ⬝ᵥ r(t) ≤ c* + ζ₁* β* + ε`, where `r = q β + r*` and `ζ₁* = Data.qUpper`
(`0` outside Case II). This is the convergence part of item 3 of
`Domains.Biology.Epidemiology.EpidemicPopulationGameEDM.convergence_to_optimal_endemic_equilibrium`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Theorem 1 ((GASb) and (GASc) of
Definition 6, and the consequences stated after it), with the proof in Appendix A. The source takes
`ρ*` valid (Section 3.2.1), a Lipschitz protocol, `P` Lipschitz on all of `𝕏 × ℝⁿ`
(Assumption 2), initial states in the state space (15) and the accumulation points of
`{𝒴(t) | t ≥ 0}`. Not stated in the cited source: dropping the validity condition on `ρ*`, the
Lipschitz condition on the protocol and the conditions `I(0) ≤ 1` and on `R(0)`; asking for `P`
Lipschitz only on bounded sets of payoffs; the reading of (10a) with a derivative of `S` within
`𝕏 × ℝⁿ`; requiring `x(t)` to stay in the simplex; and reading accumulation points as cluster
points as `t → ∞`. -/
theorem convergence_of_isSolution {D : Data n}
    {T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ} {S P : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {Tbar : ℝ} (hD : D.IsAdmissible) (hσ : 0 < D.σ) (hγ : 0 < D.γ) (hω : 0 < D.ω)
    (hσβ : D.σ < D.β 0) (hυ : 0 < D.υ)
    (hT : ∀ y ∈ simplex n, ∀ p i j, 0 ≤ T y p i j ∧ T y p i j ≤ Tbar)
    (hNS : IsNashStationary T) (hS : IsDeltaPassive T S P)
    (h10d : ∀ y ∈ simplex n, ∀ p, ∀ α : ℝ, 1 ≤ α → P (y, p) ≤ P (y, α • p))
    {I R q : ℝ → ℝ} {x : ℝ → Fin n → ℝ} (hsol : IsSolution D T I R q x) (hI0 : 0 < I 0) :
    (∃ y ∈ D.equilibriumSet, MapClusterPt y atTop (fun t => (I t, R t, x t, q t))) ∧
      (∀ y, MapClusterPt y atTop (fun t => (I t, R t, x t, q t)) → y ∈ D.equilibriumSet) ∧
      Tendsto (fun t => (I t, R t, x t)) atTop (𝓝 (D.Istar, D.Rstar, D.xstar)) ∧
      Tendsto (fun t => Metric.infDist (q t) D.Qstar) atTop (𝓝 0) ∧
      Tendsto (fun t => D.β ⬝ᵥ x t) atTop (𝓝 D.betaStar) ∧
      ∀ ε > 0, ∀ᶠ t in atTop,
        x t ⬝ᵥ (q t • D.β + D.rstar) ≤ D.cstar + D.qUpper * D.betaStar + ε := by
  have h : Standing D T S P I R q x Tbar :=
    ⟨hD, hσ, hγ, hω, hσβ, hυ, hT, hNS, hS, h10d, hsol, hI0⟩
  exact ⟨h.exists_mapClusterPt_and_tendsto_W.1, fun y hy => h.mem_equilibriumSet_of_mapClusterPt hy,
    h.tendsto_IRx, h.tendsto_infDist, h.tendsto_B, fun ε hε => h.eventually_reward_le hε⟩

end Domains.Biology.Epidemiology.EpidemicPopulationGameEDM
