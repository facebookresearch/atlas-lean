/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalChemotherapy
public import MathlibExt.Analysis.SobolevMorrey

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.NormNum

/-! Tests for the nonlocal tumour–chemotherapy model.

* **Non-vacuity of the assumptions.** The model `testModel` on `[0, 1] × ℝᴺ` with `Ω = ℝᴺ`,
  `M_tol = 1`, `α = β = γ = 1`, constant diffusion `D ≡ 1` and the remaining data zero satisfies
  (A1)–(A9) (`Model.Assumptions`) and (A10)–(A12) (`Model.OptimalityAssumptions`), with positive
  horizon, tolerance and weights: the hypotheses of the wanted theorem are satisfiable.
* **The assumptions allow a drug that acts.** `drugModel`, with supply `Γ(I, d) = c(I) d` and
  death rate `C(d, p) = c(d) p` for `c(u) = max(0, min(1, u))`, satisfies (A1)–(A9), and its supply
  and death rate depend on the infusion rate and on the drug.
* **Why (A4) is not read for all values of the arguments.** For `N ≥ 1`, a bound
  `|Γ(I, d)| ≤ g(x) (1 + |I| + |d|)` for all `x`, `I`, `d` with `g ∈ L²(ℝᴺ)` forces `Γ = 0`.
* **Non-vacuity of the solution concepts.** `(p, d) = (0, 0)` is a weak state of the infusion
  rate `I ≡ 0` for `testModel` (`Model.IsState`), with `‖0‖_{H¹} = 0`, and `(q, r) = (0, 0)` is a
  weak adjoint state of it for `quietModel`, the test model with `α = γ = 0`
  (`Model.IsAdjointState`).
* **Nonzero solutions.** On the one-point space `ℝ⁰` the system is a pair of ODEs: for
  `odeModel` (`F = 0`, `C(d, p) = p`, `Γ(I, d) = -d`, `p₀ = d₀ = 1`, `α = γ = 1`) the pair
  `(p, d) = (e^{-t}, e^{-t})` is a weak state of `I ≡ 0` and `(q, r) = (1, 0)` a weak adjoint
  state of it, which pins the signs, the initial and terminal data and the weight `α` in the weak
  forms.
* **`C_bᵏ`.** `IsCb 0` bounds the function: the identity of `ℝ` is not in `C_b⁰`.
* **The clipped dose.** `max(0, min(M, -a / (2 β)))` takes the interior value `1/2`, is clipped
  to `M` and to `0` at the ends, and the variational inequality characterizes it: the schedule
  `I ≡ 0` violates it for `a ≡ -1`, `β = 1`, `M_tol = 1`, while `I ≡ 1/2` satisfies it.
* **The cost and `U_ad`.** `J(0, 0) = 0`, the toxicity of `I ≡ 1` on `[0, 1]` with `β = 1` is
  `1`, the cost of the state `(e^{-t}, e^{-t})` of `odeModel` is `∫₀¹ e^{-t} dt + e^{-1} = 1`, and
  a convex combination of admissible schedules is admissible.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (MemSobolevWk)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsCylinderTestFunction)

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.NonlocalChemotherapy

open Domains.Biology.CancerGenomics.NonlocalChemotherapy

private theorem isCb_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (c : F) : IsCb k fun _ : E => c := by
  refine ⟨contDiff_const, fun i _ => ⟨‖c‖, fun x => ?_⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hi.ne' c]
    simp

private theorem isWeakGradient_zero (N : ℕ) :
    IsWeakGradient (0 : Space N → ℝ) (0 : Space N → Space N) := by
  intro ψ _ _
  simp

private theorem weakGradient_zero (N : ℕ) :
    weakGradient (0 : Space N → ℝ) =ᵐ[volume] (0 : Space N → Space N) :=
  weakGradient_ae_eq (isWeakGradient_zero N) locallyIntegrable_zero

private theorem ae_restrict_unitInterval_false
    (h : ∀ᵐ _ ∂volume.restrict (Ioc (0 : ℝ) 1), False) : False := by
  have h0 : volume.restrict (Ioc (0 : ℝ) 1) = 0 :=
    ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h)
  rw [Measure.restrict_eq_zero] at h0
  simp at h0

private theorem memSobolevWk_zero (N k : ℕ) (q : ENNReal) :
    MemSobolevWk k q (0 : Space N → ℝ) :=
  ⟨locallyIntegrable_zero, fun _ _ => ⟨0, fun φ _ _ => by simp, MemLp.zero⟩⟩

private theorem h1Norm_zero (N : ℕ) : h1Norm (0 : Space N → ℝ) = 0 := by
  unfold h1Norm
  rw [eLpNorm_congr_ae (weakGradient_zero N)]
  simp

/-- The test model: `T = 1`, `M_tol = 1`, `Ω = ℝᴺ`, `D ≡ 1`, `α = β = γ = 1`, all other data
zero. -/
noncomputable def testModel (N : ℕ) : Model N where
  T := 1
  Mtol := 1
  Ω := univ
  K := fun _ _ => 0
  V := fun _ => 0
  F := fun _ => 0
  C := fun _ _ => 0
  D := fun _ => 1
  Γ := fun _ _ => 0
  p₀ := 0
  d₀ := 0
  α := 1
  β := 1
  γ := 1

/-- (A1)–(A9) hold for the test model. -/
theorem testModel_assumptions (N : ℕ) : (testModel N).Assumptions := by
  refine ⟨MeasurableSet.univ, ⟨isCb_const 1 (1 : ℝ), 1, 1, one_pos, one_pos,
    fun _ => ⟨le_rfl, le_rfl⟩⟩, ⟨memSobolevWk_zero N 2 2, MemLp.zero⟩,
    ⟨0, fun _ => LipschitzWith.const _⟩, ⟨fun _ => rfl, continuous_const⟩,
    ⟨MemLp.zero, memSobolevWk_zero N 1 1⟩,
    ⟨⟨0, LipschitzWith.const _⟩, 0, fun _ => LipschitzWith.const _⟩,
    ⟨fun _ => rfl, continuous_const⟩,
    ⟨isCb_const 2 (0 : ℝ), integrable_zero _ _ _⟩, isCb_const 2 (0 : Space N)⟩

/-- (A10)–(A12) hold for the test model. -/
theorem testModel_optimalityAssumptions (N : ℕ) : (testModel N).OptimalityAssumptions :=
  ⟨⟨isCb_const 1 (0 : ℝ), isCb_const 1 (0 : ℝ), isCb_const 1 (0 : ℝ)⟩,
    ⟨0, fun _ _ => by simp [testModel]⟩, fun x hx => by simp [testModel] at hx, by simp [testModel],
    by simp [testModel]⟩

/-- The horizon, the tolerance and the weights of the test model are positive. -/
theorem testModel_pos (N : ℕ) :
    0 < (testModel N).T ∧ 0 < (testModel N).Mtol ∧ 0 < (testModel N).α ∧
      0 < (testModel N).β ∧ 0 < (testModel N).γ := by
  simp [testModel]

/-- The zero state is a weak state of `I ≡ 0` for the test model. -/
theorem testModel_isState_zero (N : ℕ) :
    (testModel N).IsState 0 (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨integrable_zero _ _ _, memSobolevWk_zero N 1 2⟩, fun t _ => ⟨?_, ?_⟩,
    by simp [testModel], by simp [testModel], fun φ _ => ⟨?_, ?_⟩⟩
  · simpa using tendsto_const_nhds
  · simp only [sub_self, h1Norm_zero]
    exact tendsto_const_nhds
  · simp [testModel]
  · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans
      (by simp)
    simp only
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [weakGradient_zero N] with x hx
    simp [testModel, hx]

/-- The cut-off `c(u) = max(0, min(1, u))`. -/
noncomputable def cutoff (u : ℝ) : ℝ := max 0 (min 1 u)

private theorem cutoff_mem (u : ℝ) : cutoff u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_cutoff : Continuous cutoff := by
  unfold cutoff
  fun_prop

private theorem lipschitzWith_cutoff_mul (a : ℝ) : LipschitzWith 1 fun b => cutoff a * b := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (cutoff_mem a).1]
  simpa using mul_le_mul_of_nonneg_right (cutoff_mem a).2 (abs_nonneg (x - y))

/-- A model whose drug acts: the test model with supply `Γ(I, d) = c(I) d` and death rate
`C(d, p) = c(d) p`, for `c(u) = max(0, min(1, u))`. -/
noncomputable def drugModel (N : ℕ) : Model N :=
  { testModel N with
    Γ := fun a b => cutoff a * b
    C := fun a b => cutoff a * b }

/-- (A1)–(A9) hold for the model whose drug acts. -/
theorem drugModel_assumptions (N : ℕ) : (drugModel N).Assumptions := by
  have hc : Continuous (Function.uncurry fun a b : ℝ => cutoff a * b) :=
    (continuous_cutoff.comp continuous_fst).mul continuous_snd
  refine ⟨MeasurableSet.univ, ⟨isCb_const 1 (1 : ℝ), 1, 1, one_pos, one_pos,
    fun _ => ⟨le_rfl, le_rfl⟩⟩, ⟨memSobolevWk_zero N 2 2, MemLp.zero⟩,
    ⟨1, lipschitzWith_cutoff_mul⟩, ⟨fun _ => by simp [drugModel], hc⟩,
    ⟨MemLp.zero, memSobolevWk_zero N 1 1⟩,
    ⟨⟨0, LipschitzWith.const _⟩, 1, lipschitzWith_cutoff_mul⟩,
    ⟨fun _ => by simp [drugModel, testModel], hc⟩,
    ⟨isCb_const 2 (0 : ℝ), integrable_zero _ _ _⟩, isCb_const 2 (0 : Space N)⟩

/-- The drug supply of `drugModel` depends on the infusion rate: `Γ(1, 1) = 1` and `Γ(0, 1) = 0`. -/
example (N : ℕ) : (drugModel N).Γ 1 1 = 1 ∧ (drugModel N).Γ 0 1 = 0 := by
  norm_num [drugModel, cutoff]

/-- The death rate of `drugModel` depends on the drug: `C(1, 1) = 1` and `C(0, 1) = 0`. -/
example (N : ℕ) : (drugModel N).C 1 1 = 1 ∧ (drugModel N).C 0 1 = 0 := by
  norm_num [drugModel, cutoff]

private theorem volume_univ_space {N : ℕ} (hN : 0 < N) : volume (univ : Set (Space N)) = ⊤ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : NoncompactSpace (Space N) := NormedSpace.noncompactSpace ℝ _
  exact measure_univ_of_isAddLeftInvariant volume

private theorem exists_lt_of_memLp_two {N : ℕ} (hN : 0 < N) {g : Space N → ℝ} (hg : MemLp g 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ x, g x < ε := by
  by_contra hc
  push Not at hc
  have h1 := hg.integrable_sq.measure_norm_ge_lt_top (pow_pos hε 2)
  have : {x | ε ^ 2 ≤ ‖g x ^ 2‖} = univ := by
    refine eq_univ_of_forall fun x => ?_
    change ε ^ 2 ≤ ‖g x ^ 2‖
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ hε.le ((hc x).trans (le_abs_self _)) 2
  rw [this, volume_univ_space hN] at h1
  exact lt_irrefl _ h1

/-- For `N ≥ 1`, the source's growth bound (A4) required for all `x`, `I` and `d`,
`|Γ(I, d)| ≤ g(x) (1 + |I| + |d|)` with `g ∈ L²(ℝᴺ)`, forces `Γ = 0`. -/
example {N : ℕ} (hN : 0 < N) (Γ : ℝ → ℝ → ℝ) (g : Space N → ℝ) (hg : MemLp g 2)
    (hb : ∀ x a b, |Γ a b| ≤ g x * (1 + |a| + |b|)) (a b : ℝ) : Γ a b = 0 := by
  by_contra hne
  have hpos : 0 < |Γ a b| := abs_pos.2 hne
  have hc : 0 < 1 + |a| + |b| := by positivity
  obtain ⟨x, hx⟩ := exists_lt_of_memLp_two hN hg (div_pos hpos hc)
  have h := hb x a b
  have : g x * (1 + |a| + |b|) < |Γ a b| := by
    rwa [lt_div_iff₀ hc] at hx
  linarith

/-- The test model with zero weights `α = γ = 0`. -/
noncomputable def quietModel (N : ℕ) : Model N :=
  { testModel N with α := 0, γ := 0 }

/-- `(q, r) = (0, 0)` is a weak adjoint state of the zero state of `I ≡ 0` for `quietModel`. -/
theorem quietModel_isAdjointState_zero (N : ℕ) :
    (quietModel N).IsAdjointState 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨MemLp.zero, memSobolevWk_zero N 1 2⟩, ⟨0, fun _ _ => ae_of_all _ fun _ => by
    simp⟩, fun t _ => ⟨fun ψ _ => by simpa using tendsto_const_nhds, ?_⟩,
    Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl,
    fun φ _ => ⟨by simp [quietModel, Model.adjointNonlocalTerm], ?_⟩⟩
  · simp only [sub_self, h1Norm_zero]
    exact tendsto_const_nhds
  · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans
      (by simp)
    simp only
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [weakGradient_zero N] with x hx
    simp [quietModel, testModel, hx]

private theorem space_zero_eq (x : Space 0) : x = 0 := by
  ext i; exact i.elim0

private instance : Unique (Space 0) := ⟨⟨0⟩, space_zero_eq⟩

private theorem volume_univ_space_zero : (volume : Measure (Space 0)) univ = 1 := by
  have h := (PiLp.volume_preserving_toLp (ι := Fin 0)).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [← h]
  rw [volume_pi, Measure.pi_univ]
  simp

private instance : IsProbabilityMeasure (volume : Measure (Space 0)) := ⟨volume_univ_space_zero⟩

private theorem integral_space_zero (f : Space 0 → ℝ) : ∫ x, f x = f 0 := by
  rw [integral_unique]
  simp
  rfl


open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem in
private theorem memSobolevWk_const_zero (k : ℕ) (q : ENNReal) (c : ℝ) :
    MemSobolevWk k q (fun _ : Space 0 => c) := by
  refine ⟨locallyIntegrable_const c, fun m _ => ⟨fun _ => c, fun φ _ _ => ?_, memLp_const c⟩⟩
  simp [mixedDeriv]

private theorem weakGradient_space_zero (u : Space 0 → ℝ) : weakGradient u = 0 := by
  funext x; exact space_zero_eq _

private theorem h1Norm_const_zero (c : ℝ) : h1Norm (fun _ : Space 0 => c) = |c| := by
  unfold h1Norm
  rw [weakGradient_space_zero]
  rw [eLpNorm_const c (by norm_num) (NeZero.ne _)]
  simp [Real.sqrt_sq_eq_abs]

private theorem test_zero_at {φ : ℝ → Space 0 → ℝ} {T : ℝ} (hφ : IsCylinderTestFunction T univ φ)
    {t : ℝ} (ht : t ∉ Ioo 0 T) (x : Space 0) : φ t x = 0 := by
  have : (t, x) ∉ tsupport (Function.uncurry φ) := fun h => ht (hφ.2.2 h).1
  exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) this

private theorem contDiff_slice {φ : ℝ → Space 0 → ℝ} {T : ℝ}
    (hφ : IsCylinderTestFunction T univ φ) :
    ContDiff ℝ ∞ fun t => φ t 0 :=
  hφ.1.comp (contDiff_id.prodMk contDiff_const)

private theorem integral_deriv_test {φ : ℝ → Space 0 → ℝ} (hφ : IsCylinderTestFunction 1 univ φ) :
    ∫ t in (0)..1, deriv (fun s => φ s 0) t = 0 := by
  have hd := contDiff_slice hφ
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (hd.differentiable (by simp)).differentiableAt)
    ((hd.continuous_deriv (by simp)).intervalIntegrable _ _)]
  rw [test_zero_at hφ (by simp) 0, test_zero_at hφ (by simp) 0, sub_self]

private theorem integral_decay_test {φ : ℝ → Space 0 → ℝ} (hφ : IsCylinderTestFunction 1 univ φ) :
    ∫ t in (0)..1, (Real.exp (-t) * deriv (fun s => φ s 0) t - Real.exp (-t) * φ t 0) = 0 := by
  have hd := contDiff_slice hφ
  have hder : ∀ t, HasDerivAt (fun s => Real.exp (-s) * φ s 0)
      (Real.exp (-t) * deriv (fun s => φ s 0) t - Real.exp (-t) * φ t 0) t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 := ((hd.differentiable (by simp)) t).hasDerivAt
    convert h1.mul h2 using 1
    ring
  have hcont : Continuous fun t => Real.exp (-t) * deriv (fun s => φ s 0) t -
      Real.exp (-t) * φ t 0 := by
    have := hd.continuous_deriv (by simp)
    have := hd.continuous
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hcont.intervalIntegrable _ _)]
  simp [test_zero_at hφ (show (1 : ℝ) ∉ Ioo 0 1 by simp) 0,
    test_zero_at hφ (show (0 : ℝ) ∉ Ioo 0 1 by simp) 0]

/-- The tumour model on the one-point space `ℝ⁰`, where the system is the pair of ODEs
`p' = -p`, `d' = -d`: `T = 1`, `F = 0`, `C(d, p) = p`, `Γ(I, d) = -d`, `p₀ = d₀ = 1`. -/
noncomputable def odeModel : Model 0 where
  T := 1
  Mtol := 1
  Ω := univ
  K := fun _ _ => 0
  V := fun _ => 0
  F := fun _ => 0
  C := fun _ b => b
  D := fun _ => 1
  Γ := fun _ b => -b
  p₀ := fun _ => 1
  d₀ := fun _ => 1
  α := 1
  β := 1
  γ := 1

/-- The decaying profile `e^{-t}` on `ℝ⁰`. -/
noncomputable def decay (t : ℝ) (_ : Space 0) : ℝ := Real.exp (-t)

private theorem tendsto_abs_exp_sub (t : ℝ) :
    Tendsto (fun s => |Real.exp (-s) - Real.exp (-t)|) (𝓝[Icc 0 1] t) (𝓝 0) := by
  have h : Continuous fun s => |Real.exp (-s) - Real.exp (-t)| := by fun_prop
  simpa using (h.tendsto t).mono_left nhdsWithin_le_nhds

/-- `(p, d) = (e^{-t}, e^{-t})` is a weak state of `I ≡ 0` for `odeModel`. -/
theorem odeModel_isState_decay : odeModel.IsState 0 decay decay := by
  refine ⟨fun t _ => ⟨integrable_const _, memSobolevWk_const_zero 1 2 _⟩, fun t _ => ⟨?_, ?_⟩,
    ae_of_all _ fun _ => by simp [decay, odeModel], ae_of_all _ fun _ => by simp [decay, odeModel],
    fun φ hφ => ⟨?_, ?_⟩⟩
  · have h : (fun s => ∫ x, |decay s x - decay t x|) =
        fun s => |Real.exp (-s) - Real.exp (-t)| := funext fun s => integral_space_zero _
    rw [h]
    exact tendsto_abs_exp_sub t
  · have h : (fun s => h1Norm (decay s - decay t)) =
        fun s => |Real.exp (-s) - Real.exp (-t)| := by
      funext s
      have e : decay s - decay t = fun _ => Real.exp (-s) - Real.exp (-t) := by
        funext x
        simp [decay]
      rw [e, h1Norm_const_zero]
    rw [h]
    exact tendsto_abs_exp_sub t
  · refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) (integral_decay_test hφ)
    simp [integral_space_zero, decay, odeModel, Model.transportVelocity]
    ring
  · refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) (integral_decay_test hφ)
    simp [integral_space_zero, decay, odeModel, weakGradient_space_zero]
    ring

/-- `(q, r) = (1, 0)` is a weak adjoint state of the state `(e^{-t}, e^{-t})` of `I ≡ 0` for
`odeModel`: `-q' + q = 1` with `q(1) = 1`, and `-r' + r = 0` with `r(1) = 0`. -/
theorem odeModel_isAdjointState : odeModel.IsAdjointState 0 decay decay (fun _ _ => 1)
    (fun _ _ => 0) := by
  refine ⟨fun _ _ => ⟨memLp_const 1, memSobolevWk_const_zero 1 2 0⟩,
    ⟨1, fun _ _ => ae_of_all _ fun _ => by simp⟩,
    fun t _ => ⟨fun ψ _ => by simpa using tendsto_const_nhds, ?_⟩,
    ae_of_all _ fun _ => by simp [odeModel], ae_of_all _ fun _ => rfl, fun φ hφ => ⟨?_, ?_⟩⟩
  · have h : (fun s : ℝ => h1Norm ((fun _ : Space 0 => (0 : ℝ)) - fun _ => 0)) = fun _ => 0 :=
      funext fun s => by rw [sub_self]; exact (h1Norm_const_zero 0).trans abs_zero
    rw [h]
    exact tendsto_const_nhds
  · refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) (integral_deriv_test hφ)
    simp [integral_space_zero, odeModel, Model.adjointNonlocalTerm, Model.transportVelocity,
      divergence]
  · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans
      (by simp)
    simp [odeModel, weakGradient_space_zero]

/-- The cost of the state `(e^{-t}, e^{-t})` of `I ≡ 0` for `odeModel` is
`∫₀¹ e^{-t} dt + e^{-1} = 1`. -/
example : odeModel.cost 0 decay = 1 := by
  have h : ∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1) := by
    rw [intervalIntegral.integral_comp_neg (fun t => Real.exp t), integral_exp]
    simp
  simp only [Model.cost, odeModel, decay, integral_space_zero]
  simp only [Pi.zero_apply, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, h]
  ring

/-- `IsCb 0` bounds the function itself: the identity of `ℝ` is continuous but not in `C_b⁰`. -/
example : ¬ IsCb 0 (fun x : ℝ => x) := by
  rintro ⟨-, h⟩
  obtain ⟨B, hB⟩ := h 0 le_rfl
  have h1 := hB (|B| + 1)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have h2 : |B| + 1 ≤ |(|B| + 1)| := le_abs_self _
  linarith [le_abs_self B]

/-- The clipped dose takes the interior value `-a / (2 β)` inside `[0, M]`. -/
example : doseProjection 1 1 (-1) = 1 / 2 := by norm_num [doseProjection]

/-- The clipped dose is clipped to `M` above the dose range. -/
example : doseProjection 1 1 (-4) = 1 := by norm_num [doseProjection]

/-- The clipped dose is clipped to `0` below the dose range. -/
example : doseProjection 1 1 3 = 0 := by norm_num [doseProjection]

/-- `I ≡ 0` violates the variational inequality for `a ≡ -1` on the test model, whose clipped
dose is `1/2`. -/
example (N : ℕ) : ¬ ∀ v ∈ (testModel N).admissibleControls,
    0 ≤ ∫ t in Ioc 0 (testModel N).T,
      (2 * (testModel N).β * (0 : ℝ → ℝ) t + (fun _ => (-1 : ℝ)) t) * (v t - (0 : ℝ → ℝ) t) := by
  intro h
  have hI : (0 : ℝ → ℝ) ∈ (testModel N).admissibleControls :=
    (testModel N).zero_mem_admissibleControls (by simp [testModel])
  have ha : IntegrableOn (fun _ => (-1 : ℝ)) (Ioc 0 (testModel N).T) := by
    simp [testModel]
  have hae := ((testModel N).variationalInequality_iff_doseProjection (by simp [testModel])
    (by simp [testModel]) ha hI).1 h
  refine ae_restrict_unitInterval_false ?_
  filter_upwards [hae] with t ht
  norm_num [doseProjection, testModel] at ht

/-- `I ≡ 1/2` satisfies the variational inequality for `a ≡ -1` on the test model. -/
example (N : ℕ) : ∀ v ∈ (testModel N).admissibleControls,
    0 ≤ ∫ t in Ioc 0 (testModel N).T,
      (2 * (testModel N).β * (fun _ => (1 / 2 : ℝ)) t + (fun _ => (-1 : ℝ)) t) *
        (v t - (fun _ => (1 / 2 : ℝ)) t) := by
  have hI : (fun _ => (1 / 2 : ℝ)) ∈ (testModel N).admissibleControls :=
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => by norm_num [testModel]⟩
  have ha : IntegrableOn (fun _ => (-1 : ℝ)) (Ioc 0 (testModel N).T) := by
    simp [testModel]
  refine ((testModel N).variationalInequality_iff_doseProjection (by simp [testModel])
    (by simp [testModel]) ha hI).2 (ae_of_all _ fun t => ?_)
  norm_num [doseProjection, testModel]

/-- The cost of the zero schedule and the zero density vanishes. -/
example (N : ℕ) : (testModel N).cost 0 (fun _ _ => 0) = 0 := by
  simp [Model.cost]

/-- The toxicity term of `I ≡ 1` with `β = 1` on `[0, 1]` is `1`: the cost of `I ≡ 1` with zero
density. -/
example (N : ℕ) : (testModel N).cost (fun _ => 1) (fun _ _ => 0) = 1 := by
  simp [Model.cost, testModel]

/-- A convex combination of the admissible schedules `0` and `1` is admissible. -/
example (N : ℕ) : ((1 / 2 : ℝ) • (0 : ℝ → ℝ) + (1 / 2 : ℝ) • fun _ => (1 : ℝ)) ∈
    (testModel N).admissibleControls :=
  (testModel N).convex_admissibleControls ((testModel N).zero_mem_admissibleControls
    (by simp [testModel])) ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => by
      simp [testModel]⟩ (by norm_num) (by norm_num) (by norm_num)

/-- The schedule `I ≡ 2` is not admissible for `M_tol = 1`. -/
example (N : ℕ) : (fun _ => (2 : ℝ)) ∉ (testModel N).admissibleControls := by
  rintro ⟨-, h⟩
  refine ae_restrict_unitInterval_false ?_
  filter_upwards [h] with t ht
  norm_num [testModel] at ht

/-- The toxicity derivative of `I ≡ 1` in the direction `h ≡ 1` on `(0, 1]` with `β = 1` is
`2 β = 2`. -/
example : HasDerivAt (fun ε => ∫ t in Ioc (0 : ℝ) 1, (1 : ℝ) * ((fun _ => (1 : ℝ)) t +
    ε * (fun _ => (1 : ℝ)) t) ^ 2) 2 0 := by
  have := hasDerivAt_toxicity (T := 1) (β := 1) (I := fun _ => (1 : ℝ)) (h := fun _ => (1 : ℝ))
    (by simp) (by simp) (by simp)
  simpa using this

/-- The nonlocal field of the test model vanishes. -/
example (N : ℕ) (p : Space N → ℝ) (x : Space N) : (testModel N).nonlocalField p x = 0 := by
  simp [Model.nonlocalField, testModel]

end DomainsTest.Biology.CancerGenomics.NonlocalChemotherapy
