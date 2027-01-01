/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.TwoAnswersImperfectChecker
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic.NormNum

/-!
# Tests for two answers and an imperfect checker

The checker accepts the first answer surely (`α = 1`) and the second with probability `1/2`
(`β = 1/2`), and the step is `η = 1`, so that `λ = 1/8` and `c = 1/16`. The process is built on
the paths `ℕ → Fin 3` by the Ionescu-Tulcea theorem: at time `t + 1` the outcome is `0` (the first
answer is sampled and accepted) with probability `p`, `1` (the second answer is sampled and
accepted) with probability `(1 - p) / 2`, and `2` (the sampled answer is rejected) with
probability `(1 - p) / 2`, where `p = σ(ℓ_t)`. Every hypothesis of the second theorem is proved
for this process, with the natural filtration of the paths.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.TwoAnswersImperfectCheckerTests

open Real MeasureTheory ProbabilityTheory Filter Topology Finset Preorder
open Cslib.MachineLearning.VerifiableRewards.TwoAnswersImperfectChecker

-- The log-ratio along a path: `0` moves it up, `1` moves it down, `2` leaves it.
private noncomputable def lr : ℕ → (ℕ → Fin 3) → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun ω => lr t ω +
      {ω : ℕ → Fin 3 | ω (t + 1) = 0}.indicator (fun ω => 2 * 1 * (1 - sigmoid (lr t ω))) ω -
        {ω : ℕ → Fin 3 | ω (t + 1) = 1}.indicator (fun ω => 2 * 1 * sigmoid (lr t ω)) ω

-- The log-ratio at time `t` depends only on the outcomes up to `t`.
private lemma lr_congr : ∀ t (ω ω' : ℕ → Fin 3), (∀ i ≤ t, ω i = ω' i) → lr t ω = lr t ω'
  | 0, _, _, _ => rfl
  | t + 1, ω, ω', h => by
    have ih := lr_congr t ω ω' fun i hi => h i (by omega)
    have ht := h (t + 1) le_rfl
    simp only [lr, Set.indicator_apply, Set.mem_ofPred_eq, ih, ht]

-- A path extending a history up to time `n`.
private def ext (n : ℕ) (x : Π _ : Iic n, Fin 3) : ℕ → Fin 3 :=
  fun i => if h : i ≤ n then x ⟨i, mem_Iic.2 h⟩ else 0

private lemma lr_ext (n : ℕ) (ω : ℕ → Fin 3) : lr n (ext n (frestrictLe n ω)) = lr n ω :=
  lr_congr n _ _ fun i hi => by simp [ext, hi, frestrictLe_apply]

-- The law of the next outcome when the first answer has probability `p`.
private noncomputable def stepMeasure (p : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal ((1 - p) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - p) / 2) • Measure.dirac 2

private noncomputable def κ (n : ℕ) : Kernel (Π _ : Iic n, Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun x => stepMeasure (sigmoid (lr n (ext n x)))

private lemma stepMeasure_univ (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    stepMeasure p Set.univ = 1 := by
  simp only [stepMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith),
    show p + (1 - p) / 2 + (1 - p) / 2 = 1 by ring, ENNReal.ofReal_one]

private instance (n : ℕ) : IsMarkovKernel (κ n) :=
  ⟨fun _ => ⟨stepMeasure_univ _ (sigmoid_pos _).le (sigmoid_le_one _)⟩⟩

-- The process starts from the history `0`.
private noncomputable def μ : Measure (ℕ → Fin 3) := Kernel.traj κ 0 (fun _ => 0)

private instance : IsProbabilityMeasure μ := by
  rw [μ]; infer_instance

private lemma measurableSet_coord (t : ℕ) (k : Fin 3) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => Fin 3) (t + 1)]
      {ω : ℕ → Fin 3 | ω (t + 1) = k} := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨{x | x ⟨t + 1, mem_Iic.2 le_rfl⟩ = k}, ?_, ?_⟩
  · exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  · ext ω; simp [frestrictLe_apply]

-- The conditional probability of the outcome `k` at time `t + 1`.
private lemma condExp_coord (t : ℕ) (k : Fin 3) :
    μ[{ω : ℕ → Fin 3 | ω (t + 1) = k}.indicator (fun _ => (1 : ℝ)) |
      Filtration.piLE (X := fun _ : ℕ => Fin 3) t] =ᵐ[μ]
      fun ω => (stepMeasure (sigmoid (lr t ω))).real {k} := by
  have hmeas : MeasurableSet {ω : ℕ → Fin 3 | ω (t + 1) = k} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hint : Integrable ({ω : ℕ → Fin 3 | ω (t + 1) = k}.indicator (fun _ => (1 : ℝ)))
      (Kernel.traj κ 0 (fun _ => 0)) := (integrable_const (1 : ℝ)).indicator hmeas
  filter_upwards [Kernel.condExp_traj (Nat.zero_le t) hint] with ω hω
  rw [μ, hω, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
  have hmap : (Kernel.traj κ t (frestrictLe t ω)).map (fun x => x (t + 1)) =
      κ t (frestrictLe t ω) := by
    rw [← Kernel.map_apply _ (measurable_pi_apply (t + 1)), Kernel.map_traj_succ_self]
  have : (Kernel.traj κ t (frestrictLe t ω)).real {ω : ℕ → Fin 3 | ω (t + 1) = k} =
      (κ t (frestrictLe t ω)).real {k} := by
    rw [← hmap, map_measureReal_apply (measurable_pi_apply (t + 1)) (measurableSet_singleton k)]
    rfl
  rw [this]
  simp only [κ, Kernel.ofFunOfCountable]
  change (stepMeasure (sigmoid (lr t (ext t (frestrictLe t ω))))).real {k} = _
  rw [lr_ext]

private lemma stepMeasure_zero (p : ℝ) (h0 : 0 ≤ p) : (stepMeasure p).real {0} = p := by
  simp [stepMeasure, Measure.real, h0]

private lemma stepMeasure_one (p : ℝ) (h1 : p ≤ 1) : (stepMeasure p).real {1} = (1 - p) / 2 := by
  have h : 0 ≤ (1 - p) / 2 := by linarith
  simp [stepMeasure, Measure.real, h]

-- The process satisfies every hypothesis of the second theorem.
private theorem conclusions :
    (Supermartingale (fun t ω => exp (-((1 - 1 / 2) / (4 * 1 * 1) * lr t ω)))
      (Filtration.piLE (X := fun _ : ℕ => Fin 3)) μ ∧
      ∀ t, μ[fun ω => exp (-((1 - 1 / 2) / (4 * 1 * 1) * lr (t + 1) ω)) |
        Filtration.piLE (X := fun _ : ℕ => Fin 3) t] ≤ᵐ[μ]
        fun ω => exp (-((1 - 1 / 2) / (4 * 1 * 1) * lr t ω)) *
          (1 - (1 - 1 / 2) ^ 2 / (4 * 1) * sigmoid (lr t ω) * (1 - sigmoid (lr t ω)))) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun t => lr t ω) atTop atTop ∧
      Tendsto (fun t => sigmoid (lr t ω)) atTop (𝓝 1)) ∧
    ∀ L : ℝ, μ {ω | ∃ t, lr t ω ≤ 0 - L} ≤
      ENNReal.ofReal (exp (-((1 - 1 / 2) / (4 * 1 * 1) * L))) :=
  sampled_policy_gradient (μ := μ)
  (ℱ := Filtration.piLE (X := fun _ : ℕ => Fin 3))
  (A := fun t => {ω : ℕ → Fin 3 | ω (t + 1) = 0}) (B := fun t => {ω : ℕ → Fin 3 | ω (t + 1) = 1})
  (ℓ := lr) (α := 1) (β := 1 / 2) (η := 1) (ℓ₀ := 0) (by norm_num) one_pos
  (fun t => measurableSet_coord t 0) (fun t => measurableSet_coord t 1)
  (fun t => Set.disjoint_left.2 fun ω h1 h2 => by simp_all)
  (fun _ => rfl) (fun _ _ => rfl)
  (fun t => (condExp_coord t 0).trans (ae_of_all _ fun ω => by
    simp only [stepMeasure_zero _ (sigmoid_pos _).le, one_mul]))
  (fun t => (condExp_coord t 1).trans (ae_of_all _ fun ω => by
    simp only [stepMeasure_one _ (sigmoid_le_one _)]; ring))

-- `λ = 1/8` and `c = 1/16`: the drift of the exponential of `-ℓ_t / 8`.
example (t : ℕ) : μ[fun ω => exp (-(1 / 8 * lr (t + 1) ω)) |
    Filtration.piLE (X := fun _ : ℕ => Fin 3) t] ≤ᵐ[μ]
    fun ω => exp (-(1 / 8 * lr t ω)) *
      (1 - 1 / 16 * sigmoid (lr t ω) * (1 - sigmoid (lr t ω))) := by
  have h := conclusions.1.2 t
  norm_num at h ⊢
  exact h

-- Almost surely the probability of the first answer tends to `1`.
example : ∀ᵐ ω ∂μ, Tendsto (fun t => sigmoid (lr t ω)) atTop (𝓝 1) :=
  conclusions.2.1.mono fun _ h => h.2

-- The log-ratio ever is at most `-L` with probability at most `exp (-L / 8)`.
example (L : ℝ) : μ {ω | ∃ t, lr t ω ≤ -L} ≤ ENNReal.ofReal (exp (-(1 / 8 * L))) := by
  have h := conclusions.2.2 L
  norm_num at h ⊢
  exact h

end Cslib.MachineLearning.VerifiableRewards.TwoAnswersImperfectCheckerTests
