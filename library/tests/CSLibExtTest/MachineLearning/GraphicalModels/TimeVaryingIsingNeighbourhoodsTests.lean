/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GraphicalModels.TimeVaryingIsingNeighbourhoods

/-! # Checks for time-varying Ising neighbourhood selection -/

open Cslib.MachineLearning.GraphicalModels.TimeVaryingIsing MetaMathlibExt.FiniteWeight
open MathlibExt.Probability.SherringtonKirkpatrick (spin)
open Cslib.MachineLearning.LogisticRegression (logLoss)

/-! ## Two spins with one coupling -/

private abbrev Pair := {e : Sym2 (Fin 2) // ¬e.IsDiag}

-- Every pair of the two nodes gets the coupling `c`.
private def constCoupling (c : ℝ) : Pair → ℝ := fun _ => c

private def other : {v : Fin 2 // v ≠ 0} := ⟨1, by decide⟩

private theorem sum_other (f : {v : Fin 2 // v ≠ 0} → ℝ) : ∑ v, f v = f other := by
  refine Fintype.sum_eq_single other fun v hv => (hv ?_).elim
  obtain ⟨v, hv0⟩ := v
  apply Subtype.ext
  fin_cases v
  · exact absurd rfl hv0
  · rfl

-- Coupling `c`, both spins up: the probability that node 0 is up given node 1 is `σ(2c)`.
example (c : ℝ) :
    isingLaw (constCoupling c) (fun _ => true) /
        marginal (isingLaw (constCoupling c)) {0}ᶜ (fun _ => true) = Real.sigmoid (2 * c) := by
  rw [(isingLaw_div_marginal _ _ 0).2, sum_other]
  simp [spin, nodeCouplings, constCoupling]

-- Coupling `c`, node 1 down: the probability that node 0 is up given node 1 is `σ(-2c)`.
example (c : ℝ) :
    isingLaw (constCoupling c) ![true, false] /
        marginal (isingLaw (constCoupling c)) {0}ᶜ ![true, false] = Real.sigmoid (-2 * c) := by
  rw [(isingLaw_div_marginal _ _ 0).2, sum_other]
  simp [spin, nodeCouplings, constCoupling, other]

-- The coupling `3` makes nodes 0 and 1 adjacent in the coupling graph; the coupling `0` does not.
example : (couplingGraph (constCoupling 3)).Adj 0 1 ∧ ¬(couplingGraph (constCoupling 0)).Adj 0 1 :=
  ⟨⟨by decide, by norm_num [nodeCouplings, constCoupling]⟩,
    fun ⟨_, h⟩ => h (by simp [nodeCouplings, constCoupling])⟩

-- Coupling `1`: for every configuration, reversing spin 1 changes the conditional probability of
-- spin 0.
example (x : Fin 2 → Bool) :
    isingLaw (constCoupling 1) (Function.update x 1 (!x 1)) /
        marginal (isingLaw (constCoupling 1)) {0}ᶜ (Function.update x 1 (!x 1)) ≠
      isingLaw (constCoupling 1) x / marginal (isingLaw (constCoupling 1)) {0}ᶜ x :=
  (couplingGraph_adj_iff _ (by decide) x).1 ⟨by decide, by norm_num [nodeCouplings, constCoupling]⟩

-- Zero couplings on two nodes: three independent observations have probability `(1/4)^3`.
example (x : Fin 3 → Fin 2 → Bool) : sampleLaw (fun _ => constCoupling 0) x = (1 / 4) ^ 3 := by
  simp [sampleLaw, isingLaw, Real.softmax, constCoupling]

/-! ## The two objectives -/

-- Zero couplings on three nodes: at node 0, `condLogLik` (the conditional log-likelihood on spin
-- vectors, extended algebraically to real vectors) is `-log 2` at every real vector.
example (x : Fin 3 → ℝ) : condLogLik (0 : Fin 3) 0 x = -Real.log 2 := by
  norm_num [condLogLik, ← two_mul]

-- The constant kernel `1` gives each of four grid points the weight `1/4`.
example (i : Fin 4) : kernelWeight (fun _ => 1) 1 0 4 i = 1 / 4 := by
  simp [kernelWeight]

-- Constant kernel `1`, three observations on two nodes, zero couplings: the objective of smooth is
-- `log 2`.
example (x : Fin 3 → Fin 2 → ℝ) :
    smoothObjective (fun _ => 1) 1 (1 / 2) 5 x 0 0 = Real.log 2 := by
  norm_num [smoothObjective, kernelWeight, condLogLik, ← two_mul, ← Finset.sum_mul]
  ring

-- The same value through the log-loss form, for three spin observations on two nodes.
example (x : Fin 3 → Fin 2 → Bool) :
    smoothObjective (fun _ => 1) 1 (1 / 2) 5 (fun i v => spin (x i v)) 0 0 = Real.log 2 := by
  rw [smoothObjective_eq_logLoss]
  norm_num [logLoss, Real.softplus, Cslib.MachineLearning.LogisticRegression.ind, kernelWeight,
    ← Finset.sum_mul]
  ring

-- Two grid points, two nodes, `λ₁ = 0`: a jump from `0` to `1` in the one coupling of node 0 adds
-- `λ_TV` to the objective of TV.
example (x : Fin 2 → Fin 2 → ℝ) (lamTV : ℝ) :
    tvObjective 0 lamTV x 0 ![0, 1] - tvObjective 0 0 x 0 ![0, 1] = lamTV := by
  simp [tvObjective]

-- Two grid points, spin data: the objective of TV is the sum of the two log-losses plus the
-- penalties.
example (x : Fin 2 → Fin 2 → Bool) (lam₁ lamTV : ℝ) (Θ : Fin 2 → {v : Fin 2 // v ≠ 0} → ℝ) :
    tvObjective lam₁ lamTV (fun i v => spin (x i v)) 0 Θ =
      logLoss (x 0 0) (2 * (Θ 0 other * spin (x 0 1))) +
        logLoss (x 1 0) (2 * (Θ 1 other * spin (x 1 1))) +
        lam₁ * (|Θ 0 other| + |Θ 1 other|) + lamTV * |Θ 1 other - Θ 0 other| := by
  rw [tvObjective_eq_logLoss]
  simp [sum_other, Fin.sum_univ_two, other]

/-! ## Boundary cases -/

-- One node: there are no pairs, so each spin has conditional probability `1/2`.
example (θ : {e : Sym2 (Fin 1) // ¬e.IsDiag} → ℝ) (x : Fin 1 → Bool) :
    isingLaw θ x / marginal (isingLaw θ) {0}ᶜ x = 1 / 2 := by
  rw [(isingLaw_div_marginal θ x 0).2]
  have : IsEmpty {v : Fin 1 // v ≠ 0} := ⟨fun v => v.2 (Subsingleton.elim _ _)⟩
  simp [Real.sigmoid_zero]

-- No observations: the objective of smooth is the penalty alone.
example (K : ℝ → ℝ) (h τ lam₁ : ℝ) (x : Fin 0 → Fin 2 → ℝ) (θu : {v : Fin 2 // v ≠ 0} → ℝ) :
    smoothObjective K h τ lam₁ x 0 θu = lam₁ * ∑ v, |θu v| := by
  simp [smoothObjective]

-- One grid point: the total-variation term is empty.
example (lam₁ lamTV : ℝ) (x : Fin 1 → Fin 2 → ℝ) (Θ : Fin 1 → {v : Fin 2 // v ≠ 0} → ℝ) :
    tvObjective lam₁ lamTV x 0 Θ = tvObjective lam₁ 0 x 0 Θ := by
  simp [tvObjective]

-- The zero kernel gives every grid point the weight `0`, whatever the bandwidth and time.
example (h τ : ℝ) (n : ℕ) (i : Fin n) : kernelWeight (fun _ => 0) h τ n i = 0 := by
  simp [kernelWeight]

-- `λ₁ = 0` is allowed in the convexity of smooth.
example (x : Fin 3 → Fin 2 → ℝ) :
    ConvexOn ℝ Set.univ (smoothObjective (fun _ => 1) 1 0 0 x 0) :=
  convexOn_smoothObjective (fun _ => zero_le_one) 1 0 le_rfl x 0

-- `λ₁ = -1`, constant kernel `1`, one observation of zeros on two nodes: the objective of smooth
-- is `log 2 - |θ|`, which is not convex.
example : ¬ConvexOn ℝ Set.univ
    (smoothObjective (fun _ => 1) 1 0 (-1) (fun (_ : Fin 1) (_ : Fin 2) => (0 : ℝ)) 0) := by
  intro hc
  have key : ∀ θu : {v : Fin 2 // v ≠ 0} → ℝ,
      smoothObjective (fun _ => 1) 1 0 (-1) (fun (_ : Fin 1) (_ : Fin 2) => (0 : ℝ)) 0 θu =
        Real.log 2 - |θu other| := by
    intro θu
    norm_num [smoothObjective, kernelWeight, condLogLik, sum_other, ← two_mul]
    ring
  have h := hc.2 (Set.mem_univ fun _ => (1 : ℝ)) (Set.mem_univ fun _ => (-1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [key, key, key] at h
  norm_num at h
  linarith

-- `λ₁ = -1`, `λ_TV = 0`, one observation of zeros on two nodes: the objective of TV is
-- `log 2 - |θ|`, which is not convex.
example : ¬ConvexOn ℝ Set.univ
    (tvObjective (-1) 0 (fun (_ : Fin 1) (_ : Fin 2) => (0 : ℝ)) 0) := by
  intro hc
  have key : ∀ Θ : Fin 1 → {v : Fin 2 // v ≠ 0} → ℝ,
      tvObjective (-1) 0 (fun (_ : Fin 1) (_ : Fin 2) => (0 : ℝ)) 0 Θ =
        Real.log 2 - |Θ 0 other| := by
    intro Θ
    norm_num [tvObjective, condLogLik, sum_other, ← two_mul]
    ring
  have h := hc.2 (Set.mem_univ fun _ _ => (1 : ℝ)) (Set.mem_univ fun _ _ => (-1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [key, key, key] at h
  norm_num at h
  linarith

-- `λ₁ = 0`, `λ_TV = -1`, two observations of zeros on two nodes: the objective of TV is
-- `2 log 2 - |θ^{t_1} - θ^{t_0}|`, which is not convex.
example : ¬ConvexOn ℝ Set.univ
    (tvObjective 0 (-1) (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ)) 0) := by
  intro hc
  have key : ∀ Θ : Fin 2 → {v : Fin 2 // v ≠ 0} → ℝ,
      tvObjective 0 (-1) (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ)) 0 Θ =
        2 * Real.log 2 - |Θ 1 other - Θ 0 other| := by
    intro Θ
    norm_num [tvObjective, condLogLik, sum_other, ← two_mul]
    ring
  have h := hc.2 (Set.mem_univ ![0, fun _ => (1 : ℝ)]) (Set.mem_univ ![0, fun _ => (-1 : ℝ)])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [key, key, key] at h
  norm_num at h
  linarith

/-! ## AND and OR combinations -/

-- Node 0 selects node 1 but node 1 does not select node 0.
private def oneSided : ∀ u : Fin 2, {v : Fin 2 // v ≠ u} → ℝ := fun u _ => if u = 0 then 1 else 0

-- With these estimates, the OR graph joins nodes 0 and 1 and the AND graph does not.
example : (orGraph oneSided).Adj 0 1 ∧ ¬(andGraph oneSided).Adj 0 1 :=
  ⟨⟨by decide, Or.inl (by simp [oneSided])⟩, fun ⟨_, _, h⟩ => h (by simp [oneSided])⟩
