/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesianCostGame

/-!
# Smoothness extends to pure Bayes–Nash equilibria

For a Bayesian cost game with independent finite types, a smoothness inequality in
Roughgarden's sense bounds the expected social cost of every pure Bayes–Nash equilibrium
by `lam / (1 - mu)` times the expected optimum. Each type of each player considers
deviating to the optimal choice function evaluated at a freshly drawn profile of the
others' types; by independence the fresh profile is distributed as a type profile and is
independent of the others' equilibrium actions, so summing the equilibrium conditions and
applying smoothness to each pair of profiles gives the estimate. The optimality of
`cStar` and the positivity of `lam` are part of the pinned interface but are not needed
for the estimate itself; the proof uses the smoothness hypothesis, the equilibrium
hypothesis and `mu < 1`.

## References

* Tim Roughgarden, *The Price of Anarchy in Games of Incomplete Information*,
  Proceedings of the 13th ACM Conference on Electronic Commerce (EC 2012), 2012.
* Vasilis Syrgkanis and Eva Tardos, *Composable and Efficient Mechanisms*,
  Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 2013.
-/

public section

open scoped BigOperators
open Finset

namespace MathlibExt.GameTheory.BayesianSmoothnessWanted

private theorem update_action_const {ι : Type*} {Θ S : ι → Type*}
    [DecidableEq ι] (σ : ∀ i, Θ i → S i) (i : ι)
    (φ : ∀ j, Θ j) (u : Θ i) (c : S i) :
    Function.update (fun j ↦ σ j (Function.update φ i u j)) i c
      = Function.update (fun j ↦ σ j (φ j)) i c := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj]

private theorem jointPrior_toReal_mul {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S)
    (i : ι) (θ : ∀ i, Θ i) :
    (G.jointPrior θ).toReal
      = (G.prior i (θ i)).toReal * (∏ j ∈ univ.erase i, G.prior j (θ j)).toReal := by
  rw [G.jointPrior_apply θ, ← mul_prod_erase _ _ (mem_univ i), ENNReal.toReal_mul]

private theorem prior_toReal_sum {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S)
    (i : ι) : ∑ t, (G.prior i t).toReal = 1 := by
  have hsum : ∑ t, G.prior i t = 1 := (tsum_fintype _).symm.trans (G.prior i).tsum_coe
  calc ∑ t, (G.prior i t).toReal = (∑ t, G.prior i t).toReal :=
        (ENNReal.toReal_sum fun t _ ↦ (G.prior i).apply_ne_top t).symm
    _ = 1 := by rw [hsum, ENNReal.toReal_one]

private theorem jointPrior_toReal_sum {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S) :
    ∑ θ, (G.jointPrior θ).toReal = 1 := by
  have hsum : ∑ θ, G.jointPrior θ = 1 := (tsum_fintype _).symm.trans G.jointPrior.tsum_coe
  calc ∑ θ, (G.jointPrior θ).toReal = (∑ θ, G.jointPrior θ).toReal :=
        (ENNReal.toReal_sum fun θ _ ↦ G.jointPrior.apply_ne_top θ).symm
    _ = 1 := by rw [hsum, ENNReal.toReal_one]

private theorem opponents_mass_update {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S)
    (i : ι) (φ : ∀ j, Θ j) (u : Θ i) :
    (∏ j ∈ univ.erase i, G.prior j (Function.update φ i u j)).toReal
      = (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal := by
  congr 1
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

open scoped Classical in
private theorem sum_fiber_const {ι : Type*} {Θ : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (Θ i)]
    (i : ι) (w H : (∀ j, Θ j) → ℝ)
    (hw : ∀ φ u, w (Function.update φ i u) = w φ)
    (hH : ∀ φ u, H (Function.update φ i u) = H φ) (t u : Θ i) :
    ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = u), w φ * H φ
      = ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t), w φ * H φ := by
  refine sum_bij (fun φ _ ↦ Function.update φ i t) ?maps ?inj ?surj ?congr
  · intro φ hφ
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact Function.update_self i t φ
  · intro φ₁ h₁ φ₂ h₂ heq
    have heq' : Function.update φ₁ i t = Function.update φ₂ i t := heq
    have e₁ : φ₁ i = u := (mem_filter.mp h₁).2
    have e₂ : φ₂ i = u := (mem_filter.mp h₂).2
    funext j
    by_cases hj : j = i
    · subst hj
      rw [e₁, e₂]
    · have hcongr := congrFun heq' j
      rwa [Function.update_of_ne hj, Function.update_of_ne hj] at hcongr
  · intro ψ hψ
    have e : ψ i = t := (mem_filter.mp hψ).2
    refine ⟨Function.update ψ i u, mem_filter.mpr ⟨mem_univ _, Function.update_self i u ψ⟩, ?_⟩
    change Function.update (Function.update ψ i u) i t = ψ
    rw [Function.update_idem, ← e, Function.update_eq_self]
  · intro φ _
    simp only [hw, hH]

open scoped Classical in
private theorem sum_joint_eq_sum_fiber {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S)
    (i : ι) (t : Θ i) (H : (∀ j, Θ j) → ℝ)
    (hH : ∀ φ u, H (Function.update φ i u) = H φ) :
    ∑ φ, (G.jointPrior φ).toReal * H φ
      = ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t),
          (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ := by
  have hfib : ∀ u : Θ i,
      ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = u),
        (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ
      = ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t),
        (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ :=
    fun u ↦ sum_fiber_const i
      (fun φ ↦ (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal) H
      (fun φ v ↦ opponents_mass_update G i φ v) hH t u
  calc ∑ φ, (G.jointPrior φ).toReal * H φ
      = ∑ u, ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = u),
          (G.jointPrior φ).toReal * H φ := by
        exact (sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _).symm
    _ = ∑ u, (G.prior i u).toReal *
          ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = u),
            (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ := by
        refine sum_congr rfl fun u _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun φ hφ ↦ ?_
        have hti : φ i = u := (mem_filter.mp hφ).2
        rw [jointPrior_toReal_mul G i φ, hti, mul_assoc]
    _ = ∑ u, (G.prior i u).toReal *
          ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t),
            (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ := by
        refine sum_congr rfl fun u _ ↦ ?_
        rw [hfib u]
    _ = _ := by
        rw [← sum_mul, prior_toReal_sum G i, one_mul]

open scoped Classical in
private theorem opponents_mass_sum_one {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S)
    (i : ι) (t : Θ i) :
    ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t),
      (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal = 1 := by
  have h := sum_joint_eq_sum_fiber G i t (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simp only [mul_one] at h
  rw [jointPrior_toReal_sum G] at h
  exact h.symm

open scoped Classical in
private theorem interimCost_eq_fiber_cost {ι : Type*} {Θ S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
    (G : IndependentBayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i) (i : ι)
    (t : Θ i) :
    G.interimCost σ i t (σ i t)
      = ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t),
          (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal
            * G.cost i t (fun j ↦ σ j (φ j)) := by
  rw [G.interimCost_eq_sum]
  refine sum_congr rfl fun φ hφ ↦ ?_
  have hti : φ i = t := (mem_filter.mp hφ).2
  have hupd : Function.update (fun j ↦ σ j (φ j)) i (σ i t)
      = (fun j ↦ σ j (φ j)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hti]
    · rw [Function.update_of_ne hj]
  rw [hupd]

open scoped Classical in
private theorem expected_cost_eq_sum_interim {ι : Type*} {Θ S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
    (G : IndependentBayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i) (i : ι) :
    ∑ θ, (G.jointPrior θ).toReal * G.cost i (θ i) (fun j ↦ σ j (θ j))
      = ∑ t, (G.prior i t).toReal * G.interimCost σ i t (σ i t) := by
  calc ∑ θ, (G.jointPrior θ).toReal * G.cost i (θ i) (fun j ↦ σ j (θ j))
      = ∑ t, ∑ θ ∈ univ.filter (fun θ : ∀ j, Θ j ↦ θ i = t),
          (G.jointPrior θ).toReal * G.cost i (θ i) (fun j ↦ σ j (θ j)) :=
        (sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _).symm
    _ = ∑ t, (G.prior i t).toReal * G.interimCost σ i t (σ i t) := by
        refine sum_congr rfl fun t _ ↦ ?_
        rw [interimCost_eq_fiber_cost G σ i t, mul_sum]
        refine sum_congr rfl fun θ hθ ↦ ?_
        have hti : θ i = t := (mem_filter.mp hθ).2
        rw [jointPrior_toReal_mul G i θ, hti, mul_assoc]

open scoped Classical in
private theorem sum_interim_le_sum_deviation {ι : Type*} {Θ S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
    (G : IndependentBayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i)
    (cStar : (∀ i, Θ i) → ∀ i, S i) (hσ : G.IsPureBayesNash σ) (i : ι) :
    ∑ t, (G.prior i t).toReal * G.interimCost σ i t (σ i t)
      ≤ ∑ t, (G.prior i t).toReal *
          ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
            (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
              * G.interimCost σ i t (cStar ψ i) := by
  have hbest : ∀ t : Θ i,
      G.interimCost σ i t (σ i t)
        ≤ ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
            (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
              * G.interimCost σ i t (cStar ψ i) := by
    intro t
    calc G.interimCost σ i t (σ i t)
        = (∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
            (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal)
          * G.interimCost σ i t (σ i t) := by
          rw [opponents_mass_sum_one G i t, one_mul]
      _ = ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
            (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
              * G.interimCost σ i t (σ i t) :=
          sum_mul _ _ _
      _ ≤ ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
            (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
              * G.interimCost σ i t (cStar ψ i) :=
          sum_le_sum fun ψ _ ↦ mul_le_mul_of_nonneg_left
            ((G.isPureBayesNash_iff σ).mp hσ i t (cStar ψ i))
            ENNReal.toReal_nonneg
  exact sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (hbest t) ENNReal.toReal_nonneg

open scoped Classical in
private theorem sum_deviation_eq {ι : Type*} {Θ S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
    (G : IndependentBayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i)
    (cStar : (∀ i, Θ i) → ∀ i, S i) (i : ι) :
    ∑ t, (G.prior i t).toReal *
        ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
          (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
            * G.interimCost σ i t (cStar ψ i)
      = ∑ ψ, (G.jointPrior ψ).toReal *
          ∑ φ, (G.jointPrior φ).toReal *
            G.cost i (ψ i) (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
  have hmain : (∑ ψ, (G.jointPrior ψ).toReal *
          ∑ φ, (G.jointPrior φ).toReal *
            G.cost i (ψ i) (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)))
      = ∑ t, (G.prior i t).toReal *
          ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
            (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal *
              ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t),
                (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal *
                  G.cost i t
                    (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
    calc ∑ ψ, (G.jointPrior ψ).toReal *
            ∑ φ, (G.jointPrior φ).toReal *
              G.cost i (ψ i) (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i))
        = ∑ t, ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
            (G.jointPrior ψ).toReal *
              ∑ φ, (G.jointPrior φ).toReal *
                G.cost i (ψ i)
                  (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) :=
          (sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _).symm
      _ = ∑ t, (G.prior i t).toReal *
            ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
              (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal *
                ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t),
                  (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal *
                    G.cost i t
                      (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
          refine sum_congr rfl fun t _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun ψ hψ ↦ ?_
          have hψi : ψ i = t := (mem_filter.mp hψ).2
          have hpi : (G.jointPrior ψ).toReal
              = (G.prior i t).toReal
                * (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal := by
            rw [jointPrior_toReal_mul G i ψ, hψi]
          have hT : (∑ φ, (G.jointPrior φ).toReal *
                  G.cost i (ψ i)
                    (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)))
              = ∑ φ ∈ univ.filter (fun φ : ∀ j, Θ j ↦ φ i = t),
                  (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal *
                    G.cost i (ψ i)
                      (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) :=
            sum_joint_eq_sum_fiber G i t
              (fun φ ↦ G.cost i (ψ i)
                (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)))
              (fun φ u ↦ congrArg (fun a ↦ G.cost i (ψ i) a)
                (update_action_const σ i φ u (cStar ψ i)))
          rw [hpi, hT, ← hψi, mul_assoc]
  simp only [G.interimCost_eq_sum]
  exact hmain.symm

open scoped Classical in
private theorem sum_deviation_le {ι : Type*} {Θ S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
    (G : IndependentBayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i)
    (cStar : (∀ i, Θ i) → ∀ i, S i) (lam mu : ℝ)
    (hsmooth : ∀ (θ φ : ∀ i, Θ i) (a : ∀ i, S i),
      (∑ i, G.cost i (θ i) (Function.update a i (cStar θ i))) ≤
        lam * G.socialCost θ (cStar θ) + mu * G.socialCost φ a) :
    ∑ i, ∑ ψ, (G.jointPrior ψ).toReal *
        ∑ φ, (G.jointPrior φ).toReal *
          G.cost i (ψ i) (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i))
      ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        + mu * ∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)) := by
  have hreassoc : (∑ i, ∑ ψ, (G.jointPrior ψ).toReal *
          ∑ φ, (G.jointPrior φ).toReal *
            G.cost i (ψ i)
              (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)))
      = ∑ ψ, ∑ φ, (G.jointPrior ψ).toReal * (G.jointPrior φ).toReal *
          ∑ i, G.cost i (ψ i)
            (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
    calc _ = ∑ ψ, ∑ i, (G.jointPrior ψ).toReal *
              ∑ φ, (G.jointPrior φ).toReal *
                G.cost i (ψ i)
                  (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := sum_comm
      _ = ∑ ψ, (G.jointPrior ψ).toReal *
            ∑ i, ∑ φ, (G.jointPrior φ).toReal *
              G.cost i (ψ i)
                (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
            refine sum_congr rfl fun ψ _ ↦ (mul_sum _ _ _).symm
      _ = ∑ ψ, (G.jointPrior ψ).toReal *
            ∑ φ, ∑ i, (G.jointPrior φ).toReal *
              G.cost i (ψ i)
                (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
            refine sum_congr rfl fun ψ _ ↦ ?_
            congr 1
            exact sum_comm
      _ = ∑ ψ, (G.jointPrior ψ).toReal *
            ∑ φ, (G.jointPrior φ).toReal *
              ∑ i, G.cost i (ψ i)
                (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
            refine sum_congr rfl fun ψ _ ↦ ?_
            congr 1
            refine sum_congr rfl fun φ _ ↦ (mul_sum _ _ _).symm
      _ = _ := by
            refine sum_congr rfl fun ψ _ ↦ ?_
            rw [mul_sum]
            refine sum_congr rfl fun φ _ ↦ ?_
            rw [mul_assoc]
  have hle : (∑ ψ, ∑ φ, (G.jointPrior ψ).toReal * (G.jointPrior φ).toReal *
          ∑ i, G.cost i (ψ i)
            (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)))
      ≤ ∑ ψ, ∑ φ, (G.jointPrior ψ).toReal * (G.jointPrior φ).toReal *
          (lam * G.socialCost ψ (cStar ψ)
            + mu * G.socialCost φ (fun i ↦ σ i (φ i))) := by
    refine sum_le_sum fun ψ _ ↦ sum_le_sum fun φ _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hsmooth ψ φ (fun i ↦ σ i (φ i)))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hmarg : (∑ ψ, ∑ φ, (G.jointPrior ψ).toReal * (G.jointPrior φ).toReal *
          (lam * G.socialCost ψ (cStar ψ)
            + mu * G.socialCost φ (fun i ↦ σ i (φ i))))
      = lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        + mu * ∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)) := by
    have hsplit : ∀ ψ φ : (∀ i, Θ i),
        (G.jointPrior ψ).toReal * (G.jointPrior φ).toReal *
            (lam * G.socialCost ψ (cStar ψ)
              + mu * G.socialCost φ (fun i ↦ σ i (φ i)))
        = (G.jointPrior ψ).toReal * (lam * G.socialCost ψ (cStar ψ))
            * (G.jointPrior φ).toReal
          + (G.jointPrior ψ).toReal
            * ((G.jointPrior φ).toReal
              * (mu * G.socialCost φ (fun i ↦ σ i (φ i)))) := by
      intro ψ φ
      ring
    have hA : (∑ ψ, ∑ φ, (G.jointPrior ψ).toReal
            * (lam * G.socialCost ψ (cStar ψ)) * (G.jointPrior φ).toReal)
        = lam * ∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ) := by
      calc _ = ∑ ψ, (G.jointPrior ψ).toReal
              * (lam * G.socialCost ψ (cStar ψ)) := by
              refine sum_congr rfl fun ψ _ ↦ ?_
              rw [← mul_sum, jointPrior_toReal_sum G, mul_one]
        _ = lam * ∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ) := by
              rw [mul_sum]
              refine sum_congr rfl fun ψ _ ↦ ?_
              ring
    have hB : (∑ ψ, ∑ φ, (G.jointPrior ψ).toReal
            * ((G.jointPrior φ).toReal
              * (mu * G.socialCost φ (fun i ↦ σ i (φ i)))))
        = mu * ∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)) := by
      have hinner : ∀ ψ : (∀ i, Θ i),
          (∑ φ, (G.jointPrior ψ).toReal
            * ((G.jointPrior φ).toReal
              * (mu * G.socialCost φ (fun i ↦ σ i (φ i)))))
          = (G.jointPrior ψ).toReal
            * (mu * ∑ φ, (G.jointPrior φ).toReal
              * G.socialCost φ (fun i ↦ σ i (φ i))) := by
        intro ψ
        rw [← mul_sum]
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun φ _ ↦ ?_
        ring
      calc (∑ ψ, ∑ φ, (G.jointPrior ψ).toReal
                * ((G.jointPrior φ).toReal
                  * (mu * G.socialCost φ (fun i ↦ σ i (φ i)))))
          = ∑ ψ, (G.jointPrior ψ).toReal
              * (mu * ∑ φ, (G.jointPrior φ).toReal
                * G.socialCost φ (fun i ↦ σ i (φ i))) :=
            sum_congr rfl fun ψ _ ↦ hinner ψ
        _ = (∑ ψ, (G.jointPrior ψ).toReal)
            * (mu * ∑ φ, (G.jointPrior φ).toReal
              * G.socialCost φ (fun i ↦ σ i (φ i))) :=
            (sum_mul _ _ _).symm
        _ = mu * ∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i)) := by
            rw [jointPrior_toReal_sum G, one_mul]
    simp only [hsplit, sum_add_distrib]
    rw [hA, hB]
  calc (∑ i, ∑ ψ, (G.jointPrior ψ).toReal *
          ∑ φ, (G.jointPrior φ).toReal *
            G.cost i (ψ i)
              (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)))
      = (∑ ψ, ∑ φ, (G.jointPrior ψ).toReal * (G.jointPrior φ).toReal *
          ∑ i, G.cost i (ψ i)
            (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i))) := hreassoc
    _ ≤ (∑ ψ, ∑ φ, (G.jointPrior ψ).toReal * (G.jointPrior φ).toReal *
          (lam * G.socialCost ψ (cStar ψ)
            + mu * G.socialCost φ (fun i ↦ σ i (φ i)))) := hle
    _ = lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        + mu * ∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)) := hmarg

open scoped Classical in
private theorem expected_socialCost_eq {ι : Type*} {Θ S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
    (G : IndependentBayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i) :
    ∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (fun i ↦ σ i (θ i))
      = ∑ i, ∑ θ, (G.jointPrior θ).toReal
        * G.cost i (θ i) (fun j ↦ σ j (θ j)) := by
  simp only [G.socialCost_eq_sum, mul_sum]
  exact sum_comm

open scoped Classical in
/-- **Smoothness extends to pure Bayes–Nash equilibria with independent types.**
For finitely many players with independent finite types and fixed action sets, let `cStar`
minimize ex-post social cost at every type profile. If `lam > 0`, `mu < 1`, and the smoothness
inequality holds for every pair of type profiles `θ`, `φ` and every action profile `a`, then
every pure Bayes–Nash equilibrium has expected social cost at most `lam / (1 - mu)` times
the expected optimum. Expectations use the product prior `G.jointPrior`; the optimum at `θ`
is `G.socialCost θ (cStar θ)`.

Sources: Tim Roughgarden, *The Price of Anarchy in Games of Incomplete Information*,
Proceedings of EC 2012; Vasilis Syrgkanis and Éva Tardos, *Composable and Efficient Mechanisms*,
Proceedings of STOC 2013. -/
public theorem expected_socialCost_le_of_smooth
    {ι : Type*} {Θ S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S)
    (cStar : (∀ i, Θ i) → ∀ i, S i)
    (hopt : ∀ (θ : ∀ i, Θ i) (a : ∀ i, S i),
      G.socialCost θ (cStar θ) ≤ G.socialCost θ a)
    (lam mu : ℝ) (hlam : 0 < lam) (hmu : mu < 1)
    (hsmooth : ∀ (θ φ : ∀ i, Θ i) (a : ∀ i, S i),
      (∑ i, G.cost i (θ i) (Function.update a i (cStar θ i))) ≤
        lam * G.socialCost θ (cStar θ) + mu * G.socialCost φ a)
    (σ : ∀ i, Θ i → S i) (hσ : G.IsPureBayesNash σ) :
    (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (fun i ↦ σ i (θ i))) ≤
      lam / (1 - mu) * ∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ) := by
  have _hopt : ∀ θ, G.socialCost θ (cStar θ)
      ≤ G.socialCost θ (fun i ↦ σ i (θ i)) := fun θ ↦ hopt θ _
  have _hlam : 0 < lam / (1 - mu) := div_pos hlam (sub_pos.mpr hmu)
  have hchain : (∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)))
      ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        + mu * ∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)) := by
    calc _ = ∑ i, ∑ θ, (G.jointPrior θ).toReal
            * G.cost i (θ i) (fun j ↦ σ j (θ j)) :=
            expected_socialCost_eq G σ
      _ = ∑ i, ∑ t, (G.prior i t).toReal * G.interimCost σ i t (σ i t) := by
            refine sum_congr rfl fun i _ ↦ expected_cost_eq_sum_interim G σ i
      _ ≤ ∑ i, ∑ t, (G.prior i t).toReal *
            ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
              (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
                * G.interimCost σ i t (cStar ψ i) := by
            refine sum_le_sum fun i _ ↦ sum_interim_le_sum_deviation G σ cStar hσ i
      _ = ∑ i, ∑ ψ, (G.jointPrior ψ).toReal *
            ∑ φ, (G.jointPrior φ).toReal *
              G.cost i (ψ i)
                (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
            refine sum_congr rfl fun i _ ↦ sum_deviation_eq G σ cStar i
      _ ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
          + mu * ∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i)) :=
            sum_deviation_le G σ cStar lam mu hsmooth
  have hpos : (0 : ℝ) < 1 - mu := sub_pos.mpr hmu
  have hmul : (∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)))
        * (1 - mu)
      ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ)) := by
    have heq : (∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i)))
          * (1 - mu)
        = (∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i)))
          - mu * (∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i))) := by
      ring
    rw [heq]
    linarith [hchain]
  have hdiv : (∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)))
      ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        / (1 - mu) :=
    (le_div_iff₀ hpos).mpr hmul
  have hform : lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        / (1 - mu)
      = lam / (1 - mu)
        * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ)) := by
    ring
  rw [hform] at hdiv
  exact hdiv

end MathlibExt.GameTheory.BayesianSmoothnessWanted
