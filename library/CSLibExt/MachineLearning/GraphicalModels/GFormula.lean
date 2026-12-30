/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.CausalBayesNet
public import CSLibExt.MachineLearning.GraphicalModels.Identifiability
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The g-formula for time-varying treatments on finite spaces

A finite study population `Ω` with weights `p` (`0 ≤ p`, `∑ ω, p ω = 1`) is followed over the
time points `k = 0, …, K`. At time `k` a covariate `L k` is measured and then a treatment `A k`
is received; the outcome `Y` is measured after the last treatment. For a static deterministic
plan `ā = (a 0, …, a K)` each individual has a counterfactual outcome `Y^ā`. Write `L̄_k` and
`Ā_k` for the covariate and treatment histories through time `k`, both empty before time `0`.

The **g-formula** of the plan `ā` is the functional of the observed variables
`∑_{l̄} E[Y | Ā = ā, L̄ = l̄] ∏_{k=0}^{K} f(l_k | ā_{k-1}, l̄_{k-1})`
(Hernán and Robins, *What If*, §21.1: p. 272 for two time points, p. 274 for `K + 1`). Under
consistency, sequential positivity along the plan and static sequential exchangeability for
`Y^ā` (Technical Point 19.2 and §19.5) it equals the counterfactual mean `E[Y^ā]`, so this mean
is identified from the observed data.

Conditional means are totalized: `E[Z | s] = (∑_{ω ∈ s} p ω Z ω) / P(s)` is `0` on a null event
(Lean's `x / 0 = 0`). Under positivity a term of positive weight in the g-formula never meets a
null conditioning event, so the convention does not affect the identity.

## Main definitions

* `ObsModel Ω 𝓛 𝓐 K`: the observed part `(p, L, A, Y)` of a study with time points `0, …, K`;
  `POModel` adds the counterfactual outcome `Ycf ā` of every static plan `ā`.
* `cmean p Z s`: the totalized conditional mean `E[Z | s]`.
* `ObsModel.Hist`, `ObsModel.Pre`, `ObsModel.HistT`: the history events
  `{L̄_k = l̄_k, Ā_{k-1} = ā_{k-1}}`, `{L̄_{k-1} = l̄_{k-1}, Ā_{k-1} = ā_{k-1}}` and
  `{L̄_k = l̄_k, Ā_k = ā_k}`.
* `ObsModel.gFormula`: the g-formula, with factors `ObsModel.condL`.
* `ObsModel.Positive`: sequential positivity along the plan.
* `POModel.Consistent`: consistency for the plan, almost surely.
* `POModel.SeqExch`: static sequential exchangeability for `Y^ā`, in product form;
  `POModel.MeanSeqExch`: its mean form.
* `BayesNet.toObsModel`: the observed part of a Bayesian network whose nodes are, in
  topological order, `L₀, A₀, L₁, A₁, …, L_K, A_K, Y`.

## Main results

* `sum_filter_mul_eq_sum`: the step shared by both milestones: expand a conditional mean over
  the next covariate, then add the next treatment to the conditioning event.
* `expectation_Ycf_eq_two_period`: the g-formula for two time points.
* `expectation_Ycf_eq_gFormula`, `expectation_Ycf_eq_gFormula_of_mean`: the g-formula for
  `K + 1` time points, by induction on the shared step; `gFormula_one`: for `K = 1` the general
  display is the two-period one.
* `identifiedOn_expectation_Ycf`: `E[Y^ā]` is identified from the observed joint law on the class of
  models satisfying the three conditions (`IdentifiedOn`, Pearl 2009, Definition 3.2.3).
* `not_identifiedOn_without_positivity`: without positivity `E[Y^ā]` is not identified, even
  from the whole observed part, on a class that keeps consistency and exchangeability.
* `gFormula_toObsModel_eq_mutilateSet`: under positivity the g-formula of a Bayesian network on
  the time-ordered layout is the mean of the outcome under `do(Ā = ā)` given by the truncated
  factorization `BayesNet.mutilateSet`. The equality fails without positivity.

Out of scope: dynamic and random strategies, the joint law of `(Y^ā, L̄^ā)` (the g-formula
density of Technical Point 21.1), causal DAGs with latent nodes, estimation (IP weighting,
g-estimation) and continuous variables.

## References

* M. A. Hernán and J. M. Robins, *Causal Inference: What If*, Chapman & Hall/CRC (2020),
  revision of 2 January 2025: §19.4 (sequential exchangeability, pp. 253–254), Technical
  Point 19.2 (sequential positivity and consistency, p. 255), §19.5 (static sequential
  exchangeability, p. 257), §21.1 (the g-formula: p. 272 for two time points, p. 274 for
  `K + 1`) and Technical Point 21.1 (the g-formula density and the ordering of the causal DAG,
  p. 275).
* T. S. Richardson and A. Rotnitzky, *Causal etiology of the research of James M. Robins*,
  Statistical Science 29(4) (2014), §2.2, eqs. (3)–(7); arXiv:1503.02894.
* J. M. Robins, *A new approach to causal inference in mortality studies with a sustained
  exposure period*, Mathematical Modelling 7 (1986), 1393–1512, cited through Richardson and
  Rotnitzky (2014).
* J. Pearl, *Causality: Models, Reasoning, and Inference*, 2nd ed., Cambridge University Press
  (2009), eq. (3.10).
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels.GFormula

open Finset MathlibExt.Probability.FiniteProbability

/-- The **observed part** of a finite study with time points `0, …, K`: the weight `p ω` of each
individual `ω : Ω`, the covariate `L k` and the treatment `A k` at each time `k`, and the
outcome `Y`. Theorems assume `0 ≤ p` and `∑ ω, p ω = 1` where they use them. -/
structure ObsModel (Ω 𝓛 𝓐 : Type*) (K : ℕ) where
  /-- The weight of each individual. -/
  p : Ω → ℝ
  /-- The covariate measured at time `k`. -/
  L : Fin (K + 1) → Ω → 𝓛
  /-- The treatment received at time `k`, after the covariate `L k` is measured. -/
  A : Fin (K + 1) → Ω → 𝓐
  /-- The outcome, measured after the last treatment. -/
  Y : Ω → ℝ

/-- A finite **potential-outcome model**: the observed part of a study together with the
counterfactual outcome `Y^ā` (`Ycf ā`) of every static deterministic plan
`ā : Fin (K + 1) → 𝓐`. Counterfactual covariates are not part of the model: the identification
of `E[Y^ā]` does not use them. -/
structure POModel (Ω 𝓛 𝓐 : Type*) (K : ℕ) extends ObsModel Ω 𝓛 𝓐 K where
  /-- The counterfactual outcome `Y^ā` under the static plan `ā`. -/
  Ycf : (Fin (K + 1) → 𝓐) → Ω → ℝ

variable {Ω 𝓛 𝓐 : Type*} {K : ℕ}

/-- The totalized conditional mean `E[Z | s] = (∑_{ω ∈ s} p ω Z ω) / P(s)` of `Z` given an
event `s : Finset Ω`; it is `0` on a null event (Lean's `x / 0 = 0`). Taking the event as a
`Finset` keeps one decidability instance for the numerator and the denominator. -/
noncomputable def cmean (p : Ω → ℝ) (Z : Ω → ℝ) (s : Finset Ω) : ℝ :=
  (∑ ω ∈ s, p ω * Z ω) / prob p s

namespace ObsModel

variable (O : ObsModel Ω 𝓛 𝓐 K)

/-- The history event `{L̄_k = l̄_k, Ā_{k-1} = ā_{k-1}}`: the covariates through time `k` and
the treatments before time `k` agree with `l` and `a`. Indices beyond `K` saturate. -/
def Hist (k : ℕ) (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) : Ω → Prop := fun ω =>
  (∀ j : Fin (K + 1), j.val ≤ k → O.L j ω = l j) ∧ ∀ j : Fin (K + 1), j.val < k → O.A j ω = a j

/-- The history event `{L̄_{k-1} = l̄_{k-1}, Ā_{k-1} = ā_{k-1}}` before time `k`; for `k = 0`
it is the whole space. -/
def Pre (k : ℕ) (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) : Ω → Prop := fun ω =>
  (∀ j : Fin (K + 1), j.val < k → O.L j ω = l j) ∧ ∀ j : Fin (K + 1), j.val < k → O.A j ω = a j

/-- The history event `{L̄_k = l̄_k, Ā_k = ā_k}` after the treatment at time `k`. -/
def HistT (k : ℕ) (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) : Ω → Prop := fun ω =>
  (∀ j : Fin (K + 1), j.val ≤ k → O.L j ω = l j) ∧ ∀ j : Fin (K + 1), j.val ≤ k → O.A j ω = a j

@[simp] theorem hist_iff (k : ℕ) (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (ω : Ω) :
    O.Hist k l a ω ↔ (∀ j : Fin (K + 1), j.val ≤ k → O.L j ω = l j) ∧
      ∀ j : Fin (K + 1), j.val < k → O.A j ω = a j :=
  Iff.rfl

@[simp] theorem pre_iff (k : ℕ) (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (ω : Ω) :
    O.Pre k l a ω ↔ (∀ j : Fin (K + 1), j.val < k → O.L j ω = l j) ∧
      ∀ j : Fin (K + 1), j.val < k → O.A j ω = a j :=
  Iff.rfl

@[simp] theorem histT_iff (k : ℕ) (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (ω : Ω) :
    O.HistT k l a ω ↔ (∀ j : Fin (K + 1), j.val ≤ k → O.L j ω = l j) ∧
      ∀ j : Fin (K + 1), j.val ≤ k → O.A j ω = a j :=
  Iff.rfl

open Classical in
/-- The factor `f(l_k | ā_{k-1}, l̄_{k-1})` of the g-formula, the totalized conditional
probability `P(L̄_k = l̄_k, Ā_{k-1} = ā_{k-1}) / P(L̄_{k-1} = l̄_{k-1}, Ā_{k-1} = ā_{k-1})`. -/
noncomputable def condL [Fintype Ω] (a : Fin (K + 1) → 𝓐) (l : Fin (K + 1) → 𝓛) (k : ℕ) : ℝ :=
  prob O.p (univ.filter (O.Hist k l a)) / prob O.p (univ.filter (O.Pre k l a))

open Classical in
/-- **The g-formula** of the static plan `ā` (Hernán and Robins, *What If*, §21.1, p. 274;
p. 272 for two time points):
`∑_{l̄} E[Y | L̄ = l̄, Ā = ā] ∏_{k=0}^{K} f(l_k | ā_{k-1}, l̄_{k-1})`, summed over all covariate
histories `l̄ : Fin (K + 1) → 𝓛`. The conditionals are totalized (`cmean`, `condL`) instead of
requiring them to be well defined. -/
noncomputable def gFormula [Fintype Ω] [Fintype 𝓛] (a : Fin (K + 1) → 𝓐) : ℝ :=
  ∑ l : Fin (K + 1) → 𝓛,
    cmean O.p O.Y (univ.filter (O.HistT K l a)) * ∏ k : Fin (K + 1), O.condL a l k

open Classical in
/-- **Sequential positivity along the static plan `ā`** (Hernán and Robins, *What If*,
Technical Point 19.2, p. 255, required only for histories compatible with the plan): every
history `{L̄_k = l̄_k, Ā_{k-1} = ā_{k-1}}` of nonzero probability keeps nonzero probability when
`A_k = a_k` is added. -/
def Positive [Fintype Ω] (a : Fin (K + 1) → 𝓐) : Prop :=
  ∀ (k : Fin (K + 1)) (l : Fin (K + 1) → 𝓛),
    prob O.p (univ.filter (O.Hist k l a)) ≠ 0 → prob O.p (univ.filter (O.HistT k l a)) ≠ 0

end ObsModel

namespace POModel

variable (M : POModel Ω 𝓛 𝓐 K)

/-- **Consistency for the static plan `ā`**, almost surely (Hernán and Robins, *What If*,
Technical Point 19.2, p. 255, the weak form sufficient for static strategies): an individual of
nonzero weight whose treatments follow the plan has `Y^ā = Y`. A model whose observed outcome
is defined by `Y ω = Y^{Ā ω} ω` satisfies it for every plan. -/
def Consistent (a : Fin (K + 1) → 𝓐) : Prop :=
  ∀ ω, M.p ω ≠ 0 → (∀ k, M.A k ω = a k) → M.Ycf a ω = M.Y ω

open Classical in
/-- **Static sequential exchangeability for `Y^ā`** (Hernán and Robins, *What If*, §19.5,
p. 257): `Y^ā ⫫ A_k | Ā_{k-1} = ā_{k-1}, L̄_k` for `k = 0, …, K`, in product form on every
history cell, so that cells of probability `0` need no case split. It is weaker than
sequential exchangeability for all strategies (§19.4, p. 254). -/
def SeqExch [Fintype Ω] (a : Fin (K + 1) → 𝓐) : Prop :=
  ∀ (k : Fin (K + 1)) (l : Fin (K + 1) → 𝓛) (y : ℝ) (b : 𝓐),
    prob M.p (univ.filter fun ω => M.Hist k l a ω ∧ M.Ycf a ω = y ∧ M.A k ω = b) *
        prob M.p (univ.filter (M.Hist k l a)) =
      prob M.p (univ.filter fun ω => M.Hist k l a ω ∧ M.Ycf a ω = y) *
        prob M.p (univ.filter fun ω => M.Hist k l a ω ∧ M.A k ω = b)

open Classical in
/-- The mean form of static sequential exchangeability: on every history cell where the planned
treatment `a_k` has nonzero probability, adding `A_k = a_k` to the conditioning event does not
change the conditional mean of `Y^ā`. It follows from `SeqExch` for nonnegative weights
(`SeqExch.meanSeqExch`) and is the form that the proofs use. -/
def MeanSeqExch [Fintype Ω] (a : Fin (K + 1) → 𝓐) : Prop :=
  ∀ (k : Fin (K + 1)) (l : Fin (K + 1) → 𝓛),
    prob M.p (univ.filter (M.HistT k l a)) ≠ 0 →
      cmean M.p (M.Ycf a) (univ.filter (M.HistT k l a)) =
        cmean M.p (M.Ycf a) (univ.filter (M.Hist k l a))

end POModel

/-! ### The shared step and the two milestones -/

open Classical in
/-- **The step shared by both milestones.** Let `p` be nonnegative weights, `E` an event, `X` a
covariate, `T` a treatment with planned value `a`, and `Z` a random variable. If every fiber
`E ∩ {X = l}` of nonzero probability keeps nonzero probability when `T = a` is added, and on
such fibers adding `T = a` does not change the conditional mean of `Z`, then
`∑_{ω ∈ E} p ω Z ω = ∑_l P(E ∩ {X = l}) E[Z | E ∩ {X = l, T = a}]`. -/
theorem sum_filter_mul_eq_sum [Fintype Ω] [Fintype 𝓛] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (E : Ω → Prop) (X : Ω → 𝓛) (T : Ω → 𝓐) (a : 𝓐) (Z : Ω → ℝ)
    (hpos : ∀ l, prob p (univ.filter fun ω => E ω ∧ X ω = l) ≠ 0 →
      prob p (univ.filter fun ω => E ω ∧ X ω = l ∧ T ω = a) ≠ 0)
    (hexch : ∀ l, prob p (univ.filter fun ω => E ω ∧ X ω = l ∧ T ω = a) ≠ 0 →
      cmean p Z (univ.filter fun ω => E ω ∧ X ω = l ∧ T ω = a) =
        cmean p Z (univ.filter fun ω => E ω ∧ X ω = l)) :
    ∑ ω ∈ univ.filter E, p ω * Z ω =
      ∑ l, prob p (univ.filter fun ω => E ω ∧ X ω = l) *
        cmean p Z (univ.filter fun ω => E ω ∧ X ω = l ∧ T ω = a) := by
  rw [← Finset.sum_fiberwise (univ.filter E) X (fun ω => p ω * Z ω)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.filter_filter]
  by_cases h0 : prob p (univ.filter fun ω => E ω ∧ X ω = l) = 0
  · have hz : ∀ ω ∈ univ.filter (fun ω => E ω ∧ X ω = l), p ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hp ω).1 h0
    rw [h0, zero_mul]
    exact Finset.sum_eq_zero fun ω hω => by rw [hz ω hω, zero_mul]
  · rw [hexch l (hpos l h0)]
    unfold cmean
    rw [mul_div_assoc', mul_div_cancel_left₀ _ h0]

private theorem gf_aux_histT_iff {Ω 𝓛 𝓐 : Type*} {K : ℕ} (M : POModel Ω 𝓛 𝓐 K)
    (a : Fin (K + 1) → 𝓐) (k : Fin (K + 1)) (l : Fin (K + 1) → 𝓛) (ω : Ω) :
    M.HistT k l a ω ↔ M.Hist k l a ω ∧ M.A k ω = a k := by
  constructor
  · intro hT
    exact ⟨⟨hT.1, fun j hj => hT.2 j (le_of_lt hj)⟩, hT.2 k le_rfl⟩
  · rintro ⟨⟨hL, hA⟩, hAk⟩
    refine ⟨hL, fun j hj => ?_⟩
    by_cases hlt : j.val < k.val
    · exact hA j hlt
    · have heq : j.val = k.val := by omega
      have hjk : j = k := Fin.ext heq
      rw [hjk]
      exact hAk

open Classical in
/-- Let `p` be real weights on a finite space, `Z` a real random variable whose values all lie in
the finite set `s`, `g` a real function and `E` an event. Then `∑_{ω ∈ E} p ω g(Z ω)` is the sum
over `y ∈ s` of `g y` times the weight of `E ∩ {Z = y}`. -/
private theorem gf_aux_sum_mul_comp_eq_sum {Ω : Type*} [Fintype Ω] (p Z : Ω → ℝ) (g : ℝ → ℝ)
    (E : Ω → Prop) {s : Finset ℝ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ ω ∈ univ.filter E, p ω * g (Z ω) =
      ∑ y ∈ s, g y * prob p (univ.filter fun ω => E ω ∧ Z ω = y) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Z) (t := s) fun ω _ => hs ω]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter, prob, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2.2, mul_comm]

/-- Static sequential exchangeability in product form implies its mean form for nonnegative
weights: on a history cell, the mean of `Y^ā` given `A_k = a_k` is its mean on the cell, by
summing the product identity over the finitely many values of `Y^ā`. -/
theorem POModel.SeqExch.meanSeqExch [Fintype Ω] {M : POModel Ω 𝓛 𝓐 K} {a : Fin (K + 1) → 𝓐}
    (hp : ∀ ω, 0 ≤ M.p ω) (h : M.SeqExch a) : M.MeanSeqExch a := by
  classical
  intro k l hT
  have hsub : univ.filter (M.HistT k l a) ⊆ univ.filter (M.Hist k l a) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact ((gf_aux_histT_iff M a k l ω).1 hω).1
  have hTpos : 0 < prob M.p (univ.filter (M.HistT k l a)) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun ω _ => hp ω) (Ne.symm hT)
  have hHpos : 0 < prob M.p (univ.filter (M.Hist k l a)) :=
    lt_of_lt_of_le hTpos (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hp ω)
  have hs : ∀ ω, M.Ycf a ω ∈ univ.image (M.Ycf a) := fun ω => Finset.mem_image_of_mem _ (mem_univ ω)
  have hsumT : ∑ ω ∈ univ.filter (M.HistT k l a), M.p ω * M.Ycf a ω = _ :=
    gf_aux_sum_mul_comp_eq_sum M.p (M.Ycf a) id (M.HistT k l a) hs
  have hsumH : ∑ ω ∈ univ.filter (M.Hist k l a), M.p ω * M.Ycf a ω = _ :=
    gf_aux_sum_mul_comp_eq_sum M.p (M.Ycf a) id (M.Hist k l a) hs
  unfold cmean
  rw [div_eq_div_iff hTpos.ne' hHpos.ne', hsumT, hsumH, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcell := h k l y (a k)
  have eQT : (univ.filter fun ω => M.Hist k l a ω ∧ M.Ycf a ω = y ∧ M.A k ω = a k)
      = univ.filter fun ω => M.HistT k l a ω ∧ M.Ycf a ω = y :=
    Finset.filter_congr fun ω _ => by rw [gf_aux_histT_iff M a k l ω, and_right_comm, and_assoc]
  have ePT : (univ.filter fun ω => M.Hist k l a ω ∧ M.A k ω = a k)
      = univ.filter (M.HistT k l a) :=
    Finset.filter_congr fun ω _ => (gf_aux_histT_iff M a k l ω).symm
  rw [eQT, ePT] at hcell
  rw [id_eq]
  linear_combination y * hcell

private def gf_aux_agree {𝓛 : Type*} {K : ℕ} (m : ℕ) (l l' : Fin (K + 1) → 𝓛) : Prop :=
  ∀ j : Fin (K + 1), j.val < m → l' j = l j

open Classical in
private noncomputable def gf_aux_weight {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω]
    (M : POModel Ω 𝓛 𝓐 K) (a : Fin (K + 1) → 𝓐) (l' : Fin (K + 1) → 𝓛) : ℝ :=
  cmean M.p (M.Ycf a) (univ.filter (M.HistT K l' a)) * ∏ k : Fin (K + 1), M.condL a l' k

private theorem gf_aux_pre_succ {Ω 𝓛 𝓐 : Type*} {K m : ℕ} (O : ObsModel Ω 𝓛 𝓐 K)
    (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (ω : Ω) :
    O.Pre (m + 1) l a ω ↔ O.HistT m l a ω := by
  simp only [ObsModel.pre_iff, ObsModel.histT_iff]
  have hiff : ∀ j : Fin (K + 1), (j.val < m + 1 ↔ j.val ≤ m) := fun j => by omega
  constructor
  · rintro ⟨hL, hA⟩
    exact ⟨fun j hj => hL j ((hiff j).mpr hj), fun j hj => hA j ((hiff j).mpr hj)⟩
  · rintro ⟨hL, hA⟩
    exact ⟨fun j hj => hL j ((hiff j).mp hj), fun j hj => hA j ((hiff j).mp hj)⟩

private theorem gf_aux_hist_update {Ω 𝓛 𝓐 : Type*} {K m : ℕ} (O : ObsModel Ω 𝓛 𝓐 K)
    (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (hm : m < K + 1) (v : 𝓛) (ω : Ω) :
    O.Hist m (Function.update l ⟨m, hm⟩ v) a ω ↔
      O.Pre m l a ω ∧ O.L ⟨m, hm⟩ ω = v := by
  simp only [ObsModel.hist_iff, ObsModel.pre_iff]
  constructor
  · rintro ⟨hL, hA⟩
    refine ⟨⟨fun j hj => ?_, hA⟩, ?_⟩
    · have hne : j ≠ ⟨m, hm⟩ := by rintro rfl; exact absurd hj (lt_irrefl m)
      have hLj := hL j (Nat.le_of_lt hj)
      rwa [Function.update_of_ne hne] at hLj
    · have hLm := hL ⟨m, hm⟩ (le_refl m)
      rwa [Function.update_self] at hLm
  · rintro ⟨⟨hL, hA⟩, hmv⟩
    refine ⟨fun j hj => ?_, hA⟩
    by_cases hjlt : j.val < m
    · have hne : j ≠ ⟨m, hm⟩ := by rintro rfl; exact absurd hjlt (lt_irrefl m)
      rw [Function.update_of_ne hne]
      exact hL j hjlt
    · have hjeq : j.val = m := by omega
      have hje : j = ⟨m, hm⟩ := Fin.ext hjeq
      subst hje
      rw [Function.update_self]
      exact hmv

private theorem gf_aux_preh_update {Ω 𝓛 𝓐 : Type*} {K m : ℕ} (O : ObsModel Ω 𝓛 𝓐 K)
    (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (hm : m < K + 1) (v : 𝓛) (ω : Ω) :
    O.Pre (m + 1) (Function.update l ⟨m, hm⟩ v) a ω ↔
      O.Pre m l a ω ∧ O.L ⟨m, hm⟩ ω = v ∧ O.A ⟨m, hm⟩ ω = a ⟨m, hm⟩ := by
  simp only [ObsModel.pre_iff]
  have hvm : (⟨m, hm⟩ : Fin (K + 1)).val = m := rfl
  constructor
  · rintro ⟨hL, hA⟩
    refine ⟨⟨fun j hj => ?_, fun j hj => hA j (by omega)⟩, ?_, ?_⟩
    · have hne : j ≠ ⟨m, hm⟩ := by rintro rfl; exact absurd hj (lt_irrefl m)
      have hLj := hL j (by omega : j.val < m + 1)
      rwa [Function.update_of_ne hne] at hLj
    · have hLm := hL ⟨m, hm⟩ (by omega : (⟨m, hm⟩ : Fin (K + 1)).val < m + 1)
      rwa [Function.update_self] at hLm
    · exact hA ⟨m, hm⟩ (by omega : (⟨m, hm⟩ : Fin (K + 1)).val < m + 1)
  · rintro ⟨⟨hL, hA⟩, hmv, ham⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · by_cases hjlt : j.val < m
      · have hne : j ≠ ⟨m, hm⟩ := by rintro rfl; exact absurd hjlt (lt_irrefl m)
        rw [Function.update_of_ne hne]
        exact hL j hjlt
      · have hjeq : j.val = m := by omega
        have hje : j = ⟨m, hm⟩ := Fin.ext hjeq
        subst hje
        rw [Function.update_self]
        exact hmv
    · by_cases hjlt : j.val < m
      · exact hA j hjlt
      · have hjeq : j.val = m := by omega
        have hje : j = ⟨m, hm⟩ := Fin.ext hjeq
        subst hje
        exact ham

private theorem gf_aux_hist_update_of_lt {Ω 𝓛 𝓐 : Type*} {K m : ℕ} (O : ObsModel Ω 𝓛 𝓐 K)
    (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (hm : m < K + 1) (v : 𝓛)
    {k : ℕ} (hkm : k < m) (ω : Ω) :
    O.Hist k (Function.update l ⟨m, hm⟩ v) a ω ↔ O.Hist k l a ω := by
  simp only [ObsModel.hist_iff]
  refine and_congr_left fun _ => forall₂_congr fun j hj => ?_
  rw [Function.update_of_ne (Fin.ne_of_val_ne (hj.trans_lt hkm).ne)]

private theorem gf_aux_pre_update_of_le {Ω 𝓛 𝓐 : Type*} {K m : ℕ} (O : ObsModel Ω 𝓛 𝓐 K)
    (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (hm : m < K + 1) (v : 𝓛)
    {k : ℕ} (hkm : k ≤ m) (ω : Ω) :
    O.Pre k (Function.update l ⟨m, hm⟩ v) a ω ↔ O.Pre k l a ω := by
  simp only [ObsModel.pre_iff]
  refine and_congr_left fun _ => forall₂_congr fun j hj => ?_
  rw [Function.update_of_ne (Fin.ne_of_val_ne (hj.trans_le hkm).ne)]

private theorem gf_aux_prod_split {K m : ℕ} (hm : m < K + 1) (f : Fin (K + 1) → ℝ) :
    ∏ k ∈ univ.filter (fun k : Fin (K + 1) => k.val < m + 1), f k =
      (∏ k ∈ univ.filter (fun k : Fin (K + 1) => k.val < m), f k) * f ⟨m, hm⟩ := by
  have hvm : (⟨m, hm⟩ : Fin (K + 1)).val = m := rfl
  have hset : univ.filter (fun k : Fin (K + 1) => k.val < m + 1) =
      insert ⟨m, hm⟩ (univ.filter (fun k : Fin (K + 1) => k.val < m)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hk : k.val < m
      · exact Or.inr hk
      · exact Or.inl (Fin.ext (by omega : k.val = m))
    · rintro (rfl | hk)
      · omega
      · omega
  have hnot : (⟨m, hm⟩ : Fin (K + 1)) ∉
      univ.filter (fun k : Fin (K + 1) => k.val < m) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hset, Finset.prod_insert hnot]
  exact mul_comm _ _

open Classical in
private theorem gf_aux_fiber {𝓛 : Type*} {K m : ℕ} [Fintype 𝓛]
    (l : Fin (K + 1) → 𝓛) (hm : m < K + 1) (W : (Fin (K + 1) → 𝓛) → ℝ) :
    ∑ l' ∈ univ.filter (gf_aux_agree m l), W l' =
      ∑ v, ∑ l' ∈ univ.filter (gf_aux_agree (m + 1) (Function.update l ⟨m, hm⟩ v)),
        W l' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (gf_aux_agree m l))
    (g := fun l' => l' ⟨m, hm⟩) (t := univ) (fun i _ => Finset.mem_univ _) W]
  refine Finset.sum_congr rfl fun v _ => ?_
  show (∑ l' ∈ (univ.filter (gf_aux_agree m l)).filter (fun l' => l' ⟨m, hm⟩ = v),
      W l') =
    ∑ l' ∈ univ.filter (gf_aux_agree (m + 1) (Function.update l ⟨m, hm⟩ v)), W l'
  have hset : (univ.filter (gf_aux_agree m l)).filter (fun l' => l' ⟨m, hm⟩ = v) =
      univ.filter (gf_aux_agree (m + 1) (Function.update l ⟨m, hm⟩ v)) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun l' _ => ?_
    show (gf_aux_agree m l l' ∧ l' ⟨m, hm⟩ = v) ↔
      gf_aux_agree (m + 1) (Function.update l ⟨m, hm⟩ v) l'
    simp only [gf_aux_agree]
    constructor
    · rintro ⟨hag, hfm⟩ j hj
      by_cases hjlt : j.val < m
      · have hne : j ≠ ⟨m, hm⟩ := by rintro rfl; exact absurd hjlt (lt_irrefl m)
        rw [hag j hjlt, Function.update_of_ne hne]
      · have hjeq : j.val = m := by omega
        have hje : j = ⟨m, hm⟩ := Fin.ext hjeq
        subst hje
        rw [Function.update_self]
        exact hfm
    · intro hag
      refine ⟨fun j hj => ?_, ?_⟩
      · have hlt : j.val < m + 1 := by omega
        have hne : j ≠ ⟨m, hm⟩ := by rintro rfl; exact absurd hj (lt_irrefl m)
        have hagj := hag j hlt
        rwa [Function.update_of_ne hne] at hagj
      · have hvm : (⟨m, hm⟩ : Fin (K + 1)).val = m := rfl
        have hagm := hag ⟨m, hm⟩ (by omega : (⟨m, hm⟩ : Fin (K + 1)).val < m + 1)
        rwa [Function.update_self] at hagm
  rw [hset]

private theorem gf_aux_sum_zero_of_prob_zero {Ω : Type*} (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω)
    (Z : Ω → ℝ) (s : Finset Ω) (h : prob p s = 0) :
    (∑ ω ∈ s, p ω * Z ω) = 0 := by
  have h0 : ∀ ω ∈ s, p ω = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hp0 ω).1 h
  exact Finset.sum_eq_zero fun ω hω => by rw [h0 ω hω, zero_mul]

open Classical in
private theorem gf_aux_cmean_consistent {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω]
    (M : POModel Ω 𝓛 𝓐 K) (a : Fin (K + 1) → 𝓐)
    (hcons : M.Consistent a) (l : Fin (K + 1) → 𝓛) :
    cmean M.p (M.Ycf a) (univ.filter (M.HistT K l a)) =
      cmean M.p M.Y (univ.filter (M.HistT K l a)) := by
  unfold cmean
  congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ObsModel.histT_iff] at hω
  by_cases hp : M.p ω = 0
  · rw [hp, zero_mul, zero_mul]
  · have hY : M.Ycf a ω = M.Y ω := by
      apply hcons ω hp
      intro k
      have hkK : k.val ≤ K := by have h := k.isLt; omega
      exact hω.2 k hkK
    rw [hY]

open Classical in
private theorem gf_aux_induct {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω] [Fintype 𝓛]
    (M : POModel Ω 𝓛 𝓐 K) (a : Fin (K + 1) → 𝓐)
    (hp0 : ∀ ω, 0 ≤ M.p ω) (hpos : M.Positive a) (hexch : M.MeanSeqExch a)
    (m : ℕ) (hmle : m ≤ K + 1) (l : Fin (K + 1) → 𝓛) :
    prob M.p (univ.filter (M.Pre m l a)) *
        ∑ l' ∈ univ.filter (gf_aux_agree m l), gf_aux_weight M a l' =
      (∑ ω ∈ univ.filter (M.Pre m l a), M.p ω * M.Ycf a ω) *
        ∏ k ∈ univ.filter (fun k : Fin (K + 1) => k.val < m), M.condL a l k := by
  induction hmle using Nat.decreasingInduction generalizing l with
  | self =>
    have hag : univ.filter (gf_aux_agree (K + 1) l) = {l} := by
      ext l'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        gf_aux_agree]
      exact ⟨fun h => funext fun j => h j j.isLt, fun h j _ => congrFun h j⟩
    have hpre : univ.filter (M.Pre (K + 1) l a) = univ.filter (M.HistT K l a) :=
      Finset.filter_congr fun ω _ => gf_aux_pre_succ _ l a ω
    have hprod : univ.filter (fun k : Fin (K + 1) => k.val < K + 1) = univ :=
      Finset.filter_true_of_mem fun k _ => k.isLt
    rw [hag, hpre, hprod, Finset.sum_singleton]
    simp only [gf_aux_weight, cmean]
    by_cases hP : prob M.p (univ.filter (M.HistT K l a)) = 0
    · have hS := gf_aux_sum_zero_of_prob_zero M.p hp0 (M.Ycf a) _ hP
      rw [hP, hS, zero_mul, zero_mul]
    · rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hP]
  | of_succ m hm ih =>
    by_cases hPE : prob M.p (univ.filter (M.Pre m l a)) = 0
    · have hSE := gf_aux_sum_zero_of_prob_zero M.p hp0 (M.Ycf a) _ hPE
      rw [hPE, hSE, zero_mul, zero_mul]
    have hH : ∀ v, univ.filter (M.Hist m (Function.update l ⟨m, hm⟩ v) a) =
        univ.filter (fun ω => M.Pre m l a ω ∧ M.L ⟨m, hm⟩ ω = v) := fun v =>
      Finset.filter_congr fun ω _ => gf_aux_hist_update _ l a hm v ω
    have hT : ∀ v, univ.filter (M.HistT m (Function.update l ⟨m, hm⟩ v) a) =
        univ.filter (fun ω => M.Pre m l a ω ∧ M.L ⟨m, hm⟩ ω = v ∧
          M.A ⟨m, hm⟩ ω = a ⟨m, hm⟩) := fun v =>
      Finset.filter_congr fun ω _ =>
        (gf_aux_pre_succ _ _ a ω).symm.trans (gf_aux_preh_update _ l a hm v ω)
    have hposE : ∀ v, prob M.p (univ.filter fun ω => M.Pre m l a ω ∧ M.L ⟨m, hm⟩ ω = v) ≠ 0 →
        prob M.p (univ.filter fun ω => M.Pre m l a ω ∧ M.L ⟨m, hm⟩ ω = v ∧
          M.A ⟨m, hm⟩ ω = a ⟨m, hm⟩) ≠ 0 := fun v => by
      rw [← hH v, ← hT v]
      exact hpos ⟨m, hm⟩ _
    rw [gf_aux_fiber l hm, Finset.mul_sum, sum_filter_mul_eq_sum hp0 (M.Pre m l a) (M.L ⟨m, hm⟩)
      (M.A ⟨m, hm⟩) (a ⟨m, hm⟩) (M.Ycf a) hposE fun v => by
        rw [← hH v, ← hT v]
        exact hexch ⟨m, hm⟩ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hP1 : prob M.p (univ.filter fun ω => M.Pre m l a ω ∧ M.L ⟨m, hm⟩ ω = v ∧
        M.A ⟨m, hm⟩ ω = a ⟨m, hm⟩) = 0
    · have hPH : prob M.p (univ.filter fun ω => M.Pre m l a ω ∧ M.L ⟨m, hm⟩ ω = v) = 0 :=
        not_not.1 fun hne => hposE v hne hP1
      rw [hPH, zero_mul, zero_mul, Finset.sum_eq_zero, mul_zero]
      intro l' hl'
      have hl : ∀ j : Fin (K + 1), j.val < m + 1 → l' j = Function.update l ⟨m, hm⟩ v j :=
        (Finset.mem_filter.1 hl').2
      have hset : univ.filter (M.Hist m l' a) =
          univ.filter (M.Hist m (Function.update l ⟨m, hm⟩ v) a) :=
        Finset.filter_congr fun ω _ => and_congr_left fun _ => forall₂_congr fun j hj => by
          rw [hl j (Nat.lt_succ_of_le hj)]
      have hfactor : M.condL a l' m = 0 := by rw [ObsModel.condL, hset, hH v, hPH, zero_div]
      rw [gf_aux_weight, Finset.prod_eq_zero (Finset.mem_univ (⟨m, hm⟩ : Fin (K + 1))) hfactor,
        mul_zero]
    · have hprod : ∏ k ∈ univ.filter (fun k : Fin (K + 1) => k.val < m + 1),
          M.condL a (Function.update l ⟨m, hm⟩ v) k =
          (∏ k ∈ univ.filter (fun k : Fin (K + 1) => k.val < m), M.condL a l k) *
          (prob M.p (univ.filter fun ω => M.Pre m l a ω ∧ M.L ⟨m, hm⟩ ω = v) /
            prob M.p (univ.filter (M.Pre m l a))) := by
        rw [gf_aux_prod_split hm]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hk : k.val < m := (Finset.mem_filter.1 hk).2
          simp only [ObsModel.condL, gf_aux_hist_update_of_lt _ l a hm v hk,
            gf_aux_pre_update_of_le _ l a hm v hk.le]
        · simp only [ObsModel.condL, hH v, gf_aux_pre_update_of_le _ l a hm v le_rfl]
      have hIH := ih (Function.update l ⟨m, hm⟩ v)
      simp only [hprod, gf_aux_preh_update] at hIH
      rw [cmean]
      field_simp at hIH ⊢
      linear_combination hIH

open Classical in
/-- The g-formula without normalized weights, on a finite population with finitely many covariate
values: for nonnegative weights `p`, under consistency, sequential positivity along the plan `ā` and
the mean form of static sequential exchangeability for `Y^ā`, the sum `∑_ω p ω Y^ā(ω)` is `P(Ω)`
times the g-formula of `ā`. -/
private theorem gf_aux_expectation {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω] [Fintype 𝓛]
    (M : POModel Ω 𝓛 𝓐 K) (a : Fin (K + 1) → 𝓐)
    (hp0 : ∀ ω, 0 ≤ M.p ω)
    (hcons : M.Consistent a) (hpos : M.Positive a) (hexch : M.MeanSeqExch a) :
    expectation M.p (M.Ycf a) = prob M.p univ * M.gFormula a := by
  rcases isEmpty_or_nonempty 𝓛 with hE | ⟨⟨lstar⟩⟩
  · have hO : IsEmpty Ω := ⟨fun ω => hE.false (M.L 0 ω)⟩
    simp [expectation, prob]
  · have hP0 := gf_aux_induct M a hp0 hpos hexch 0 (Nat.zero_le _) (fun _ => lstar)
    have hpre0 : univ.filter (M.Pre 0 (fun _ : Fin (K + 1) => lstar) a) = univ :=
      Finset.filter_true_of_mem fun ω _ =>
        ⟨fun j hj => absurd hj j.val.not_lt_zero, fun j hj => absurd hj j.val.not_lt_zero⟩
    have hagree0 : univ.filter (gf_aux_agree 0 (fun _ : Fin (K + 1) => lstar)) = univ :=
      Finset.filter_true_of_mem fun l' _ j hj => absurd hj j.val.not_lt_zero
    have hprod0 : univ.filter (fun k : Fin (K + 1) => k.val < 0) = ∅ :=
      Finset.filter_false_of_mem fun k _ => k.val.not_lt_zero
    rw [hpre0, hagree0, hprod0, Finset.prod_empty, mul_one] at hP0
    rw [expectation, ← hP0, ObsModel.gFormula]
    simp only [gf_aux_weight, gf_aux_cmean_consistent M a hcons]

/-- **Milestone 2: the g-formula for `K + 1` time points** (Hernán and Robins, *What If*,
§21.1, p. 274). Under consistency, sequential positivity along the plan and static sequential
exchangeability for `Y^ā`, the counterfactual mean `E[Y^ā]` is the g-formula of `ā`. The proof
is an induction whose step is `sum_filter_mul_eq_sum`; iterating the two-period case instead
would merge treatments and drop the intermediate exchangeability conditions. -/
theorem expectation_Ycf_eq_gFormula [Fintype Ω] [Fintype 𝓛] (M : POModel Ω 𝓛 𝓐 K)
    (a : Fin (K + 1) → 𝓐) (hp0 : ∀ ω, 0 ≤ M.p ω) (hp1 : ∑ ω, M.p ω = 1)
    (hcons : M.Consistent a) (hpos : M.Positive a) (hexch : M.SeqExch a) :
    expectation M.p (M.Ycf a) = M.gFormula a := by
  rw [gf_aux_expectation M a hp0 hcons hpos (hexch.meanSeqExch hp0), prob_univ hp1, one_mul]

/-- The g-formula for `K + 1` time points under the mean form of static sequential
exchangeability (`POModel.MeanSeqExch`), which `POModel.SeqExch` implies for nonnegative
weights. -/
theorem expectation_Ycf_eq_gFormula_of_mean [Fintype Ω] [Fintype 𝓛] (M : POModel Ω 𝓛 𝓐 K)
    (a : Fin (K + 1) → 𝓐) (hp0 : ∀ ω, 0 ≤ M.p ω) (hp1 : ∑ ω, M.p ω = 1)
    (hcons : M.Consistent a) (hpos : M.Positive a) (hexch : M.MeanSeqExch a) :
    expectation M.p (M.Ycf a) = M.gFormula a := by
  rw [gf_aux_expectation M a hp0 hcons hpos hexch, prob_univ hp1, one_mul]

/-- For `K = 1` the g-formula is the two-period display of `expectation_Ycf_eq_two_period`,
with the factor of time `0` written as `P(L₀ = l₀) / P(Ω)` (no normalization is assumed). -/
theorem gFormula_one [Fintype Ω] [Fintype 𝓛] [DecidableEq 𝓛] [DecidableEq 𝓐]
    (O : ObsModel Ω 𝓛 𝓐 1) (a : Fin 2 → 𝓐) :
    O.gFormula a =
      ∑ l₀ : 𝓛, ∑ l₁ : 𝓛,
        cmean O.p O.Y
            (univ.filter fun ω => O.L 0 ω = l₀ ∧ O.A 0 ω = a 0 ∧ O.L 1 ω = l₁ ∧ O.A 1 ω = a 1) *
          (prob O.p (univ.filter fun ω => O.L 0 ω = l₀ ∧ O.A 0 ω = a 0 ∧ O.L 1 ω = l₁) /
            prob O.p (univ.filter fun ω => O.L 0 ω = l₀ ∧ O.A 0 ω = a 0)) *
          (prob O.p (univ.filter fun ω => O.L 0 ω = l₀) / prob O.p univ) := by
  classical
  rw [ObsModel.gFormula, sum_snoc, sum_snoc, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun l₀ _ => Finset.sum_congr rfl fun l₁ _ => ?_
  set l : Fin (1 + 1) → 𝓛 :=
    Fin.snoc (n := 1) (Fin.snoc (n := 0) (default : Fin 0 → 𝓛) l₀) l₁ with hl
  have e0 : (0 : Fin (1 + 1)) = Fin.castSucc (0 : Fin 1) := Fin.ext (by decide)
  have e0' : (0 : Fin 1) = Fin.last 0 := Fin.ext (by decide)
  have eS : (0 : Fin 1).succ = Fin.last 1 := Fin.ext (by decide)
  have hl0 : l 0 = l₀ := by rw [hl, e0, Fin.snoc_castSucc, e0', Fin.snoc_last]
  have hlS : l ((0 : Fin 1).succ) = l₁ := by rw [hl, eS, Fin.snoc_last]
  have hprod : ∏ k : Fin (1 + 1), O.condL a l k =
      O.condL a l ↑(0 : Fin (1 + 1)) * O.condL a l (0 : Fin 1).succ := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_one]
  rw [hprod]
  unfold ObsModel.condL
  have eT : univ.filter (O.HistT 1 l a) =
      univ.filter (fun ω => O.L 0 ω = l₀ ∧ O.A 0 ω = a 0 ∧ O.L 1 ω = l₁ ∧
        O.A 1 ω = a 1) := by
    refine Finset.filter_congr fun ω _ => ?_
    simp only [ObsModel.histT_iff, Fin.forall_fin_succ]
    rw [hl0, hlS]
    have t0 : (0 : Fin (1 + 1)).val ≤ 1 := by decide
    have tS : ((0 : Fin 1).succ).val ≤ 1 := by decide
    simp only [t0, tS, true_imp_iff, Fin.forall_fin_zero]
    constructor
    · rintro ⟨⟨hL0, hLS, -⟩, ⟨hA0, hAS, -⟩⟩
      exact ⟨hL0, hA0, hLS, hAS⟩
    · rintro ⟨hL0, hA0, hLS, hAS⟩
      exact ⟨⟨hL0, hLS, trivial⟩, ⟨hA0, hAS, trivial⟩⟩
  have eH1 : univ.filter (O.Hist ↑((0 : Fin 1).succ) l a) =
      univ.filter (fun ω => O.L 0 ω = l₀ ∧ O.A 0 ω = a 0 ∧ O.L 1 ω = l₁) := by
    refine Finset.filter_congr fun ω _ => ?_
    simp only [ObsModel.hist_iff, Fin.forall_fin_succ]
    rw [hl0, hlS]
    have u0 : (0 : Fin (1 + 1)).val ≤ ↑((0 : Fin 1).succ) := by decide
    have uS : ((0 : Fin 1).succ).val ≤ ↑((0 : Fin 1).succ) := by decide
    have v0 : (0 : Fin (1 + 1)).val < ↑((0 : Fin 1).succ) := by decide
    have vS : ¬ ((0 : Fin 1).succ).val < ↑((0 : Fin 1).succ) := by decide
    simp only [u0, uS, v0, vS, true_imp_iff, false_imp_iff, Fin.forall_fin_zero]
    constructor
    · rintro ⟨⟨hL0, hLS, -⟩, ⟨hA0, -, -⟩⟩
      exact ⟨hL0, hA0, hLS⟩
    · rintro ⟨hL0, hA0, hLS⟩
      exact ⟨⟨hL0, hLS, trivial⟩, ⟨hA0, trivial, trivial⟩⟩
  have eP1 : univ.filter (O.Pre ↑((0 : Fin 1).succ) l a) =
      univ.filter (fun ω => O.L 0 ω = l₀ ∧ O.A 0 ω = a 0) := by
    refine Finset.filter_congr fun ω _ => ?_
    simp only [ObsModel.pre_iff, Fin.forall_fin_succ]
    rw [hl0, hlS]
    have v0 : (0 : Fin (1 + 1)).val < ↑((0 : Fin 1).succ) := by decide
    have vS : ¬ ((0 : Fin 1).succ).val < ↑((0 : Fin 1).succ) := by decide
    simp only [v0, vS, true_imp_iff, false_imp_iff, Fin.forall_fin_zero]
    constructor
    · rintro ⟨⟨hL0, -, -⟩, ⟨hA0, -, -⟩⟩
      exact ⟨hL0, hA0⟩
    · rintro ⟨hL0, hA0⟩
      exact ⟨⟨hL0, trivial, trivial⟩, ⟨hA0, trivial, trivial⟩⟩
  have eH0 : univ.filter (O.Hist ↑(0 : Fin (1 + 1)) l a) =
      univ.filter (fun ω => O.L 0 ω = l₀) := by
    refine Finset.filter_congr fun ω _ => ?_
    simp only [ObsModel.hist_iff, Fin.forall_fin_succ]
    rw [hl0, hlS]
    have w0 : (0 : Fin (1 + 1)).val ≤ ↑(0 : Fin (1 + 1)) := by decide
    have wS : ¬ ((0 : Fin 1).succ).val ≤ ↑(0 : Fin (1 + 1)) := by decide
    have w0lt : ¬ (0 : Fin (1 + 1)).val < ↑(0 : Fin (1 + 1)) := by decide
    have wSlt : ¬ ((0 : Fin 1).succ).val < ↑(0 : Fin (1 + 1)) := by decide
    simp only [w0, wS, w0lt, wSlt, true_imp_iff, false_imp_iff, Fin.forall_fin_zero]
    constructor
    · rintro ⟨⟨hL0, -, -⟩, ⟨-, -, -⟩⟩
      exact hL0
    · intro hL0
      exact ⟨⟨hL0, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩
  have eP0 : univ.filter (O.Pre ↑(0 : Fin (1 + 1)) l a) = univ := by
    apply Finset.filter_true_of_mem
    intro ω _
    have hz : (↑(0 : Fin (1 + 1)) : ℕ) = 0 := by decide
    simp only [ObsModel.pre_iff]
    rw [hz]
    exact ⟨fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  rw [eT, eH1, eP1, eH0, eP0]
  ring

/-- **Milestone 1: the g-formula for two time points** (Hernán and Robins, *What If*, §21.1,
p. 272, here with a baseline covariate `L₀`; the book's display is the case of a constant
`L₀`). Under consistency, positivity and static sequential exchangeability for the plan
`(a₀, a₁)`, `E[Y^{a₀,a₁}] = ∑_{l₀, l₁} E[Y | l₀, a₀, l₁, a₁] P(L₁ = l₁ | l₀, a₀) P(L₀ = l₀)`. -/
theorem expectation_Ycf_eq_two_period [Fintype Ω] [Fintype 𝓛] [DecidableEq 𝓛] [DecidableEq 𝓐]
    (M : POModel Ω 𝓛 𝓐 1) (a : Fin 2 → 𝓐) (hp0 : ∀ ω, 0 ≤ M.p ω)
    (hcons : M.Consistent a) (hpos : M.Positive a) (hexch : M.SeqExch a) :
    expectation M.p (M.Ycf a) =
      ∑ l₀ : 𝓛, ∑ l₁ : 𝓛,
        cmean M.p M.Y
            (univ.filter fun ω => M.L 0 ω = l₀ ∧ M.A 0 ω = a 0 ∧ M.L 1 ω = l₁ ∧ M.A 1 ω = a 1) *
          (prob M.p (univ.filter fun ω => M.L 0 ω = l₀ ∧ M.A 0 ω = a 0 ∧ M.L 1 ω = l₁) /
            prob M.p (univ.filter fun ω => M.L 0 ω = l₀ ∧ M.A 0 ω = a 0)) *
          prob M.p (univ.filter fun ω => M.L 0 ω = l₀) := by
  rw [gf_aux_expectation M a hp0 hcons hpos (hexch.meanSeqExch hp0), gFormula_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  by_cases hP : prob M.p univ = 0
  · have hP0 : prob M.p (univ.filter fun ω => M.L 0 ω = l₀) = 0 :=
      le_antisymm (hP ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun ω _ _ => hp0 ω) (prob_nonneg hp0 _)
    rw [hP, hP0, zero_mul, mul_zero]
  · rw [mul_left_comm, mul_div_cancel₀ _ hP]

/-! ### The observed joint law and its cell moments -/

namespace ObsModel

open Classical in
/-- The **observed joint law**: the pushforward of the study weights to covariate
histories, treatment histories and outcomes. `observedLaw l a y` is the probability of
the cell `{L̄ = l, Ā = a, Y = y}`. -/
noncomputable def observedLaw {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω] (O : ObsModel Ω 𝓛 𝓐 K)
    (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (y : ℝ) : ℝ :=
  prob O.p (univ.filter (fun ω => (∀ j : Fin (K + 1), O.L j ω = l j) ∧
    (∀ j : Fin (K + 1), O.A j ω = a j) ∧ O.Y ω = y))

open Classical in
/-- The **cell moments** of the observed law: for each covariate history `l` and treatment
history `a`, the probability of the cell `{L̄ = l, Ā = a}` and its `Y`-weighted mass
`∑_{ω ∈ cell} p ω * Y ω`. This is a summary of `observedLaw`, not the law itself:
different outcome distributions on one cell can share the same two components. The
g-formula consumes only these moments (`gFormula_eq_gFormulaOfMoments`), and the law
determines them (`cellMoments_eq_of_observedLaw_eq`). -/
noncomputable def cellMoments {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω] (O : ObsModel Ω 𝓛 𝓐 K)
    (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) : ℝ × ℝ :=
  (prob O.p (univ.filter (O.HistT K l a)),
    ∑ ω ∈ univ.filter (O.HistT K l a), O.p ω * O.Y ω)

open Classical in
/-- For a study on a finite population, let `s` be a finite set of reals containing every value of
the outcome `Y`, and `g` a real function. Then the sum of `p ω g(Y ω)` over the cell
`{L̄ = l, Ā = a}` is the sum over `y ∈ s` of `g y` times the observed law at `(l, a, y)`. -/
private theorem gf_aux_sum_histT_eq_sum_observedLaw {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω]
    (O : ObsModel Ω 𝓛 𝓐 K) (l : Fin (K + 1) → 𝓛) (a : Fin (K + 1) → 𝓐) (g : ℝ → ℝ)
    {s : Finset ℝ} (hs : ∀ ω, O.Y ω ∈ s) :
    ∑ ω ∈ univ.filter (O.HistT K l a), O.p ω * g (O.Y ω) = ∑ y ∈ s, g y * O.observedLaw l a y := by
  rw [gf_aux_sum_mul_comp_eq_sum O.p O.Y g _ hs]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [observedLaw]
  congr 2
  refine Finset.filter_congr fun ω _ => ?_
  simp only [O.histT_iff, fun j : Fin (K + 1) => Nat.le_of_lt_succ j.isLt, true_imp_iff, and_assoc]

/-- **The observed law determines the cell moments**: two studies on the same sample space
with the same `observedLaw` have the same `cellMoments`. Each cell mass is the sum of
the law over the outcome values in the cell, and each weighted mass is the
corresponding first-moment sum. -/
theorem cellMoments_eq_of_observedLaw_eq {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω]
    {O₁ O₂ : ObsModel Ω 𝓛 𝓐 K} (h : O₁.observedLaw = O₂.observedLaw) :
    O₁.cellMoments = O₂.cellMoments := by
  classical
  funext l a
  have key : ∀ g : ℝ → ℝ, ∑ ω ∈ univ.filter (O₁.HistT K l a), O₁.p ω * g (O₁.Y ω) =
      ∑ ω ∈ univ.filter (O₂.HistT K l a), O₂.p ω * g (O₂.Y ω) := fun g => by
    rw [gf_aux_sum_histT_eq_sum_observedLaw O₁ l a g (s := univ.image O₁.Y ∪ univ.image O₂.Y)
        (by simp), gf_aux_sum_histT_eq_sum_observedLaw O₂ l a g
        (s := univ.image O₁.Y ∪ univ.image O₂.Y) (by simp), h]
  exact Prod.ext (by simpa [cellMoments, prob] using key fun _ => 1) (key id)

open Classical in
private theorem gf_aux_prob_cell_eq_sum_cellMoments {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω] [Fintype 𝓛]
    [Fintype 𝓐] (O : ObsModel Ω 𝓛 𝓐 K) (k : ℕ) (l : Fin (K + 1) → 𝓛)
    (a : Fin (K + 1) → 𝓐) (BL : ℕ → Prop) [DecidablePred BL] (cell : Ω → Prop)
    (hcell : ∀ ω, cell ω ↔ (∀ j : Fin (K + 1), BL j.val → O.L j ω = l j) ∧
      ∀ j : Fin (K + 1), j.val < k → O.A j ω = a j) :
    prob O.p (univ.filter cell) =
      ∑ l' ∈ univ.filter (fun l' : Fin (K + 1) → 𝓛 => ∀ j : Fin (K + 1), BL j.val → l' j = l j),
        ∑ a' ∈ univ.filter (fun a' : Fin (K + 1) → 𝓐 => ∀ j : Fin (K + 1), j.val < k → a' j = a j),
          (O.cellMoments l' a').1 := by
  set F : Ω → ((Fin (K + 1) → 𝓛) × (Fin (K + 1) → 𝓐)) :=
    fun ω => ((fun j => O.L j ω), (fun j => O.A j ω)) with hF
  have hK : ∀ j : Fin (K + 1), j.val ≤ K := by
    intro j
    have h := j.2
    omega
  have hchar : ∀ (ω : Ω) (lq : Fin (K + 1) → 𝓛) (aq : Fin (K + 1) → 𝓐),
      (F ω = (lq, aq) ↔ (∀ j, O.L j ω = lq j) ∧ ∀ j, O.A j ω = aq j) := by
    intro ω lq aq
    simp only [hF, Prod.mk.injEq, funext_iff]
  have hmaps : ∀ ω ∈ univ.filter cell,
      F ω ∈ (univ.filter (fun l' : Fin (K + 1) → 𝓛 => ∀ j : Fin (K + 1), BL j.val → l' j = l j)) ×ˢ
        (univ.filter (fun a' : Fin (K + 1) → 𝓐 => ∀ j : Fin (K + 1), j.val < k → a' j = a j)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [hcell ω] at hω
    rw [Finset.mem_product]
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hω
  have hfiber : ∀ (lq : Fin (K + 1) → 𝓛) (aq : Fin (K + 1) → 𝓐),
      (∀ j : Fin (K + 1), BL j.val → lq j = l j) →
      (∀ j : Fin (K + 1), j.val < k → aq j = a j) →
      (univ.filter cell).filter (fun ω => F ω = (lq, aq)) =
        univ.filter (O.HistT K lq aq) := by
    intro lq aq hlag haag
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hchar ω lq aq, hcell ω, O.histT_iff]
    constructor
    · rintro ⟨⟨hHL, hHA⟩, hFL, hFA⟩
      exact ⟨fun j _ => hFL j, fun j _ => hFA j⟩
    · rintro ⟨hTL, hTA⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro j hjk
        rw [hTL j (hK j), hlag j hjk]
      · intro j hjk
        rw [hTA j (hK j), haag j hjk]
      · intro j
        exact hTL j (hK j)
      · intro j
        exact hTA j (hK j)
  show (∑ ω ∈ univ.filter cell, O.p ω) =
      ∑ l' ∈ univ.filter (fun l' : Fin (K + 1) → 𝓛 => ∀ j : Fin (K + 1), BL j.val → l' j = l j),
        ∑ a' ∈ univ.filter (fun a' : Fin (K + 1) → 𝓐 => ∀ j : Fin (K + 1), j.val < k → a' j = a j),
          (O.cellMoments l' a').1
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter cell) (g := F)
    (t := (univ.filter (fun l' : Fin (K + 1) → 𝓛 => ∀ j : Fin (K + 1), BL j.val → l' j = l j)) ×ˢ
      (univ.filter (fun a' : Fin (K + 1) → 𝓐 => ∀ j : Fin (K + 1), j.val < k → a' j = a j)))
    hmaps (fun ω => O.p ω)]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun lq hlq => Finset.sum_congr rfl fun aq haq => ?_
  show (∑ ω ∈ (univ.filter cell).filter (fun ω => F ω = (lq, aq)), O.p ω) =
    (O.cellMoments lq aq).1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlq haq
  have hfin : (O.cellMoments lq aq).1 = ∑ ω ∈ univ.filter (O.HistT K lq aq), O.p ω := rfl
  rw [hfiber lq aq hlq haq, hfin]

open Classical in
/-- The probability of the history event `{L̄_k = l̄_k, Ā_{k-1} = ā_{k-1}}` is the sum of the
cell masses of `cellMoments` over the full histories extending it. -/
theorem prob_hist_eq_sum_cellMoments {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω] [Fintype 𝓛]
    [Fintype 𝓐] (O : ObsModel Ω 𝓛 𝓐 K) (k : ℕ) (l : Fin (K + 1) → 𝓛)
    (a : Fin (K + 1) → 𝓐) :
    prob O.p (univ.filter (O.Hist k l a)) =
      ∑ l' ∈ univ.filter (fun l' : Fin (K + 1) → 𝓛 => ∀ j : Fin (K + 1), j.val ≤ k → l' j = l j),
        ∑ a' ∈ univ.filter (fun a' : Fin (K + 1) → 𝓐 => ∀ j : Fin (K + 1), j.val < k → a' j = a j),
          (O.cellMoments l' a').1 := by
  exact gf_aux_prob_cell_eq_sum_cellMoments O k l a (fun n => n ≤ k) (O.Hist k l a)
    (fun ω => O.hist_iff k l a ω)

open Classical in
/-- The probability of the history event `{L̄_{k-1} = l̄_{k-1}, Ā_{k-1} = ā_{k-1}}` is the sum
of the cell masses of `cellMoments` over the full histories extending it. -/
theorem prob_pre_eq_sum_cellMoments {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω] [Fintype 𝓛]
    [Fintype 𝓐] (O : ObsModel Ω 𝓛 𝓐 K) (k : ℕ) (l : Fin (K + 1) → 𝓛)
    (a : Fin (K + 1) → 𝓐) :
    prob O.p (univ.filter (O.Pre k l a)) =
      ∑ l' ∈ univ.filter (fun l' : Fin (K + 1) → 𝓛 => ∀ j : Fin (K + 1), j.val < k → l' j = l j),
        ∑ a' ∈ univ.filter (fun a' : Fin (K + 1) → 𝓐 => ∀ j : Fin (K + 1), j.val < k → a' j = a j),
          (O.cellMoments l' a').1 := by
  exact gf_aux_prob_cell_eq_sum_cellMoments O k l a (fun n => n < k) (O.Pre k l a)
    (fun ω => O.pre_iff k l a ω)

end ObsModel

open Classical in
/-- The g-formula as a function of the cell moments alone: the display of `ObsModel.gFormula`
with every cell probability and conditional mean read from the moments `q` instead of
from a study. -/
noncomputable def gFormulaOfMoments {𝓛 𝓐 : Type*} {K : ℕ} [Fintype 𝓛] [Fintype 𝓐]
    (q : (Fin (K + 1) → 𝓛) → (Fin (K + 1) → 𝓐) → ℝ × ℝ) (a : Fin (K + 1) → 𝓐) : ℝ :=
  ∑ l : Fin (K + 1) → 𝓛, ((q l a).2 / (q l a).1) * ∏ k : Fin (K + 1),
    (∑ l' ∈ univ.filter (fun l' : Fin (K + 1) → 𝓛 => ∀ j : Fin (K + 1), j.val ≤ k.val → l' j = l j),
        ∑ a' ∈ univ.filter (fun a' : Fin (K + 1) → 𝓐 =>
          ∀ j : Fin (K + 1), j.val < k.val → a' j = a j),
          (q l' a').1) /
    (∑ l' ∈ univ.filter (fun l' : Fin (K + 1) → 𝓛 => ∀ j : Fin (K + 1), j.val < k.val → l' j = l j),
        ∑ a' ∈ univ.filter (fun a' : Fin (K + 1) → 𝓐 =>
          ∀ j : Fin (K + 1), j.val < k.val → a' j = a j),
          (q l' a').1)

/-- **The g-formula factors through the cell moments**: `O.gFormula a` depends on the study
only through `O.cellMoments`, and hence, by `ObsModel.cellMoments_eq_of_observedLaw_eq`,
only through the observed joint law. -/
theorem ObsModel.gFormula_eq_gFormulaOfMoments {Ω 𝓛 𝓐 : Type*} {K : ℕ} [Fintype Ω] [Fintype 𝓛]
    [Fintype 𝓐] (O : ObsModel Ω 𝓛 𝓐 K) (a : Fin (K + 1) → 𝓐) :
    O.gFormula a = gFormulaOfMoments O.cellMoments a := by
  unfold ObsModel.gFormula gFormulaOfMoments
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun k _ => by
    have hk : (↑k : ℕ) = k.val := rfl
    unfold ObsModel.condL
    rw [hk, ObsModel.prob_hist_eq_sum_cellMoments, ObsModel.prob_pre_eq_sum_cellMoments]

/-- **Identification of `E[Y^ā]`**: on the class of models with nonnegative weights summing to
`1` that satisfy consistency, positivity and static sequential exchangeability for the plan
`ā`, the counterfactual mean is a function of the observed joint law (`ObsModel.observedLaw`)
(`IdentifiedOn`, Pearl 2009, Definition 3.2.3), namely the g-formula, which factors through
the cell moments of that law (`gFormulaOfMoments`). -/
theorem identifiedOn_expectation_Ycf [Fintype Ω] [Finite 𝓛] [Finite 𝓐] (a : Fin (K + 1) → 𝓐) :
    IdentifiedOn {M : POModel Ω 𝓛 𝓐 K | (∀ ω, 0 ≤ M.p ω) ∧ ∑ ω, M.p ω = 1 ∧ M.Consistent a ∧
        M.Positive a ∧ M.SeqExch a}
      (fun M => M.toObsModel.observedLaw) (fun M => expectation M.p (M.Ycf a)) := by
  intro M hM M1 hM1 h
  have := Fintype.ofFinite 𝓛
  have := Fintype.ofFinite 𝓐
  have hcell : M.toObsModel.cellMoments = M1.toObsModel.cellMoments :=
    ObsModel.cellMoments_eq_of_observedLaw_eq h
  have e1 := expectation_Ycf_eq_gFormula M a hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2
  have e2 := expectation_Ycf_eq_gFormula M1 a hM1.1 hM1.2.1 hM1.2.2.1 hM1.2.2.2.1 hM1.2.2.2.2
  have g1 := ObsModel.gFormula_eq_gFormulaOfMoments M.toObsModel a
  have g2 := ObsModel.gFormula_eq_gFormulaOfMoments M1.toObsModel a
  show expectation M.p (M.Ycf a) = expectation M1.p (M1.Ycf a)
  rw [e1, e2, g1, g2, hcell]

/-! ### Positivity cannot be dropped -/

/-- The static plan "always treat" for two time points. -/
def tt : Fin 2 → Bool := fun _ => true

/-- The positivity counterexample on `Ω = A₀ × L₁ × A₁` (Booleans), with `L₀` constant:
`A₀ ~ Bern(1/2)`; `L₁ ~ Bern(1/2)` independent of `A₀`; `A₁ = L₁` when `A₀ = 1` and
`A₁ ~ Bern(1/2)` otherwise; `Y = 1`. Under the plan `(1, 1)` the counterfactual outcome is `c`
on `{L₁ = 0}`, the stratum in which nobody follows the plan, and `1` elsewhere; the null points
with `Ā = (1, 1)` and `L₁ = 0` are excluded so that consistency also holds pointwise. Every
other plan has counterfactual outcome `1`. -/
noncomputable def cxModel (c : ℝ) : POModel (Bool × Bool × Bool) Bool Bool 1 where
  p ω := if ω.1 then (if ω.2.2 = ω.2.1 then 1 / 4 else 0) else 1 / 8
  L k ω := if k = 0 then false else ω.2.1
  A k ω := if k = 0 then ω.1 else ω.2.2
  Y _ := 1
  Ycf a ω := if a = tt ∧ ω.2.1 = false ∧ ¬(ω.1 = true ∧ ω.2.2 = true) then c else 1

/-- The observed part of the counterexample does not depend on `c`. -/
theorem cxModel_toObsModel (c c' : ℝ) : (cxModel c).toObsModel = (cxModel c').toObsModel := rfl

theorem cxModel_nonneg (c : ℝ) : ∀ ω, 0 ≤ (cxModel c).p ω := by
  rintro ⟨a0, l1, a1⟩
  cases a0 <;> cases l1 <;> cases a1 <;> norm_num [cxModel]

theorem cxModel_sum (c : ℝ) : ∑ ω, (cxModel c).p ω = 1 := by
  simp [cxModel, Fintype.sum_prod_type]
  norm_num

/-- The counterfactual mean under "always treat" is `1 / 2 + c / 2`. -/
theorem cxModel_expectation (c : ℝ) :
    expectation (cxModel c).p ((cxModel c).Ycf tt) = 1 / 2 + c / 2 := by
  simp [expectation, cxModel, Fintype.sum_prod_type]
  ring

theorem cxModel_consistent (c : ℝ) (a : Fin 2 → Bool) : (cxModel c).Consistent a := by
  rintro ⟨a0, l1, a1⟩ hp hA
  have h0 := hA 0
  have h1 := hA 1
  cases a0 <;> cases l1 <;> cases a1 <;> simp_all [cxModel, tt, funext_iff, Fin.forall_fin_two]

/-- Positivity fails at time `1` on the history `A₀ = 1, L₁ = 0`. -/
theorem cxModel_not_positive (c : ℝ) : ¬ (cxModel c).Positive tt := by
  intro h
  have := h 1 (fun _ => false)
  apply this
  · simp [prob, cxModel, Fintype.sum_prod_type, Finset.sum_filter, Fin.forall_fin_two, tt]
  · simp [prob, cxModel, Fintype.sum_prod_type, Finset.sum_filter, Fin.forall_fin_two, tt]

theorem cxModel_seqExch (c : ℝ) : (cxModel c).SeqExch tt := by
  intro k l y b
  fin_cases k <;> cases h0 : l 0 <;> cases h1 : l 1 <;> cases b <;>
    simp [prob, cxModel, Fintype.sum_prod_type, Finset.sum_filter, Fin.forall_fin_two, tt, h0,
      h1] <;>
    by_cases hy1 : (1 : ℝ) = y <;> by_cases hyc : c = y <;> simp [hy1, hyc] <;> ring_nf

/-- **Positivity cannot be dropped**: on the class with consistency and static sequential
exchangeability but not positivity, `E[Y^{(1,1)}]` is not identified even from the whole
observed part `(p, L, A, Y)`; in particular no functional of the observed data, the g-formula
included, equals it on the whole class. -/
theorem not_identifiedOn_without_positivity :
    ¬ IdentifiedOn {M : POModel (Bool × Bool × Bool) Bool Bool 1 |
        (∀ ω, 0 ≤ M.p ω) ∧ ∑ ω, M.p ω = 1 ∧ M.Consistent tt ∧ M.SeqExch tt}
      POModel.toObsModel (fun M => expectation M.p (M.Ycf tt)) := by
  intro h
  have := h (cxModel 0)
    ⟨cxModel_nonneg 0, cxModel_sum 0, cxModel_consistent 0 tt, cxModel_seqExch 0⟩
    (cxModel 1) ⟨cxModel_nonneg 1, cxModel_sum 1, cxModel_consistent 1 tt, cxModel_seqExch 1⟩
    (cxModel_toObsModel 0 1)
  simp only [cxModel_expectation] at this
  norm_num at this

/-! ### Agreement with the truncated factorization -/

/-- The node of the covariate `L_k` in the time-ordered layout `L₀, A₀, L₁, A₁, …, L_K, A_K, Y`
of a Bayesian network with `2 * K + 3` nodes. -/
def lNode (K : ℕ) (k : Fin (K + 1)) : Fin (2 * K + 3) := ⟨2 * k.val, by have := k.isLt; omega⟩

/-- The node of the treatment `A_k` in the time-ordered layout. -/
def aNode (K : ℕ) (k : Fin (K + 1)) : Fin (2 * K + 3) := ⟨2 * k.val + 1, by have := k.isLt; omega⟩

/-- The node of the outcome `Y`, the last node of the time-ordered layout. -/
def yNode (K : ℕ) : Fin (2 * K + 3) := ⟨2 * K + 2, by omega⟩

/-- The treatment nodes `A₀, …, A_K`, the nodes that the intervention `do(Ā = ā)` sets. -/
def treatNodes (K : ℕ) : Finset (Fin (2 * K + 3)) := univ.image (aNode K)

/-- The intervention values of the plan `ā` on the layout: node `j` gets `ā (min (j / 2) K)`, so
the treatment node `2k + 1` gets `ā k`; the values on the other nodes are never read. -/
def planVec {α : Type*} (K : ℕ) (a : Fin (K + 1) → α) : Fin (2 * K + 3) → α :=
  fun j => a ⟨min (j.val / 2) K, by omega⟩

/-- The observed part of a Bayesian network `b` on the time-ordered layout: the population is
the set of configurations `Fin (2 * K + 3) → α` weighted by the joint law of `b`, the covariate
and the treatment at time `k` are the values of the nodes `2k` and `2k + 1`, and the outcome is
`f` applied to the value of the last node. -/
noncomputable def _root_.Cslib.MachineLearning.GraphicalModels.BayesNet.toObsModel
    {α : Type*} [Nonempty α] (b : BayesNet α (2 * K + 3)) (f : α → ℝ) :
    ObsModel (Fin (2 * K + 3) → α) α α K where
  p := b.joint
  L k x := x (lNode K k)
  A k x := x (aNode K k)
  Y x := f (x (yNode K))

/-- Summing a function of the first `k` variables against the joint of `n ≥ k` variables of a
chain gives the sum against the joint of the first `k` variables. A local copy of the private
marginalization lemma of `CausalBayesNet.lean`, for the proof of
`gFormula_toObsModel_eq_mutilateSet`. -/
private theorem gf_aux_chain_sum_mul_joint_castLE {α : Type*} [Fintype α] (c : Chain α) {k : ℕ}
    (g : (Fin k → α) → ℝ) (n : ℕ) (h : k ≤ n) :
    ∑ x : Fin n → α, g (fun j => x (Fin.castLE h j)) * c.joint n x =
      ∑ y : Fin k → α, g y * c.joint k y := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [sum_snoc]
    have hc : ∀ (y : Fin n → α) (a : α),
        (fun j : Fin k => (Fin.snoc y a : Fin (n + 1) → α) (Fin.castLE (hkn.trans n.le_succ) j)) =
          fun j => y (Fin.castLE hkn j) := by
      intro y a; funext j
      have : Fin.castLE (hkn.trans n.le_succ) j = Fin.castSucc (Fin.castLE hkn j) := Fin.ext rfl
      rw [this, Fin.snoc_castSucc]
    simp_rw [hc, Chain.joint_snoc, ← mul_assoc, ← mul_sum, (c.cond n _).total_of_fintype,
      mul_one]
    exact ih

private noncomputable def gf_aux_val {α : Type*} (K : ℕ) (l a : Fin (K + 1) → α) (y : α) :
    Fin (2 * K + 3) → α :=
  fun j => if _h : j.val < 2 * K + 2 then
    (if j.val % 2 = 0 then l ⟨j.val / 2, by omega⟩ else a ⟨j.val / 2, by omega⟩)
    else y

private noncomputable def gf_aux_pre {α : Type*} [Nonempty α] (K : ℕ) (l a : Fin (K + 1) → α)
    (m : ℕ) : Fin m → α :=
  fun j => if h : j.val / 2 < K + 1 then
    (if j.val % 2 = 0 then l ⟨j.val / 2, h⟩ else a ⟨j.val / 2, h⟩)
    else Classical.arbitrary α

private theorem gf_aux_val_even {α : Type*} (K : ℕ) (l a : Fin (K + 1) → α) (y : α)
    (j : Fin (2 * K + 3)) (hj : j.val < 2 * K + 2) (he : j.val % 2 = 0) :
    gf_aux_val K l a y j = l ⟨j.val / 2, by omega⟩ := by
  simp only [gf_aux_val, dite_eq_left hj, ite_eq_left he]

private theorem gf_aux_val_odd {α : Type*} (K : ℕ) (l a : Fin (K + 1) → α) (y : α)
    (j : Fin (2 * K + 3)) (hj : j.val < 2 * K + 2) (he : ¬ j.val % 2 = 0) :
    gf_aux_val K l a y j = a ⟨j.val / 2, by omega⟩ := by
  simp only [gf_aux_val, dite_eq_left hj, ite_eq_right he]

private theorem gf_aux_pre_even {α : Type*} [Nonempty α] (K : ℕ) (l a : Fin (K + 1) → α)
    (m : ℕ) (j : Fin m) (hlt : j.val / 2 < K + 1) (he : j.val % 2 = 0) :
    gf_aux_pre K l a m j = l ⟨j.val / 2, hlt⟩ := by
  simp only [gf_aux_pre, dite_eq_left hlt, ite_eq_left he]

private theorem gf_aux_pre_odd {α : Type*} [Nonempty α] (K : ℕ) (l a : Fin (K + 1) → α)
    (m : ℕ) (j : Fin m) (hlt : j.val / 2 < K + 1) (he : ¬ j.val % 2 = 0) :
    gf_aux_pre K l a m j = a ⟨j.val / 2, hlt⟩ := by
  simp only [gf_aux_pre, dite_eq_left hlt, ite_eq_right he]

private theorem gf_aux_lNode_half (K : ℕ) (j : Fin (2 * K + 3)) (hj : j.val / 2 < K + 1)
    (he : j.val % 2 = 0) : lNode K ⟨j.val / 2, hj⟩ = j :=
  Fin.ext (by simp only [lNode]; omega)

private theorem gf_aux_aNode_half (K : ℕ) (j : Fin (2 * K + 3)) (hj : j.val / 2 < K + 1)
    (he : ¬ j.val % 2 = 0) : aNode K ⟨j.val / 2, hj⟩ = j :=
  Fin.ext (by simp only [aNode]; omega)

private theorem gf_aux_val_lNode {α : Type*} (K : ℕ) (l a : Fin (K + 1) → α) (y : α)
    (k : Fin (K + 1)) : gf_aux_val K l a y (lNode K k) = l k := by
  have hv : (lNode K k).val = 2 * k.val := rfl
  have hk := k.isLt
  have hlt : (lNode K k).val < 2 * K + 2 := by omega
  have hev : (lNode K k).val % 2 = 0 := by omega
  rw [gf_aux_val_even K l a y _ hlt hev]
  congr 1
  apply Fin.ext
  show (lNode K k).val / 2 = k.val
  omega

private theorem gf_aux_val_aNode {α : Type*} (K : ℕ) (l a : Fin (K + 1) → α) (y : α)
    (k : Fin (K + 1)) : gf_aux_val K l a y (aNode K k) = a k := by
  have hv : (aNode K k).val = 2 * k.val + 1 := rfl
  have hk := k.isLt
  have hlt : (aNode K k).val < 2 * K + 2 := by omega
  have hev : ¬ (aNode K k).val % 2 = 0 := by omega
  rw [gf_aux_val_odd K l a y _ hlt hev]
  congr 1
  apply Fin.ext
  show (aNode K k).val / 2 = k.val
  omega

private theorem gf_aux_val_yNode {α : Type*} (K : ℕ) (l a : Fin (K + 1) → α) (y : α) :
    gf_aux_val K l a y (yNode K) = y := by
  have hv : (yNode K).val = 2 * K + 2 := rfl
  simp only [gf_aux_val, dite_eq_right (by omega : ¬ (yNode K).val < 2 * K + 2)]

private theorem gf_aux_plan_aNode {α : Type*} (K : ℕ) (a : Fin (K + 1) → α)
    (k : Fin (K + 1)) : planVec K a (aNode K k) = a k := by
  have hv : (aNode K k).val = 2 * k.val + 1 := rfl
  have hk := k.isLt
  simp only [planVec]
  congr 1
  apply Fin.ext
  show min ((aNode K k).val / 2) K = k.val
  omega

private theorem gf_aux_mem_treat (K : ℕ) (j : Fin (2 * K + 3)) :
    j ∈ treatNodes K ↔ ∃ k : Fin (K + 1), aNode K k = j := by
  simp [treatNodes]

private theorem gf_aux_aNode_mem (K : ℕ) (k : Fin (K + 1)) : aNode K k ∈ treatNodes K := by
  simp [treatNodes]

private theorem gf_aux_lNode_not_mem (K : ℕ) (k : Fin (K + 1)) :
    lNode K k ∉ treatNodes K := by
  rw [gf_aux_mem_treat]
  rintro ⟨k', hk'⟩
  have hv1 : (aNode K k').val = 2 * k'.val + 1 := rfl
  have hv2 : (lNode K k).val = 2 * k.val := rfl
  have h := congrArg Fin.val hk'
  omega

private theorem gf_aux_yNode_not_mem (K : ℕ) : yNode K ∉ treatNodes K := by
  rw [gf_aux_mem_treat]
  rintro ⟨k', hk'⟩
  have hv1 : (aNode K k').val = 2 * k'.val + 1 := rfl
  have hv2 : (yNode K).val = 2 * K + 2 := rfl
  have h := congrArg Fin.val hk'
  omega

private theorem gf_aux_lNode_ne_yNode (K : ℕ) (k : Fin (K + 1)) : lNode K k ≠ yNode K := by
  intro h
  have hv1 : (lNode K k).val = 2 * k.val := rfl
  have hv2 : (yNode K).val = 2 * K + 2 := rfl
  have hk := k.isLt
  have h2 := congrArg Fin.val h
  omega

private theorem gf_aux_lNode_inj (K : ℕ) {k1 k2 : Fin (K + 1)}
    (h : lNode K k1 = lNode K k2) : k1 = k2 := by
  have hv1 : (lNode K k1).val = 2 * k1.val := rfl
  have hv2 : (lNode K k2).val = 2 * k2.val := rfl
  have h2 := congrArg Fin.val h
  have hv : k1.val = k2.val := by omega
  exact Fin.ext hv

private theorem gf_aux_pre_last_L {α : Type*} [Nonempty α] (K : ℕ) (l a : Fin (K + 1) → α)
    (k : Fin (K + 1)) :
    gf_aux_pre K l a (2 * k.val + 1) (Fin.last (2 * k.val)) = l k := by
  have hk := k.isLt
  have hv : (Fin.last (2 * k.val)).val = 2 * k.val := rfl
  have hlt : (Fin.last (2 * k.val)).val / 2 < K + 1 := by omega
  have hev : (Fin.last (2 * k.val)).val % 2 = 0 := by omega
  have hp := gf_aux_pre_even K l a (2 * k.val + 1) _ hlt hev
  rw [hp]
  congr 1
  apply Fin.ext
  have hmk : (⟨(Fin.last (2 * k.val)).val / 2, hlt⟩ : Fin (K + 1)).val =
    (Fin.last (2 * k.val)).val / 2 := rfl
  omega

private theorem gf_aux_pred_iff_pre {α : Type*} [Nonempty α] (K : ℕ) (l a : Fin (K + 1) → α)
    (m : ℕ) (hm : m ≤ 2 * K + 2) (hm3 : m ≤ 2 * K + 3)
    (x : Fin (2 * K + 3) → α) :
    ((∀ j : Fin (K + 1), j.val < (m + 1) / 2 → x (lNode K j) = l j) ∧
      (∀ j : Fin (K + 1), j.val < m / 2 → x (aNode K j) = a j)) ↔
      (fun j : Fin m => x (Fin.castLE hm3 j)) = gf_aux_pre K l a m := by
  constructor
  · intro hH
    funext j
    show x (Fin.castLE hm3 j) = gf_aux_pre K l a m j
    have hj := j.isLt
    by_cases he : j.val % 2 = 0
    · have hK : j.val / 2 < K + 1 := by omega
      rw [gf_aux_pre_even K l a m j hK he, ← hH.1 ⟨j.val / 2, hK⟩ (by omega : j.val / 2 < _)]
      exact congrArg x (gf_aux_lNode_half K (Fin.castLE hm3 j) hK he).symm
    · have hK : j.val / 2 < K + 1 := by omega
      rw [gf_aux_pre_odd K l a m j hK he, ← hH.2 ⟨j.val / 2, hK⟩ (by omega : j.val / 2 < _)]
      exact congrArg x (gf_aux_aNode_half K (Fin.castLE hm3 j) hK he).symm
  · intro hP
    constructor
    · intro j hjL
      have h2m : 2 * j.val < m := by omega
      have hjK := j.isLt
      have hcast : lNode K j = Fin.castLE hm3 ⟨2 * j.val, h2m⟩ := by
        apply Fin.ext
        have hv : (lNode K j).val = 2 * j.val := rfl
        have hv2 : (Fin.castLE hm3 ⟨2 * j.val, h2m⟩).val = 2 * j.val := rfl
        omega
      have h2 : x (Fin.castLE hm3 ⟨2 * j.val, h2m⟩) =
          gf_aux_pre K l a m ⟨2 * j.val, h2m⟩ := congrFun hP _
      rw [hcast, h2]
      have hv : (⟨2 * j.val, h2m⟩ : Fin m).val = 2 * j.val := rfl
      have hp := gf_aux_pre_even K l a m ⟨2 * j.val, h2m⟩ (by omega) (by omega)
      rw [hp]
      congr 1
      apply Fin.ext
      show (⟨2 * j.val, h2m⟩ : Fin m).val / 2 = j.val
      omega
    · intro j hjA
      have h2m : 2 * j.val + 1 < m := by omega
      have hjK := j.isLt
      have hcast : aNode K j = Fin.castLE hm3 ⟨2 * j.val + 1, h2m⟩ := by
        apply Fin.ext
        have hv : (aNode K j).val = 2 * j.val + 1 := rfl
        have hv2 : (Fin.castLE hm3 ⟨2 * j.val + 1, h2m⟩).val = 2 * j.val + 1 := rfl
        omega
      have h2 : x (Fin.castLE hm3 ⟨2 * j.val + 1, h2m⟩) =
          gf_aux_pre K l a m ⟨2 * j.val + 1, h2m⟩ := congrFun hP _
      rw [hcast, h2]
      have hv : (⟨2 * j.val + 1, h2m⟩ : Fin m).val = 2 * j.val + 1 := rfl
      have hp := gf_aux_pre_odd K l a m ⟨2 * j.val + 1, h2m⟩ (by omega) (by omega)
      rw [hp]
      congr 1
      apply Fin.ext
      show (⟨2 * j.val + 1, h2m⟩ : Fin m).val / 2 = j.val
      omega

/-- Let `b` be a Bayesian network on the time-ordered layout with values in a finite nonempty type,
`l` and `a` covariate and treatment histories, and `m ≤ 2K + 2`. Let `P` be the event that
`L_j = l_j` for `j < ⌊(m + 1) / 2⌋` and `A_j = a_j` for `j < ⌊m / 2⌋`, that is, that the first `m`
nodes take the values of `l` and `a`. Its probability under the joint law of `b` is the joint law of
the first `m` nodes at these values. -/
private theorem gf_aux_prob_eq_joint {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (l a : Fin (K + 1) → α) (m : ℕ) (hm : m ≤ 2 * K + 2)
    {P : (Fin (2 * K + 3) → α) → Prop} [DecidablePred P]
    (hP : ∀ x, P x ↔ (∀ j : Fin (K + 1), j.val < (m + 1) / 2 → x (lNode K j) = l j) ∧
      ∀ j : Fin (K + 1), j.val < m / 2 → x (aNode K j) = a j) :
    prob b.joint (univ.filter P) = b.toChain.joint m (gf_aux_pre K l a m) := by
  classical
  have hm3 : m ≤ 2 * K + 3 := by omega
  have hmain := gf_aux_chain_sum_mul_joint_castLE b.toChain
    (fun y : Fin m → α => if y = gf_aux_pre K l a m then (1 : ℝ) else 0) (2 * K + 3) hm3
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true,
    ← gf_aux_pred_iff_pre K l a m hm hm3, ← hP] at hmain
  rw [prob, Finset.sum_filter, ← hmain]
  rfl

open Classical in
private theorem gf_aux_mass_pre {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a : Fin (K + 1) → α)
    (k : Fin (K + 1)) :
    prob (b.toObsModel f).p (univ.filter ((b.toObsModel f).Pre k.val l a)) =
      b.toChain.joint (2 * k.val) (gf_aux_pre K l a (2 * k.val)) := by
  refine gf_aux_prob_eq_joint K b l a (2 * k.val) (by omega) fun x => ?_
  simp only [ObsModel.pre_iff, show (2 * k.val + 1) / 2 = k.val by omega,
    show 2 * k.val / 2 = k.val by omega]
  exact Iff.rfl

open Classical in
private theorem gf_aux_mass_hist {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a : Fin (K + 1) → α)
    (k : Fin (K + 1)) :
    prob (b.toObsModel f).p (univ.filter ((b.toObsModel f).Hist k.val l a)) =
      b.toChain.joint (2 * k.val + 1) (gf_aux_pre K l a (2 * k.val + 1)) := by
  refine gf_aux_prob_eq_joint K b l a (2 * k.val + 1) (by omega) fun x => ?_
  simp only [ObsModel.hist_iff, show (2 * k.val + 1 + 1) / 2 = k.val + 1 by omega,
    show (2 * k.val + 1) / 2 = k.val by omega, Nat.lt_add_one_iff]
  exact Iff.rfl

open Classical in
private theorem gf_aux_mass_histT {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a : Fin (K + 1) → α)
    (k : Fin (K + 1)) :
    prob (b.toObsModel f).p (univ.filter ((b.toObsModel f).HistT k.val l a)) =
      b.toChain.joint (2 * k.val + 2) (gf_aux_pre K l a (2 * k.val + 2)) := by
  refine gf_aux_prob_eq_joint K b l a (2 * k.val + 2) (by omega) fun x => ?_
  simp only [ObsModel.histT_iff, show (2 * k.val + 2 + 1) / 2 = k.val + 1 by omega,
    show (2 * k.val + 2) / 2 = k.val + 1 by omega, Nat.lt_add_one_iff]
  exact Iff.rfl

private theorem gf_aux_pre_init {α : Type*} [Nonempty α] (K : ℕ) (l a : Fin (K + 1) → α)
    (m : ℕ) : Fin.init (gf_aux_pre K l a (m + 1)) = gf_aux_pre K l a m := by
  funext j
  show gf_aux_pre K l a (m + 1) j.castSucc = gf_aux_pre K l a m j
  simp only [gf_aux_pre]
  have hv : (Fin.castSucc j).val = j.val := rfl
  rw [hv]

private theorem gf_aux_pre_snoc {α : Type*} [Nonempty α] (K : ℕ) (l a : Fin (K + 1) → α)
    (m : ℕ) : gf_aux_pre K l a (m + 1) =
      Fin.snoc (gf_aux_pre K l a m) (gf_aux_pre K l a (m + 1) (Fin.last m)) := by
  have heta := Fin.snoc_init_self (gf_aux_pre K l a (m + 1))
  rw [gf_aux_pre_init] at heta
  exact heta.symm

private theorem gf_aux_val_pre {α : Type*} [Nonempty α] (K : ℕ) (l a : Fin (K + 1) → α)
    (y : α) (m : ℕ) (hm : m ≤ 2 * K + 2) (hm3 : m ≤ 2 * K + 3) (j : Fin m) :
    gf_aux_val K l a y (Fin.castLE hm3 j) =
      gf_aux_pre K l a m j := by
  have hj := j.isLt
  have hc : (Fin.castLE hm3 j).val = j.val := rfl
  have hlt : (Fin.castLE hm3 j).val < 2 * K + 2 := by omega
  have hK : j.val / 2 < K + 1 := by omega
  by_cases he : j.val % 2 = 0
  · have he' : (Fin.castLE hm3 j).val % 2 = 0 := by omega
    have h1 := gf_aux_val_even K l a y _ hlt he'
    have h2 := gf_aux_pre_even K l a m j hK he
    rw [h1, h2]
    congr 1
  · have he' : ¬ (Fin.castLE hm3 j).val % 2 = 0 := by omega
    have h1 := gf_aux_val_odd K l a y _ hlt he'
    have h2 := gf_aux_pre_odd K l a m j hK he
    rw [h1, h2]
    congr 1

private theorem gf_aux_paVal_lNode {α : Type*} [Nonempty α] (K : ℕ) (b : BayesNet α (2 * K + 3))
    (l a : Fin (K + 1) → α) (y : α) (k : Fin (K + 1)) :
    b.paVal (lNode K k) (gf_aux_val K l a y) =
      (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α) := by
  funext j
  simp only [BayesNet.paVal]
  have hk := k.isLt
  have hm : 2 * k.val ≤ 2 * K + 2 := by omega
  exact gf_aux_val_pre K l a y (2 * k.val) hm _ _

private theorem gf_aux_paVal_yNode {α : Type*} [Nonempty α] (K : ℕ) (b : BayesNet α (2 * K + 3))
    (l a : Fin (K + 1) → α) (y : α) :
    b.paVal (yNode K) (gf_aux_val K l a y) =
      (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α) := by
  funext j
  simp only [BayesNet.paVal]
  have hm : 2 * K + 2 ≤ 2 * K + 2 := le_rfl
  exact gf_aux_val_pre K l a y (2 * K + 2) hm _ _

open Classical in
private theorem gf_aux_condL_eq_cpt {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a : Fin (K + 1) → α)
    (k : Fin (K + 1))
    (hR : prob (b.toObsModel f).p (univ.filter ((b.toObsModel f).Pre k.val l a)) ≠ 0) :
    (b.toObsModel f).condL a l k.val =
      (b.cpt (lNode K k)
        (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
        (l k) := by
  classical
  have hk := k.isLt
  have hH := gf_aux_mass_hist K b f l a k
  have hR0 := gf_aux_mass_pre K b f l a k
  have hsnoc := gf_aux_pre_snoc K l a (2 * k.val)
  have hlast := gf_aux_pre_last_L K l a k
  have hsnocL : gf_aux_pre K l a (2 * k.val + 1) =
      Fin.snoc (gf_aux_pre K l a (2 * k.val)) (l k) := by
    rw [hsnoc, hlast]
  have hR' : b.toChain.joint (2 * k.val) (gf_aux_pre K l a (2 * k.val)) ≠ 0 := by
    rw [← hR0]
    exact hR
  have hk3 : 2 * k.val < 2 * K + 3 := by omega
  have hcpt := BayesNet.cond_eq_cpt b hk3 hR' (l k)
  unfold ObsModel.condL
  rw [hH, hR0, hsnocL]
  exact hcpt

open Classical in
private theorem gf_aux_cmean_num {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a : Fin (K + 1) → α) :
    ∑ ω ∈ univ.filter ((b.toObsModel f).HistT K l a),
        (b.toObsModel f).p ω * (b.toObsModel f).Y ω =
      b.toChain.joint (2 * K + 2) (gf_aux_pre K l a (2 * K + 2)) *
        ∑ yv : α, (b.cpt (yNode K)
          (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
          yv * f yv := by
  classical
  have hm : 2 * K + 2 ≤ 2 * K + 2 := le_rfl
  have hm3 : 2 * K + 2 ≤ 2 * K + 3 := by omega
  have e1 : (2 * K + 2 + 1) / 2 = K + 1 := by omega
  have e2 : (2 * K + 2) / 2 = K + 1 := by omega
  have hP : ∀ ω : Fin (2 * K + 3) → α,
      (b.toObsModel f).HistT K l a ω ↔
        (fun j => ω (Fin.castLE hm3 j)) = gf_aux_pre K l a (2 * K + 2) := by
    intro ω
    have h := gf_aux_pred_iff_pre K l a (2 * K + 2) hm hm3 ω
    simp only [e1, e2, Nat.lt_add_one_iff] at h
    rw [ObsModel.histT_iff]
    exact h
  show (∑ ω ∈ univ.filter ((b.toObsModel f).HistT K l a),
    b.joint ω * f (ω (yNode K))) = _
  rw [Finset.sum_filter]
  have hss := sum_snoc (n := 2 * K + 2)
    (fun x : Fin (2 * K + 2 + 1) → α =>
      if (b.toObsModel f).HistT K l a (x : Fin (2 * K + 3) → α) then
        b.joint (x : Fin (2 * K + 3) → α) * f ((x : Fin (2 * K + 3) → α) (yNode K))
      else 0)
  have hss2 : (∑ ω ∈ (univ : Finset (Fin (2 * K + 3) → α)),
      (if (b.toObsModel f).HistT K l a ω then
        b.joint ω * f (ω (yNode K)) else (0 : ℝ))) =
      ∑ q' : Fin (2 * K + 2) → α, ∑ yv : α,
        (if (b.toObsModel f).HistT K l a
          ((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α) then
          b.joint ((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α) *
            f (((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α)
              (yNode K)) else (0 : ℝ)) := hss
  rw [hss2]
  have hcast : ∀ j : Fin (2 * K + 2),
      Fin.castLE hm3 j = (⟨j.val, j.isLt⟩ : Fin (2 * K + 2)).castSucc :=
    fun j => Fin.ext rfl
  have hpre_snoc : ∀ q' : Fin (2 * K + 2) → α, ∀ yv : α,
      (fun j : Fin (2 * K + 2) =>
        (((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α))
          (Fin.castLE hm3 j)) = q' := by
    intro q' yv
    funext j
    show (((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α))
      (Fin.castLE hm3 j) = q' j
    rw [hcast j, Fin.snoc_castSucc]
  have hyN : ∀ q' : Fin (2 * K + 2) → α, ∀ yv : α,
      (((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α))
        (yNode K) = yv := by
    intro q' yv
    have hyl : yNode K = Fin.last (2 * K + 2) := Fin.ext rfl
    rw [hyl]
    exact Fin.snoc_last (α := fun _ => α) yv q'
  have hJ : ∀ q' : Fin (2 * K + 2) → α, ∀ yv : α,
      b.joint ((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α) =
        b.toChain.joint (2 * K + 2) q' * (b.toChain.cond (2 * K + 2) q').weights yv :=
    fun q' yv => Chain.joint_snoc b.toChain (2 * K + 2) q' yv
  have hcond : ∀ q' : Fin (2 * K + 2) → α, b.toChain.cond (2 * K + 2) q' =
      b.cpt (yNode K) (fun j => q' j.val : b.pa (yNode K) → α) := by
    intro q'
    have hlt : 2 * K + 2 < 2 * K + 3 := by omega
    show dite (2 * K + 2 < 2 * K + 3)
      (fun hk => b.cpt ⟨2 * K + 2, hk⟩ (fun j => q' j.val)) _
      = b.cpt (yNode K) (fun j => q' j.val : b.pa (yNode K) → α)
    rw [dite_eq_left hlt]
    rfl
  have hpt : ∀ q' : Fin (2 * K + 2) → α, ∀ yv : α,
      (if (b.toObsModel f).HistT K l a
        ((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α) then
        b.joint ((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α) *
          f (((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α)
            (yNode K)) else (0 : ℝ)) =
      (if q' = gf_aux_pre K l a (2 * K + 2) then
        b.toChain.joint (2 * K + 2) (gf_aux_pre K l a (2 * K + 2)) *
          ((b.cpt (yNode K)
            (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
            yv * f yv) else (0 : ℝ)) := by
    intro q' yv
    by_cases hq : q' = gf_aux_pre K l a (2 * K + 2)
    · have hpre := hpre_snoc q' yv
      have hHolds : (b.toObsModel f).HistT K l a
          ((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α) :=
        (hP _).mpr (by rw [hpre]; exact hq)
      rw [ite_eq_left hHolds, ite_eq_left hq, hJ q' yv, hyN q' yv, hcond q', hq, mul_assoc]
    · have hpre := hpre_snoc q' yv
      have hFail : ¬ (b.toObsModel f).HistT K l a
          ((Fin.snoc q' yv : Fin (2 * K + 2 + 1) → α) : Fin (2 * K + 3) → α) := by
        intro hH
        apply hq
        have h2 := (hP _).mp hH
        rw [hpre] at h2
        exact h2
      rw [ite_eq_right hFail, ite_eq_right hq]
  simp only [hpt]
  rw [Fintype.sum_eq_single _ (fun q' hq =>
    Finset.sum_eq_zero (fun yv _ => by rw [ite_eq_right hq]))]
  have hif : ∀ yv : α, (if gf_aux_pre K l a (2 * K + 2) = gf_aux_pre K l a (2 * K + 2)
      then b.toChain.joint (2 * K + 2) (gf_aux_pre K l a (2 * K + 2)) *
        ((b.cpt (yNode K)
          (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
          yv * f yv) else (0 : ℝ)) =
      b.toChain.joint (2 * K + 2) (gf_aux_pre K l a (2 * K + 2)) *
        ((b.cpt (yNode K)
          (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
          yv * f yv) :=
    fun yv => ite_eq_left rfl
  simp only [hif]
  have hmul := Finset.mul_sum (univ : Finset α)
    (fun yv : α => (b.cpt (yNode K)
      (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
      yv * f yv)
    (b.toChain.joint (2 * K + 2) (gf_aux_pre K l a (2 * K + 2)))
  exact hmul.symm

open Classical in
private theorem gf_aux_cmean_eq {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a : Fin (K + 1) → α)
    (hT : prob (b.toObsModel f).p (univ.filter ((b.toObsModel f).HistT K l a)) ≠ 0) :
    cmean (b.toObsModel f).p (b.toObsModel f).Y
        (univ.filter ((b.toObsModel f).HistT K l a)) =
      ∑ yv : α, (b.cpt (yNode K)
        (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
        yv * f yv := by
  classical
  have hnum := gf_aux_cmean_num K b f l a
  have hTmass : prob (b.toObsModel f).p (univ.filter ((b.toObsModel f).HistT K l a)) =
      b.toChain.joint (2 * K + 2) (gf_aux_pre K l a (2 * K + 2)) :=
    gf_aux_mass_histT K b f l a (Fin.last K)
  have hT' : b.toChain.joint (2 * K + 2) (gf_aux_pre K l a (2 * K + 2)) ≠ 0 := by
    rw [← hTmass]
    exact hT
  unfold cmean
  rw [hnum, hTmass]
  exact mul_div_cancel_left₀ _ hT'

/-- Let `b` be a Bayesian network on the time-ordered layout with values in a nonempty type, and `l`
and `a` covariate and treatment histories. If the joint law of the nodes through `L_k` is `0` at the
values of `l` and `a`, then the joint law of the nodes before `L_k` is `0` at these values, or the
table of `L_k` gives `l_k` the probability `0` at the values of the parents of `L_k`. -/
private theorem gf_aux_joint_eq_zero_or {α : Type*} [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (l a : Fin (K + 1) → α) (k : Fin (K + 1))
    (h : b.toChain.joint (2 * k.val + 1) (gf_aux_pre K l a (2 * k.val + 1)) = 0) :
    b.toChain.joint (2 * k.val) (gf_aux_pre K l a (2 * k.val)) = 0 ∨
      (b.cpt (lNode K k)
        (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
        (l k) = 0 := by
  have hlt : 2 * k.val < 2 * K + 3 := by omega
  rw [gf_aux_pre_snoc, gf_aux_pre_last_L, Chain.joint_snoc] at h
  refine (mul_eq_zero.1 h).imp_right fun hc => ?_
  simp only [BayesNet.toChain, dite_eq_left hlt] at hc
  exact hc

private theorem gf_aux_chase {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a : Fin (K + 1) → α)
    (hpos : (b.toObsModel f).Positive a) (t : ℕ) (ht : t < K + 1)
    (hz : b.toChain.joint (2 * t) (gf_aux_pre K l a (2 * t)) = 0) :
    ∃ k' : Fin (K + 1), (b.cpt (lNode K k')
      (fun j => gf_aux_pre K l a (2 * k'.val) j.val : b.pa (lNode K k') → α)).weights
      (l k') = 0 := by
  classical
  induction t with
  | zero => exact absurd hz one_ne_zero
  | succ t ih =>
    have ht' : t < K + 1 := by omega
    by_cases hJ1 : b.toChain.joint (2 * t + 1) (gf_aux_pre K l a (2 * t + 1)) = 0
    · exact (gf_aux_joint_eq_zero_or K b l a ⟨t, ht'⟩ hJ1).elim (ih ht') fun h => ⟨⟨t, ht'⟩, h⟩
    · have hH := hpos ⟨t, ht'⟩ l
      rw [gf_aux_mass_hist K b f l a ⟨t, ht'⟩, gf_aux_mass_histT K b f l a ⟨t, ht'⟩] at hH
      exact absurd hz (hH hJ1)

open Classical in
private theorem gf_aux_term_eq {α : Type*} [Fintype α] [Nonempty α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a : Fin (K + 1) → α)
    (hpos : (b.toObsModel f).Positive a) :
    cmean (b.toObsModel f).p (b.toObsModel f).Y
        (univ.filter ((b.toObsModel f).HistT K l a)) *
        ∏ k : Fin (K + 1), (b.toObsModel f).condL a l k.val =
      (∏ k : Fin (K + 1), (b.cpt (lNode K k)
        (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
        (l k)) *
        (∑ yv : α, (b.cpt (yNode K)
          (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
          yv * f yv) := by
  classical
  by_cases hall : ∀ k : Fin (K + 1),
      prob (b.toObsModel f).p (univ.filter ((b.toObsModel f).Pre k.val l a)) ≠ 0 ∧
      prob (b.toObsModel f).p (univ.filter ((b.toObsModel f).Hist k.val l a)) ≠ 0
  · have hKlt : K < K + 1 := Nat.lt_succ_self K
    have hHne := (hall ⟨K, hKlt⟩).2
    have hTne := hpos ⟨K, hKlt⟩ l hHne
    have hC := gf_aux_cmean_eq K b f l a hTne
    have hP : (∏ k : Fin (K + 1), (b.toObsModel f).condL a l k.val) =
        (∏ k : Fin (K + 1), (b.cpt (lNode K k)
          (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
          (l k)) :=
      Finset.prod_congr rfl fun k _ => gf_aux_condL_eq_cpt K b f l a k (hall k).1
    rw [hC, hP]
    exact mul_comm _ _
  · obtain ⟨k, hk⟩ := not_forall.1 hall
    obtain ⟨hcond0, k', hk'⟩ : (b.toObsModel f).condL a l k.val = 0 ∧ ∃ k' : Fin (K + 1),
        (b.cpt (lNode K k')
          (fun j => gf_aux_pre K l a (2 * k'.val) j.val : b.pa (lNode K k') → α)).weights
          (l k') = 0 := by
      rcases not_and_or.1 hk with hk | hk <;> rw [not_not] at hk
      · refine ⟨by rw [ObsModel.condL, hk, div_zero], ?_⟩
        rw [gf_aux_mass_pre] at hk
        exact gf_aux_chase K b f l a hpos k.val k.isLt hk
      · refine ⟨by rw [ObsModel.condL, hk, zero_div], ?_⟩
        rw [gf_aux_mass_hist] at hk
        exact (gf_aux_joint_eq_zero_or K b l a k hk).elim
          (gf_aux_chase K b f l a hpos k.val k.isLt) fun h => ⟨k, h⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hcond0,
      Finset.prod_eq_zero (Finset.mem_univ k') hk', mul_zero, zero_mul]

private noncomputable def gf_aux_valEquiv {α : Type*} (K : ℕ) :
    ((Fin (K + 1) → α) × (Fin (K + 1) → α) × α) ≃ (Fin (2 * K + 3) → α) where
  toFun p := gf_aux_val K p.1 p.2.1 p.2.2
  invFun x := ((fun k => x (lNode K k)), ((fun k => x (aNode K k)), x (yNode K)))
  left_inv := by
    rintro ⟨l, a', y⟩
    show ((fun k => gf_aux_val K l a' y (lNode K k)),
      ((fun k => gf_aux_val K l a' y (aNode K k)), gf_aux_val K l a' y (yNode K))) =
      (l, a', y)
    refine Prod.ext (funext fun k => gf_aux_val_lNode K l a' y k)
      (Prod.ext (funext fun k => gf_aux_val_aNode K l a' y k)
        (gf_aux_val_yNode K l a' y))
  right_inv := by
    intro x
    funext j
    show gf_aux_val K (fun k => x (lNode K k)) (fun k => x (aNode K k)) (x (yNode K)) j
      = x j
    by_cases hj : j.val < 2 * K + 2
    · by_cases he : j.val % 2 = 0
      · rw [← gf_aux_lNode_half K j (by omega) he]
        exact gf_aux_val_lNode K _ _ _ _
      · rw [← gf_aux_aNode_half K j (by omega) he]
        exact gf_aux_val_aNode K _ _ _ _
    · have hj2 : j.val = 2 * K + 2 := by
        have hj3 := j.isLt
        omega
      have hjnode : j = yNode K := by
        apply Fin.ext
        show j.val = (yNode K).val
        have hv : (yNode K).val = 2 * K + 2 := rfl
        omega
      rw [hjnode]
      exact gf_aux_val_yNode K _ _ _

private theorem gf_aux_mut_eq_zero {α : Type*} [Nonempty α] [DecidableEq α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (l a' a : Fin (K + 1) → α) (y : α)
    (hne : a' ≠ a) :
    (b.mutilateSet (treatNodes K) (planVec K a)).joint
        (gf_aux_val K l a' y) * f (gf_aux_val K l a' y (yNode K)) = 0 := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hmem := gf_aux_aNode_mem K k
  have hfactor : (if (aNode K k) ∈ treatNodes K then
      (if gf_aux_val K l a' y (aNode K k) = planVec K a (aNode K k) then (1 : ℝ) else 0)
      else (b.cpt (aNode K k) (b.paVal (aNode K k) (gf_aux_val K l a' y))).weights
        (gf_aux_val K l a' y (aNode K k))) = 0 := by
    rw [ite_eq_left hmem, gf_aux_val_aNode, gf_aux_plan_aNode]
    exact ite_eq_right hk
  have hmut0 : (b.mutilateSet (treatNodes K) (planVec K a)).joint
      (gf_aux_val K l a' y) = 0 := by
    rw [BayesNet.joint_mutilateSet]
    exact Finset.prod_eq_zero (Finset.mem_univ _) hfactor
  rw [hmut0, zero_mul]

private theorem gf_aux_filter_compl (K : ℕ) :
    univ.filter (fun j : Fin (2 * K + 3) => j ∉ treatNodes K) =
      univ.image (lNode K) ∪ {yNode K} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, Finset.mem_singleton]
  constructor
  · intro hjW
    by_cases hjy : j = yNode K
    · exact Or.inr hjy
    · left
      by_cases hjb : j.val < 2 * K + 2
      · by_cases he : j.val % 2 = 0
        · exact ⟨_, gf_aux_lNode_half K j (by omega) he⟩
        · exact absurd ((gf_aux_mem_treat K j).2 ⟨_, gf_aux_aNode_half K j (by omega) he⟩) hjW
      · exfalso
        apply hjy
        apply Fin.ext
        show j.val = (yNode K).val
        have hv : (yNode K).val = 2 * K + 2 := rfl
        have hj3 := j.isLt
        omega
  · intro h
    rcases h with ⟨k, rfl⟩ | rfl
    · exact gf_aux_lNode_not_mem K k
    · exact gf_aux_yNode_not_mem K

private theorem gf_aux_mut_eq {α : Type*} [Nonempty α] [DecidableEq α] (K : ℕ)
    (b : BayesNet α (2 * K + 3)) (l a : Fin (K + 1) → α) (y : α) :
    (b.mutilateSet (treatNodes K) (planVec K a)).joint (gf_aux_val K l a y) =
      (∏ k : Fin (K + 1), (b.cpt (lNode K k)
        (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
        (l k)) *
        (b.cpt (yNode K)
          (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
          y := by
  classical
  rw [BayesNet.joint_mutilateSet]
  have hW1 : ∀ j ∈ univ.filter (fun j : Fin (2 * K + 3) => j ∈ treatNodes K),
      (if j ∈ treatNodes K then
        (if gf_aux_val K l a y j = planVec K a j then (1 : ℝ) else 0)
        else (b.cpt j (b.paVal j (gf_aux_val K l a y))).weights
          (gf_aux_val K l a y j)) = 1 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [ite_eq_left hj]
    obtain ⟨k', rfl⟩ := (gf_aux_mem_treat K j).mp hj
    rw [gf_aux_val_aNode K l a y k', gf_aux_plan_aNode K a k']
    exact ite_eq_left rfl
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (univ : Finset (Fin (2 * K + 3))) (fun j => j ∈ treatNodes K)
    (fun j => if j ∈ treatNodes K then
      (if gf_aux_val K l a y j = planVec K a j then (1 : ℝ) else 0)
      else (b.cpt j (b.paVal j (gf_aux_val K l a y))).weights (gf_aux_val K l a y j))
  have hsplit' : (∏ j : Fin (2 * K + 3),
      (if j ∈ treatNodes K then
        (if gf_aux_val K l a y j = planVec K a j then (1 : ℝ) else 0)
        else (b.cpt j (b.paVal j (gf_aux_val K l a y))).weights
          (gf_aux_val K l a y j))) =
      (∏ j ∈ univ.filter (fun j : Fin (2 * K + 3) => j ∈ treatNodes K),
        (if j ∈ treatNodes K then
          (if gf_aux_val K l a y j = planVec K a j then (1 : ℝ) else 0)
          else (b.cpt j (b.paVal j (gf_aux_val K l a y))).weights
            (gf_aux_val K l a y j))) *
      (∏ j ∈ univ.filter (fun j : Fin (2 * K + 3) => j ∉ treatNodes K),
        (if j ∈ treatNodes K then
          (if gf_aux_val K l a y j = planVec K a j then (1 : ℝ) else 0)
          else (b.cpt j (b.paVal j (gf_aux_val K l a y))).weights
            (gf_aux_val K l a y j))) := hsplit.symm
  rw [hsplit']
  have hW1' : (∏ j ∈ univ.filter (fun j : Fin (2 * K + 3) => j ∈ treatNodes K),
      (if j ∈ treatNodes K then
        (if gf_aux_val K l a y j = planVec K a j then (1 : ℝ) else 0)
        else (b.cpt j (b.paVal j (gf_aux_val K l a y))).weights
          (gf_aux_val K l a y j))) = 1 :=
    Finset.prod_eq_one hW1
  rw [hW1', one_mul]
  have hF : ∀ j ∈ univ.filter (fun j : Fin (2 * K + 3) => j ∉ treatNodes K),
      (if j ∈ treatNodes K then
        (if gf_aux_val K l a y j = planVec K a j then (1 : ℝ) else 0)
        else (b.cpt j (b.paVal j (gf_aux_val K l a y))).weights
          (gf_aux_val K l a y j)) =
        (b.cpt j (b.paVal j (gf_aux_val K l a y))).weights
          (gf_aux_val K l a y j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [ite_eq_right hj]
  rw [Finset.prod_congr rfl hF, gf_aux_filter_compl]
  have hdisj : Disjoint (univ.image (lNode K)) ({yNode K} : Finset (Fin (2 * K + 3))) := by
    rw [Finset.disjoint_left]
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_singleton]
    exact gf_aux_lNode_ne_yNode K k
  rw [Finset.prod_union hdisj]
  have hinj : Set.InjOn (lNode K) (↑(univ : Finset (Fin (K + 1)))) :=
    fun k1 _ k2 _ h => gf_aux_lNode_inj K h
  rw [Finset.prod_image hinj, Finset.prod_singleton]
  have hL : ∀ k ∈ (univ : Finset (Fin (K + 1))),
      (b.cpt (lNode K k) (b.paVal (lNode K k) (gf_aux_val K l a y))).weights
        (gf_aux_val K l a y (lNode K k)) =
        (b.cpt (lNode K k)
          (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
          (l k) := by
    intro k _
    rw [gf_aux_paVal_lNode, gf_aux_val_lNode]
  rw [Finset.prod_congr rfl hL]
  have hY : (b.cpt (yNode K) (b.paVal (yNode K) (gf_aux_val K l a y))).weights
      (gf_aux_val K l a y (yNode K)) =
      (b.cpt (yNode K)
        (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
        y := by
    rw [gf_aux_paVal_yNode, gf_aux_val_yNode]
  rw [hY]

private theorem gf_aux_valEquiv_apply {α : Type*} (K : ℕ) (l a' : Fin (K + 1) → α) (y : α) :
    (gf_aux_valEquiv K).toFun (l, (a', y)) = gf_aux_val K l a' y := rfl

/-- **The g-formula is the truncated factorization** on the time-ordered causal DAG
(Richardson and Rotnitzky 2014, §2.2, eq. (5), after Robins 1986; Pearl 2009, eq. (3.10); the
point-mass form on p. 275 of Hernán and Robins, *What If*). Let `b` be a Bayesian network whose
nodes are `L₀, A₀, …, L_K, A_K, Y` in this order, with no latent nodes, and `f` an outcome
readout. If the plan `ā` satisfies positivity for the observational joint, then the g-formula
of `ā` is the mean of `f(Y)` under `do(Ā = ā)`, computed by `BayesNet.mutilateSet` on the
treatment nodes. Positivity cannot be dropped: two networks that differ only in a table entry
at a parent value of probability `0` have the same joint, hence the same g-formula, and can
have different interventional means. -/
theorem gFormula_toObsModel_eq_mutilateSet {α : Type*} [Fintype α] [Nonempty α]
    (b : BayesNet α (2 * K + 3)) (f : α → ℝ) (a : Fin (K + 1) → α)
    (hpos : (b.toObsModel f).Positive a) :
    (b.toObsModel f).gFormula a =
      ∑ x, (b.mutilateSet (treatNodes K) (planVec K a)).joint x * f (x (yNode K)) := by
  classical
  have hreidx : (∑ x : Fin (2 * K + 3) → α,
        (b.mutilateSet (treatNodes K) (planVec K a)).joint x * f (x (yNode K))) =
      ∑ l : Fin (K + 1) → α, ∑ a' : Fin (K + 1) → α, ∑ y : α,
        (b.mutilateSet (treatNodes K) (planVec K a)).joint (gf_aux_val K l a' y) *
          f (gf_aux_val K l a' y (yNode K)) := by
    have h1 : (∑ x : Fin (2 * K + 3) → α,
          (b.mutilateSet (treatNodes K) (planVec K a)).joint x * f (x (yNode K))) =
        (∑ p : (Fin (K + 1) → α) × (Fin (K + 1) → α) × α,
          (b.mutilateSet (treatNodes K) (planVec K a)).joint
            ((gf_aux_valEquiv K).toFun p) *
          f (((gf_aux_valEquiv K).toFun p) (yNode K))) :=
      (Equiv.sum_comp (gf_aux_valEquiv K) _).symm
    rw [h1]
    simp only [Fintype.sum_prod_type, gf_aux_valEquiv_apply]
  have hmid : ∀ l : Fin (K + 1) → α,
      (∑ a' : Fin (K + 1) → α, ∑ y : α,
        (b.mutilateSet (treatNodes K) (planVec K a)).joint (gf_aux_val K l a' y) *
          f (gf_aux_val K l a' y (yNode K))) =
      (∏ k : Fin (K + 1), (b.cpt (lNode K k)
        (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
        (l k)) *
        (∑ yv : α, (b.cpt (yNode K)
          (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
          yv * f yv) := by
    intro l
    have hpt : ∀ y : α,
        (b.mutilateSet (treatNodes K) (planVec K a)).joint (gf_aux_val K l a y) *
          f (gf_aux_val K l a y (yNode K)) =
        (∏ k : Fin (K + 1), (b.cpt (lNode K k)
          (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
          (l k)) *
          (((b.cpt (yNode K)
            (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
            y) * f y) := by
      intro y
      rw [gf_aux_mut_eq, gf_aux_val_yNode]
      exact mul_assoc _ _ _
    rw [Fintype.sum_eq_single _
      (fun a' ha' => Finset.sum_eq_zero
        (fun y _ => gf_aux_mut_eq_zero K b f l a' a y ha'))]
    simp only [hpt]
    exact (Finset.mul_sum univ
      (fun yv : α => (b.cpt (yNode K)
        (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
        yv * f yv)
      (∏ k : Fin (K + 1), (b.cpt (lNode K k)
        (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
        (l k))).symm
  have hLHS : (b.toObsModel f).gFormula a =
      ∑ l : Fin (K + 1) → α,
        (∏ k : Fin (K + 1), (b.cpt (lNode K k)
          (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
          (l k)) *
        (∑ yv : α, (b.cpt (yNode K)
          (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
          yv * f yv) := by
    have h1 : (b.toObsModel f).gFormula a =
        ∑ l : Fin (K + 1) → α, cmean (b.toObsModel f).p (b.toObsModel f).Y
          (univ.filter ((b.toObsModel f).HistT K l a)) *
          ∏ k : Fin (K + 1), (b.toObsModel f).condL a l k.val := rfl
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => gf_aux_term_eq K b f l a hpos
  have hRHS : (∑ l : Fin (K + 1) → α, ∑ a' : Fin (K + 1) → α, ∑ y : α,
        (b.mutilateSet (treatNodes K) (planVec K a)).joint (gf_aux_val K l a' y) *
          f (gf_aux_val K l a' y (yNode K))) =
      ∑ l : Fin (K + 1) → α,
        (∏ k : Fin (K + 1), (b.cpt (lNode K k)
          (fun j => gf_aux_pre K l a (2 * k.val) j.val : b.pa (lNode K k) → α)).weights
          (l k)) *
        (∑ yv : α, (b.cpt (yNode K)
          (fun j => gf_aux_pre K l a (2 * K + 2) j.val : b.pa (yNode K) → α)).weights
          yv * f yv) := by
    refine Finset.sum_congr rfl fun l _ => hmid l
  rw [hreidx, hLHS, hRHS]

end Cslib.MachineLearning.GraphicalModels.GFormula
