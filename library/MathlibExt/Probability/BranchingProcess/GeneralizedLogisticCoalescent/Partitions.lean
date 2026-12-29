/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Assignments
public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Transforms
import MathlibExt.Probability.Process.PoissonProcess

/-!
# The partition recursion

Assume `IsGeneralizedLogistic Λ ρ T`, a positive sample size, and a positive Laplace
argument. For strictly increasing times starting at zero and partitions refining from
one block, the intrinsic expected score factors over steps and blocks. Each factor is
a derivative of the size generating function of the corresponding interval.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching.Splitting

local notation "Pop" => Finset (List ℕ)
local notation "Part" m => Finpartition (Finset.univ : Finset (Fin m))
variable {m r : ℕ} {A Z : Pop}
variable {X : Fin (r + 1) → Pop} {γ : Fin (r + 1) → Part m} {β : Part m}

open Classical in
/-- Sum over ordered assignments of the sample to `A` inducing history `γ`. Each contributes
`z` raised to the natural number difference between the size of `A` and the number of
blocks at the last observation. -/
noncomputable def score (A : Pop) (X : Fin (r + 1) → Pop) (γ : Fin (r + 1) → Part m)
    (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x : Fin m → A, if treeEvent X γ (fun i ↦ (x i).val)
    then z ^ (A.card - (γ (Fin.last r)).parts.card) else 0

private lemma earlier (hs : ∀ k, IsAntichain (@List.IsPrefix ℕ) ↑(X k))
    (hx : ∀ k, HasAncestors (X k) A) (hz : HasAncestors A Z) (y : Fin m → Z) :
    treeEvent (Fin.snoc X Z) (Fin.snoc γ β) (fun i ↦ (y i).val) ↔
      treeEvent X γ (fun i ↦ (hz.ancestor (y i)).val) ∧
        ancestralPartition Z (fun i ↦ (y i).val) = β := by
  have hp (k) := (hx k).partition_eq ((hx k).trans hz (hs k))
    (x := fun i ↦ (hz.ancestor (y i)).val)
    (y := fun i ↦ (y i).val) (fun i ↦ (hz.ancestor (y i)).2) (fun i ↦ (y i).2)
    (fun i ↦ hz.prefix (y i))
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, by simpa using h (Fin.last _)⟩
    simpa only [Fin.snoc_castSucc, hp] using h i.castSucc
  · rintro ⟨h, he⟩ i
    cases i using Fin.lastCases with
    | last => simpa using he
    | cast i => simpa only [Fin.snoc_castSucc, hp] using h i

private noncomputable def offspringWeight (z : ℝ≥0∞) (k n : ℕ) :=
  (n.descFactorial k : ℝ≥0∞) * z ^ (n - k)

open Classical in
private lemma score_snoc (hs : ∀ k, IsAntichain (@List.IsPrefix ℕ) ↑(X k))
    (hx : ∀ k, HasAncestors (X k) (X (Fin.last r))) (hz : HasAncestors (X (Fin.last r)) Z)
    (hc : IsAntichain (@List.IsPrefix ℕ) ↑Z) (hb : β ≤ γ (Fin.last r)) (z : ℝ≥0∞) :
    score Z (Fin.snoc X Z) (Fin.snoc γ β) z =
      ∑ x : Fin m → X (Fin.last r), if treeEvent X γ (fun i ↦ (x i).val) then
        ∏ a : X (Fin.last r), offspringWeight z (blockCount β (univ.filter (fun i ↦ x i = a)))
          (descendantCount a Z) else 0 := by
  unfold score
  rw [Fin.snoc_last, ← sum_fiberwise univ (fun y : Fin m → Z ↦ hz.ancestor ∘ y)]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases he : treeEvent X γ (fun i ↦ (x i).val)
  · unfold offspringWeight
    rw [ite_eq_left he, ← weighted_choices (hs _) hc hz hb (he (Fin.last r)) z,
      Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
    rw [← sum_filter, filter_filter]
    congr 1
    ext y
    simp only [mem_filter, earlier hs hx hz, mem_univ, true_and]
    exact and_congr_right fun hy ↦ and_iff_right (by
      simpa only [← hy, Function.comp_apply] using he)
  · rw [ite_eq_right he]
    refine sum_eq_zero fun y hy ↦ ite_eq_right fun h ↦ he ?_
    simpa only [← (mem_filter.mp hy).2, Function.comp_apply] using ((earlier hs hx hz y).mp h).1

variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
variable (h : IsGeneralizedLogistic Λ ρ T) {v : ℝ}
local notation "L" => (fun _ : ℕ ↦ ρ)
local notation "P" => stepLaw L

private noncomputable def argument (ρ : ℕ → ℝ≥0) (s : ℝ≥0) (v : ℝ) :=
  Real.exp (-(growthRate ρ * s)) * v

include h

private lemma value_score (hs : ∀ k, IsAntichain (@List.IsPrefix ℕ) ↑(X k))
    (hx : ∀ k, HasAncestors (X k) (X (Fin.last r))) (ha : (X (Fin.last r)).Nonempty)
    (hb : β ≤ γ (Fin.last r)) (hv : 0 < v) (s : ℝ≥0) :
    value L (X (Fin.last r)) s (fun Z ↦ score Z (Fin.snoc X Z) (Fin.snoc γ β)
      (ENNReal.ofReal (laplaceLimit ρ (argument ρ s v)))) =
      score (X (Fin.last r)) X γ (ENNReal.ofReal (laplaceLimit ρ v)) *
        ∏ b ∈ (γ (Fin.last r)).parts, ENNReal.ofReal
          (iteratedDeriv (blockCount β b) (sizePGF ρ s) (laplaceLimit ρ (argument ρ s v))) := by
  classical
  let A := X (Fin.last r)
  let z := ENNReal.ofReal (laplaceLimit ρ (argument ρ s v))
  let g := fun b : Finset (Fin m) ↦ offspringWeight z (blockCount β b)
  let G := fun b ↦ ∫⁻ ω, g b (size L ω s) ∂P
  have h0 : G ∅ = ENNReal.ofReal (laplaceLimit ρ v) := by
    have he : blockCount β ∅ = 0 := by
      simp [blockCount]
    simpa [G, g, he, offspringWeight, z, argument] using laplace_power h hv s
  have hg (b) : G b = ENNReal.ofReal
      (iteratedDeriv (blockCount β b) (sizePGF ρ s) (laplaceLimit ρ (argument ρ s v))) :=
    (sizePGF_deriv s _ (laplace_mem h (mul_pos (Real.exp_pos _) hv))).2.symm
  let F := fun (x : Fin m → A) (Z : Pop) ↦ if treeEvent X γ (fun i ↦ (x i).val)
    then ∏ a : A, g (univ.filter (fun i ↦ x i = a)) (descendantCount a Z) else 0
  refine Eq.trans (b := ∫⁻ ω, ∑ x : Fin m → A, F x (atTime L A ω s) ∂P) ?_ ?_
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_frontier h ha (hs _)] with ω hw
    exact score_snoc hs hx (hw s).2.2 (hw s).2.1 hb z
  have hm (x : Fin m → A) : Measurable fun ω ↦ F x (atTime L A ω s) :=
    (measurable_of_countable (F x)).comp (measurable_atTime L A measurable_const measurable_id)
  rw [lintegral_finsetSum _ (fun x _ ↦ hm x), score, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases he : treeEvent X γ (fun i ↦ (x i).val)
  · simp only [F, he, ↓reduceIte]
    refine (value_counts h ha (hs _) s
      (fun a ↦ g (univ.filter (fun i ↦ x i = a)))).trans ?_
    refine (prod_blocks (hs _) (he (Fin.last r)) G).trans ?_
    rw [h0]
    exact congrArg (_ * ·) (prod_congr rfl fun b _ ↦ hg b)
  · simp [F, he]


omit h in
/-- For a positive sample size `m` and any extended nonnegative `z`, the score is one when the
assignment population and the sole observed population are both `{[]}` and the prescribed
partition has one block. -/
lemma score_root (hm : 0 < m) (z : ℝ≥0∞) :
    score {[]} (fun _ : Fin 1 ↦ {[]}) (fun _ ↦ (⊤ : Part m)) z = 1 := by
  have he (x : Fin m → ({[]} : Pop)) :
      treeEvent (fun _ : Fin 1 ↦ {[]}) (fun _ ↦ (⊤ : Part m)) (fun i ↦ (x i).val) :=
    fun _ ↦ ancestralPartition_root _
  have hc : 1 ≤ (⊤ : Part m).parts.card := by
    apply card_pos.mpr
    apply Finpartition.parts_nonempty
    exact (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0, hm⟩, mem_univ _⟩).ne_empty
  simp [score, he, Nat.sub_eq_zero_of_le hc]

omit h in
private lemma argument_add (s u : ℝ≥0) :
    argument ρ u (argument ρ s v) = argument ρ (s + u) v := by
  simp only [argument, NNReal.coe_add, mul_add, neg_add, Real.exp_add]
  ring

omit h in
private lemma population_zero :
    ∀ᵐ ω ∂P, population L ω 0 = {[]} := by
  open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion in
    filter_upwards [ae_strictMono_jumpTime L {[]},
      PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L)] with ω hs hp
    have he : JumpHold.jumpTime (holdRate L) {[]} ω 0 = ((0 : ℝ≥0) : ℝ) := by
      simp [JumpHold.jumpTime]
    exact JumpHold.path_eq_ctmcJumpChain (k := 0) (holdRate_pos L) (fun i ↦ (hp i).le)
      he.le (he ▸ hs (Nat.lt_succ_self 0))

omit h in
private lemma measurable_score (t : Fin (r + 1) → ℝ≥0) (γ : Fin (r + 1) → Part m) (z : ℝ≥0∞) :
    Measurable (fun ω ↦ score (population L ω (t (Fin.last r))) (population L ω ∘ t) γ z) := by
  have hm : Measurable (fun ω i ↦ population L ω (t i)) :=
    Measurable.of_eval fun i ↦ measurable_population L (measurable_const (a := t i))
  have hh := (measurable_of_countable (fun p : Pop × (Fin (r + 1) → Pop) ↦ score p.1 p.2 γ z)).comp
    ((measurable_population L (measurable_const (a := t (Fin.last r)))).prodMk hm)
  exact hh

/-- Assume `IsGeneralizedLogistic Λ ρ T`, `m > 0`, and `v > 0`. Let the observation times
increase strictly from `t₀ = 0`, with `γ₀ = ⊤` and `γᵢ₊₁ ≤ γᵢ` at every step. Under the
intrinsic law `stepLaw (fun _ ↦ ρ)`, put `zᵢ = laplaceLimit ρ (exp (−growthRate ρ * tᵢ) * v)`.
The expected score at the last observation with weight `zᵣ` is the product over steps `i`
and blocks `b` of `γᵢ` of the derivative of `sizePGF ρ (tᵢ₊₁ − tᵢ)` at `zᵢ₊₁` of order
`blockCount γᵢ₊₁ b`, with each factor converted by `ENNReal.ofReal`. -/
theorem expected_score {t : Fin (r + 1) → ℝ≥0} (hm : 0 < m) (ht0 : t 0 = 0) (ht : StrictMono t)
    (hγ0 : γ 0 = ⊤) (hγ : ∀ i : Fin r, γ i.succ ≤ γ i.castSucc) (hv : 0 < v) :
    (∫⁻ ω, score (population L ω (t (Fin.last r))) (population L ω ∘ t) γ
      (ENNReal.ofReal (laplaceLimit ρ (Real.exp (-(growthRate ρ * t (Fin.last r))) * v))) ∂P) =
      ∏ i : Fin r, ∏ b ∈ (γ i.castSucc).parts, ENNReal.ofReal
        (iteratedDeriv (blockCount (γ i.succ) b) (sizePGF ρ (t i.succ - t i.castSucc))
          (laplaceLimit ρ (Real.exp (-(growthRate ρ * t i.succ)) * v))) := by
  induction r with
  | zero =>
    rw [prod_of_isEmpty]
    refine Eq.trans ?_ (show (∫⁻ _ : Steps, (1 : ℝ≥0∞) ∂P) = 1 by simp)
    refine lintegral_congr_ae ?_
    filter_upwards [population_zero (ρ := ρ)] with ω hw
    have et : t = fun _ ↦ 0 := funext fun i ↦ (congrArg t (show i = 0 by omega)).trans ht0
    have eg : γ = fun _ ↦ ⊤ := funext fun i ↦ (congrArg γ (show i = 0 by omega)).trans hγ0
    rw [et, eg, hw, Function.comp_def]
    simp only [hw]
    exact score_root hm _
  | succ r ih =>
    let u := fun i : Fin (r + 1) ↦ t i.castSucc
    let δ := fun i : Fin (r + 1) ↦ γ i.castSucc
    let s := u (Fin.last r)
    let d := t (Fin.last (r + 1)) - s
    let β := γ (Fin.last (r + 1))
    let z := ENNReal.ofReal (laplaceLimit ρ (argument ρ (t (Fin.last (r + 1))) v))
    have hu : StrictMono u := fun _ _ hij ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hsd : s + d = t (Fin.last (r + 1)) :=
      add_tsub_cancel_of_le (ht.monotone (Fin.le_last _))
    have hv' : 0 < argument ρ s v := mul_pos (Real.exp_pos _) hv
    have he := markov_at h (s := s) u (fun i ↦ hu.monotone (Fin.le_last i)) d
      (fun X _ Z ↦ score Z (Fin.snoc X Z) (Fin.snoc δ β) z)
    rw [hsd] at he
    rw [Fin.prod_univ_castSucc]
    refine Eq.trans ?_ (he.trans ?_)
    · have eg : Fin.snoc δ β = γ := Fin.snoc_init_self γ
      refine lintegral_congr fun ω ↦ ?_
      have ex : Fin.snoc (population L ω ∘ u) (population L ω (t (Fin.last (r + 1)))) =
          population L ω ∘ t :=
        Fin.snoc_init_self (population L ω ∘ t)
      rw [ex, eg]
      rfl
    have hi := ih (γ := δ) (t := u) ht0 hu hγ0 (fun i ↦ hγ i.castSucc)
    refine Eq.trans ?_ (congrArg (· * _) hi)
    rw [← lintegral_mul_const _ (measurable_score u δ _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_history h, ae_root h] with ω hw hr
    have hf := value_score h (X := population L ω ∘ u) (γ := δ) (β := β)
      (fun i ↦ (hr _).2) (fun i ↦ hw _ _ (hu.monotone (Fin.le_last i))) (hr _).1
      (hγ (Fin.last r)) hv' d
    simp only [argument_add, hsd] at hf
    exact hf

end ProbabilityTheory.SizeDependentBranching.Splitting
