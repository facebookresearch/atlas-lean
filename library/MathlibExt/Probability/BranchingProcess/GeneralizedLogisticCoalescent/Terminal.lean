/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Transforms

/-!
# Normalized family sizes at a late sampling time

Under `IsGeneralizedLogistic Λ ρ T`, let the observation times be nondecreasing and
let `M` agree almost surely with `martingaleLimit ρ` under the intrinsic step law.
Condition on at least `m` individuals at the sampling time `T κ`. As `κ` tends to infinity,
the mean history probability for `m` draws without replacement tends to the intrinsic
expectation of the terminal weight computed from independent copies of `M`.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching.Splitting

local notation "Pop" => Finset (List ℕ)
local notation "Part" m => Finpartition (Finset.univ : Finset (Fin m))
variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
variable {m r : ℕ} (X : Fin (r + 1) → Pop) (γ : Fin (r + 1) → Part m)
local notation "A" => X (Fin.last r)
local notation "L" => (fun _ : ℕ ↦ ρ)
local notation "P" => stepLaw L

/-- Sample from a vector of masses on the last observed population after dividing by the
total mass. A zero total gives zero weights. -/
noncomputable def normalizedWeight (w : X (Fin.last r) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (treeWeight X γ (fun a ↦ w a / ∑ i, w i))

private lemma normalizedWeight_le {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) : normalizedWeight X γ w ≤ 1 := by
  let p := fun a ↦ w a / ∑ i, w i
  have hp (a) : 0 ≤ p a := div_nonneg (hw a) (sum_nonneg fun i _ ↦ hw i)
  have hsum : ∑ a, p a ≤ 1 := by
    unfold p
    rw [← sum_div]
    exact div_self_le_one _
  apply ENNReal.ofReal_le_one.mpr
  calc
    treeWeight X γ p ≤ ∑ x : Fin m → A, ∏ i, p (x i) := by
      apply sum_le_sum
      intro x _
      split
      · exact le_rfl
      · exact prod_nonneg fun _ _ ↦ hp _
    _ = (∑ a, p a) ^ m := by
      simpa using (Fintype.prod_sum (fun _ : Fin m ↦ p)).symm
    _ ≤ 1 := pow_le_one₀ (sum_nonneg fun a _ ↦ hp a) hsum

private lemma normalized_limit [Nonempty (A : Type)] {w : A → ℝ} {f : ℕ → A → ℝ}
    {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) (hw : ∀ i, 0 < w i)
    (hf : ∀ i, Tendsto (fun n ↦ c n * f n i) atTop (𝓝 (w i))) :
    Tendsto (fun n ↦ normalizedWeight X γ (f n)) atTop (𝓝 (normalizedWeight X γ w)) := by
  have hs : 0 < ∑ i, w i := sum_pos (fun i _ ↦ hw i) univ_nonempty
  have ht := tendsto_finsetSum univ (fun i _ ↦ hf i)
  have hratio : Tendsto (fun n a ↦ f n a / ∑ i, f n i) atTop (𝓝 (fun a ↦ w a / ∑ i, w i)) := by
    refine tendsto_pi_nhds.mpr fun a ↦ ((hf a).div ht hs.ne').congr' ?_
    filter_upwards with n
    rw [Pi.div_apply, ← mul_sum, mul_div_mul_left _ _ (hc n).ne']
  exact ENNReal.tendsto_ofReal ((continuous_treeWeight X γ).continuousAt.tendsto.comp hratio)

/-- Mean tree weight of independent terminal masses, conditional on the observations.
The function `M` is evaluated on a fresh copy of the intrinsic process for each label. -/
noncomputable def terminalWeight (ρ : ℕ → ℝ≥0) (M : Steps → ℝ)
    (X : Fin (r + 1) → Pop) (γ : Fin (r + 1) → Part m) :=
  ∫⁻ ω, normalizedWeight X γ (fun a ↦ M (ω a))
    ∂Measure.pi (fun _ : X (Fin.last r) ↦ stepLaw (fun _ ↦ ρ))

variable (h : IsGeneralizedLogistic Λ ρ T) {M : Steps → ℝ}

private lemma value_iid (h : IsGeneralizedLogistic Λ ρ T)
    (ha : (A).Nonempty) (hs : ∀ i, IsAntichain (@List.IsPrefix ℕ) ↑(X i))
    (hx : ∀ i, HasAncestors (X i) A) (s : ℝ≥0) :
    value L A s (fun Z ↦ ENNReal.ofReal (iidTreeProb X γ Z)) =
      ∫⁻ ω, normalizedWeight X γ (fun a ↦ (size L (ω a) s : ℝ)) ∂Measure.pi (fun _ : A ↦ P) := by
  let G := fun y : A → ℕ ↦ normalizedWeight X γ (fun i ↦ y i)
  have hg := measurable_of_countable G
  have hm : Measurable (fun ω (a : A) ↦ descendantCount a (atTime L A ω s)) :=
    (measurable_of_countable (fun Z : Pop ↦ fun a : A ↦ descendantCount a Z)).comp
      (measurable_atTime L A measurable_const measurable_id)
  have hz : Measurable (fun ω : A → Steps ↦ fun a ↦ size L (ω a) s) :=
    Measurable.of_eval fun i ↦ (measurable_size s).comp (measurable_pi_apply i)
  refine Eq.trans ?_ (lintegral_map (f := G) hg hz)
  rw [← map_counts h ha (hs _) s, lintegral_map hg hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_frontier h ha (hs _)] with ω hw
  have hd := (hw s).2.2
  rw [iidTreeProb_eq_treeWeight X γ hx (fun i ↦ (hx i).trans hd (hs i))]
  simp only [G, normalizedWeight, ← Nat.cast_sum, hd.sum_counts]
  rfl

include h

/-- Assume `IsGeneralizedLogistic Λ ρ T` and that `M` equals `martingaleLimit ρ` almost surely
under the intrinsic step law. Under the product of this law over any finite index type, almost
surely for every index `i`, `M (ω i)` is positive and the intrinsic size in copy `i` multiplied
by `exp (-(growthRate ρ * s))` converges to `M (ω i)` as `s` tends to infinity. -/
lemma ae_copies {ι : Type} [Fintype ι] (he : M =ᵐ[P] martingaleLimit ρ) :
    ∀ᵐ ω ∂Measure.pi (fun _ : ι ↦ P), ∀ i, 0 < M (ω i) ∧
      Tendsto (fun s : ℝ≥0 ↦ Real.exp (-(growthRate ρ * s)) * size L (ω i) s)
        atTop (𝓝 (M (ω i))) := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have ht := Measure.tendsto_eval_ae_ae (μ := fun _ : ι ↦ P) (i := i)
  exact ht.eventually ((he.and h.ae_tendsto_martingaleLimit).mono fun ω hw ↦ hw.1.symm ▸ hw.2)

private lemma tendsto_value (he : M =ᵐ[P] martingaleLimit ρ)
    (ha : (A).Nonempty) (hs : ∀ i, IsAntichain (@List.IsPrefix ℕ) ↑(X i))
    (hx : ∀ i, HasAncestors (X i) A) {U : ℕ → ℝ≥0} (hu : Tendsto U atTop atTop) :
    Tendsto (fun n ↦ value L A (U n) (fun Z ↦ ENNReal.ofReal (iidTreeProb X γ Z))) atTop
      (𝓝 (terminalWeight ρ M X γ)) := by
  simp_rw [value_iid X γ h ha hs hx]
  have : Nonempty (A : Type) := ha.to_subtype
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) ?_
    (fun n ↦ ae_of_all _ fun ω ↦ normalizedWeight_le X γ (fun _ ↦ Nat.cast_nonneg _))
    (by simp) ?_
  · intro n
    exact (measurable_of_countable (fun y : A → ℕ ↦ normalizedWeight X γ (fun i ↦ y i))).comp
      (Measurable.of_eval fun i ↦ (measurable_size (U n)).comp (measurable_pi_apply i))
  · filter_upwards [ae_copies (ι := A) h he] with ω hw
    exact normalized_limit X γ (c := fun n ↦ Real.exp (-(growthRate ρ * U n)))
      (fun _ ↦ Real.exp_pos _) (fun i ↦ (hw i).1) (fun i ↦ (hw i).2.comp hu)


private lemma terminalWeight_le (he : M =ᵐ[P] martingaleLimit ρ) :
    terminalWeight ρ M X γ ≤ 1 :=
  lintegral_le_const ((ae_copies (ι := A) h he).mono fun _ hw ↦
    normalizedWeight_le X γ (fun a ↦ (hw a).1.le))

variable {t : Fin (r + 1) → ℝ≥0}

private lemma intrinsic_limit (he : M =ᵐ[P] martingaleLimit ρ) (ht : Monotone t)
    {U : ℕ → ℝ≥0} (hu : Tendsto U atTop atTop) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (iidTreeProb (population L ω ∘ t) γ
      (population L ω (t (Fin.last r) + U n))) ∂P) atTop
      (𝓝 (∫⁻ ω, terminalWeight ρ M (population L ω ∘ t) γ ∂P)) := by
  let F := fun (Y : Fin (r + 1) → Pop) (_ : Pop) Z ↦ ENNReal.ofReal (iidTreeProb Y γ Z)
  have hm : Measurable (fun ω i ↦ population L ω (t i)) :=
    Measurable.of_eval fun i ↦ measurable_population L (measurable_const (a := t i))
  have ha := measurable_population L (measurable_const (a := t (Fin.last r)))
  have hh (n) := markov_at h (s := t (Fin.last r)) t (fun i ↦ ht (Fin.le_last _)) (U n) F
  refine Tendsto.congr' (Eventually.of_forall fun n ↦ (hh n).symm) ?_
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) ?_ ?_ (by simp) ?_
  · intro n
    have hf := (measurable_of_countable (fun p : Pop × (Fin (r + 1) → Pop) ↦
      value L p.1 (U n) (F p.2 p.1))).comp (ha.prodMk hm)
    exact hf
  · intro n
    refine ae_of_all _ fun ω ↦ lintegral_le_const (ae_of_all _ fun η ↦ ?_)
    exact ENNReal.ofReal_le_one.mpr (iidTreeProb_mem (population L ω ∘ t) γ
      (atTime L (population L ω (t (Fin.last r))) η (U n))).2
  · filter_upwards [ae_root h, ae_history h] with ω hw hp
    exact tendsto_value (population L ω ∘ t) γ h he (hw _).1 (fun _ ↦ (hw _).2)
      (fun i ↦ hp _ _ (ht (Fin.le_last i))) hu

/-- Assume `IsGeneralizedLogistic Λ ρ T` and nondecreasing observation times `t`.
Let `M` equal `martingaleLimit ρ` almost surely under `stepLaw (fun _ ↦ ρ)`. Under
`stepLaw (Λ κ)`, condition on at least `m` individuals being available at `T κ`. The
mean probability of history `γ` for `m` draws without replacement then tends, as `κ`
tends to infinity, to the intrinsic expectation of `terminalWeight ρ M` for the observed
populations and `γ`. -/
theorem tendsto_terminalWeight (he : M =ᵐ[P] martingaleLimit ρ) (ht : Monotone t) :
    Tendsto (fun κ ↦ ∫ ω, sampleTreeProb (population (Λ κ) ω) (T κ ω) t γ
      ∂(stepLaw (Λ κ))[|{ω | m ≤ size (Λ κ) ω (T κ ω)}]) atTop
      (𝓝 (∫⁻ ω, terminalWeight ρ M (population L ω ∘ t) γ ∂P).toReal) := by
  let U := fun n : ℕ ↦ (n : ℝ≥0) + 1
  have hu : Tendsto U atTop atTop := tendsto_atTop_mono (fun _ ↦ le_self_add)
    tendsto_natCast_atTop_atTop
  have hn : (∫⁻ ω, terminalWeight ρ M (population L ω ∘ t) γ ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (lintegral_le_const (ae_of_all _ fun ω ↦ terminalWeight_le _ γ h he))
  refine Sampling.tendsto_of_intrinsic γ t h ht (U := fun n ↦ t (Fin.last r) + U n)
    (fun n ↦ by unfold U; positivity) (tendsto_atTop_mono (fun _ ↦ le_add_self) hu) ?_
  refine ((ENNReal.tendsto_toReal hn).comp (intrinsic_limit γ h he ht hu)).congr' ?_
  filter_upwards with n
  have hm : Measurable (fun ω i ↦ population L ω (t i)) :=
    Measurable.of_eval fun i ↦ measurable_population L (measurable_const (a := t i))
  have hi := (measurable_of_countable (fun p : (Fin (r + 1) → Pop) × Pop ↦
    iidTreeProb p.1 γ p.2)).comp (hm.prodMk (measurable_population L
      (measurable_const (a := t (Fin.last r) + U n))))
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (iidTreeProb_mem _ γ _).1)
    hi.aestronglyMeasurable).symm

end ProbabilityTheory.SizeDependentBranching.Splitting
