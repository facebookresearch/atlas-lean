/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Deterministic restart versus an independent renewal clock -/

public section

open MeasureTheory Set Filter Finset
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory.Restart

local notation "T₊" => Ioi (0 : ℝ≥0∞)
local notation "R₊" => Ioi (0 : ℝ≥0)
local notation "Trial" => T₊ × R₊

private abbrev win : Set Trial := {z | (z.1 : ℝ≥0∞) ≤ (z.2.val : ℝ≥0∞)}
private abbrev spent (z : Trial) : ℝ≥0∞ := min z.1.val z.2.val
private lemma win_meas : MeasurableSet win :=
  measurableSet_le (measurable_subtype_coe.comp measurable_fst)
    ((measurable_subtype_coe.comp measurable_snd).coe_nnreal_ennreal)
private lemma spent_meas : Measurable spent := by unfold spent; fun_prop

/-- **Elapsed time under repeated restart.** In trial $n$ let $T_n\in(0,\infty]$ be the
uninterrupted completion time and $R_n\in(0,\infty)$ the deadline. Elapsed time is the sum
of the durations $\min(T_n,R_n)$ up to and including the first trial with $T_n\le R_n$.
If there is no such trial, elapsed time is infinite.

Source: A. Pal and S. Reuveni, *First Passage Under Restart*,
[Eq. (1), p. 2](https://arxiv.org/pdf/1607.06048#page=2), for the trial decomposition.
Their convention restarts on a tie; here a tie is a completion. -/
noncomputable def elapsed (ω : ℕ → Trial) : ℝ≥0∞ := by
  classical
  exact if ∃ n, ω n ∈ win then
    ∑' n, (∏ i ∈ range n, if ω i ∈ win then (0 : ℝ≥0∞) else 1) * spent (ω n)
  else ⊤

/-- **Measurability of elapsed completion time under restart.** The total time through the
first successful trial, set to infinity on paths that never succeed, is measurable in the
sequence of completion times and deadlines.

Source: A. Pal and S. Reuveni, *First Passage Under Restart*,
[Eq. (1), p. 2](https://arxiv.org/pdf/1607.06048#page=2), for the trial model.
The path-space measurability statement uses completion on ties. -/
@[fun_prop] theorem measurable_elapsed : Measurable elapsed := by
  classical
  have hs (i : ℕ) := (measurable_pi_apply (X := fun _ : ℕ ↦ Trial) i) win_meas
  unfold elapsed; apply Measurable.ite
  · simp only [Set.ofPred_exists]; exact MeasurableSet.iUnion hs
  · apply Measurable.tsum; intro n
    exact ((Finset.range n).measurable_prod (fun i _ ↦ Measurable.ite (hs i)
      measurable_const measurable_const)).mul (spent_meas.comp (measurable_pi_apply n))
  · exact measurable_const

private lemma trial_mean (L : Measure Trial) [IsProbabilityMeasure L] (hp : 0 < L win) :
    (∫⁻ ω, elapsed ω ∂Measure.infinitePi (fun _ : ℕ ↦ L)) = (∫⁻ z, spent z ∂L) / L win := by
  classical
  let M := Measure.infinitePi (fun _ : ℕ ↦ L)
  let q := L winᶜ
  have hq : q = 1 - L win := prob_compl_eq_one_sub win_meas
  have hq' : 1 - q = L win := by rw [hq, ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one)]
  have hq1 : q < 1 := by rw [hq]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  -- A never-ending string of failures lies in every finite failure cylinder.
  have hs : ∀ᵐ ω ∂M, ∃ n, ω n ∈ win := by
    rw [ae_iff]; apply le_antisymm _ bot_le
    apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1)
    refine Eventually.of_forall fun n ↦ ?_
    calc M {ω | ¬∃ n, ω n ∈ win} ≤ M ((Finset.range n : Set ℕ).pi (fun _ ↦ winᶜ)) :=
           measure_mono fun ω h i _ ↦ fun hi ↦ h ⟨i, hi⟩
         _ = q ^ n := by rw [Measure.infinitePi_pi _ (fun _ _ ↦ win_meas.compl)]; simp [q]
  let miss (z : Trial) : ℝ≥0∞ := if z ∈ win then 0 else 1
  have hf : Measurable miss := Measurable.ite win_meas measurable_const measurable_const
  have hfint : (∫⁻ z, miss z ∂L) = q := by
    rw [show miss = winᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) by
      funext z; by_cases hz : z ∈ win <;> simp only [miss, indicator, mem_compl_iff, hz,
        not_true_eq_false, not_false_eq_true, ite_true, ite_false]]
    rw [lintegral_indicator win_meas.compl]; simp [q]
  let term (n : ℕ) (ω : ℕ → Trial) := (∏ i ∈ range n, miss (ω i)) * spent (ω n)
  have hterm (n) : Measurable (term n) :=
    ((range n).measurable_prod fun i _ ↦ hf.comp (measurable_pi_apply i)).mul
      (spent_meas.comp (measurable_pi_apply n))
  -- The first n failure indicators use different trials from the nth duration.
  have ht (n) : (∫⁻ ω, term n ω ∂M) = q ^ n * ∫⁻ z, spent z ∂L := by
    let g (i : ℕ) := if i = n then spent else miss
    have hg (i) : Measurable (g i) := by dsimp [g]; split <;> first | exact spent_meas | exact hf
    have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun (range (n + 1))
      (fun i (ω : ℕ → Trial) ↦ g i (ω i)) (iIndepFun_infinitePi (P := fun _ ↦ L) hg)
      (fun i ↦ (hg i).comp (measurable_pi_apply i))
    have hmap (i) : (∫⁻ ω, g i (ω i) ∂M) = ∫⁻ z, g i z ∂L := by
      rw [← lintegral_map (hg i) (measurable_pi_apply i), Measure.infinitePi_map_eval]
    change (∫⁻ ω, ∏ i ∈ range (n + 1), g i (ω i) ∂M) =
      ∏ i ∈ range (n + 1), (∫⁻ ω, g i (ω i) ∂M) at hprod
    have step (ω : ℕ → Trial) : (∏ i ∈ range (n + 1), g i (ω i)) = term n ω := by
      rw [prod_range_succ]; simp only [g, ite_eq_left rfl, term]; congr 1
      exact prod_congr rfl fun i hi ↦ by rw [ite_eq_right (mem_range.mp hi).ne]
    simp_rw [step, hmap] at hprod
    rw [hprod, prod_range_succ]; simp only [g, ite_eq_left rfl]; congr 1
    calc _ = ∏ _i ∈ range n, q := prod_congr rfl fun i hi ↦ by
           rw [ite_eq_right (mem_range.mp hi).ne, hfint]
         _ = _ := by simp
  change (∫⁻ ω, elapsed ω ∂M) = _
  calc _ = ∫⁻ ω, ∑' n, term n ω ∂M := lintegral_congr_ae (hs.mono fun ω h ↦ by
           simp only [elapsed, ite_eq_left h, term, miss])
    _ = _ := by rw [lintegral_tsum (fun n ↦ (hterm n).aemeasurable)]; simp_rw [ht]
                rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, hq', div_eq_mul_inv, mul_comm]

private lemma some_period (μ : Measure T₊) (h : 0 < μ {u | u.val < ⊤}) :
    ∃ t : R₊, 0 < μ {u | u.val ≤ (t.val : ℝ≥0∞)} := by
  let t (n : ℕ) : R₊ := ⟨(n : ℝ≥0) + 1, by change 0 < (n : ℝ≥0) + 1; positivity⟩
  by_contra! hn
  have sub : {u : T₊ | u.val < ⊤} ⊆ ⋃ n, {u : T₊ | u.val ≤ ((t n).val : ℝ≥0∞)} := by
    intro u hu
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_of_lt hu)
    exact mem_iUnion.mpr ⟨n, hn.le.trans (by simp [t])⟩
  exact h.ne' (measure_mono_null sub (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hn (t n))))

/-- **Equality of mean-time infima for sharp and randomized restart.**
Let the positive, possibly infinite completion time $T$ have positive probability of being finite.
Let $F_R$ be a probability law on $(0,\infty)$. Take i.i.d. trial pairs $(T_n,R_n)$, each with
product law $\mathcal L(T)\otimes F_R$. A trial succeeds when $T\le R$, including ties. Write
$V(F_R)$ for the mean elapsed time, $p(t)=\Pr(T\le t)$ and $b(t)=\mathbb E[\min(T,t)]$. If $\Pr(T\le
R)>0$ and $\mathbb E[\min(T,R)]<\infty$, then $V(F_R)=\mathbb E[\min(T,R)]/\Pr(T\le R)$ is finite
and equals $\int b(t)\,dF_R(t)/\int p(t)\,dF_R(t)$. The infimum over these protocols equals the
finite infimum of $b(t)/p(t)$ over fixed $t>0$ with $p(t)>0$. Any period attaining that infimum is
optimal among all admissible renewal protocols.

Source: A. Pal and S. Reuveni, *First Passage Under Restart*,
[pp. 2–3, Eqs. (1)–(4), and Supplemental Material §1, (1.1)–(1.5)](https://arxiv.org/pdf/1607.06048#page=2).
The source uses strict success before a deadline and compares with an optimal period when one
exists. Here completion wins a tie, the base time can be infinite, and the infima are compared
without assuming attainment. -/
theorem sharp_restart_optimality (μ : Measure T₊) [IsProbabilityMeasure μ]
    (hfin : 0 < μ {u | u.val < ⊤}) :
    let p := fun t : R₊ ↦ μ {u | u.val ≤ (t.val : ℝ≥0∞)}
    let b := fun t : R₊ ↦ ∫⁻ u : T₊, min u.val (t.val : ℝ≥0∞) ∂μ
    let trial := fun ν : ProbabilityMeasure R₊ ↦ μ.prod ν.toMeasure
    let P := fun ν ↦ trial ν {z | z.1.val ≤ (z.2.val : ℝ≥0∞)}
    let B := fun ν ↦ ∫⁻ z : Trial, min z.1.val (z.2.val : ℝ≥0∞) ∂trial ν
    let admissible := fun ν ↦ 0 < P ν ∧ B ν < ⊤
    let V := fun ν ↦ ∫⁻ ω, elapsed ω ∂Measure.infinitePi (fun _ : ℕ ↦ trial ν)
    let sharp := ⨅ (t : R₊) (_ : 0 < p t), b t / p t
    (∀ ν, admissible ν → V ν = B ν / P ν ∧
      V ν = (∫⁻ t, b t ∂ν.toMeasure) / (∫⁻ t, p t ∂ν.toMeasure) ∧ V ν < ⊤ ∧ sharp ≤ V ν) ∧
    (⨅ (ν : ProbabilityMeasure R₊) (_ : admissible ν), V ν) = sharp ∧ sharp < ⊤ ∧
    ∀ t : R₊, 0 < p t → b t / p t = sharp →
      ∀ ν, admissible ν → V ⟨Measure.dirac t, inferInstance⟩ ≤ V ν := by
  intro p b trial P B admissible V sharp
  have hp : Measurable p := measurable_measure_prodMk_right win_meas
  have hb (t) : b t ≤ (t.val : ℝ≥0∞) := by
    calc b t ≤ ∫⁻ _ : T₊, (t.val : ℝ≥0∞) ∂μ := lintegral_mono fun _ ↦ min_le_right ..
         _ = _ := by simp
  have hP (ν) : P ν = ∫⁻ t, p t ∂ν.toMeasure := Measure.prod_apply_symm win_meas
  have hB (ν) : B ν = ∫⁻ t, b t ∂ν.toMeasure := lintegral_prod_symm' spent spent_meas
  have bound (t) : sharp * p t ≤ b t := by
    by_cases hz : p t = 0
    · simp [hz]
    · exact (ENNReal.le_div_iff_mul_le (Or.inl hz) (Or.inl (measure_ne_top μ _))).mp
        (iInf_le_of_le t (iInf_le _ (pos_iff_ne_zero.mpr hz)))
  have hV (ν) (h : admissible ν) : V ν = B ν / P ν := trial_mean (trial ν) h.1
  have hlo (ν) (h : admissible ν) : sharp ≤ V ν := by
    rw [hV ν h, ENNReal.le_div_iff_mul_le (Or.inl h.1.ne') (Or.inl (measure_ne_top (trial ν) _)),
      hP, hB, ← lintegral_const_mul sharp hp]
    exact lintegral_mono bound
  let δ (t : R₊) : ProbabilityMeasure R₊ := ⟨Measure.dirac t, inferInstance⟩
  have hdP (t) : P (δ t) = p t := (hP _).trans (lintegral_dirac t p)
  have hdB (t) : B (δ t) = b t := (hB _).trans (lintegral_dirac t b)
  have hd (t) (ht : 0 < p t) : admissible (δ t) :=
    ⟨hdP t ▸ ht, hdB t ▸ (hb t).trans_lt ENNReal.coe_lt_top⟩
  have hcost (t) (ht : 0 < p t) : V (δ t) = b t / p t := by rw [hV _ (hd t ht), hdP, hdB]
  refine ⟨fun ν h ↦ ⟨hV ν h, by rw [hV ν h, hB, hP], hV ν h ▸ ENNReal.div_lt_top h.2.ne h.1.ne',
    hlo ν h⟩, le_antisymm ?_ (le_iInf₂ hlo), ?_, ?_⟩
  · refine le_iInf₂ fun t ht ↦ ?_
    exact (iInf_le_of_le (δ t) (iInf_le _ (hd t ht))).trans_eq (hcost t ht)
  · obtain ⟨t, ht⟩ := some_period μ hfin
    exact (iInf_le_of_le t (iInf_le _ ht)).trans_lt (ENNReal.div_lt_top
      ((hb t).trans_lt ENNReal.coe_lt_top).ne ht.ne')
  · intro t ht hmin ν h; exact (hcost t ht).trans hmin ▸ hlo ν h

end ProbabilityTheory.Restart
