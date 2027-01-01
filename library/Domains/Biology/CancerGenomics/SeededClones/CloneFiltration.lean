/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SeededClones.CloneTransitions
public import Mathlib.Probability.Martingale.Basic

/-!
# Conditional mean of a clone given its history

For a clone with birth and death rates `b, d ≥ 0` started from any count vector, write `Y(t)`
for its type-one count. At times `0 ≤ s ≤ t`, the conditional mean of `Y(t)` given the count
history through `s` is `exp((b - d)(t - s)) Y(s)`. In integral form, every nonnegative
extended-real test `H` measurable with respect to that history satisfies
`E[H Y(t)] = exp((b - d)(t - s)) E[H Y(s)]`.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

/-- The count path viewed at nonnegative times. -/
abbrev traj (b d : ℝ≥0) (x : Counts) (w : Steps 1) (s : ℝ≥0) := cpath b d x w s

private def observes (U : Finset ℝ≥0) (k : PathSpace) (a : ℝ≥0) (p : PathSpace) : Prop :=
  ∀ u ∈ U, p (u - a) = k u

open scoped Classical in
private def fiberPay (U : Finset ℝ≥0) (k : PathSpace) (a r : ℝ≥0) (p : PathSpace) : ℝ≥0∞ :=
  if observes U k a p then p (r - a) 1 else 0

private lemma meas_observes (U : Finset ℝ≥0) (k : PathSpace) (a : ℝ≥0) :
    MeasurableSet {p | observes U k a p} := by
  simp only [observes, Set.ofPred_forall]
  exact U.measurableSet_biInter fun u _ => measurableSet_eq_fun
    (measurable_pi_apply _) measurable_const

private lemma meas_fiberPay (U : Finset ℝ≥0) (k : PathSpace) (a r : ℝ≥0) :
    Measurable (fiberPay U k a r) := by
  classical
  apply Measurable.ite (meas_observes U k a) _ measurable_const
  exact (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp
    ((measurable_pi_apply (1 : Fin 2)).comp (measurable_pi_apply (r - a)))

private abbrev momentU (b d : ℝ≥0) (U : Finset ℝ≥0) (k : PathSpace) (a r : ℝ≥0) (x : Counts) :=
  ∫⁻ w, fiberPay U k a r (traj b d x w) ∂cloneLaw b d

private lemma traj_shift (b d : ℝ≥0) (x : Counts) (w : Steps 1) {a v t : ℝ≥0} (hav : a ≤ v) (hvt :
    v ≤ t) :
    future b d x w (v - a : ℝ≥0) (t - v) = traj b d x w (t - a) := by
  unfold future traj
  rw [← NNReal.coe_add, add_comm, tsub_add_tsub_cancel hvt hav]

private lemma peel_fiber (b d : ℝ≥0) (U : Finset ℝ≥0) (k : PathSpace) {a v r : ℝ≥0} (hav : a ≤ v)
    (hvr : v ≤ r)
    (hvu : ∀ u ∈ U, v ≤ u) (x : Counts) :
    momentU b d (insert v U) k a r x = cloneLaw b d {w | traj b d x w (v - a) = k v} *
      momentU b d U k v r (k v) := by
  classical
  let F (z : Counts × PathSpace) : ℝ≥0∞ := if z.1 = k v then fiberPay U k v r z.2 else 0
  have hF : Measurable F := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((meas_fiberPay ..).comp measurable_snd) measurable_const
  have pathMeas (x : Counts) (t : ℝ≥0) : Measurable (fun w => traj b d x w t) := by
    change Measurable ((fun p : ℝ × Steps 1 => cpath b d x p.2 p.1) ∘ fun w => ((t : ℝ), w))
    exact (meas_cpath b d x).comp (measurable_const.prodMk measurable_id)
  have hK (y : Counts) :
      restartKernel b d F y = if y = k v then momentU b d U k v r (k v) else 0 := by
    unfold restartKernel
    by_cases hy : y = k v
    · subst y; simp only [F, ite_eq_left rfl]; congr 1; funext w; congr 1; funext t; simp [future,
      traj]
    · simp [F, hy]
  have hobs (w : Steps 1) : observes U k v (future b d x w (v - a : ℝ≥0)) ↔ observes U k a
    (traj b d x w) := by
    unfold observes
    exact forall₂_congr fun u hu => by rw [traj_shift b d x w hav (hvu u hu)]
  have hval (w : Steps 1) : fiberPay (insert v U) k a r (traj b d x w) =
      F (traj b d x w (v - a), future b d x w (v - a : ℝ≥0)) := by
    have htest : observes (insert v U) k a (traj b d x w) ↔ traj b d x w (v - a) = k v ∧
      observes U k a (traj b d x w) := by simp [observes]
    simp only [F, fiberPay, hobs w, htest, traj_shift b d x w hav hvr]
    split_ifs <;> tauto
  unfold momentU
  simp_rw [hval]
  rw [clone_restart b d F hF x (v - a : ℝ≥0).coe_nonneg]
  have hmeas : MeasurableSet {w | traj b d x w (v - a) = k v} :=
    measurableSet_eq_fun (pathMeas ..) measurable_const
  calc
    _ = ∫⁻ w, ({w | traj b d x w (v - a) = k v} : Set (Steps 1)).indicator
        (fun _ => momentU b d U k v r (k v)) w ∂cloneLaw b d := by
      apply lintegral_congr
      intro w
      simp only [Set.indicator, Set.mem_ofPred_eq, hK, traj]
    _ = _ := by rw [lintegral_indicator hmeas, setLIntegral_const, mul_comm]

private lemma moment_history (b d : ℝ≥0) (U : Finset ℝ≥0) (k : PathSpace) {a s t : ℝ≥0} (has :
    a ≤ s)
    (hst : s ≤ t) (hu : ∀ v ∈ U, a ≤ v ∧ v ≤ s) (x : Counts) :
    momentU b d U k a t x = ENNReal.ofReal (exp (((b : ℝ) - d) * ((t : ℝ) - s))) *
      momentU b d U k a s x := by
  classical
  induction U using Finset.induction_on_min generalizing x a with
  | empty =>
    simp only [momentU, fiberPay, observes, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      ↓reduceIte]
    rw [mean_from b d x (t - a : ℝ≥0).coe_nonneg, mean_from b d x (s - a : ℝ≥0).coe_nonneg,
      ← ENNReal.ofReal_mul (exp_pos _).le, NNReal.coe_sub (has.trans hst), NNReal.coe_sub has]
    congr 1
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  | insert v U hv ih =>
    obtain ⟨hav, hvs⟩ := hu v (Finset.mem_insert_self ..)
    have hU j (hj : j ∈ U) := (hv j hj).le
    rw [peel_fiber b d U k hav (hvs.trans hst) hU, peel_fiber b d U k hav hvs hU,
      ih hvs (fun j hj => ⟨hU j hj, (hu j (Finset.mem_insert_of_mem hj)).2⟩) (k v), mul_left_comm]

/-- The complete count vector of a clone is measurable at each fixed time. -/
lemma measurable_traj (b d : ℝ≥0) (x : Counts) (t : ℝ≥0) :
    Measurable (fun w => traj b d x w t) := by
  change Measurable ((fun p : ℝ × Steps 1 => cpath b d x p.2 p.1) ∘ fun w => ((t : ℝ), w))
  exact (meas_cpath b d x).comp (measurable_const.prodMk measurable_id)

/-- The single-clone count process, with the time argument first. -/
abbrev trajectory (b d : ℝ≥0) (x : Counts) (t : ℝ≥0) (w : Steps 1) := traj b d x w t
/-- Natural filtration generated by observing the count trajectory of one clone. -/
abbrev historyFiltration (b d : ℝ≥0) (x : Counts) := Filtration.natural (trajectory b d x)
  (fun t => (measurable_traj b d x t).stronglyMeasurable)

private def cylinder (b d : ℝ≥0) (x : Counts) (U : Finset ℝ≥0) (k : PathSpace) :=
    {w | ∀ v ∈ U, traj b d x w v = k v}
private def atoms (b d : ℝ≥0) (x : Counts) (s : ℝ≥0) :=
  {A | ∃ U : Finset ℝ≥0, ∃ k : PathSpace, (∀ v ∈ U, v ≤ s) ∧ A = cylinder b d x U k}

private lemma atom_pi (b d : ℝ≥0) (x : Counts) (s : ℝ≥0) : IsPiSystem (atoms b d x s) := by
  classical
  rintro _ ⟨U, k, hU, rfl⟩ _ ⟨V, l, hV, rfl⟩ ⟨w, hw, hv⟩
  refine ⟨U ∪ V, traj b d x w, fun v h => (Finset.mem_union.mp h).elim (hU v) (hV v), ?_⟩
  change (∀ v ∈ U, traj b d x w v = k v) at hw
  change (∀ v ∈ V, traj b d x w v = l v) at hv
  ext z
  simp only [cylinder, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_union]
  exact and_congr (forall₂_congr fun v h => by rw [hw v h])
    (forall₂_congr fun v h => by rw [hv v h])

private lemma atom_generate (b d : ℝ≥0) (x : Counts) (s : ℝ≥0) : historyFiltration b d x s =
    MeasurableSpace.generateFrom (atoms b d x s) := by
  classical
  apply le_antisymm
  · apply iSup₂_le; intro v hv
    apply measurable_iff_comap_le.mp
    apply @measurable_to_countable' _ _ _ _ (MeasurableSpace.generateFrom (atoms b d x s)) _
    intro j
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{v}, fun _ => j, by simpa using hv, ?_⟩
    ext w; simp [cylinder, trajectory]
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨U, k, hU, rfl⟩
    simp only [cylinder, Set.ofPred_forall]
    apply U.measurableSet_biInter
    intro v hv
    exact measurableSet_eq_fun (((Filtration.stronglyAdapted_natural (u := trajectory b d x)
      (fun t => (measurable_traj b d x t).stronglyMeasurable) v).mono
        ((historyFiltration b d x).mono (hU v hv))).measurable) measurable_const

/-- The observed type-one count as an extended nonnegative real number. -/
abbrev yc (b d : ℝ≥0) (x : Counts) (t : ℝ≥0) (w : Steps 1) : ℝ≥0∞ := traj b d x w t 1
/-- The extended nonnegative count of a clone is measurable at each fixed time. -/
lemma meas_yc (b d : ℝ≥0) (x : Counts) (t : ℝ≥0) : Measurable (yc b d x t) :=
  (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp ((measurable_pi_apply (1 : Fin 2)).comp
    (measurable_traj b d x t))

private lemma cylinder_meas (b d : ℝ≥0) (x : Counts) (U : Finset ℝ≥0) (k : PathSpace) :
    MeasurableSet (cylinder b d x U k) := by
  simp only [cylinder, Set.ofPred_forall]
  exact U.measurableSet_biInter fun v _ => measurableSet_eq_fun
    (measurable_traj b d x v) measurable_const

private lemma integral_cylinder_yc (b d : ℝ≥0) (x : Counts) (U : Finset ℝ≥0) (k : PathSpace) (r :
    ℝ≥0) :
    (∫⁻ w in cylinder b d x U k, yc b d x r w ∂cloneLaw b d) = momentU b d U k 0 r x := by
  classical
  rw [← lintegral_indicator (cylinder_meas ..)]
  refine lintegral_congr fun w => ?_
  have he : w ∈ cylinder b d x U k ↔ observes U k 0 (traj b d x w) := by simp [cylinder, observes]
  by_cases h : w ∈ cylinder b d x U k
  · rw [Set.indicator_of_mem h, fiberPay, ite_eq_left (he.mp h), tsub_zero]
  · rw [Set.indicator_of_notMem h, fiberPay, ite_eq_right (mt he.mpr h)]

/-- Against every nonnegative test of the observed clone history through `s`, the future count
has the current count's weighted mean times exponential growth. -/
lemma clone_history_weight (b d : ℝ≥0) (x : Counts) {s t : ℝ≥0} (hst : s ≤ t) {H : Steps 1 → ℝ≥0∞}
    (hH : Measurable[historyFiltration b d x s] H) :
    (∫⁻ w, yc b d x t w * H w ∂cloneLaw b d) = ENNReal.ofReal (exp (((b : ℝ) - d) *
      ((t : ℝ) - s))) *
      ∫⁻ w, yc b d x s w * H w ∂cloneLaw b d := by
  classical
  let μ := cloneLaw b d
  let m := historyFiltration b d x s
  have hm := (historyFiltration b d x).le s
  let K (r : ℝ≥0) := μ.withDensity (yc b d x r)
  let c := ENNReal.ofReal (exp (((b : ℝ) - d) * ((t : ℝ) - s)))
  have eqM : (K t).trim hm = c • (K s).trim hm := by
    apply Measure.ext_of_generateFrom_of_iUnion (m0 := m) (atoms b d x s) (fun _ => univ)
      (atom_generate b d x s) (atom_pi b d x s) (Set.iUnion_const _)
    · intro _; exact ⟨∅, fun _ => x, by simp, by ext w; simp [cylinder]⟩
    · intro n
      rw [trim_measurableSet_eq hm MeasurableSet.univ]
      unfold K
      rw [withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ, mean_from b d x t.coe_nonneg]
      exact ENNReal.ofReal_ne_top
    · intro A hA
      have hAm : MeasurableSet[m] A := by rw [show m = _ from atom_generate b d x s]; exact
        MeasurableSpace.measurableSet_generateFrom hA
      obtain ⟨U, k, hU, rfl⟩ := hA
      rw [smul_apply, smul_eq_mul, trim_measurableSet_eq hm hAm, trim_measurableSet_eq hm hAm]
      unfold K
      rw [withDensity_apply _ (cylinder_meas ..), withDensity_apply _ (cylinder_meas ..),
        integral_cylinder_yc, integral_cylinder_yc]
      exact moment_history b d U k zero_le hst (fun v hv => ⟨zero_le, hU v hv⟩) x
  have hI (r : ℝ≥0) : (∫⁻ w, H w ∂(K r).trim hm) = ∫⁻ w, yc b d x r w * H w ∂μ := by
    rw [lintegral_trim hm hH]
    unfold K
    rw [lintegral_withDensity_eq_lintegral_mul _ (meas_yc ..) (hH.mono hm le_rfl)]
    rfl
  rw [← hI t, eqM, lintegral_smul_measure, smul_eq_mul, hI s]

end

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

end
