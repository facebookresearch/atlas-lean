/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Threshold and cascade models on finite directed graphs

A threshold round adds vertices whose sampled threshold is at most their score on the
currently active in-neighbors. Linear threshold scores sum nonnegative incoming weights.
A cascade gives an active vertex one attempt on each inactive out-neighbor, with the conditional
chance of success allowed to depend on the previous failed attempts at that target.

The sample laws use independent uniform coordinates: one per vertex for thresholds and one
per ordered pair for cascade trials. Coordinates for nonedges are unused. These are abstract
finite graph models. We do not prove equivalence of the models or an influence bound.

## References

* David Kempe, Jon Kleinberg and Éva Tardos, *Maximizing the Spread of Influence through a
  Social Network*, KDD 2003; *Influential Nodes in a Diffusion Model for Social Networks*,
  ICALP 2005.
* Jon Kleinberg, *Cascading Behavior in Networks: Algorithmic and Economic Issues*, in
  *Algorithmic Game Theory*, Cambridge University Press, 2007.
-/

namespace MathlibExt.GameTheory.GraphInfluenceModels

open MeasureTheory
open scoped BigOperators ENNReal

private theorem fixed_at_card_of_subset {α : Type*} [Fintype α]
    (f : Finset α → Finset α) (hf : ∀ s, s ⊆ f s) (s : Finset α) :
    f (f^[Fintype.card α] s) = f^[Fintype.card α] s := by
  classical
  let r : ℕ → Finset α := fun n => f^[n] s
  have hs (n : ℕ) : r (n + 1) = f (r n) := Function.iterate_succ_apply' f n s
  have subseq (n : ℕ) : r n ⊆ r (n + 1) := by rw [hs]; exact hf _
  have bound (n : ℕ) (hn : r (n + 1) ≠ r n) : n < (r (n + 1)).card := by
    induction n with
    | zero =>
      exact lt_of_le_of_lt (Nat.zero_le _) (Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨subseq 0, Ne.symm hn⟩))
    | succ n ih =>
      have hn₀ : r (n + 1) ≠ r n := by
        intro e
        apply hn
        calc
          r (n + 1 + 1) = f (r (n + 1)) := hs _
          _ = f (r n) := congrArg f e
          _ = r (n + 1) := (hs n).symm
      have ha := ih hn₀
      have hb := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨subseq (n + 1), Ne.symm hn⟩)
      omega
  have hcard := Finset.card_le_univ (r (Fintype.card α + 1))
  rw [← hs]
  by_contra hn
  exact (Nat.not_lt_of_ge hcard) (bound _ hn)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of vertices with an edge directed into `v`. -/
noncomputable def incoming (G : Digraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj · v)

omit [DecidableEq V] in
@[simp] theorem mem_incoming {G : Digraph V} {u v : V} : u ∈ incoming G v ↔ G.Adj u v := by
  classical
  simp [incoming]

/-- Each vertex has a monotone score in `[0,1]` that vanishes on the empty input.
Only subsets of the in-neighbor set are passed to this score by the update. -/
structure GeneralThresholdModel (V : Type*) where
  score : V → Finset V → ℝ
  mono_score : ∀ v, Monotone (score v)
  score_empty : ∀ v, score v ∅ = 0
  score_unit : ∀ v s, score v s ∈ Set.Icc 0 1

/-- Nonnegative directed weights whose total into any vertex is at most one. -/
structure LinearThresholdModel (G : Digraph V) where
  weight : V → V → ℝ
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  sum_le_one : ∀ v, ∑ u ∈ incoming G v, weight u v ≤ 1

/-- A linear score adds the weights of the active in-neighbors. -/
noncomputable def LinearThresholdModel.toGeneral {G : Digraph V} (L : LinearThresholdModel G) :
    GeneralThresholdModel V where
  score v s := ∑ u ∈ s ∩ incoming G v, L.weight u v
  mono_score v _ _ h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_inter_right h) (fun u _ _ => L.weight_nonneg u v)
  score_empty v := by simp
  score_unit v s := ⟨Finset.sum_nonneg (fun u _ => L.weight_nonneg u v),
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun u _ _ => L.weight_nonneg u v)).trans (L.sum_le_one v)⟩

/-- Keep current adopters and activate each vertex whose threshold is at most its score on
its currently active in-neighbors. Updates within one round are simultaneous. -/
noncomputable def thresholdRound (G : Digraph V) (M : GeneralThresholdModel V)
    (θ : V → ℝ) (active : Finset V) : Finset V := by
  classical
  exact active ∪ Finset.univ.filter (fun v => θ v ≤ M.score v (active ∩ incoming G v))

/-- A vertex is active after one round exactly when it was already active or its threshold
is met. Equality to the threshold counts as activation. -/
theorem mem_thresholdRound {G : Digraph V} {M : GeneralThresholdModel V}
    {θ : V → ℝ} {active : Finset V} {v : V} :
    v ∈ thresholdRound G M θ active ↔
      v ∈ active ∨ θ v ≤ M.score v (active ∩ incoming G v) := by
  classical
  simp [thresholdRound]

/-- The eventual active set of a threshold process. Since the rounds are iterates of the
same inflationary update, the process is stable after at most `card V` rounds. -/
noncomputable def thresholdFinal (G : Digraph V) (M : GeneralThresholdModel V)
    (seed : Finset V) (θ : V → ℝ) : Finset V :=
  (thresholdRound G M θ)^[Fintype.card V] seed

/-- The threshold process has stabilized at `thresholdFinal`. -/
theorem thresholdRound_final (G : Digraph V) (M : GeneralThresholdModel V)
    (seed : Finset V) (θ : V → ℝ) :
    thresholdRound G M θ (thresholdFinal G M seed θ) = thresholdFinal G M seed θ :=
  fixed_at_card_of_subset _ (fun _ _ h => mem_thresholdRound.mpr (Or.inl h)) _

/-- A conditional success probability for the edge `u → v`, given a set of neighbors of `v`
whose previous attempts all failed. The dynamics ask only about eligible directed edges. -/
structure CascadeModel (V : Type*) where
  chance : V → V → Finset V → ℝ
  chance_unit : ∀ u v s, chance u v s ∈ Set.Icc 0 1

/-- The probability that all the listed attempts at `v` fail, starting with prior failures
`past`. Each factor uses the failure history **before** the corresponding trial. -/
def CascadeModel.failureProbability (M : CascadeModel V) (v : V) :
    List V → Finset V → ℝ
  | [], _ => 1
  | u :: us, past => (1 - M.chance u v past) * M.failureProbability v us (insert u past)

/-- For any list of distinct incoming neighbors, the chance that all their attempts fail is
unchanged by permuting their order. The probability of any success is its complement. -/
def CascadeModel.IsOrderIndependent (M : CascadeModel V) (G : Digraph V) : Prop :=
  ∀ v (us ws : List V), us.Nodup → (∀ u ∈ us, G.Adj u v) → us.Perm ws →
    M.failureProbability v us ∅ = M.failureProbability v ws ∅

/-- In an independent cascade, the chance is the edge's fixed probability, regardless
of previous failures. -/
def independentCascade (p : V → V → ℝ) (hp : ∀ u v, p u v ∈ Set.Icc 0 1) : CascadeModel V :=
  ⟨fun u v _ => p u v, fun u v _ => hp u v⟩

omit [Fintype V] in
private theorem independent_failure (p : V → V → ℝ) (hp : ∀ u v, p u v ∈ Set.Icc 0 1)
    (v : V) (us : List V) (past : Finset V) :
    (independentCascade p hp).failureProbability v us past = (us.map fun u => 1 - p u v).prod := by
  induction us generalizing past with
  | nil => rfl
  | cons u us ih =>
    simp only [CascadeModel.failureProbability, List.map_cons, List.prod_cons, ih]
    rfl

omit [Fintype V] in
/-- An independent cascade satisfies the order-independence condition. -/
theorem independentCascade_orderIndependent (G : Digraph V) (p : V → V → ℝ)
    (hp : ∀ u v, p u v ∈ Set.Icc 0 1) : (independentCascade p hp).IsOrderIndependent G := by
  intro v us ws _ _ h
  rw [independent_failure, independent_failure]
  exact (h.map fun u => 1 - p u v).prod_eq

/-- The active vertices and ordered pairs already tried in a cascade. -/
structure CascadeState (V : Type*) where
  active : Finset V
  tried : Finset (V × V)

/-- Available trials have an active source, an inactive target, an edge, and no prior attempt. -/
noncomputable def availableTrials (G : Digraph V) (s : CascadeState V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => G.Adj e.1 e.2 ∧ e.1 ∈ s.active ∧
    e.2 ∉ s.active ∧ e ∉ s.tried)

/-- A state in which every vertex is active has no eligible trials. -/
theorem availableTrials_eq_empty_of_active_eq_univ (G : Digraph V) (s : CascadeState V)
    (h : s.active = Finset.univ) : availableTrials G s = ∅ := by
  classical
  simp [availableTrials, h]

/-- A deterministic choice of a trial from each nonempty eligible set. Such a choice can
implement a fixed edge order, without referring to trial samples. -/
structure TrialOrder (V : Type*) where
  choose : ∀ e : Finset (V × V), e.Nonempty → V × V
  choose_mem : ∀ e h, choose e h ∈ e

/-- One cascade transition. The chosen edge is recorded even on failure. Its target is
activated precisely when the edge sample falls below its conditional chance. -/
noncomputable def cascadeStep (G : Digraph V) (M : CascadeModel V) (order : TrialOrder V)
    (sample : V × V → ℝ) (s : CascadeState V) : CascadeState V := by
  classical
  exact if h : (availableTrials G s).Nonempty then
    let e := order.choose (availableTrials G s) h
    let past := Finset.univ.filter (fun u => (u, e.2) ∈ s.tried)
    ⟨if sample e < M.chance e.1 e.2 past then insert e.2 s.active else s.active,
      insert e s.tried⟩
  else s

/-- A cascade step leaves a state unchanged when there is no eligible trial. -/
theorem cascadeStep_of_no_trials (G : Digraph V) (M : CascadeModel V) (order : TrialOrder V)
    (sample : V × V → ℝ) (s : CascadeState V) (h : ¬ (availableTrials G s).Nonempty) :
    cascadeStep G M order sample s = s := by
  rw [cascadeStep, dite_eq_right h]

/-- If a cascade can move, the number of tried ordered pairs increases by one. -/
theorem cascadeStep_card_tried (G : Digraph V) (M : CascadeModel V) (order : TrialOrder V)
    (sample : V × V → ℝ) (s : CascadeState V) (h : (availableTrials G s).Nonempty) :
    (cascadeStep G M order sample s).tried.card = s.tried.card + 1 := by
  classical
  rw [cascadeStep, dite_eq_left h]
  exact Finset.card_insert_of_notMem (Finset.mem_filter.mp
    (order.choose_mem (availableTrials G s) h)).2.2.2.2

/-- The terminal cascade state: run at most `card (V × V)` attempted edges, retaining a
state once no trial is eligible. -/
noncomputable def cascadeFinal (G : Digraph V) (M : CascadeModel V) (order : TrialOrder V)
    (seed : Finset V) (sample : V × V → ℝ) : CascadeState V :=
  (cascadeStep G M order sample)^[Fintype.card (V × V)] ⟨seed, ∅⟩

/-- No trial remains eligible in the terminal state. -/
theorem not_availableTrials_cascadeFinal (G : Digraph V) (M : CascadeModel V)
    (order : TrialOrder V) (seed : Finset V) (sample : V × V → ℝ) :
    ¬ (availableTrials G (cascadeFinal G M order seed sample)).Nonempty := by
  classical
  let step := cascadeStep G M order sample
  let r : ℕ → CascadeState V := fun n => step^[n] ⟨seed, ∅⟩
  have hs (n : ℕ) : r (n + 1) = step (r n) := Function.iterate_succ_apply' step n _
  have grow (n : ℕ) (h : (availableTrials G (r n)).Nonempty) : n ≤ (r n).tried.card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hp : (availableTrials G (r n)).Nonempty := by
        by_contra hn
        have he : r (n + 1) = r n := by rw [hs]; exact dite_eq_right hn
        exact hn (he ▸ h)
      rw [hs, cascadeStep_card_tried G M order sample _ hp]
      exact Nat.succ_le_succ (ih hp)
  intro h
  have hcard := Finset.card_le_univ (r (Fintype.card (V × V) + 1)).tried
  change (availableTrials G (r (Fintype.card (V × V)))).Nonempty at h
  rw [hs, cascadeStep_card_tried G M order sample _ h] at hcard
  have hlo := grow _ h
  omega

/-- Independent uniform samples on `[0,1]`, one for each element of a finite index type. -/
noncomputable def uniformCoordinates (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => volume.restrict (Set.Icc (0 : ℝ) 1))

/-- The finite product of uniform laws on `[0,1]` has total mass one. -/
@[simp] theorem uniformCoordinates_univ (ι : Type*) [Fintype ι] :
    uniformCoordinates ι Set.univ = 1 := by
  simp [uniformCoordinates, Measure.pi_univ, Real.volume_Icc]

/-- The expected number of active vertices at the end of the general threshold process. -/
noncomputable def thresholdInfluence (G : Digraph V) (M : GeneralThresholdModel V)
    (seed : Finset V) : ℝ≥0∞ :=
  ∫⁻ θ, (thresholdFinal G M seed θ).card ∂(uniformCoordinates V)

/-- With every vertex seeded, the influence (the expected final active count) is the number
of vertices. -/
@[simp] theorem thresholdInfluence_univ (G : Digraph V) (M : GeneralThresholdModel V) :
    thresholdInfluence G M Finset.univ = Fintype.card V := by
  have h (θ : V → ℝ) : thresholdFinal G M Finset.univ θ = Finset.univ :=
    Function.iterate_fixed (Finset.eq_univ_of_forall fun _ =>
      mem_thresholdRound.mpr (Or.inl (Finset.mem_univ _))) _
  simp [thresholdInfluence, h, lintegral_const]

/-- The expected number of active vertices at the end of the chosen cascade process. -/
noncomputable def cascadeInfluence (G : Digraph V) (M : CascadeModel V) (order : TrialOrder V)
    (seed : Finset V) : ℝ≥0∞ :=
  ∫⁻ sample, (cascadeFinal G M order seed sample).active.card ∂(uniformCoordinates (V × V))

/-- With every vertex seeded, the cascade influence (the expected final active count) is
the number of vertices. -/
@[simp] theorem cascadeInfluence_univ (G : Digraph V) (M : CascadeModel V)
    (order : TrialOrder V) : cascadeInfluence G M order Finset.univ = Fintype.card V := by
  let s : CascadeState V := ⟨Finset.univ, ∅⟩
  have h (sample : V × V → ℝ) : cascadeFinal G M order Finset.univ sample = s :=
    Function.iterate_fixed (cascadeStep_of_no_trials G M order sample s (by
      rw [availableTrials_eq_empty_of_active_eq_univ G s rfl]
      simp)) _
  simp [cascadeInfluence, h, s, lintegral_const]

end MathlibExt.GameTheory.GraphInfluenceModels
