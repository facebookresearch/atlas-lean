/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Runs
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Reachable configurations

Under strong fairness, only reachability matters: a strongly fair run meets every set of
configurations that stays reachable. Two tools compare runs on different graphs and under different
selections. Runs lift along coverings of graphs, also when the covering property holds only near a
vertex; and a set of pairwise nonadjacent vertices can move at once or one after the other.

## Main results

* `strong_visits`, `strong_eventuallyIn_iff`: strongly fair runs in terms of reachability.
* `run_eq_of_cover_on`, `run_comp_of_cover`: lifting runs along local and global coverings.
* `reach_exclusive_of_indep`, `exists_exclusive_schedule`: independent sets of vertices moved one
  vertex at a time.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

variable {Λ : Type} {M : DistMachine Λ} {G H : LabeledGraph Λ} {s : SelectionMode}

/-! ## Reachability -/

/-- `Reach s M G C D` says that finitely many steps of `M` on `G`, each under a selection permitted
by `s`, lead from the configuration `C` to the configuration `D`. -/
def Reach (s : SelectionMode) (M : DistMachine Λ) (G : LabeledGraph Λ) :
    (G.graph.V → M.Q) → (G.graph.V → M.Q) → Prop :=
  Relation.ReflTransGen fun C D => ∃ S, Permitted s S ∧ D = step M G C S

/-- Every configuration is reachable from itself. -/
theorem Reach.refl (C : G.graph.V → M.Q) : Reach s M G C C := Relation.ReflTransGen.refl

/-- If `D` is reachable from `C` and `E` is reachable from `D`, then `E` is reachable from `C`. -/
theorem Reach.trans {C D E : G.graph.V → M.Q} (h : Reach s M G C D) (h' : Reach s M G D E) :
    Reach s M G C E := Relation.ReflTransGen.trans h h'

/-- A step under a permitted selection leads from `C` to a configuration reachable from `C`. -/
theorem reach_step {S : Set G.graph.V} (hS : Permitted s S) (C : G.graph.V → M.Q) :
    Reach s M G C (step M G C S) := Relation.ReflTransGen.single ⟨S, hS, rfl⟩

/-- If all selections of `σ` are permitted, every configuration of the run from `C` under `σ` is
reachable from `C`. -/
theorem reach_runFrom {σ : ℕ → Set G.graph.V} (h : ∀ i, Permitted s (σ i)) (C : G.graph.V → M.Q)
    (i : ℕ) : Reach s M G C (runFrom M G C σ i) := by
  induction i with
  | zero => exact Reach.refl _
  | succ i ih => exact ih.trans (reach_step (h i) _)

/-- If all selections of `σ` are permitted and `i ≤ j`, the configuration of the run under `σ` at
time `j` is reachable from its configuration at time `i`. -/
theorem reach_run {σ : ℕ → Set G.graph.V} (h : ∀ i, Permitted s (σ i)) {i j : ℕ} (hij : i ≤ j) :
    Reach s M G (run M G σ i) (run M G σ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [run, runFrom_add]
  exact reach_runFrom (fun k => h _) _ k

private theorem Reach.exists_word {C D : G.graph.V → M.Q} (h : Reach s M G C D) :
    ∃ (n : ℕ) (w : ℕ → Set G.graph.V), (∀ i, Permitted s (w i)) ∧ runFrom M G C w n = D := by
  classical
  induction h with
  | refl =>
    obtain ⟨S, hS, -⟩ := exists_permitted_mem s (Classical.arbitrary G.graph.V)
    exact ⟨0, fun _ => S, fun _ => hS, rfl⟩
  | tail _ h ih =>
    obtain ⟨S, hS, rfl⟩ := h
    obtain ⟨n, w, hw, rfl⟩ := ih
    refine ⟨n + 1, Function.update w n S, fun i => ?_, ?_⟩
    · by_cases hi : i = n
      · subst hi; simpa using hS
      · simpa [hi] using hw i
    · rw [runFrom_succ, Function.update_self]
      congr 1
      exact runFrom_congr fun i hi => by simp [hi.ne]

/-- Every configuration reachable from the initial one occurs in the run under some strongly fair
schedule. -/
theorem Reach.exists_strong_run {C : G.graph.V → M.Q} (h : Reach s M G (initConfig M G) C) :
    ∃ σ ∈ fairSchedules s FairnessMode.strong G.graph.V, ∃ i, run M G σ i = C := by
  obtain ⟨n, w, hw, rfl⟩ := h.exists_word
  obtain ⟨σ, hσ, h⟩ := exists_strong_prefix s w n fun i _ => hw i
  exact ⟨σ, hσ, n, run_congr h⟩

/-! ## Strong fairness -/

/-- If `X` can be reached from everything reachable from `C₀`, one finite word of permitted
selections leads from every configuration reachable from `C₀` through `X`. -/
private theorem exists_uniform_word (X : Set (G.graph.V → M.Q)) (C₀ : G.graph.V → M.Q)
    (hX : ∀ C, Reach s M G C₀ C → ∃ D ∈ X, Reach s M G C D) :
    ∃ (n : ℕ) (w : ℕ → Set G.graph.V), (∀ i, Permitted s (w i)) ∧
      ∀ C, Reach s M G C₀ C → ∃ k ≤ n, runFrom M G C w k ∈ X := by
  classical
  have key : ∀ F : Set (G.graph.V → M.Q), F.Finite → (∀ C ∈ F, Reach s M G C₀ C) →
      ∃ (n : ℕ) (w : ℕ → Set G.graph.V), (∀ i, Permitted s (w i)) ∧
        ∀ C ∈ F, ∃ k ≤ n, runFrom M G C w k ∈ X := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty =>
      intro _
      obtain ⟨S, hS, -⟩ := exists_permitted_mem s (Classical.arbitrary G.graph.V)
      exact ⟨0, fun _ => S, fun _ => hS, by simp⟩
    | @insert C F _ _ ih =>
      intro hR
      obtain ⟨n, w, hw, hF⟩ := ih fun C hC => hR C (Set.mem_insert_of_mem _ hC)
      have hC : Reach s M G C₀ (runFrom M G C w n) :=
        (hR C (Set.mem_insert _ _)).trans (reach_runFrom hw C n)
      obtain ⟨D, hD, hCD⟩ := hX _ hC
      obtain ⟨m, u, hu, rfl⟩ := hCD.exists_word
      have hpre : ∀ C' k, k ≤ n →
          runFrom M G C' (fun i => if i < n then w i else u (i - n)) k = runFrom M G C' w k :=
        fun C' k hk => runFrom_congr fun i hi => by simp [lt_of_lt_of_le hi hk]
      refine ⟨n + m, fun i => if i < n then w i else u (i - n), fun i => ?_, ?_⟩
      · by_cases hi : i < n
        · simpa [hi] using hw i
        · simpa [hi] using hu (i - n)
      · rintro C' (rfl | hC')
        · refine ⟨n + m, le_rfl, ?_⟩
          rw [runFrom_add, hpre _ _ le_rfl]
          simpa using hD
        · obtain ⟨k, hk, h⟩ := hF C' hC'
          exact ⟨k, hk.trans (Nat.le_add_right _ _), by rwa [hpre _ _ hk]⟩
  exact key {C | Reach s M G C₀ C} (Set.toFinite _) fun C hC => hC

/-- **Strongly fair runs meet what stays reachable.** Take a run under a strongly fair schedule and
a set `X` of configurations. If from every configuration reachable from the one of the run at time
`n₀` some configuration in `X` is reachable, then the run is in `X` at arbitrarily late times. -/
theorem strong_visits {σ : ℕ → Set G.graph.V}
    (hσ : σ ∈ fairSchedules s FairnessMode.strong G.graph.V) (X : Set (G.graph.V → M.Q)) (n₀ : ℕ)
    (hX : ∀ C, Reach s M G (run M G σ n₀) C → ∃ D ∈ X, Reach s M G C D) (N : ℕ) :
    ∃ i ≥ N, run M G σ i ∈ X := by
  obtain ⟨n, w, hw, h⟩ := exists_uniform_word X _ hX
  obtain ⟨j, hj, hjN⟩ :=
    (hσ.2 n (fun i => w i) fun i => hw i).exists_gt (max N n₀)
  obtain ⟨k, hk, hkX⟩ := h (run M G σ j)
    (reach_run hσ.1 ((le_max_right _ _).trans hjN.le))
  refine ⟨j + k, by omega, ?_⟩
  rw [run, runFrom_add]
  have : runFrom M G (run M G σ j) (fun i => σ (j + i)) k = runFrom M G (run M G σ j) w k :=
    runFrom_congr fun i hi => hj ⟨i, by omega⟩
  exact this ▸ hkX

/-- Every configuration reachable from `C` has all its states in `Y`. -/
def StableIn (s : SelectionMode) (M : DistMachine Λ) (G : LabeledGraph Λ) (Y : Set M.Q)
    (C : G.graph.V → M.Q) : Prop :=
  ∀ D, Reach s M G C D → ∀ v, D v ∈ Y

/-- **Strong fairness through reachability.** All strongly fair runs are eventually always in `Y`
exactly when every configuration reachable from the initial one can reach a configuration from which
only configurations with all states in `Y` are reachable. -/
theorem strong_eventuallyIn_iff {Y : Set M.Q} :
    (∀ σ ∈ fairSchedules s FairnessMode.strong G.graph.V, EventuallyIn (run M G σ) Y) ↔
      ∀ C, Reach s M G (initConfig M G) C → ∃ D, Reach s M G C D ∧ StableIn s M G Y D := by
  constructor
  · intro h C hC
    by_contra hcon
    push Not at hcon
    obtain ⟨σ, hσ, n, rfl⟩ := hC.exists_strong_run
    obtain ⟨I, hI⟩ := h σ hσ
    obtain ⟨i, hi, v, hv⟩ := strong_visits hσ {D | ∃ v, D v ∉ Y} n (fun D hD => by
      have h1 := hcon D hD
      simp only [StableIn] at h1
      push Not at h1
      obtain ⟨E, hE, v, hv⟩ := h1
      exact ⟨E, ⟨v, hv⟩, hE⟩) I
    exact hv (hI i hi v)
  · intro h σ hσ
    obtain ⟨i, -, hi⟩ := strong_visits hσ {D | StableIn s M G Y D} 0 (fun C hC => by
      obtain ⟨D, hD, hD'⟩ := h C hC
      exact ⟨D, hD', hD⟩) 0
    exact ⟨i, fun j hj v => hi _ (reach_run hσ.1 hj) v⟩

/-! ## Lifting runs -/

/-- The map `π` from the vertices of `H` to those of `G` looks like a covering at the vertex `v`,
for the counting bound `β`: it maps the neighbors of `v` onto the neighbors of `π v`, and it does
so injectively unless `β` is `1`. -/
structure NbrCover (β : ℕ) (H G : LabeledGraph Λ) (π : H.graph.V → G.graph.V)
    (v : H.graph.V) : Prop where
  /-- Neighbors of `v` are mapped to neighbors of `π v`. -/
  map : ∀ w, H.graph.G.Adj v w → G.graph.G.Adj (π v) (π w)
  /-- Every neighbor of `π v` is the image of a neighbor of `v`. -/
  lift : ∀ w', G.graph.G.Adj (π v) w' → ∃ w, H.graph.G.Adj v w ∧ π w = w'
  /-- The counting bound is `1`, or `π` is injective on the neighbors of `v`. -/
  inj : β = 1 ∨ Set.InjOn π {w | H.graph.G.Adj v w}

/-- Let `π` look like a covering at the vertex `v` of `H`, for the counting bound of `M`. If the
state of every neighbor `w` of `v` in `C'` is that of `π w` in `C`, then the neighborhood count of
`v` in `C'` is that of `π v` in `C`. -/
theorem neighborCount_eq_of_cover {π : H.graph.V → G.graph.V} {v : H.graph.V}
    (h : NbrCover M.β H G π v) {C' : H.graph.V → M.Q} {C : G.graph.V → M.Q}
    (hC : ∀ w, H.graph.G.Adj v w → C' w = C (π w)) :
    neighborCount M H C' v = neighborCount M G C (π v) := by
  funext q
  have himg : π '' {w | H.graph.G.Adj v w ∧ C' w = q} = {w | G.graph.G.Adj (π v) w ∧ C w = q} := by
    ext w'
    constructor
    · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
      exact ⟨h.map w hw, (hC w hw).symm⟩
    · rintro ⟨hw', rfl⟩
      obtain ⟨w, hw, rfl⟩ := h.lift w' hw'
      exact ⟨w, ⟨hw, hC w hw⟩, rfl⟩
  apply Fin.ext
  change min (Set.ncard {w | H.graph.G.Adj v w ∧ C' w = q}) M.β =
    min (Set.ncard {w | G.graph.G.Adj (π v) w ∧ C w = q}) M.β
  rcases h.inj with hβ | hinj
  · rw [← himg, hβ]
    rcases Set.eq_empty_or_nonempty {w | H.graph.G.Adj v w ∧ C' w = q} with he | hne
    · simp [he]
    · have h1 : 0 < Set.ncard {w | H.graph.G.Adj v w ∧ C' w = q} :=
        (Set.ncard_pos (Set.toFinite _)).2 hne
      have h2 : 0 < Set.ncard (π '' {w | H.graph.G.Adj v w ∧ C' w = q}) :=
        (Set.ncard_pos (Set.toFinite _)).2 (hne.image π)
      omega
  · have hinj' : Set.InjOn π {w | H.graph.G.Adj v w ∧ C' w = q} := hinj.mono fun w hw => hw.1
    rw [← himg, hinj'.ncard_image]

private theorem step_eq_of_cover {π : H.graph.V → G.graph.V} {v : H.graph.V}
    (h : NbrCover M.β H G π v) {C' : H.graph.V → M.Q} {C : G.graph.V → M.Q}
    (hv : C' v = C (π v)) (hC : ∀ w, H.graph.G.Adj v w → C' w = C (π w))
    {S' : Set H.graph.V} {S : Set G.graph.V} (hS : v ∈ S' ↔ π v ∈ S) :
    step M H C' S' v = step M G C S (π v) := by
  by_cases hm : v ∈ S'
  · rw [step_of_mem hm, step_of_mem (hS.1 hm), hv, neighborCount_eq_of_cover h hC]
  · rw [step_of_notMem hm, step_of_notMem fun h => hm (hS.2 h), hv]

/-- **Runs lift along local coverings.** Let `R 0 ⊇ R 1 ⊇ …` be sets of vertices of `H` such that at
the vertices of `R (t + 1)` the map `π` looks like a covering and all neighbors lie in `R t`. If on
`R 0` the labels agree along `π`, and on `R (t + 1)` the selections at time `t` do, then at time `t`
the run on `H` is, on `R t`, the run on `G` read through `π`. -/
theorem run_eq_of_cover_on {π : H.graph.V → G.graph.V} (R : ℕ → Set H.graph.V)
    (hlab : ∀ v ∈ R 0, H.labeling v = G.labeling (π v))
    (hR : ∀ t, ∀ v ∈ R (t + 1), v ∈ R t ∧ NbrCover M.β H G π v ∧
      ∀ w, H.graph.G.Adj v w → w ∈ R t)
    {τ : ℕ → Set H.graph.V} {σ : ℕ → Set G.graph.V}
    (hτ : ∀ t, ∀ v ∈ R (t + 1), v ∈ τ t ↔ π v ∈ σ t) (t : ℕ) :
    ∀ v ∈ R t, run M H τ t v = run M G σ t (π v) := by
  induction t with
  | zero => intro v hv; simp only [run_zero, initConfig, hlab v hv]
  | succ t ih =>
    intro v hv
    obtain ⟨h1, h2, h3⟩ := hR t v hv
    exact step_eq_of_cover h2 (ih v h1) (fun w hw => ih w (h3 w hw)) (hτ t v hv)

/-- **Steps lift along coverings.** Let `π` look like a covering at every vertex of `H`, for the
counting bound of `M`. The step from `C ∘ π` on `H` in which the preimage of `S` moves leads to the
configuration that the step from `C` on `G` in which `S` moves leads to, read through `π`. -/
theorem step_comp_of_cover {π : H.graph.V → G.graph.V} (h : ∀ v, NbrCover M.β H G π v)
    (C : G.graph.V → M.Q) (S : Set G.graph.V) :
    step M H (C ∘ π) (π ⁻¹' S) = step M G C S ∘ π :=
  funext fun v => step_eq_of_cover (h v) rfl (fun _ _ => rfl) Iff.rfl

private theorem initConfig_comp {π : H.graph.V → G.graph.V}
    (hlab : ∀ v, H.labeling v = G.labeling (π v)) :
    initConfig M H = initConfig M G ∘ π :=
  funext fun v => by simp [initConfig, hlab v]

/-- **Runs lift along coverings.** Let `π` look like a covering at every vertex of `H`, for the
counting bound of `M`, and let every vertex `v` of `H` have the label of `π v`. Then the run on `H`
under the preimages of the selections `σ i` is the run on `G` under `σ`, read through `π`. -/
theorem run_comp_of_cover {π : H.graph.V → G.graph.V} (h : ∀ v, NbrCover M.β H G π v)
    (hlab : ∀ v, H.labeling v = G.labeling (π v)) (σ : ℕ → Set G.graph.V) (i : ℕ) :
    run M H (fun i => π ⁻¹' σ i) i = run M G σ i ∘ π := by
  induction i with
  | zero => exact initConfig_comp hlab
  | succ i ih => rw [run_succ, ih, step_comp_of_cover h, run_succ]

/-! ## Independent sets of vertices -/

/-- The neighborhood count of a vertex depends only on the states of its neighbors. -/
theorem neighborCount_congr {C C' : G.graph.V → M.Q} {v : G.graph.V}
    (h : ∀ w, G.graph.G.Adj v w → C w = C' w) :
    neighborCount M G C v = neighborCount M G C' v := by
  funext q
  apply Fin.ext
  change min (Set.ncard {w | G.graph.G.Adj v w ∧ C w = q}) M.β =
    min (Set.ncard {w | G.graph.G.Adj v w ∧ C' w = q}) M.β
  congr 2
  ext w
  constructor
  · rintro ⟨hw, rfl⟩
    exact ⟨hw, (h w hw).symm⟩
  · rintro ⟨hw, rfl⟩
    exact ⟨hw, h w hw⟩

/-- When no vertex of `B` is in `A` or next to a vertex of `A`, moving `A` and then `B` moves both
at once. -/
private theorem step_step {C : G.graph.V → M.Q} {A B : Set G.graph.V}
    (h : ∀ v ∈ B, v ∉ A ∧ ∀ w, G.graph.G.Adj v w → w ∉ A) :
    step M G (step M G C A) B = step M G C (A ∪ B) := by
  funext v
  by_cases hB : v ∈ B
  · obtain ⟨h1, h2⟩ := h v hB
    rw [step_of_mem hB, step_of_mem (Set.mem_union_right A hB), step_of_notMem h1,
      neighborCount_congr fun w hw => step_of_notMem (h2 w hw)]
  · rw [step_of_notMem hB]
    by_cases hA : v ∈ A
    · rw [step_of_mem hA, step_of_mem (Set.mem_union_left B hA)]
    · rw [step_of_notMem hA, step_of_notMem (by simp [hA, hB])]

/-- A step in which no vertex moves changes nothing. -/
theorem step_empty (C : G.graph.V → M.Q) : step M G C ∅ = C :=
  funext fun v => step_of_notMem (Set.notMem_empty v)

/-- Moving the vertices `w 0, w 1, …`, distinct and pairwise not adjacent, one after the other
moves them all at once. -/
private theorem runFrom_singletons (C : G.graph.V → M.Q) (w : ℕ → G.graph.V) (n : ℕ)
    (hinj : ∀ j < n, ∀ k < n, w j = w k → j = k)
    (hind : ∀ j < n, ∀ k < n, ¬ G.graph.G.Adj (w j) (w k)) {j : ℕ} (hj : j ≤ n) :
    runFrom M G C (fun j => {w j}) j = step M G C {v | ∃ k < j, w k = v} := by
  induction j with
  | zero =>
    rw [runFrom_zero, show {v | ∃ k < 0, w k = v} = (∅ : Set G.graph.V) by ext; simp, step_empty]
  | succ j ih =>
    rw [runFrom_succ, ih (by omega), step_step]
    · congr 1
      ext v
      constructor
      · rintro (⟨k, hk, rfl⟩ | rfl)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases (by omega : k < j ∨ k = j) with hk | rfl
        · exact Or.inl ⟨k, hk, rfl⟩
        · exact Or.inr rfl
    · rintro _ rfl
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, hkj⟩
        have := hinj k (by omega) j (by omega) hkj
        omega
      · rintro _ hw ⟨k, hk, rfl⟩
        exact hind j (by omega) k (by omega) hw

private theorem exists_enumeration {V : Type} [Finite V] [Nonempty V] (A : Set V) :
    ∃ (n : ℕ) (w : ℕ → V), (∀ j < n, ∀ k < n, w j = w k → j = k) ∧
      {v | ∃ k < n, w k = v} = A := by
  classical
  have := Fintype.ofFinite V
  have e := Fintype.equivFin A
  refine ⟨Fintype.card A, fun j => if h : j < Fintype.card A then (e.symm ⟨j, h⟩).1 else
    Classical.arbitrary V, fun j hj k hk hjk => ?_, ?_⟩
  · simp only [hj, hk, dite_true] at hjk
    simpa using e.symm.injective (Subtype.ext hjk)
  · ext v
    constructor
    · rintro ⟨k, hk, rfl⟩
      simp only [hk, dite_true]
      exact (e.symm ⟨k, hk⟩).2
    · intro hv
      refine ⟨(e ⟨v, hv⟩).1, (e ⟨v, hv⟩).2, ?_⟩
      change (if h : (e ⟨v, hv⟩).1 < Fintype.card A then (e.symm ⟨(e ⟨v, hv⟩).1, h⟩).1 else
        Classical.arbitrary V) = v
      rw [dite_eq_left (e ⟨v, hv⟩).2]
      simp

/-- **Independent sets move one vertex at a time.** If no two vertices of `A` are adjacent, the step
in which `A` moves can be made by exclusive selections. -/
theorem reach_exclusive_of_indep (C : G.graph.V → M.Q) (A : Set G.graph.V)
    (hA : ∀ v ∈ A, ∀ w ∈ A, ¬ G.graph.G.Adj v w) :
    Reach SelectionMode.exclusive M G C (step M G C A) := by
  obtain ⟨n, w, hinj, rfl⟩ := exists_enumeration A
  rw [← runFrom_singletons C w n hinj
    (fun j hj k hk => hA _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩) le_rfl]
  exact reach_runFrom (fun i => show Permitted SelectionMode.exclusive {w i} from ⟨w i, rfl⟩) C n

/-- Finite words `w i` of length `n i` can be concatenated to an infinite one. -/
private theorem exists_concat {α : Type} (n : ℕ → ℕ) (w : ℕ → ℕ → α)
    (hn : ∀ p, ∃ i, p < ∑ k ∈ Finset.range i, n k) :
    ∃ σ : ℕ → α, (∀ i j, j < n i → σ (∑ k ∈ Finset.range i, n k + j) = w i j) ∧
      ∀ p, ∃ i j, j < n i ∧ p = ∑ k ∈ Finset.range i, n k + j := by
  classical
  let T : ℕ → ℕ := fun i => ∑ k ∈ Finset.range i, n k
  have hT : ∀ i, T (i + 1) = T i + n i := fun i => Finset.sum_range_succ _ _
  have hmono : Monotone T := monotone_nat_of_le_succ fun i => by rw [hT]; omega
  have hex : ∀ p, ∃ i, p < T (i + 1) := by
    intro p
    obtain ⟨i, hi⟩ := hn p
    exact ⟨i, lt_of_lt_of_le hi (hmono (Nat.le_succ i))⟩
  have hle : ∀ p, T (Nat.find (hex p)) ≤ p := by
    intro p
    rcases h : Nat.find (hex p) with _ | i
    · simp [T]
    · exact not_lt.1 (Nat.find_min (hex p) (by omega : i < Nat.find (hex p)))
  refine ⟨fun p => w (Nat.find (hex p)) (p - T (Nat.find (hex p))), fun i j hj => ?_, fun p => ?_⟩
  · have hfind : Nat.find (hex (T i + j)) = i := by
      refine (Nat.find_eq_iff _).2 ⟨by rw [hT]; omega, fun k hk => ?_⟩
      have := hmono (Nat.succ_le_of_lt hk)
      rw [Nat.succ_eq_add_one] at this
      omega
    change w (Nat.find (hex (T i + j))) (T i + j - T (Nat.find (hex (T i + j)))) = w i j
    rw [hfind, Nat.add_sub_cancel_left]
  · refine ⟨Nat.find (hex p), p - T (Nat.find (hex p)), ?_, ?_⟩
    · have h1 := Nat.find_spec (hex p)
      rw [hT] at h1
      have h2 := hle p
      omega
    · have h2 := hle p
      change p = T (Nat.find (hex p)) + (p - T (Nat.find (hex p)))
      omega

/-- **Independent selections made exclusive.** Let the selections `A i` be sets of pairwise
nonadjacent vertices, with every vertex in infinitely many of them. For some weakly fair exclusive
schedule the following holds for every set `Y` of states: if its run is eventually always in `Y`, so
is the run under `A`, and its run visits `Y` exactly when the run under `A` does. -/
theorem exists_exclusive_schedule (M : DistMachine Λ) (G : LabeledGraph Λ)
    (A : ℕ → Set G.graph.V) (hind : ∀ i, ∀ v ∈ A i, ∀ w ∈ A i, ¬ G.graph.G.Adj v w)
    (hinf : ∀ v n, ∃ i ≥ n, v ∈ A i) :
    ∃ σ ∈ fairSchedules SelectionMode.exclusive FairnessMode.weak G.graph.V,
      (∀ Y, EventuallyIn (run M G σ) Y → EventuallyIn (run M G A) Y) ∧
      ∀ Y, Visits (run M G σ) Y ↔ Visits (run M G A) Y := by
  choose n w hinj hA using fun i => exists_enumeration (A i)
  let T : ℕ → ℕ := fun i => ∑ k ∈ Finset.range i, n k
  have hT : ∀ i, T (i + 1) = T i + n i := fun i => Finset.sum_range_succ _ _
  have hmono : Monotone T := monotone_nat_of_le_succ fun i => by rw [hT]; omega
  have hunb : ∀ p, ∃ i, p < T i := by
    intro p
    let v := Classical.arbitrary G.graph.V
    induction p with
    | zero =>
      obtain ⟨i, -, hi⟩ := hinf v 0
      rw [← hA i] at hi
      obtain ⟨k, hk, -⟩ := hi
      exact ⟨i + 1, by rw [hT]; omega⟩
    | succ p ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj, hv⟩ := hinf v i
      rw [← hA j] at hv
      obtain ⟨k, hk, -⟩ := hv
      have := hmono hj
      exact ⟨j + 1, by rw [hT]; omega⟩
  obtain ⟨σ₀, hσ₀, hcover⟩ := exists_concat n w hunb
  have hword : ∀ i, ∀ j ≤ n i, run M G (fun p => {σ₀ p}) (T i) = run M G A i →
      run M G (fun p => {σ₀ p}) (T i + j) =
        step M G (run M G A i) {v | ∃ k < j, w i k = v} := by
    intro i j hj hi
    have h1 : runFrom M G (run M G A i) (fun k => {σ₀ (T i + k)}) j =
        runFrom M G (run M G A i) (fun k => {w i k}) j :=
      runFrom_congr fun k hk => by rw [hσ₀ i k (by omega)]
    rw [run, runFrom_add, ← run, hi, h1]
    exact runFrom_singletons _ _ (n i) (hinj i) (fun j hj k hk =>
      hind i _ (hA i ▸ ⟨j, hj, rfl⟩) _ (hA i ▸ ⟨k, hk, rfl⟩)) hj
  have hrun : ∀ i, run M G (fun p => {σ₀ p}) (T i) = run M G A i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hT, hword i (n i) le_rfl ih, hA i, run_succ]
  refine ⟨fun p => {σ₀ p}, ⟨fun v => ?_, fun p => ⟨σ₀ p, rfl⟩⟩, fun Y hY => ?_, fun Y => ?_⟩
  · refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    obtain ⟨i, hi⟩ := hunb B
    obtain ⟨j, hj, hv⟩ := hinf v i
    rw [← hA j] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    have h1 : T j + k ∈ {p | w j k ∈ ({σ₀ p} : Set G.graph.V)} := by
      change w j k = σ₀ (T j + k)
      rw [hσ₀ j k hk]
    have h2 := hB h1
    have h3 := hmono hj
    omega
  · obtain ⟨I, hI⟩ := hY
    obtain ⟨J, hJ⟩ := hunb I
    refine ⟨J, fun i hi v => ?_⟩
    rw [← hrun i]
    exact hI _ (hJ.le.trans (hmono hi)) v
  · constructor
    · rintro ⟨p, v, hv⟩
      obtain ⟨i, j, hj, rfl⟩ := hcover p
      change run M G (fun p => {σ₀ p}) (T i + j) v ∈ Y at hv
      rw [hword i j hj.le (hrun i)] at hv
      by_cases hm : v ∈ {v | ∃ k < j, w i k = v}
      · refine ⟨i + 1, v, ?_⟩
        rw [step_of_mem hm] at hv
        have hvA : v ∈ A i := by
          obtain ⟨k, hk, hkv⟩ := hm
          exact hA i ▸ ⟨k, by omega, hkv⟩
        rwa [run_succ, step_of_mem hvA]
      · rw [step_of_notMem hm] at hv
        exact ⟨i, v, hv⟩
    · rintro ⟨i, v, hv⟩
      exact ⟨T i, v, by rwa [hrun i]⟩

end Cslib.DistributedAutomataSchedulers
