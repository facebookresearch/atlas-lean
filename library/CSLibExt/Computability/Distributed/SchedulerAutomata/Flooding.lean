/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Reachability
public import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.Tactic

/-!
# Deciding by flags, and flooding a verdict

To show that a language is decided with halting acceptance, it is enough that some vertex raises a
flag for the right answer and that no vertex ever raises the wrong one (`FlagDecides`): the machine
can be extended so that the first flag spreads through the whole graph and is never given up. With a
flag for acceptance alone the same extension gives stable consensus.

The module also reads neighborhood counts: whether a neighbor in a given kind of state is seen
(`Sees`), and the count of the images of the states under a map (`pushCount`), which lets a machine
simulate another one whose states it carries as components.

## Main results

* `FlagDecides.exists_halting`: a language decided by flags is decided by a halting machine.
* `exists_decides_of_visits`: a flag for acceptance alone gives a machine with stable consensus.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

variable {Λ : Type} {M : DistMachine Λ} {G : LabeledGraph Λ} {s : SelectionMode}
  {f : FairnessMode}

/-- In a labeled graph, either every vertex has a neighbor or no vertex has one. -/
theorem exists_adj_or (G : LabeledGraph Λ) :
    (∀ v, ∃ w, G.graph.G.Adj v w) ∨ ∀ v w, ¬ G.graph.G.Adj v w := by
  rcases subsingleton_or_nontrivial G.graph.V with h | h
  · exact Or.inr fun v w hvw => hvw.ne (Subsingleton.elim v w)
  · exact Or.inl G.connected.preconnected.exists_adj_of_nontrivial

/-- The number of neighbors of the vertex `v`. -/
noncomputable def numNeighbors (G : LabeledGraph Λ) (v : G.graph.V) : ℕ :=
  Set.ncard {w | G.graph.G.Adj v w}

/-- A vertex has a positive number of neighbors exactly when it has a neighbor. -/
theorem numNeighbors_pos_iff {v : G.graph.V} : 0 < numNeighbors G v ↔ ∃ w, G.graph.G.Adj v w :=
  Set.ncard_pos (Set.toFinite _)

/-- If the vertex `v` has exactly one neighbor, any two neighbors of `v` are equal. -/
theorem eq_of_numNeighbors_eq_one {v w w' : G.graph.V} (hv : numNeighbors G v = 1)
    (hw : G.graph.G.Adj v w) (hw' : G.graph.G.Adj v w') : w = w' := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.1 hv
  have h1 : w ∈ {w | G.graph.G.Adj v w} := hw
  have h2 : w' ∈ {w | G.graph.G.Adj v w} := hw'
  rw [hu] at h1 h2
  exact h1.trans h2.symm

/-! ## Reading neighborhood counts -/

private theorem neighborCount_ne_zero {C : G.graph.V → M.Q} {v : G.graph.V} {q : M.Q} :
    neighborCount M G C v q ≠ 0 ↔ ∃ w, G.graph.G.Adj v w ∧ C w = q := by
  have hval : ((neighborCount M G C v q : Fin (M.β + 1)) : ℕ) =
      min (Set.ncard {w | G.graph.G.Adj v w ∧ C w = q}) M.β := rfl
  have hβ := M.βpos
  rw [Ne, Fin.ext_iff, hval, Fin.val_zero]
  constructor
  · intro h
    have : Set.ncard {w | G.graph.G.Adj v w ∧ C w = q} ≠ 0 := by omega
    exact Set.nonempty_of_ncard_ne_zero this
  · rintro ⟨w, hw⟩
    have : 0 < Set.ncard {w | G.graph.G.Adj v w ∧ C w = q} :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨w, hw⟩
    omega

/-- The neighborhood count `N` shows a neighbor in a state satisfying `P`: some state satisfying
`P` has a nonzero count. -/
def Sees {Q : Type} {β : ℕ} (N : Q → Fin (β + 1)) (P : Q → Prop) : Prop :=
  ∃ q, P q ∧ N q ≠ 0

/-- The neighborhood count of `v` shows a neighbor in a state satisfying `P` exactly when `v` has
such a neighbor. -/
theorem sees_iff {C : G.graph.V → M.Q} {v : G.graph.V} {P : M.Q → Prop} :
    Sees (neighborCount M G C v) P ↔ ∃ w, G.graph.G.Adj v w ∧ P (C w) := by
  constructor
  · rintro ⟨q, hP, hq⟩
    obtain ⟨w, hw, rfl⟩ := neighborCount_ne_zero.1 hq
    exact ⟨w, hw, hP⟩
  · rintro ⟨w, hw, hP⟩
    exact ⟨C w, hP, neighborCount_ne_zero.2 ⟨w, hw, rfl⟩⟩

private theorem min_sum_min {ι : Type*} (t : Finset ι) (a : ι → ℕ) (β : ℕ) :
    min (∑ x ∈ t, min (a x) β) β = min (∑ x ∈ t, a x) β := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    omega

/-- From a count `N` of the states in `Q'`, capped at `β`, the count of their images under
`g : Q' → Q`: the state `q` is counted with the sum of `N` over the states that `g` maps to `q`,
capped at `β` again. -/
noncomputable def pushCount {Q Q' : Type} [Finite Q'] {β : ℕ} (g : Q' → Q)
    (N : Q' → Fin (β + 1)) : Q → Fin (β + 1) :=
  fun q => ⟨min (∑ x ∈ (Set.toFinite {x | g x = q}).toFinset, (N x : ℕ)) β,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem min_sum_ncard {V Q Q' : Type} [Finite V] [Finite Q'] (β : ℕ) (A : V → Prop)
    {C' : V → Q'} {D : V → Q} {g : Q' → Q} (h : ∀ w, A w → g (C' w) = D w) (q : Q) :
    min (∑ x ∈ (Set.toFinite {x | g x = q}).toFinset,
      min (Set.ncard {w | A w ∧ C' w = x}) β) β = min (Set.ncard {w | A w ∧ D w = q}) β := by
  classical
  have := Fintype.ofFinite V
  rw [min_sum_min]
  congr 1
  rw [Set.ncard_eq_toFinset_card' {w | A w ∧ D w = q},
    Finset.card_eq_sum_card_fiberwise (f := C') (t := (Set.toFinite {x | g x = q}).toFinset)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext w
    have hx' : g x = q := by simpa using hx
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter]
    constructor
    · rintro ⟨hw, rfl⟩
      exact ⟨⟨hw, by rw [← h w hw, hx']⟩, rfl⟩
    · rintro ⟨⟨hw, -⟩, rfl⟩
      exact ⟨hw, rfl⟩
  · intro w hw
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq] at hw
    simp [h w hw.1, hw.2]

/-- Let `g` map the state of every neighbor `w` of `v` in `C'` to `D w`. Then the count of images
under `g` made from the neighborhood count of `v` in `C'` gives, for each `q`, the number of
neighbors `w` of `v` with `D w = q`, capped at the counting bound of `M'`. -/
theorem pushCount_neighborCount (M' : DistMachine Λ) {Q : Type} {C' : G.graph.V → M'.Q}
    {D : G.graph.V → Q} {g : M'.Q → Q} {v : G.graph.V}
    (h : ∀ w, G.graph.G.Adj v w → g (C' w) = D w) (q : Q) :
    (pushCount g (neighborCount M' G C' v) q : ℕ) =
      min (Set.ncard {w | G.graph.G.Adj v w ∧ D w = q}) M'.β :=
  min_sum_ncard M'.β (fun w => G.graph.G.Adj v w) h q

/-! ## Flooding a verdict -/

open Classical in
/-- The machine `M` with a flooding phase. A selected vertex with a neighbor that has a verdict
adopts this verdict; otherwise a selected vertex in a flag state of `Ya` or `Yr` takes the verdict
`Sum.inr true` or `Sum.inr false`; otherwise it moves like `M`. Verdicts are never given up. -/
private noncomputable abbrev flood (M : DistMachine Λ) (Ya Yr : Set M.Q) (A R : Set (M.Q ⊕ Bool))
    (h : Disjoint A R) : DistMachine Λ where
  Q := M.Q ⊕ Bool
  finite := inferInstance
  β := M.β
  βpos := M.βpos
  init l := Sum.inl (M.init l)
  trans x N := match x with
    | Sum.inr b => Sum.inr b
    | Sum.inl q =>
      if N (Sum.inr true) ≠ 0 then Sum.inr true
      else if N (Sum.inr false) ≠ 0 then Sum.inr false
      else if q ∈ Ya then Sum.inr true
      else if q ∈ Yr then Sum.inr false
      else Sum.inl (M.trans q fun p => N (Sum.inl p))
  accept := A
  reject := R
  disjoint := h

section Flood

variable {Ya Yr : Set M.Q} {A R : Set (M.Q ⊕ Bool)} {h : Disjoint A R}

/-- A strongly fair schedule is permitted by the same selection mode and either fairness mode. -/
theorem strong_mem_fair {V : Type} {σ : ℕ → Set V}
    (hσ : σ ∈ fairSchedules s FairnessMode.strong V) : σ ∈ fairSchedules s f V := by
  cases f
  · exact fair_weak hσ
  · exact hσ

private theorem reach_step_subset (hs : s ≠ SelectionMode.synchronous) {S S' : Set G.graph.V}
    (hS : Permitted s S) (hS' : S' ⊆ S) (C : G.graph.V → M.Q) :
    Reach s M G C (step M G C S') := by
  cases s
  · exact absurd rfl hs
  · exact reach_step (show Permitted SelectionMode.liberal S' from trivial) C
  · obtain ⟨v, rfl⟩ := hS
    rcases Set.subset_singleton_iff_eq.1 hS' with rfl | rfl
    · rw [step_empty]
      exact Reach.refl _
    · exact reach_step (show Permitted SelectionMode.exclusive {v} from ⟨v, rfl⟩) C

open Classical in
private theorem flood_trans_inl (q : M.Q) (N : M.Q ⊕ Bool → Fin (M.β + 1)) :
    (flood M Ya Yr A R h).trans (Sum.inl q) N =
      if N (Sum.inr true) ≠ 0 then Sum.inr true
      else if N (Sum.inr false) ≠ 0 then Sum.inr false
      else if q ∈ Ya then Sum.inr true
      else if q ∈ Yr then Sum.inr false
      else Sum.inl (M.trans q fun p => N (Sum.inl p)) := rfl

private theorem flood_step_inr {C : G.graph.V → (flood M Ya Yr A R h).Q} {S : Set G.graph.V}
    {v : G.graph.V} {b : Bool} (hv : C v = Sum.inr b) :
    step (flood M Ya Yr A R h) G C S v = Sum.inr b := by
  by_cases hS : v ∈ S
  · rw [step_of_mem hS, hv]
  · rw [step_of_notMem hS, hv]

private theorem flood_inr_mono {σ : ℕ → Set G.graph.V} {i j : ℕ} (hij : i ≤ j) {v : G.graph.V}
    {b : Bool} (hv : run (flood M Ya Yr A R h) G σ i v = Sum.inr b) :
    run (flood M Ya Yr A R h) G σ j v = Sum.inr b := by
  induction j, hij using Nat.le_induction with
  | base => exact hv
  | succ j _ ih => exact flood_step_inr ih

/-- The counts of unflooded neighbors are those of the underlying machine. -/
private theorem flood_count {C : G.graph.V → (flood M Ya Yr A R h).Q} {D : G.graph.V → M.Q}
    {v : G.graph.V} (hC : ∀ w, G.graph.G.Adj v w → C w = Sum.inl (D w)) :
    (fun p => neighborCount (flood M Ya Yr A R h) G C v (Sum.inl p)) = neighborCount M G D v := by
  funext p
  apply Fin.ext
  change min (Set.ncard {w | G.graph.G.Adj v w ∧ C w = Sum.inl p}) M.β =
    min (Set.ncard {w | G.graph.G.Adj v w ∧ D w = p}) M.β
  congr 2
  ext w
  constructor
  · rintro ⟨hw, h'⟩
    exact ⟨hw, by rw [hC w hw] at h'; exact Sum.inl_injective h'⟩
  · rintro ⟨hw, rfl⟩
    exact ⟨hw, hC w hw⟩

/-- A wrong verdict never appears when no reachable configuration of `M` raises its flag. -/
private theorem flood_never (hs : s ≠ SelectionMode.synchronous) (b : Bool)
    (hb : ∀ C, Reach s M G (initConfig M G) C → ∀ v, C v ∉ (if b then Ya else Yr))
    {σ : ℕ → Set G.graph.V} (hσ : ∀ i, Permitted s (σ i)) (i : ℕ) :
    ∃ D, Reach s M G (initConfig M G) D ∧ ∀ v,
      (∀ q, run (flood M Ya Yr A R h) G σ i v = Sum.inl q → D v = q) ∧
      run (flood M Ya Yr A R h) G σ i v ≠ Sum.inr b := by
  classical
  induction i with
  | zero =>
    exact ⟨initConfig M G, Reach.refl _, fun v => ⟨fun q hq => Sum.inl_injective hq, by
      simp [run_zero, initConfig, flood]⟩⟩
  | succ i ih =>
    obtain ⟨D, hD, hinv⟩ := ih
    set C := run (flood M Ya Yr A R h) G σ i with hC
    let S' : Set G.graph.V :=
      {v | v ∈ σ i ∧ ∃ q, step (flood M Ya Yr A R h) G C (σ i) v = Sum.inl q}
    have hsub : S' ⊆ σ i := fun v (hv : v ∈ S') => hv.1
    refine ⟨step M G D S', hD.trans (reach_step_subset hs (hσ i) hsub D), fun v => ?_⟩
    rw [run_succ, ← hC]
    by_cases hv : v ∈ σ i
    · rcases hCv : C v with q | b'
      · have hDv : D v = q := (hinv v).1 q hCv
        have htr : step (flood M Ya Yr A R h) G C (σ i) v =
            (flood M Ya Yr A R h).trans (Sum.inl q)
              (neighborCount (flood M Ya Yr A R h) G C v) := by
          rw [step_of_mem hv, hCv]
        have hnb : neighborCount (flood M Ya Yr A R h) G C v (Sum.inr b) = 0 := by
          by_contra hne
          obtain ⟨w, -, hw⟩ := neighborCount_ne_zero.1 hne
          exact (hinv w).2 hw
        have hflag : q ∉ (if b then Ya else Yr) := hDv ▸ hb D hD v
        constructor
        · intro q' hq'
          have hvS : v ∈ S' := ⟨hv, q', hq'⟩
          rw [htr, flood_trans_inl] at hq'
          split_ifs at hq' with h1 h2 h3 h4
          have hall : ∀ w, G.graph.G.Adj v w → C w = Sum.inl (D w) := by
            intro w hw
            rcases hCw : C w with p | b'
            · rw [(hinv w).1 p hCw]
            · exfalso
              have : neighborCount (flood M Ya Yr A R h) G C v (Sum.inr b') ≠ 0 :=
                neighborCount_ne_zero.2 ⟨w, hw, hCw⟩
              cases b'
              · exact h2 this
              · exact h1 this
          rw [step_of_mem hvS, hDv, ← flood_count (h := h) hall]
          exact Sum.inl_injective hq'
        · rw [htr, flood_trans_inl]
          cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hflag <;>
            split_ifs <;> simp_all
      · rw [flood_step_inr hCv]
        exact ⟨fun q hq => by simp at hq, fun hb' => (hinv v).2 (hCv.trans hb')⟩
    · rw [step_of_notMem hv, step_of_notMem fun hvS : v ∈ S' => hv hvS.1]
      exact hinv v

/-- While no vertex has a verdict, the flooding machine runs like the underlying machine. -/
private theorem flood_run_inl {σ : ℕ → Set G.graph.V}
    (hinl : ∀ i v b, run (flood M Ya Yr A R h) G σ i v ≠ Sum.inr b) (i : ℕ) (v : G.graph.V) :
    run (flood M Ya Yr A R h) G σ i v = Sum.inl (run M G σ i v) := by
  classical
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    have hne := hinl (i + 1) v
    rw [run_succ] at hne ⊢
    by_cases hv : v ∈ σ i
    · rw [step_of_mem hv, ih v] at hne ⊢
      rw [run_succ, step_of_mem hv, ← flood_count (h := h) fun w _ => ih w]
      rw [flood_trans_inl] at hne ⊢
      split_ifs at hne ⊢ with h1 h2 h3 h4
      · exact absurd rfl (hne true)
      · exact absurd rfl (hne false)
      · exact absurd rfl (hne true)
      · exact absurd rfl (hne false)
      · rfl
    · rw [step_of_notMem hv, ih v, run_succ, step_of_notMem hv]

/-- Once a verdict has appeared and the other one never does, it reaches every vertex. -/
private theorem flood_spreads {σ : ℕ → Set G.graph.V} (hσ : ∀ v n, ∃ i ≥ n, v ∈ σ i) {b : Bool}
    (hb : ∀ i v, run (flood M Ya Yr A R h) G σ i v ≠ Sum.inr (!b))
    (hex : ∃ i v b', run (flood M Ya Yr A R h) G σ i v = Sum.inr b') :
    ∃ I, ∀ i ≥ I, ∀ v, run (flood M Ya Yr A R h) G σ i v = Sum.inr b := by
  classical
  have hb' : ∀ i v b', run (flood M Ya Yr A R h) G σ i v = Sum.inr b' → b' = b := by
    intro i v b' hv
    by_contra hne
    exact hb i v (by rw [hv, Bool.eq_not.2 hne])
  obtain ⟨i₀, v₀, b₀, h₀⟩ := hex
  obtain rfl := hb' _ _ _ h₀
  have key : ∀ v, ∃ I, ∀ i ≥ I, run (flood M Ya Yr A R h) G σ i v = Sum.inr b₀ := by
    intro v
    have hr := (SimpleGraph.reachable_iff_reflTransGen v₀ v).1 (G.connected.preconnected v₀ v)
    induction hr with
    | refl => exact ⟨i₀, fun i hi => flood_inr_mono hi h₀⟩
    | @tail u w _ huw ih =>
      obtain ⟨I, hI⟩ := ih
      obtain ⟨j, hj, hw⟩ := hσ w I
      have hstep : ∃ b', run (flood M Ya Yr A R h) G σ (j + 1) w = Sum.inr b' := by
        rw [run_succ, step_of_mem hw]
        have hsee : neighborCount (flood M Ya Yr A R h) G (run (flood M Ya Yr A R h) G σ j) w
            (Sum.inr b₀) ≠ 0 := neighborCount_ne_zero.2 ⟨u, huw.symm, hI j hj⟩
        rcases run (flood M Ya Yr A R h) G σ j w with q | b'
        · rw [flood_trans_inl]
          split_ifs with h1 h2 h3 h4
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exfalso
            cases b₀
            · exact h2 hsee
            · exact h1 hsee
        · exact ⟨b', rfl⟩
      obtain ⟨b', hb''⟩ := hstep
      obtain rfl := hb' _ _ _ hb''
      exact ⟨j + 1, fun i hi => flood_inr_mono hi hb''⟩
  choose I hI using key
  have := Fintype.ofFinite G.graph.V
  exact ⟨Finset.univ.sup I, fun i hi v => hI v i ((Finset.le_sup (Finset.mem_univ v)).trans hi)⟩

/-- The flooding machine reaches the verdict `b` everywhere when every run of `M` raises the flag
of `b` and none raises the other one. -/
private theorem flood_eventually (hs : s ≠ SelectionMode.synchronous) (b : Bool)
    (hvis : ∀ σ ∈ fairSchedules s f G.graph.V, Visits (run M G σ) (if b then Ya else Yr))
    (hnot : ∀ σ ∈ fairSchedules s f G.graph.V, ¬ Visits (run M G σ) (if b then Yr else Ya))
    {σ : ℕ → Set G.graph.V} (hσ : σ ∈ fairSchedules s f G.graph.V) :
    ∃ I, ∀ i ≥ I, ∀ v, run (flood M Ya Yr A R h) G σ i v = Sum.inr b := by
  classical
  have hnever : ∀ i v, run (flood M Ya Yr A R h) G σ i v ≠ Sum.inr (!b) := by
    intro i v
    have hb : ∀ C, Reach s M G (initConfig M G) C → ∀ v, C v ∉ (if (!b) then Ya else Yr) := by
      intro C hC v hv
      obtain ⟨τ, hτ, j, rfl⟩ := hC.exists_strong_run
      refine hnot τ (strong_mem_fair hτ) ⟨j, v, ?_⟩
      cases b <;> simpa using hv
    obtain ⟨D, -, hD⟩ := flood_never (h := h) hs (!b) hb (fair_permitted hσ) i
    exact (hD v).2
  refine flood_spreads (fun v n => fair_exists_ge hσ v n) hnever ?_
  by_contra hcon
  push Not at hcon
  have hrun := flood_run_inl (h := h) (σ := σ) hcon
  obtain ⟨i, v, hv⟩ := hvis σ hσ
  -- the flagged vertex keeps its state until it is selected, and then adopts a verdict
  obtain ⟨j, hj, hvj⟩ := fair_exists_ge hσ v i
  have hex : ∃ j ≥ i, v ∈ σ j := ⟨j, hj, hvj⟩
  let k := Nat.find hex
  obtain ⟨hk, hvk⟩ := Nat.find_spec hex
  have hconst : ∀ m, i ≤ m → m ≤ k → run M G σ m v = run M G σ i v := by
    intro m him
    induction m, him using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ m him ih =>
      intro hmk
      rw [run_succ, step_of_notMem fun hmem => ?_, ih (by omega)]
      exact Nat.find_min hex (by omega : m < k) ⟨him, hmem⟩
  have h1 := hcon (k + 1) v
  rw [run_succ, step_of_mem hvk, hrun k v, hconst k hk le_rfl, flood_trans_inl] at h1
  split_ifs at h1 with h2 h3 h4 h5
  · exact h1 true rfl
  · exact h1 false rfl
  · exact h1 true rfl
  · exact h1 false rfl
  · cases b
    · exact h5 hv
    · exact h4 hv

/-- When no run of `M` raises the flag of `b`, the flooding machine never shows the verdict `b`. -/
private theorem flood_no_verdict (hs : s ≠ SelectionMode.synchronous) (b : Bool)
    (hnot : ∀ σ ∈ fairSchedules s f G.graph.V, ¬ Visits (run M G σ) (if b then Ya else Yr))
    {σ : ℕ → Set G.graph.V} (hσ : σ ∈ fairSchedules s f G.graph.V) (i : ℕ) (v : G.graph.V) :
    run (flood M Ya Yr A R h) G σ i v ≠ Sum.inr b := by
  obtain ⟨D, -, hD⟩ := flood_never (h := h) hs b (fun C hC v hv => by
    obtain ⟨τ, hτ, j, rfl⟩ := hC.exists_strong_run
    exact hnot τ (strong_mem_fair hτ) ⟨j, v, hv⟩) (fair_permitted hσ) i
  exact (hD v).2

end Flood

/-- The machine `M` decides the language `L` by the flags `Ya` and `Yr`, sets of states: on a graph
of `L`, every run under a permitted schedule visits `Ya` and none visits `Yr`; on any other graph,
every such run visits `Yr` and none visits `Ya`. -/
def FlagDecides (M : DistMachine Λ) (Ya Yr : Set M.Q) (s : SelectionMode) (f : FairnessMode)
    (L : Set (LabeledGraph Λ)) : Prop :=
  ∀ G : LabeledGraph Λ,
    (G ∈ L → ∀ σ ∈ fairSchedules s f G.graph.V, Visits (run M G σ) Ya ∧ ¬ Visits (run M G σ) Yr) ∧
    (G ∉ L → ∀ σ ∈ fairSchedules s f G.graph.V, Visits (run M G σ) Yr ∧ ¬ Visits (run M G σ) Ya)

/-- **Flags give halting machines.** If some machine decides `L` by flags under liberal or exclusive
selection, then a machine with halting acceptance and the same counting bound decides `L` under the
same selection and fairness modes: the first flag raised floods the graph. -/
theorem FlagDecides.exists_halting {Ya Yr : Set M.Q} {L : Set (LabeledGraph Λ)}
    (hs : s ≠ SelectionMode.synchronous) (h : FlagDecides M Ya Yr s f L) :
    ∃ M' : DistMachine Λ, M'.β = M.β ∧ IsHaltingAcceptance M' ∧ Decides M' s f L := by
  have hd : Disjoint ({Sum.inr true} : Set (M.Q ⊕ Bool)) {Sum.inr false} := by simp
  refine ⟨flood M Ya Yr {Sum.inr true} {Sum.inr false} hd, rfl, ?_, fun G => ⟨fun hG σ hσ => ?_,
    fun hG σ hσ => ?_⟩⟩
  · rintro q (rfl | rfl) N <;> rfl
  · obtain ⟨I, hI⟩ := flood_eventually (h := hd) (Yr := Yr) hs true
      (fun τ hτ => ((h G).1 hG τ hτ).1) (fun τ hτ => ((h G).1 hG τ hτ).2) hσ
    exact ⟨I, fun i hi v => hI i hi v⟩
  · obtain ⟨I, hI⟩ := flood_eventually (h := hd) (Ya := Ya) hs false
      (fun τ hτ => ((h G).2 hG τ hτ).1) (fun τ hτ => ((h G).2 hG τ hτ).2) hσ
    exact ⟨I, fun i hi v => hI i hi v⟩

/-- **A flag for acceptance alone gives stable consensus.** Suppose that, under liberal or exclusive
selection, every run under a permitted schedule visits `Y` on the graphs of `L`, and none does on
the other graphs. Then a machine with the same counting bound decides `L` under the same selection
and fairness modes. -/
theorem exists_decides_of_visits {Y : Set M.Q} {L : Set (LabeledGraph Λ)}
    (hs : s ≠ SelectionMode.synchronous)
    (h : ∀ G : LabeledGraph Λ,
      (G ∈ L → ∀ σ ∈ fairSchedules s f G.graph.V, Visits (run M G σ) Y) ∧
      (G ∉ L → ∀ σ ∈ fairSchedules s f G.graph.V, ¬ Visits (run M G σ) Y)) :
    ∃ M' : DistMachine Λ, M'.β = M.β ∧ Decides M' s f L := by
  have hd : Disjoint ({Sum.inr true} : Set (M.Q ⊕ Bool)) {Sum.inr true}ᶜ := disjoint_compl_right
  refine ⟨flood M Y ∅ {Sum.inr true} {Sum.inr true}ᶜ hd, rfl, fun G => ⟨fun hG σ hσ => ?_,
    fun hG σ hσ => ?_⟩⟩
  · obtain ⟨I, hI⟩ := flood_eventually (h := hd) (Yr := ∅) hs true
      (fun τ hτ => (h G).1 hG τ hτ) (fun τ _ => by simp [Visits]) hσ
    exact ⟨I, fun i hi v => hI i hi v⟩
  · exact ⟨0, fun i _ v => flood_no_verdict (h := hd) (Yr := ∅) hs true
      (fun τ hτ => (h G).2 hG τ hτ) hσ i v⟩

/-- A machine with halting acceptance that decides `L` decides `L` by flags, under the same
selection and fairness modes: its accepting states are the flag for `L`, and its rejecting states
the other flag. -/
theorem Decides.flagDecides {L : Set (LabeledGraph Λ)} (hM : IsHaltingAcceptance M)
    (h : Decides M s f L) : FlagDecides M M.accept M.reject s f L := by
  have habs : ∀ {G : LabeledGraph Λ} {σ : ℕ → Set G.graph.V} {i : ℕ} {v : G.graph.V},
      run M G σ i v ∈ M.accept ∪ M.reject → ∀ j ≥ i, run M G σ j v = run M G σ i v := by
    intro G σ i v hv j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      rw [run_succ]
      by_cases hvj : v ∈ σ j
      · rw [step_of_mem hvj, ih, hM _ hv]
      · rw [step_of_notMem hvj, ih]
  intro G
  refine ⟨fun hG σ hσ => ⟨((h G).1 hG σ hσ).visits, ?_⟩,
    fun hG σ hσ => ⟨((h G).2 hG σ hσ).visits, ?_⟩⟩
  · rintro ⟨i, v, hv⟩
    obtain ⟨I, hI⟩ := (h G).1 hG σ hσ
    have h1 := hI (max I i) (le_max_left _ _) v
    rw [habs (Or.inr hv) _ (le_max_right _ _)] at h1
    exact Set.disjoint_left.1 M.disjoint h1 hv
  · rintro ⟨i, v, hv⟩
    obtain ⟨I, hI⟩ := (h G).2 hG σ hσ
    have h1 := hI (max I i) (le_max_left _ _) v
    rw [habs (Or.inl hv) _ (le_max_right _ _)] at h1
    exact Set.disjoint_left.1 M.disjoint hv h1

/-! ## Verdicts seen after finitely many selections -/

/-- Let `M` decide `L` by the flags `Ya` and `Yr` under liberal selection and the fairness mode `f`.
If, under some sequence of selections, fair or not, a vertex of `G` is at some time in a state of
`Ya`, then `G` is in `L`. -/
theorem FlagDecides.mem_of_run {Ya Yr : Set M.Q} {L : Set (LabeledGraph Λ)}
    (h : FlagDecides M Ya Yr SelectionMode.liberal f L) {w : ℕ → Set G.graph.V} {i : ℕ}
    {v : G.graph.V} (hv : run M G w i v ∈ Ya) : G ∈ L := by
  obtain ⟨σ, hσ, hw⟩ := exists_strong_prefix SelectionMode.liberal w i fun _ _ => trivial
  by_contra hG
  exact ((h G).2 hG σ (strong_mem_fair hσ)).2 ⟨i, v, by rwa [run_congr hw]⟩

/-- Let `M` decide `L` by the flags `Ya` and `Yr` under liberal selection and the fairness mode `f`.
If, under some sequence of selections, fair or not, a vertex of `G` is at some time in a state of
`Yr`, then `G` is not in `L`. -/
theorem FlagDecides.notMem_of_run {Ya Yr : Set M.Q} {L : Set (LabeledGraph Λ)}
    (h : FlagDecides M Ya Yr SelectionMode.liberal f L) {w : ℕ → Set G.graph.V} {i : ℕ}
    {v : G.graph.V} (hv : run M G w i v ∈ Yr) : G ∉ L := by
  obtain ⟨σ, hσ, hw⟩ := exists_strong_prefix SelectionMode.liberal w i fun _ _ => trivial
  intro hG
  exact ((h G).1 hG σ (strong_mem_fair hσ)).2 ⟨i, v, by rwa [run_congr hw]⟩

end Cslib.DistributedAutomataSchedulers
