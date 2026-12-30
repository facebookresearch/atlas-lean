/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.DoubleCover
public import CSLibExt.Computability.Distributed.SchedulerAutomata.StrongSelection
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic

/-!
# The collapse to seven classes

The twenty-four classes of distributed automata have at most seven different powers: the selection
mode does not matter, except that synchronous selection makes strong fairness as weak as weak
fairness, and with halting acceptance and existence detection the fairness mode does not matter
either.

## Main results

* `classPower_weak`: under weak fairness the selection mode does not matter.
* `exists_samePower`: every class has the power of one of the seven.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

variable {Λ : Type} {M : DistMachine Λ} {G H : LabeledGraph Λ} {s : SelectionMode}
  {f : FairnessMode}

/-! ## The selection modes -/

private theorem MeetsDetection.congr {M' : DistMachine Λ} {d : Detection} (h : MeetsDetection d M)
    (hβ : M'.β = M.β) : MeetsDetection d M' := by
  cases d
  · exact hβ.trans h
  · exact lt_of_lt_of_eq h hβ.symm

/-- Restricting the permitted schedules does not change what a machine decides. -/
private theorem Decides.mono {s' : SelectionMode} {f' : FairnessMode} {L : Set (LabeledGraph Λ)}
    (h : Decides M s f L)
    (hsub : ∀ G : LabeledGraph Λ, fairSchedules s' f' G.graph.V ⊆ fairSchedules s f G.graph.V) :
    Decides M s' f' L := fun G =>
  ⟨fun hG σ hσ => (h G).1 hG σ (hsub G hσ), fun hG σ hσ => (h G).2 hG σ (hsub G hσ)⟩

private theorem fair_synchronous_subset (f f' : FairnessMode) (V : Type) :
    fairSchedules SelectionMode.synchronous f V ⊆ fairSchedules SelectionMode.synchronous f' V := by
  intro σ hσ
  rw [fair_synchronous hσ]
  exact univ_mem_fair f' V

/-- Under synchronous selection both fairness modes permit only the schedule that always selects all
vertices, so they give the same classes. -/
private theorem classPower_synchronous (d : Detection) (a : AcceptanceMode) :
    classPower (Λ := Λ) ⟨d, a, SelectionMode.synchronous, FairnessMode.strong⟩ =
      classPower ⟨d, a, SelectionMode.synchronous, FairnessMode.weak⟩ := by
  ext L
  rw [mem_classPower_iff, mem_classPower_iff]
  exact ⟨fun ⟨M, h1, h2, h3⟩ => ⟨M, h1, h2, h3.mono fun G => fair_synchronous_subset _ _ _⟩,
    fun ⟨M, h1, h2, h3⟩ => ⟨M, h1, h2, h3.mono fun G => fair_synchronous_subset _ _ _⟩⟩

/-- **The selection modes under weak fairness.** Under weak fairness, synchronous, liberal and
exclusive selection give the same classes, for every detection parameter `d` and every acceptance
parameter `a`. -/
theorem classPower_weak (d : Detection) (a : AcceptanceMode) (s : SelectionMode) :
    classPower (Λ := Λ) ⟨d, a, s, FairnessMode.weak⟩ =
      classPower ⟨d, a, SelectionMode.liberal, FairnessMode.weak⟩ := by
  ext L
  rw [mem_classPower_iff, mem_classPower_iff]
  constructor
  · rintro ⟨M, hd, ha, hM⟩
    cases s
    · cases a
      · obtain ⟨M₁, Ya, Yr, hβ₁, h₁⟩ := (hM.flagDecides ha).liberal_of_synchronous
        obtain ⟨M₂, hβ₂, ha₂, h₂⟩ := h₁.exists_halting (by simp)
        exact ⟨M₂, hd.congr (hβ₂.trans hβ₁), ha₂, h₂⟩
      · obtain ⟨M₁, hβ₁, h₁⟩ := hM.liberal_of_synchronous
        exact ⟨M₁, hd.congr hβ₁, trivial, h₁⟩
    · exact ⟨M, hd, ha, hM⟩
    · cases a
      · obtain ⟨M₁, Ya, Yr, hβ₁, h₁⟩ := (hM.flagDecides ha).synchronous_of_exclusive
        obtain ⟨M₂, Ya', Yr', hβ₂, h₂⟩ := h₁.liberal_of_synchronous
        obtain ⟨M₃, hβ₃, ha₃, h₃⟩ := h₂.exists_halting (by simp)
        exact ⟨M₃, hd.congr (hβ₃.trans (hβ₂.trans hβ₁)), ha₃, h₃⟩
      · obtain ⟨M₁, hβ₁, h₁⟩ := hM.synchronous_of_exclusive
        obtain ⟨M₂, hβ₂, h₂⟩ := h₁.liberal_of_synchronous
        exact ⟨M₂, hd.congr (hβ₂.trans hβ₁), trivial, h₂⟩
  · rintro ⟨M, hd, ha, hM⟩
    exact ⟨M, hd, ha, hM.mono fun G σ hσ => ⟨hσ.1, fun _ => trivial⟩⟩

/-- Under strong fairness, exclusive and liberal selection give the same classes, for every
detection parameter `d` and every acceptance parameter `a`. -/
private theorem classPower_strong (d : Detection) (a : AcceptanceMode) :
    classPower (Λ := Λ) ⟨d, a, SelectionMode.exclusive, FairnessMode.strong⟩ =
      classPower ⟨d, a, SelectionMode.liberal, FairnessMode.strong⟩ := by
  ext L
  rw [mem_classPower_iff, mem_classPower_iff]
  constructor
  · rintro ⟨M, hd, ha, hM⟩
    obtain ⟨M', hβ, ha', h'⟩ := hM.liberal_of_exclusive ha
    exact ⟨M', hd.congr hβ, ha', h'⟩
  · rintro ⟨M, hd, ha, hM⟩
    obtain ⟨M', hβ, ha', h'⟩ := hM.exclusive_of_liberal ha
    exact ⟨M', hd.congr hβ, ha', h'⟩

/-- A class with weak fairness is contained in the class with strong fairness and the same other
parameters. -/
theorem classPower_weak_subset_strong (d : Detection) (a : AcceptanceMode) (s : SelectionMode) :
    classPower (Λ := Λ) ⟨d, a, s, FairnessMode.weak⟩ ⊆
      classPower ⟨d, a, s, FairnessMode.strong⟩ := by
  intro L
  rw [mem_classPower_iff, mem_classPower_iff]
  rintro ⟨M, hd, ha, hM⟩
  exact ⟨M, hd, ha, hM.mono fun _ _ hσ => fair_weak hσ⟩

/-! ## Halting acceptance without counting

With counting bound one a vertex cannot tell a graph from a longer one in which it has several
copies. Two graphs in which every vertex has a neighbor can thus be joined, far away from given
vertices, to one graph in which a halting machine would give both verdicts. -/

/-- The adjacency of `T + 1` layers, each a copy of `G` and a copy of `H`: adjacent vertices of the
same or of consecutive layers stay adjacent, and in the last layer the two copies are joined. -/
private def layeredGraph (G H : LabeledGraph Λ) (T : ℕ) :
    SimpleGraph ((G.graph.V ⊕ H.graph.V) × Fin (T + 1)) where
  Adj x y := ((x.2 : ℕ) ≤ y.2 + 1 ∧ (y.2 : ℕ) ≤ x.2 + 1 ∧
      (G.graph.G.sum H.graph.G).Adj x.1 y.1) ∨
    ((x.2 : ℕ) = T ∧ (y.2 : ℕ) = T ∧ x.1.isLeft ≠ y.1.isLeft)
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact h.ne rfl
    · exact h rfl⟩

private theorem layeredGraph_connected (hG : ∀ v, ∃ w, G.graph.G.Adj v w)
    (hH : ∀ v, ∃ w, H.graph.G.Adj v w) (T : ℕ) : (layeredGraph G H T).Connected := by
  let g₀ : G.graph.V := Classical.arbitrary _
  let h₀ : H.graph.V := Classical.arbitrary _
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(Sum.inl g₀, Fin.last T), fun x => SimpleGraph.Reachable.symm ?_⟩
  obtain ⟨x, i⟩ := x
  have hlast : ∀ x, (layeredGraph G H T).Reachable (x, Fin.last T) (Sum.inl g₀, Fin.last T) := by
    have hr : ∀ h, (layeredGraph G H T).Reachable (Sum.inr h, Fin.last T)
        (Sum.inl g₀, Fin.last T) := fun h =>
      SimpleGraph.Adj.reachable (Or.inr ⟨by simp, by simp, by simp⟩)
    rintro (g | h)
    · refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable
        (v := (Sum.inr h₀, Fin.last T)) (Or.inr ⟨by simp, by simp, by simp⟩)) (hr h₀)
    · exact hr h
  obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) + k = T := ⟨T - i, by omega⟩
  induction k generalizing x i with
  | zero =>
    obtain rfl : i = Fin.last T := Fin.ext (by simpa using hk)
    exact hlast x
  | succ k ih =>
    have hex : ∃ y, (G.graph.G.sum H.graph.G).Adj x y := by
      rcases x with g | h
      · obtain ⟨g', hg⟩ := hG g
        exact ⟨Sum.inl g', by simpa using hg⟩
      · obtain ⟨h', hh⟩ := hH h
        exact ⟨Sum.inr h', by simpa using hh⟩
    obtain ⟨y, hy⟩ := hex
    exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable
      (v := (y, ⟨i + 1, by omega⟩)) (Or.inl ⟨by simp; omega, by simp, hy⟩))
      (ih y _ (by simp; omega))

/-- The layered graph as a labeled graph. -/
private def layered (G H : LabeledGraph Λ) (hG : ∀ v, ∃ w, G.graph.G.Adj v w)
    (hH : ∀ v, ∃ w, H.graph.G.Adj v w) (T : ℕ) : LabeledGraph Λ where
  graph := { V := (G.graph.V ⊕ H.graph.V) × Fin (T + 1), G := layeredGraph G H T }
  labeling x := Sum.elim G.labeling H.labeling x.1
  connected := layeredGraph_connected hG hH T

/-- A vertex of the first layer runs for `T` steps like the vertex it is a copy of. -/
private theorem layered_run (hβ : M.β = 1) {hG : ∀ v, ∃ w, G.graph.G.Adj v w}
    {hH : ∀ v, ∃ w, H.graph.G.Adj v w} {T : ℕ} (G' : LabeledGraph Λ)
    (π : G.graph.V ⊕ H.graph.V → G'.graph.V) (P : Set (G.graph.V ⊕ H.graph.V))
    (hlab : ∀ x ∈ P, Sum.elim G.labeling H.labeling x = G'.labeling (π x))
    (hmap : ∀ x ∈ P, ∀ y, (G.graph.G.sum H.graph.G).Adj x y → y ∈ P ∧ G'.graph.G.Adj (π x) (π y))
    (hlift : ∀ x ∈ P, ∀ w, G'.graph.G.Adj (π x) w →
      ∃ y, (G.graph.G.sum H.graph.G).Adj x y ∧ π y = w)
    {σ : ℕ → Set G'.graph.V} {τ : ℕ → Set (layered G H hG hH T).graph.V}
    (hτ : ∀ t, ∀ x ∈ P, ∀ i, (x, i) ∈ τ t ↔ π x ∈ σ t) {x : G.graph.V ⊕ H.graph.V} (hx : x ∈ P) :
    run M (layered G H hG hH T) τ T (x, 0) = run M G' σ T (π x) := by
  refine run_eq_of_cover_on (H := layered G H hG hH T) (π := fun y => π y.1)
    (fun t => {y | y.1 ∈ P ∧ (y.2 : ℕ) + t ≤ T}) ?_ ?_ ?_ T (x, 0) ⟨hx, by simp⟩
  · rintro y ⟨hy, -⟩
    exact hlab y.1 hy
  · rintro t y ⟨hy, hyt⟩
    have hadj : ∀ z, (layered G H hG hH T).graph.G.Adj y z →
        (z.2 : ℕ) ≤ y.2 + 1 ∧ (G.graph.G.sum H.graph.G).Adj y.1 z.1 := by
      rintro z (⟨h1, h2, h3⟩ | ⟨h1, -, -⟩)
      · exact ⟨h2, h3⟩
      · omega
    refine ⟨⟨hy, by omega⟩, ⟨fun z hz => (hmap _ hy _ (hadj z hz).2).2, fun w hw => ?_,
      Or.inl hβ⟩, fun z hz => ⟨(hmap _ hy _ (hadj z hz).2).1, ?_⟩⟩
    · obtain ⟨z, hz, rfl⟩ := hlift y.1 hy w hw
      exact ⟨(z, y.2), Or.inl ⟨by simp, by simp, hz⟩, rfl⟩
    · have := (hadj z hz).1
      omega
  · rintro t y ⟨hy, -⟩
    exact hτ t y.1 hy y.2

/-- A machine with halting acceptance and counting bound one does not separate two graphs in which
every vertex has a neighbor. -/
private theorem Decides.mem_of_mem (hβ : M.β = 1) (hM : IsHaltingAcceptance M)
    {L : Set (LabeledGraph Λ)} (h : Decides M SelectionMode.liberal FairnessMode.strong L)
    (hG : ∀ v, ∃ w, G.graph.G.Adj v w) (hH : ∀ v, ∃ w, H.graph.G.Adj v w) (hGL : G ∈ L) :
    H ∈ L := by
  by_contra hHL
  let g₀ : G.graph.V := Classical.arbitrary _
  let h₀ : H.graph.V := Classical.arbitrary _
  obtain ⟨σ, hσ⟩ := fair_nonempty SelectionMode.liberal FairnessMode.strong G.graph.V
  obtain ⟨σ', hσ'⟩ := fair_nonempty SelectionMode.liberal FairnessMode.strong H.graph.V
  obtain ⟨I, hI⟩ := (h G).1 hGL σ hσ
  obtain ⟨J, hJ⟩ := (h H).2 hHL σ' hσ'
  let T := max I J
  let τ : ℕ → Set (layered G H hG hH T).graph.V := fun t =>
    {x | Sum.elim (· ∈ σ t) (· ∈ σ' t) x.1}
  have h1 : run M (layered G H hG hH T) τ T (Sum.inl g₀, 0) = run M G σ T g₀ := by
    refine layered_run hβ G (Sum.elim id fun _ => g₀) (Set.range Sum.inl) ?_ ?_ ?_ ?_ ⟨g₀, rfl⟩
    · rintro _ ⟨g, rfl⟩; rfl
    · rintro _ ⟨g, rfl⟩ (y | y) hy
      · exact ⟨⟨y, rfl⟩, by simpa using hy⟩
      · simp at hy
    · rintro _ ⟨g, rfl⟩ w hw
      exact ⟨Sum.inl w, by simpa using hw, rfl⟩
    · rintro t _ ⟨g, rfl⟩ i
      exact Iff.rfl
  have h2 : run M (layered G H hG hH T) τ T (Sum.inr h₀, 0) = run M H σ' T h₀ := by
    refine layered_run hβ H (Sum.elim (fun _ => h₀) id) (Set.range Sum.inr) ?_ ?_ ?_ ?_ ⟨h₀, rfl⟩
    · rintro _ ⟨g, rfl⟩; rfl
    · rintro _ ⟨g, rfl⟩ (y | y) hy
      · simp at hy
      · exact ⟨⟨y, rfl⟩, by simpa using hy⟩
    · rintro _ ⟨g, rfl⟩ w hw
      exact ⟨Sum.inr w, by simpa using hw, rfl⟩
    · rintro t _ ⟨g, rfl⟩ i
      exact Iff.rfl
  have hflag := h.flagDecides hM
  exact hflag.notMem_of_run (h2 ▸ hJ T (le_max_right _ _) h₀)
    (hflag.mem_of_run (h1 ▸ hI T (le_max_left _ _) g₀))

/-- A halting machine does not separate two one-vertex graphs with the same label. -/
private theorem Decides.mem_of_mem_single (hM : IsHaltingAcceptance M) {L : Set (LabeledGraph Λ)}
    (h : Decides M SelectionMode.liberal f L)
    {v : G.graph.V} {w : H.graph.V} (hG : ∀ u, ¬ G.graph.G.Adj v u) (hH : ∀ u, ¬ H.graph.G.Adj w u)
    (hlab : H.labeling w = G.labeling v) (hGL : G ∈ L) : H ∈ L := by
  obtain ⟨σ, hσ⟩ := fair_nonempty SelectionMode.liberal f G.graph.V
  obtain ⟨I, hI⟩ := (h G).1 hGL σ hσ
  have h1 : run M H (fun t => {_u | v ∈ σ t}) I w = run M G σ I v := by
    refine run_eq_of_cover_on (π := fun _ => v) (fun _ => {w}) ?_ ?_ ?_ I w rfl
    · rintro _ rfl; exact hlab
    · rintro t _ rfl
      exact ⟨rfl, ⟨fun u hu => absurd hu (hH u), fun u hu => absurd hu (hG u),
        Or.inr fun u hu => absurd hu (hH u)⟩, fun u hu => absurd hu (hH u)⟩
    · rintro t _ rfl; exact Iff.rfl
  exact (h.flagDecides hM).mem_of_run (h1 ▸ hI I le_rfl v)

open Classical in
/-- The machine that gives the verdict `c` at a vertex with a neighbor, and at a vertex without
neighbors looks up its label in `A`. -/
private noncomputable abbrev lookup [Finite Λ] (A : Set Λ) (c : Prop) : DistMachine Λ where
  Q := Λ ⊕ Bool
  finite := inferInstance
  β := 1
  βpos := le_rfl
  init := Sum.inl
  trans x N := match x with
    | Sum.inr b => Sum.inr b
    | Sum.inl l => if Sees N (fun _ => True) then Sum.inr (decide c) else Sum.inr (decide (l ∈ A))
  accept := {Sum.inr true}
  reject := {Sum.inr false}
  disjoint := by simp

private theorem lookup_eventually [Finite Λ] (A : Set Λ) (c : Prop) {σ : ℕ → Set G.graph.V}
    (hσ : ∀ v n, ∃ i ≥ n, v ∈ σ i) (b : Bool)
    (hb : ∀ v, ((∃ w, G.graph.G.Adj v w) → (b = true ↔ c)) ∧
      ((¬ ∃ w, G.graph.G.Adj v w) → (b = true ↔ G.labeling v ∈ A))) :
    ∃ I, ∀ i ≥ I, ∀ v, run (lookup A c) G σ i v = Sum.inr b := by
  classical
  have hstep : ∀ (C : G.graph.V → (lookup A c).Q) (S : Set G.graph.V) (v : G.graph.V), v ∈ S →
      C v = Sum.inl (G.labeling v) → step (lookup A c) G C S v = Sum.inr b := by
    intro C S v hv hC
    have hs : Sees (neighborCount (lookup A c) G C v) (fun _ => True) ↔
        ∃ w, G.graph.G.Adj v w := (sees_iff (P := fun _ => True)).trans (by simp)
    rw [step_of_mem hv, hC]
    by_cases hw : ∃ w, G.graph.G.Adj v w
    · have h1 := (hb v).1 hw
      simp only [hs.2 hw, ite_true]
      cases b <;> simp_all
    · have h1 := (hb v).2 hw
      simp only [mt hs.1 hw, ite_false]
      cases b <;> simp_all
  have hinv : ∀ i v, run (lookup A c) G σ i v = Sum.inl (G.labeling v) ∨
      run (lookup A c) G σ i v = Sum.inr b := by
    intro i v
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [run_succ]
      by_cases hv : v ∈ σ i
      · rcases ih with h | h
        · exact Or.inr (hstep _ _ _ hv h)
        · right; rw [step_of_mem hv, h]
      · rw [step_of_notMem hv]; exact ih
  have hmono : ∀ i j v, i ≤ j → run (lookup A c) G σ i v = Sum.inr b →
      run (lookup A c) G σ j v = Sum.inr b := by
    intro i j v hij h
    induction j, hij using Nat.le_induction with
    | base => exact h
    | succ j _ ih =>
      rw [run_succ]
      by_cases hv : v ∈ σ j
      · rw [step_of_mem hv, ih]
      · rw [step_of_notMem hv, ih]
  have key : ∀ v, ∃ I, run (lookup A c) G σ I v = Sum.inr b := by
    intro v
    obtain ⟨i, -, hi⟩ := hσ v 0
    refine ⟨i + 1, ?_⟩
    rcases hinv i v with h | h
    · rw [run_succ]; exact hstep _ _ _ hi h
    · exact hmono i (i + 1) v (Nat.le_succ i) h
  choose I hI using key
  have := Fintype.ofFinite G.graph.V
  exact ⟨Finset.univ.sup I, fun i hi v =>
    hmono _ _ v ((Finset.le_sup (Finset.mem_univ v)).trans hi) (hI v)⟩

/-- Halting acceptance without counting. Over a finite alphabet, the class `daF` is contained in
the class `daf`: with halting acceptance and existence detection, strong fairness decides no more
than weak fairness. -/
private theorem classPower_halting_existence [Finite Λ] :
    classPower (Λ := Λ) ⟨Detection.existence, AcceptanceMode.halting, SelectionMode.liberal,
      FairnessMode.strong⟩ ⊆
      classPower ⟨Detection.existence, AcceptanceMode.halting, SelectionMode.liberal,
        FairnessMode.weak⟩ := by
  classical
  intro L
  rw [mem_classPower_iff, mem_classPower_iff]
  rintro ⟨M, hβ, hM, h⟩
  let c : Prop := ∃ G ∈ L, ∀ v, ∃ w, G.graph.G.Adj v w
  let A : Set Λ := {l | ∃ G ∈ L, (∀ v w, ¬ G.graph.G.Adj v w) ∧ ∃ v, G.labeling v = l}
  have hc : ∀ G : LabeledGraph Λ, (∀ v, ∃ w, G.graph.G.Adj v w) → (G ∈ L ↔ c) :=
    fun G hG => ⟨fun h => ⟨G, h, hG⟩, fun ⟨H, hHL, hH⟩ => h.mem_of_mem hβ hM hH hG hHL⟩
  have hA : ∀ G : LabeledGraph Λ, (∀ v w, ¬ G.graph.G.Adj v w) → ∀ v,
      (G ∈ L ↔ G.labeling v ∈ A) :=
    fun G hG v => ⟨fun h => ⟨G, h, hG, v, rfl⟩, fun ⟨H, hHL, hH, w, hw⟩ =>
      h.mem_of_mem_single hM (hH w) (hG v) hw.symm hHL⟩
  have hverdict : ∀ G : LabeledGraph Λ, ∀ b : Bool, (b = true ↔ G ∈ L) →
      ∀ v, ((∃ w, G.graph.G.Adj v w) → (b = true ↔ c)) ∧
        ((¬ ∃ w, G.graph.G.Adj v w) → (b = true ↔ G.labeling v ∈ A)) := by
    intro G b hb v
    rcases exists_adj_or G with hG | hG
    · exact ⟨fun _ => hb.trans (hc G hG), fun h => absurd (hG v) h⟩
    · exact ⟨fun ⟨w, hw⟩ => absurd hw (hG v w), fun _ => hb.trans (hA G hG v)⟩
  refine ⟨lookup A c, rfl, ?_, fun G => ⟨fun hG σ hσ => ?_, fun hG σ hσ => ?_⟩⟩
  · rintro q (rfl | rfl) N <;> rfl
  · exact lookup_eventually A c (fair_exists_ge hσ) true (hverdict G true (by simp [hG]))
  · exact lookup_eventually A c (fair_exists_ge hσ) false (hverdict G false (by simp [hG]))

/-! ## The seven classes -/

/-- **The collapse to seven classes.** Every class of distributed automata has the power of one of
the seven classes `daf`, `Daf`, `dAf`, `DAf`, `DaF`, `dAF` and `DAF`: the two decide the same
languages over every finite alphabet. -/
theorem exists_samePower (P : ParamQuad) : ∃ Q ∈ sevenClassSet, SamePower P Q := by
  obtain ⟨d, a, s, f⟩ := P
  have hweak : liberalQuad d a FairnessMode.weak ∈ sevenClassSet := by
    cases d <;> cases a <;> simp [sevenClassSet, liberalQuad]
  cases f
  · exact ⟨_, hweak, fun Λ _ => classPower_weak d a s⟩
  · cases s
    · exact ⟨_, hweak, fun Λ _ => (classPower_synchronous d a).trans (classPower_weak d a _)⟩
    · by_cases h : d = Detection.existence ∧ a = AcceptanceMode.halting
      · obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, hweak, fun Λ _ => classPower_halting_existence.antisymm
          (classPower_weak_subset_strong _ _ _)⟩
      · refine ⟨liberalQuad d a FairnessMode.strong, ?_, fun Λ _ => rfl⟩
        cases d <;> cases a <;> simp_all [sevenClassSet, liberalQuad]
    · by_cases h : d = Detection.existence ∧ a = AcceptanceMode.halting
      · obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, hweak, fun Λ _ => (classPower_strong _ _).trans
          (classPower_halting_existence.antisymm (classPower_weak_subset_strong _ _ _))⟩
      · refine ⟨liberalQuad d a FairnessMode.strong, ?_, fun Λ _ => classPower_strong d a⟩
        cases d <;> cases a <;> simp_all [sevenClassSet, liberalQuad]

end Cslib.DistributedAutomataSchedulers
