/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Multiset.Count
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.Conditional

/-!
# Localized haplotype clusters and their induced haplotype HMM

* `localizedHaplotypeCluster_inducedHMM` constructs the finite-horizon path law and proves
  the counting, normalization and conditional independence properties of the model.
-/

@[expose] public section

namespace WantedExt.Biology.LocalizedHaplotypeClusterWanted

open scoped ENNReal BigOperators
open Cslib.MachineLearning.Sequence.HiddenMarkov

/-- An edge of the multigraph `V`: a parent vertex `v`, a child vertex `w` and an arrow `v ⟶ w`.
Parallel arrows (same parent and child) are distinct edges. -/
abbrev Edge (V : Type*) [Quiver V] := Σ v w : V, v ⟶ w

def parent {V : Type*} [Quiver V] (e : Edge V) : V := e.1

def child {V : Type*} [Quiver V] (e : Edge V) : V := e.2.1

/-- A cluster graph for `M` markers with allele types `A i` on the multigraph `V`: a root vertex, a
terminal vertex, a level in `{0, …, M}` for each vertex, a marker index in `{0, …, M - 1}` for each
edge (markers are zero-based), and for each edge a label, an allele of its marker. No condition
links these data; `IsModel` states the model's conditions. -/
structure ClusterGraph (M : ℕ) (A : Fin M → Type*) (V : Type*) [Quiver V] where
  root : V
  terminal : V
  level : V → Fin (M + 1)
  marker : Edge V → Fin M
  label : (e : Edge V) → A (marker e)

def allele {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (e : Edge V) : Σ i : Fin M, A i :=
  ⟨G.marker e, G.label e⟩

/-- An edge path `p` with one edge `p i` for each marker index `i < M` is complete when its first
edge leaves the root, the child of each edge is the parent of the next, and its last edge enters the
terminal node. For `M = 0` the only path is the empty one, and it is complete exactly when the root
and the terminal node coincide. -/
def CompletePath {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (p : Fin M → Edge V) : Prop :=
  (M = 0 → G.root = G.terminal) ∧
  (∀ i : Fin M, i.val = 0 → parent (p i) = G.root) ∧
  (∀ i j : Fin M, i.val + 1 = j.val → child (p i) = parent (p j)) ∧
  (∀ i : Fin M, i.val + 1 = M → child (p i) = G.terminal)

def Spells {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (h : (i : Fin M) → A i)
    (p : Fin M → Edge V) : Prop :=
  CompletePath G p ∧ ∀ i, allele G (p i) = ⟨i, h i⟩

/-- `G` is a localized haplotype-cluster model for the multiset `H` of haplotypes when: (1) the root
is the only vertex with no incoming edge and the terminal node the only vertex with no outgoing
edge; (2) the root has level `0`, the terminal node level `M`, and each edge goes from a vertex at
level `i` to a vertex at level `i + 1`, where `i` is its marker index; (3) two edges with the same
parent and the same allele (marker and label) are equal; (4) every haplotype in `H` is spelled by a
complete path (its edge at marker index `i` is labeled with the haplotype's allele at `i`), and
every edge lies on a spelling path of some haplotype in `H`. No probability properties are assumed.
-/
def IsModel {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i)) : Prop :=
  (∀ v, (¬ ∃ e : Edge V, child e = v) ↔ v = G.root) ∧
  (∀ v, (¬ ∃ e : Edge V, parent e = v) ↔ v = G.terminal) ∧
  G.level G.root = 0 ∧ G.level G.terminal = Fin.last M ∧
  (∀ e, (G.level (parent e)).val = (G.marker e).val ∧
    (G.level (child e)).val = (G.marker e).val + 1) ∧
  (∀ e f, parent e = parent f → allele G e = allele G f → e = f) ∧
  (∀ h ∈ H, ∃ p, Spells G h p) ∧
  (∀ e, ∃ h ∈ H, ∃ p, Spells G h p ∧ ∃ i, p i = e)

/-- The cluster of an edge `e`: the haplotypes of `H` that have a spelling path (a complete path
whose edge at each marker index `i` is labeled with the haplotype's allele at `i`) through `e`, as a
set (multiplicities are not kept). -/
def cluster {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i))
    (e : Edge V) : Set ((i : Fin M) → A i) :=
  {h | h ∈ H ∧ ∃ p, Spells G h p ∧ ∃ i, p i = e}

noncomputable def edgeCount {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i))
    (e : Edge V) : ℕ := by
  classical
  exact Multiset.countP (fun h => h ∈ cluster G H e) H

noncomputable def nodeCount {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i)) (v : V) : ℕ := by
  classical
  exact Multiset.countP
    (fun h => ∃ p, Spells G h p ∧ (v = G.root ∨ ∃ i, child (p i) = v)) H

noncomputable def parentCount {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i))
    (e : Edge V) : ℕ :=
  nodeCount G H (parent e)

/-- The layer `L_m`: the edges whose child vertex is at level `m`, indexed by `i` with `m = i + 1`,
so `m` runs from `1` to `M`. -/
def layer {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (i : Fin M) : Set (Edge V) :=
  {e | (G.level (child e)).val = i.val + 1}

/-- The weight of a hidden state path `p = (p_0, …, p_{M-1})` under the HMM `K`: the initial weight
of `p_0` times the transition weights from `p_{i-1}` to `p_i` for `1 ≤ i < M`. Emission weights are
not included, no transition is taken after the last marker, and the empty path (`M = 0`) has weight
`1`. -/
noncomputable def hiddenPathWeight {M : ℕ} {S O : Type*}
    (K : HMM S O ℝ≥0∞) (p : Fin M → S) : ℝ≥0∞ :=
  ∏ i : Fin M, if i.val = 0 then K.init (p i)
    else K.trans (p ⟨i.val - 1, by omega⟩) (p i)

def pastAlleles {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (m : Fin M) (p : Fin M → Edge V) :
    {i : Fin M // i.val ≤ m.val} → (Σ i : Fin M, A i) :=
  fun i => allele G (p i.val)

def futureAlleles {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (m : Fin M) (p : Fin M → Edge V) :
    {i : Fin M // m.val < i.val} → (Σ i : Fin M, A i) :=
  fun i => allele G (p i.val)

/-- For a cluster graph with finitely many edges and a probability law `μ` on edge paths `p` (one
edge per marker index, all σ-algebras discrete), `ClusterMarkov G μ` holds when, for every marker
index `m`, the alleles of the path at marker indices `i ≤ m` and those at indices `i > m` are
conditionally independent under `μ` given the edge `p m`. -/
def ClusterMarkov {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    [Finite (Edge V)] (G : ClusterGraph M A V) (μ : PMF (Fin M → Edge V)) : Prop :=
  letI : MeasurableSpace (Edge V) := ⊤
  letI : MeasurableSpace (Σ i : Fin M, A i) := ⊤
  letI : MeasurableSpace (Fin M → Edge V) := ⊤
  ∀ m : Fin M,
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun p : Fin M → Edge V => p m) ⊤) le_top
      (pastAlleles G m) (futureAlleles G m) μ.toMeasure

section Helpers

open MeasureTheory

variable {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
  {G : ClusterGraph M A V} {H : Multiset ((i : Fin M) → A i)}

private lemma edge_levels (hm : IsModel G H) (e : Edge V) :
    (G.level (parent e)).val = (G.marker e).val ∧
      (G.level (child e)).val = (G.marker e).val + 1 :=
  hm.2.2.2.2.1 e

private lemma path_level (hm : IsModel G H) {v w : V} (p : Quiver.Path v w) :
    (G.level w).val = (G.level v).val + p.length := by
  induction p with
  | nil => simp
  | @cons u w p e ih =>
    have he := edge_levels hm ⟨u, w, e⟩
    change (G.level u).val = _ ∧ (G.level w).val = _ at he
    rw [Quiver.Path.length_cons]
    omega

private lemma spells_marker {h : (i : Fin M) → A i} {p : Fin M → Edge V}
    (hp : Spells G h p) (i : Fin M) : G.marker (p i) = i :=
  congrArg Sigma.fst (hp.2 i)

private lemma spelling_eq (hm : IsModel G H) {h : (i : Fin M) → A i}
    {p q : Fin M → Edge V} (hp : Spells G h p) (hq : Spells G h q) : p = q := by
  have agree (n : ℕ) : ∀ i : Fin M, i.val = n → p i = q i := by
    induction n with
    | zero =>
      intro i hi
      exact hm.2.2.2.2.2.1 _ _ ((hp.1.2.1 i hi).trans (hq.1.2.1 i hi).symm)
        ((hp.2 i).trans (hq.2 i).symm)
    | succ n ih =>
      intro i hi
      let j : Fin M := ⟨n, by omega⟩
      have hj : j.val + 1 = i.val := hi.symm
      apply hm.2.2.2.2.2.1 _ _ ?_ ((hp.2 i).trans (hq.2 i).symm)
      rw [← hp.1.2.2.1 j i hj, ← hq.1.2.2.1 j i hj, ih j rfl]
  exact funext fun i => agree i.val i rfl

private lemma unique_spelling (hm : IsModel G H) (h : (i : Fin M) → A i) (hh : h ∈ H) :
    ∃! p, Spells G h p := by
  obtain ⟨p, hp⟩ := hm.2.2.2.2.2.2.1 h hh
  exact ⟨p, hp, fun _ hq => spelling_eq hm hq hp⟩

private lemma finite_edges (hm : IsModel G H) : Finite (Edge V) := by
  classical
  let sample := H.toFinset
  let p (h : sample) := (unique_spelling hm h (Multiset.mem_toFinset.mp h.2)).exists.choose
  have hp (h : sample) : Spells G h (p h) :=
    (unique_spelling hm h (Multiset.mem_toFinset.mp h.2)).exists.choose_spec
  refine Finite.of_surjective (fun x : sample × Fin M => p x.1 x.2) ?_
  intro e
  obtain ⟨h, hh, q, hq, i, hi⟩ := hm.2.2.2.2.2.2.2 e
  let x : sample := ⟨h, Multiset.mem_toFinset.mpr hh⟩
  exact ⟨(x, i), (congrFun (spelling_eq hm (hp x) hq) i).trans hi⟩

private lemma parent_visited {p : Fin M → Edge V} (hp : CompletePath G p) (i : Fin M) :
    parent (p i) = G.root ∨ ∃ j, child (p j) = parent (p i) := by
  by_cases hi : i.val = 0
  · exact Or.inl (hp.2.1 i hi)
  · exact Or.inr ⟨⟨i.val - 1, by omega⟩, hp.2.2.1 _ _ (by simp; omega)⟩

private lemma counts_pos (hm : IsModel G H) (e : Edge V) :
    0 < edgeCount G H e ∧ 0 < parentCount G H e := by
  classical
  obtain ⟨h, hh, p, hp, i, rfl⟩ := hm.2.2.2.2.2.2.2 e
  exact ⟨Multiset.countP_pos.mpr ⟨h, hh, hh, p, hp, i, rfl⟩,
    Multiset.countP_pos.mpr ⟨h, hh, p, hp, parent_visited hp.1 i⟩⟩

private lemma root_count (hm : IsModel G H) : nodeCount G H G.root = H.card := by
  classical
  unfold nodeCount
  rw [← Multiset.countP_true (s := H)]
  exact Multiset.countP_congr rfl fun h hh =>
    propext ⟨fun _ => trivial, fun _ => by
      obtain ⟨p, hp⟩ := hm.2.2.2.2.2.2.1 h hh
      exact ⟨p, hp, Or.inl rfl⟩⟩

private lemma outgoing_visited {v : V} (hv : v ≠ G.terminal)
    {p : Fin M → Edge V} (hp : CompletePath G p)
    (hvisit : v = G.root ∨ ∃ i, child (p i) = v) : ∃ i, parent (p i) = v := by
  rcases hvisit with rfl | ⟨i, rfl⟩
  · have hM : 0 < M := by
      by_contra! hn
      exact hv (hp.1 (by omega))
    exact ⟨⟨0, hM⟩, hp.2.1 _ rfl⟩
  · have hi : i.val + 1 ≠ M := fun hlast => hv (hp.2.2.2 i hlast)
    exact ⟨⟨i.val + 1, by omega⟩, (hp.2.2.1 _ _ rfl).symm⟩

private lemma outgoing_cluster (hm : IsModel G H) {v : V} (hv : v ≠ G.terminal)
    {h : (i : Fin M) → A i} (hh : h ∈ H)
    (hvisit : ∃ p, Spells G h p ∧ (v = G.root ∨ ∃ i, child (p i) = v)) :
    ∃! e, parent e = v ∧ h ∈ cluster G H e := by
  obtain ⟨p, hp, hvisit⟩ := hvisit
  obtain ⟨i, hi⟩ := outgoing_visited hv hp.1 hvisit
  refine ⟨p i, ⟨hi, hh, p, hp, i, rfl⟩, ?_⟩
  rintro e ⟨he, -, q, hq, j, rfl⟩
  rw [spelling_eq hm hq hp] at he ⊢
  have hlevel (k : Fin M) : (G.level (parent (p k))).val = k.val := by
    rw [(edge_levels hm (p k)).1, spells_marker hp k]
  have hij : j = i := Fin.ext ((hlevel j).symm.trans
    ((congrArg (fun w => (G.level w).val) (he.trans hi.symm)).trans (hlevel i)))
  rw [hij]

private lemma count_partition {α E : Type*} [Fintype E]
    (s : Multiset α) (P : α → Prop) (Q : E → α → Prop)
    [DecidablePred P] [∀ e, DecidablePred (Q e)]
    (h : ∀ a ∈ s, (P a → ∃! e, Q e a) ∧ (∀ e, Q e a → P a)) :
    (∑ e, s.countP (Q e)) = s.countP P := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs : ∀ b ∈ s, (P b → ∃! e, Q e b) ∧ (∀ e, Q e b → P b) :=
      fun b hb => h b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.countP_cons, Finset.sum_add_distrib, ih hs]
    congr 1
    by_cases hPa : P a
    · obtain ⟨e, he, hu⟩ := ha.1 hPa
      simp only [ite_eq_left hPa]
      rw [Finset.sum_eq_single e (fun f _ hf => ite_eq_right (fun hQ => hf (hu f hQ)))
        (fun he' => (he' (Finset.mem_univ e)).elim), ite_eq_left he]
    · simp [hPa, show ∀ e, ¬ Q e a from fun e hQ => hPa (ha.2 e hQ)]

open Classical in
private lemma outgoing_count [Fintype (Edge V)] (hm : IsModel G H) {v : V}
    (hv : v ≠ G.terminal) :
    (∑ e : Edge V, if parent e = v then (edgeCount G H e : ℝ≥0∞) else 0) =
      (nodeCount G H v : ℝ≥0∞) := by
  classical
  let P (h : (i : Fin M) → A i) :=
    ∃ p, Spells G h p ∧ (v = G.root ∨ ∃ i, child (p i) = v)
  let : DecidablePred P := fun _ => Classical.propDecidable _
  let Q (e : Edge V) (h : (i : Fin M) → A i) := parent e = v ∧ h ∈ cluster G H e
  have hpartition := count_partition H P Q (fun h hh => by
    refine ⟨outgoing_cluster hm hv hh, ?_⟩
    rintro e ⟨he, -, p, hp, i, rfl⟩
    exact ⟨p, hp, he ▸ parent_visited hp.1 i⟩)
  have hcount (e : Edge V) : H.countP (Q e) = if parent e = v then edgeCount G H e else 0 := by
    by_cases he : parent e = v
    · rw [ite_eq_left he, edgeCount]
      exact Multiset.countP_congr rfl (fun _ _ => by simp [Q, he])
    · rw [ite_eq_right he, Multiset.countP_eq_zero]
      exact fun _ _ hQ => he hQ.1
  have hnode : H.countP P = nodeCount G H v := by
    unfold nodeCount
    rfl
  rw [← hnode, ← hpartition, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [hcount]; split_ifs <;> simp

private noncomputable def outgoingWeight (G : ClusterGraph M A V)
    (H : Multiset ((i : Fin M) → A i)) (v : V) (e : Edge V) : ℝ≥0∞ := by
  classical
  exact if parent e = v then (edgeCount G H e : ℝ≥0∞) / parentCount G H e else 0

private lemma outgoingWeight_sum [Fintype (Edge V)] (hm : IsModel G H) {v : V}
    (hv : v ≠ G.terminal) : (∑ e, outgoingWeight G H v e) = 1 := by
  classical
  have hex : ∃ e : Edge V, parent e = v := by
    by_contra h
    exact hv ((hm.2.1 v).mp h)
  obtain ⟨e, he⟩ := hex
  have hpos : 0 < nodeCount G H v := by
    simpa [parentCount, he] using (counts_pos hm e).2
  calc
    (∑ f, outgoingWeight G H v f) =
        (∑ f : Edge V, if parent f = v then (edgeCount G H f : ℝ≥0∞) else 0) /
          (nodeCount G H v : ℝ≥0∞) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f _
      unfold outgoingWeight
      split_ifs with hf <;> simp [parentCount, hf, div_eq_mul_inv]
    _ = 1 := by
      rw [outgoing_count hm hv]
      exact ENNReal.div_self (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)

private lemma root_ne_terminal (hm : IsModel G H) (hM : 0 < M) :
    G.root ≠ G.terminal := by
  intro he
  have hr := congrArg Fin.val hm.2.2.1
  have ht := congrArg Fin.val hm.2.2.2.1
  simp only [Fin.val_zero, Fin.val_last] at hr ht
  rw [he] at hr
  omega

private lemma outgoingWeight_ne_zero {v : V} {e : Edge V}
    (h : outgoingWeight G H v e ≠ 0) : parent e = v := by
  classical
  by_contra he
  exact h (ite_eq_right he)

private noncomputable def clusterHMM (G : ClusterGraph M A V)
    (H : Multiset ((i : Fin M) → A i)) : HMM (Edge V) (Σ i : Fin M, A i) ℝ≥0∞ := by
  classical
  exact ⟨outgoingWeight G H G.root, fun e => outgoingWeight G H (child e),
    fun e a => if a = allele G e then 1 else 0⟩

private lemma prefix_levels (hm : IsModel G H) {n : ℕ} {p : Fin n → Edge V}
    (hw : hiddenPathWeight (clusterHMM G H) p ≠ 0) :
    ∀ i, (G.level (parent (p i))).val = i.val ∧ (G.level (child (p i))).val = i.val + 1 := by
  classical
  have hstep (i : Fin n) :
      (if i.val = 0 then (clusterHMM G H).init (p i)
       else (clusterHMM G H).trans (p ⟨i.val - 1, by omega⟩) (p i)) ≠ 0 := by
    intro hz
    exact hw (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  have hparent (k : ℕ) : ∀ i : Fin n, i.val = k → (G.level (parent (p i))).val = k := by
    induction k with
    | zero =>
      intro i hi
      have he := outgoingWeight_ne_zero (show outgoingWeight G H G.root (p i) ≠ 0 by
        simpa only [ite_eq_left hi, clusterHMM] using hstep i)
      rw [he, hm.2.2.1]
      rfl
    | succ k ih =>
      intro i hi
      let j : Fin n := ⟨k, by omega⟩
      have hprev : (⟨i.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [j]; omega)
      have he : parent (p i) = child (p j) := outgoingWeight_ne_zero (by
        simpa only [ite_eq_right (show i.val ≠ 0 by omega), hprev, clusterHMM] using hstep i)
      rw [he, (edge_levels hm (p j)).2, ← (edge_levels hm (p j)).1, ih j rfl]
  intro i
  exact ⟨hparent _ i rfl, by
    rw [(edge_levels hm (p i)).2, ← (edge_levels hm (p i)).1, hparent _ i rfl]⟩

private lemma path_support (hm : IsModel G H) {p : Fin M → Edge V}
    (hw : hiddenPathWeight (clusterHMM G H) p ≠ 0) :
    CompletePath G p ∧ ∀ i, p i ∈ layer G i := by
  classical
  have hl := prefix_levels hm hw
  have hstep (i : Fin M) :
      (if i.val = 0 then (clusterHMM G H).init (p i)
       else (clusterHMM G H).trans (p ⟨i.val - 1, by omega⟩) (p i)) ≠ 0 := by
    intro hz
    exact hw (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i => (hl i).2⟩
  · intro hM
    refine (hm.2.1 G.root).mp ?_
    rintro ⟨e, -⟩
    have := (G.marker e).isLt
    omega
  · intro i hi
    exact outgoingWeight_ne_zero (by simpa only [ite_eq_left hi, clusterHMM] using hstep i)
  · intro i j hij
    have hprev : (⟨j.val - 1, by omega⟩ : Fin M) = i := Fin.ext (by simp; omega)
    have hne : outgoingWeight G H (child (p i)) (p j) ≠ 0 := by
      simpa only [ite_eq_right (show j.val ≠ 0 by omega), hprev, clusterHMM] using hstep j
    exact (outgoingWeight_ne_zero hne).symm
  · intro i hi
    refine (hm.2.1 _).mp ?_
    rintro ⟨e, he⟩
    have hlevel := (edge_levels hm e).1
    rw [he, (hl i).2, hi] at hlevel
    exact (G.marker e).isLt.ne hlevel.symm

private lemma hiddenPathWeight_snoc {S O : Type*} (K : HMM S O ℝ≥0∞)
    {n : ℕ} (p : Fin (n + 1) → S) (e : S) :
    hiddenPathWeight K (Fin.snoc p e) =
      hiddenPathWeight K p * K.trans (p (Fin.last n)) e := by
  unfold hiddenPathWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel, Fin.snoc_last]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    split_ifs
    · rfl
    · let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      change K.trans (Fin.snoc (α := fun _ => S) p e j.castSucc) (p i) =
        K.trans (p j) (p i)
      rw [Fin.snoc_castSucc]
  · change K.trans (Fin.snoc (α := fun _ => S) p e (Fin.last n).castSucc) e = _
    rw [Fin.snoc_castSucc]

private lemma pathWeight_sum [Fintype (Edge V)] (hm : IsModel G H) :
    ∀ n ≤ M, (∑ p : Fin n → Edge V, hiddenPathWeight (clusterHMM G H) p) = 1 := by
  classical
  intro n
  induction n with
  | zero => simp [hiddenPathWeight]
  | succ n ih =>
    intro hn
    cases n with
    | zero =>
      rw [← (Equiv.funUnique (Fin 1) (Edge V)).symm.sum_comp]
      simpa [hiddenPathWeight, clusterHMM] using outgoingWeight_sum hm (root_ne_terminal hm
        (show 0 < M by omega))
    | succ n =>
      rw [sum_snoc, ← ih (by omega)]
      apply Finset.sum_congr rfl
      intro p _
      simp only [hiddenPathWeight_snoc, ← Finset.mul_sum]
      by_cases hp : hiddenPathWeight (clusterHMM G H) p = 0
      · simp [hp]
      · have hl := (prefix_levels hm hp (Fin.last n)).2
        have hnt : child (p (Fin.last n)) ≠ G.terminal := by
          intro he
          rw [he, hm.2.2.2.1, Fin.val_last, Fin.val_last] at hl
          omega
        rw [clusterHMM, outgoingWeight_sum hm hnt, mul_one]

private def splice {I S : Type*} (L : I → Prop) [DecidablePred L] (p q : I → S) (i : I) : S :=
  if L i then p i else q i

private def swapFuture {M : ℕ} {S : Type*} (m : Fin M) :
    ((Fin M → S) × (Fin M → S)) ≃ ((Fin M → S) × (Fin M → S)) where
  toFun x :=
    (splice (fun i => i.val ≤ m.val) x.1 x.2, splice (fun i => i.val ≤ m.val) x.2 x.1)
  invFun x :=
    (splice (fun i => i.val ≤ m.val) x.1 x.2, splice (fun i => i.val ≤ m.val) x.2 x.1)
  left_inv x := Prod.ext (funext fun i => by by_cases hi : i.val ≤ m.val <;> simp [splice, hi])
    (funext fun i => by by_cases hi : i.val ≤ m.val <;> simp [splice, hi])
  right_inv x := Prod.ext (funext fun i => by by_cases hi : i.val ≤ m.val <;> simp [splice, hi])
    (funext fun i => by by_cases hi : i.val ≤ m.val <;> simp [splice, hi])

private lemma swap_weight {S O : Type*} (K : HMM S O ℝ≥0∞) (m : Fin M)
    (p q : Fin M → S) (hrow : K.trans (p m) = K.trans (q m)) :
    hiddenPathWeight K (swapFuture m (p, q)).1 *
        hiddenPathWeight K (swapFuture m (p, q)).2 =
      hiddenPathWeight K p * hiddenPathWeight K q := by
  unfold hiddenPathWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change
    (if i.val = 0 then K.init (splice (fun j : Fin M => j.val ≤ m.val) p q i)
      else K.trans (splice (fun j : Fin M => j.val ≤ m.val) p q ⟨i.val - 1, by omega⟩)
        (splice (fun j : Fin M => j.val ≤ m.val) p q i)) *
    (if i.val = 0 then K.init (splice (fun j : Fin M => j.val ≤ m.val) q p i)
      else K.trans (splice (fun j : Fin M => j.val ≤ m.val) q p ⟨i.val - 1, by omega⟩)
        (splice (fun j : Fin M => j.val ≤ m.val) q p i)) = _
  by_cases hi : i.val ≤ m.val
  · simp [splice, hi, show i.val - 1 ≤ m.val by omega]
  · have h0 : i.val ≠ 0 := by omega
    by_cases hp : i.val - 1 ≤ m.val
    · have heq : (⟨i.val - 1, by omega⟩ : Fin M) = m := Fin.ext (by simp; omega)
      simp only [h0, ite_false, splice, hi, hp, ite_true]
      rw [heq, hrow, mul_comm]
    · simp [splice, hi, hp, h0, mul_comm]

private def pathEvent (G : ClusterGraph M A V) (m : Fin M) (e : Edge V)
    (B : Set ({i : Fin M // i.val ≤ m.val} → (Σ i : Fin M, A i)))
    (C : Set ({i : Fin M // m.val < i.val} → (Σ i : Fin M, A i))) :
    Set (Fin M → Edge V) :=
  {p | p m = e ∧ pastAlleles G m p ∈ B ∧ futureAlleles G m p ∈ C}

-- Swapping the two future blocks exchanges the events without changing the joint weight.
private lemma mass_swap [Finite (Edge V)] {K : HMM (Edge V) (Σ i : Fin M, A i) ℝ≥0∞}
    {μ : PMF (Fin M → Edge V)} (hμ : ∀ p, μ p = hiddenPathWeight K p)
    (m : Fin M) (e f : Edge V) (hrow : K.trans e = K.trans f)
    (B B' : Set ({i : Fin M // i.val ≤ m.val} → (Σ i : Fin M, A i)))
    (C C' : Set ({i : Fin M // m.val < i.val} → (Σ i : Fin M, A i))) :
    μ.toOuterMeasure (pathEvent G m e B C) * μ.toOuterMeasure (pathEvent G m f B' C') =
      μ.toOuterMeasure (pathEvent G m e B C') * μ.toOuterMeasure (pathEvent G m f B' C) := by
  classical
  let := Fintype.ofFinite (Edge V)
  simp only [PMF.toOuterMeasure_apply_fintype, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← (swapFuture m).sum_comp
    (fun x => (pathEvent G m e B C').indicator μ x.1 * (pathEvent G m f B' C).indicator μ x.2)]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ _
  let p' := (swapFuture m (p, q)).1
  let q' := (swapFuture m (p, q)).2
  have hm₁ : p' m = p m := ite_eq_left le_rfl
  have hm₂ : q' m = q m := ite_eq_left le_rfl
  have hpast₁ : pastAlleles G m p' = pastAlleles G m p := by
    funext i
    change allele G (splice (fun j : Fin M => j.val ≤ m.val) p q i.val) = _
    simp only [splice, ite_eq_left i.property, pastAlleles]
  have hpast₂ : pastAlleles G m q' = pastAlleles G m q := by
    funext i
    change allele G (splice (fun j : Fin M => j.val ≤ m.val) q p i.val) = _
    simp only [splice, ite_eq_left i.property, pastAlleles]
  have hfut₁ : futureAlleles G m p' = futureAlleles G m q := by
    funext i
    change allele G (splice (fun j : Fin M => j.val ≤ m.val) p q i.val) = _
    simp only [splice, ite_eq_right (Nat.not_le_of_lt i.property), futureAlleles]
  have hfut₂ : futureAlleles G m q' = futureAlleles G m p := by
    funext i
    change allele G (splice (fun j : Fin M => j.val ≤ m.val) q p i.val) = _
    simp only [splice, ite_eq_right (Nat.not_le_of_lt i.property), futureAlleles]
  change (pathEvent G m e B C).indicator μ p * (pathEvent G m f B' C').indicator μ q =
    (pathEvent G m e B C').indicator μ p' * (pathEvent G m f B' C).indicator μ q'
  have hmem :
      (p ∈ pathEvent G m e B C ∧ q ∈ pathEvent G m f B' C') ↔
        (p' ∈ pathEvent G m e B C' ∧ q' ∈ pathEvent G m f B' C) := by
    simp only [pathEvent, Set.mem_ofPred_eq, hm₁, hm₂, hpast₁, hpast₂, hfut₁, hfut₂]
    tauto
  by_cases h : p ∈ pathEvent G m e B C ∧ q ∈ pathEvent G m f B' C'
  · have h' := hmem.mp h
    simp only [Set.indicator_of_mem h.1, Set.indicator_of_mem h.2,
      Set.indicator_of_mem h'.1, Set.indicator_of_mem h'.2, hμ]
    have he : p m = e := h.1.1
    have hf : q m = f := h.2.1
    exact (swap_weight K m p q (by rw [he, hf, hrow])).symm
  · have h' := fun hx => h (hmem.mpr hx)
    simp only [Set.indicator_apply]
    split_ifs <;> simp_all

-- On each fiber of positive mass, conditioning gives its event mass divided by its total mass.
private lemma condExp_indicator_fiber {Ω E : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] (z : Ω → E)
    (hle : MeasurableSpace.comap z ⊤ ≤ ‹MeasurableSpace Ω›) (s : Set Ω) (hs : MeasurableSet s)
    (x : Ω) (hpos : ν {y | z y = z x} ≠ 0) :
    ν[s.indicator ( fun _ => (1 : ℝ)) | MeasurableSpace.comap z ⊤] x =
      ν.real ({y | z y = z x} ∩ s) / ν.real {y | z y = z x} := by
  let t : Set Ω := {y | z y = z x}
  let g := ν[s.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap z ⊤]
  have ht : MeasurableSet[MeasurableSpace.comap z ⊤] t :=
    ⟨{z x}, trivial, rfl⟩
  have hg : Measurable[MeasurableSpace.comap z ⊤] g :=
    stronglyMeasurable_condExp.measurable
  have hgconst (y : Ω) (hy : y ∈ t) : g y = g x := by
    obtain ⟨U, -, hU⟩ := hg (measurableSet_singleton (g x))
    have hmem : z x ∈ U := by
      change x ∈ z ⁻¹' U
      rw [hU]
      rfl
    have hy' : z y = z x := hy
    have : y ∈ z ⁻¹' U := by simpa only [Set.mem_preimage, hy'] using hmem
    rwa [hU] at this
  have hint := setIntegral_condExp (μ := ν) hle ((integrable_const (1 : ℝ)).indicator hs) ht
  change (∫ y in t, g y ∂ν) = ∫ y in t, s.indicator (fun _ => (1 : ℝ)) y ∂ν at hint
  rw [setIntegral_congr_fun (hle _ ht) hgconst, setIntegral_const, smul_eq_mul,
    setIntegral_indicator hs] at hint
  rw [setIntegral_const, smul_eq_mul, mul_one] at hint
  have ht_ne_zero : ν.real t ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top ν t)).mpr hpos
  exact (eq_div_iff ht_ne_zero).mpr (by simpa [mul_comm] using hint)

private lemma cluster_markov [Finite (Edge V)] {K : HMM (Edge V) (Σ i : Fin M, A i) ℝ≥0∞}
    {μ : PMF (Fin M → Edge V)} (hμ : ∀ p, μ p = hiddenPathWeight K p) :
    ClusterMarkov G μ := by
  classical
  let := Fintype.ofFinite (Edge V)
  let : MeasurableSpace (Edge V) := ⊤
  let : MeasurableSpace (Σ i : Fin M, A i) := ⊤
  let : MeasurableSpace (Fin M → Edge V) := ⊤
  let : MeasurableSingletonClass (Fin M → Edge V) := ⟨fun _ => trivial⟩
  intro m
  let z (p : Fin M → Edge V) := p m
  have hle : MeasurableSpace.comap z ⊤ ≤ ‹MeasurableSpace (Fin M → Edge V)› := le_top
  have hmeas (s : Set (Fin M → Edge V)) : MeasurableSet s := trivial
  have hpast : Measurable (pastAlleles G m) := fun _ _ => hmeas _
  have hfuture : Measurable (futureAlleles G m) := fun _ _ => hmeas _
  rw [ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul hpast hfuture]
  intro B C _ _
  let s := pastAlleles G m ⁻¹' B
  let t := futureAlleles G m ⁻¹' C
  change (μ.toMeasure[(s ∩ t).indicator 1 | MeasurableSpace.comap z ⊤]) =ᵐ[μ.toMeasure]
    fun p => μ.toMeasure[s.indicator 1 | MeasurableSpace.comap z ⊤] p *
      μ.toMeasure[t.indicator 1 | MeasurableSpace.comap z ⊤] p
  refine ae_iff_of_countable.mpr ?_
  intro p hp
  let u : Set (Fin M → Edge V) := {q | z q = z p}
  have hu : μ.toMeasure u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hp) (measure_mono ?_))
    intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    rfl
  change μ.toMeasure[(s ∩ t).indicator 1 | MeasurableSpace.comap z ⊤] p =
    μ.toMeasure[s.indicator 1 | MeasurableSpace.comap z ⊤] p *
      μ.toMeasure[t.indicator 1 | MeasurableSpace.comap z ⊤] p
  have hone : (fun _ : Fin M → Edge V => (1 : ℝ)) = 1 := rfl
  rw [← hone, condExp_indicator_fiber z hle _ (hmeas _) p hu,
    condExp_indicator_fiber z hle _ (hmeas _) p hu, condExp_indicator_fiber z hle _ (hmeas _) p hu]
  change μ.toMeasure.real (u ∩ (s ∩ t)) / μ.toMeasure.real u =
    (μ.toMeasure.real (u ∩ s) / μ.toMeasure.real u) *
      (μ.toMeasure.real (u ∩ t) / μ.toMeasure.real u)
  have hcross := mass_swap (G := G) hμ m (p m) (p m) rfl B Set.univ C Set.univ
  have h₁ : pathEvent G m (p m) B C = u ∩ (s ∩ t) := rfl
  have h₂ : pathEvent G m (p m) Set.univ Set.univ = u := by
    ext q
    simp [pathEvent, u, z]
  have h₃ : pathEvent G m (p m) B Set.univ = u ∩ s := by
    ext q
    simp [pathEvent, u, z, s]
  have h₄ : pathEvent G m (p m) Set.univ C = u ∩ t := by
    ext q
    simp [pathEvent, u, z, t]
  rw [h₁, h₂, h₃, h₄, ← μ.toMeasure_apply_eq_toOuterMeasure_apply (hmeas _),
    ← μ.toMeasure_apply_eq_toOuterMeasure_apply (hmeas _),
    ← μ.toMeasure_apply_eq_toOuterMeasure_apply (hmeas _),
    ← μ.toMeasure_apply_eq_toOuterMeasure_apply (hmeas _)] at hcross
  have hreal := congrArg ENNReal.toReal hcross
  simp only [ENNReal.toReal_mul] at hreal
  have hu' : μ.toMeasure.real u ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top μ.toMeasure u)).mpr hu
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero hu' hu')).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ hu']
  exact hreal

end Helpers

open Classical in
/-- A localized haplotype-cluster multigraph has unique spelling paths and induces a
finite-horizon haplotype HMM with multiplicity-based initial and transition probabilities,
deterministic allele emissions, and the cluster Markov property. Edges entering a common node
have identical transition rows and conditional laws of the entire future allele block.

No finiteness of the vertex or allele types is assumed: edge finiteness follows from sample
coverage. Count conservation and transition normalization concern nonterminal nodes; terminal
rows are zero because no further marker is emitted. Initial normalization concerns `M > 0`.
For `M = 0`, the induced law is the unit mass on the empty path, even for an empty sample.
Independence is asserted under the induced path law, rather than the empirical sample law.

Source: S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods sections "The Localized Haplotype-Cluster
Model" and "The Induced HMM". -/
public theorem localizedHaplotypeCluster_inducedHMM
    (M : ℕ) (A : Fin M → Type*) (V : Type*) [Quiver V]
    (H : Multiset ((i : Fin M) → A i)) (G : ClusterGraph M A V)
    (hmodel : IsModel G H) :
    (∀ v : V, ∀ p : Quiver.Path v v, p.length = 0) ∧
    (∀ h ∈ H, ∃! p, Spells G h p) ∧
    (∀ e, 0 < edgeCount G H e ∧ 0 < parentCount G H e) ∧
    nodeCount G H G.root = H.card ∧
    (∀ v, v ≠ G.terminal →
      (∑' e : Edge V, if parent e = v then (edgeCount G H e : ℝ≥0∞) else 0) =
        (nodeCount G H v : ℝ≥0∞)) ∧
    ∃ hedge : Finite (Edge V),
      letI := hedge
      ∃ K : HMM (Edge V) (Σ i : Fin M, A i) ℝ≥0∞,
        (∀ e, K.init e = if parent e = G.root then
          (edgeCount G H e : ℝ≥0∞) / (parentCount G H e : ℝ≥0∞) else 0) ∧
        (∀ e₂ e₁, K.trans e₂ e₁ = if parent e₁ = child e₂ then
          (edgeCount G H e₁ : ℝ≥0∞) / (parentCount G H e₁ : ℝ≥0∞) else 0) ∧
        (∀ e a, K.emit e a = if a = allele G e then 1 else 0) ∧
        (0 < M → (∑' e, K.init e) = 1) ∧
        (∀ e, child e ≠ G.terminal → (∑' f, K.trans e f) = 1) ∧
        (∀ e, child e = G.terminal → ∀ f, K.trans e f = 0) ∧
        (∀ e, (∑' a, K.emit e a) = 1) ∧
        (∀ e f, child e = child f → K.trans e = K.trans f) ∧
        ∃ μ : PMF (Fin M → Edge V),
          (∀ p, μ p = hiddenPathWeight K p) ∧
          (∀ p ∈ μ.support, CompletePath G p ∧ ∀ i, p i ∈ layer G i) ∧
          (M = 0 → ∀ p, μ p = 1) ∧
          ClusterMarkov G μ ∧
          (∀ (m : Fin M) (e f : Edge V), child e = child f →
            ∀ B : Set ({i : Fin M // m.val < i.val} → (Σ i : Fin M, A i)),
              μ.toOuterMeasure {p | p m = e ∧ futureAlleles G m p ∈ B} *
                μ.toOuterMeasure {p | p m = f} =
              μ.toOuterMeasure {p | p m = f ∧ futureAlleles G m p ∈ B} *
                μ.toOuterMeasure {p | p m = e})
    := by
  classical
  have hedge := finite_edges hmodel
  let := Fintype.ofFinite (Edge V)
  refine ⟨fun v p => ?_, unique_spelling hmodel, counts_pos hmodel, root_count hmodel,
    fun v hv => ?_, hedge, clusterHMM G H, ?_⟩
  · have := path_level hmodel p
    omega
  · rw [tsum_fintype]
    exact outgoing_count hmodel hv
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hM
    rw [tsum_fintype]
    exact outgoingWeight_sum hmodel (root_ne_terminal hmodel hM)
  · intro e he
    rw [tsum_fintype]
    exact outgoingWeight_sum hmodel he
  · intro e he f
    have hn := (hmodel.2.1 G.terminal).mpr rfl
    exact ite_eq_right (fun hf => hn ⟨f, hf.trans he⟩)
  · intro e
    change (∑' a, if a = allele G e then (1 : ℝ≥0∞) else 0) = 1
    rw [tsum_eq_single (allele G e)]
    · simp
    · intro a ha
      exact ite_eq_right ha
  · intro e f hef
    change outgoingWeight G H (child e) = outgoingWeight G H (child f)
    rw [hef]
  let μ : PMF (Fin M → Edge V) :=
    ⟨hiddenPathWeight (clusterHMM G H), CompleteLattice.summable.hasSum_iff.mpr
      (by rw [tsum_fintype]; exact pathWeight_sum hmodel M le_rfl)⟩
  have hμ (p : Fin M → Edge V) : μ p = hiddenPathWeight (clusterHMM G H) p := rfl
  refine ⟨μ, hμ, ?_, ?_, cluster_markov hμ, ?_⟩
  · intro p hp
    exact path_support hmodel ((μ.mem_support_iff p).mp hp)
  · rintro rfl p
    simp [hμ, hiddenPathWeight]
  · intro m e f hef B
    have hrow : (clusterHMM G H).trans e = (clusterHMM G H).trans f :=
      congrArg (outgoingWeight G H) hef
    simpa only [pathEvent, Set.mem_univ, true_and, and_true] using
      (mass_swap (G := G) hμ m e f hrow Set.univ Set.univ B Set.univ).trans (mul_comm _ _)

end WantedExt.Biology.LocalizedHaplotypeClusterWanted
