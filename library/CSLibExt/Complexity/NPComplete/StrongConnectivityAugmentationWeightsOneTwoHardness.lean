/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwoDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# SAT reduces to STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs

This module proves `satDec_polyManyOneRed_strongConnectivityAugmentationWeightsOneTwo`: SAT
reduces to STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwo

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open StrongConnectivityAugmentation (StrongConnectivityAugmentationInstance weight arcDigraph
  StrongConnectivityAugmentationFeasible)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance
  HamiltonianPathUndirectedFeasible hamiltonianPathUndirectedDec)

/-! ### Counting with flat maps -/

-- The entries of a list that pass a test, counted through a flat map.
private theorem length_flatMap_ite {α : Type} (l : List α) (p : α → Bool) :
    (l.flatMap fun a => if p a then [0] else []).length = l.countP p := by
  refine l.rec rfl fun a l ih => ?_
  rw [List.flatMap_cons, List.length_append, ih, List.countP_cons, Nat.add_comm]
  congr 1
  cases p a <;> rfl

-- In a list of numbers that are at least `1`, the sum is the length exactly when all are `1`.
private theorem sum_eq_length_iff {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) :
    l.sum = l.length ↔ ∀ x ∈ l, x = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl : ∀ x ∈ l, 1 ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hge := List.length_le_sum_of_one_le l hl
    rw [List.sum_cons, List.length_cons, List.forall_mem_cons, ← ih hl]
    constructor
    · intro h'
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      omega

/-! ### Well-formedness of a graph as a test -/

-- Well-formedness of a graph `(n, E)` as a test: `n > 0`, every entry of `E` has distinct
-- endpoints below `n`, every entry occurs once, and no entry occurs reversed.
private def wfTest (i : HamiltonianPathUndirectedInstance) : Bool :=
  !decide (i.1 = 0) &&
    (decide ((i.2.flatMap fun e =>
        if decide (e.1 < i.1) && (decide (e.2 < i.1) && !decide (e.1 = e.2)) then [] else
          [0]).length = 0) &&
      (decide ((i.2.flatMap fun e => i.2.flatMap fun f =>
          if decide (f.1 = e.1) && decide (f.2 = e.2) then [0] else []).length = i.2.length) &&
        decide ((i.2.flatMap fun e => i.2.flatMap fun f =>
          if decide (f.1 = e.2) && decide (f.2 = e.1) then [0] else []).length = 0)))

private theorem wfTest_iff (i : HamiltonianPathUndirectedInstance) :
    wfTest i = true ↔ HamiltonianPathUndirected.WellFormed i := by
  obtain ⟨n, E⟩ := i
  have h1 : (E.flatMap fun e =>
      if decide (e.1 < n) && (decide (e.2 < n) && !decide (e.1 = e.2)) then [] else
        [0]).length = 0 ↔ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    refine forall₂_congr fun e _ => ?_
    by_cases h : e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
    · simp [h.1, h.2.1, h.2.2]
    · have : (decide (e.1 < n) && (decide (e.2 < n) && !decide (e.1 = e.2))) = false := by
        simpa [Bool.and_eq_false_iff, or_assoc, imp_iff_not_or] using h
      simp [this, h]
  -- The occurrences of a pair in `E`, counted through a flat map.
  have hcount : ∀ e : ℕ × ℕ, (E.flatMap fun f =>
      if decide (f.1 = e.1) && decide (f.2 = e.2) then [0] else []).length = E.count e := by
    intro e
    rw [length_flatMap_ite, List.count]
    exact List.countP_congr fun f _ => by simp [Prod.ext_iff]
  have h2 : (E.flatMap fun e => E.flatMap fun f =>
      if decide (f.1 = e.1) && decide (f.2 = e.2) then [0] else []).length = E.length ↔
      E.Nodup := by
    rw [List.length_flatMap]
    simp only [hcount]
    have hge : ∀ x ∈ E.map fun e => E.count e, 1 ≤ x := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact List.count_pos_iff.2 he
    rw [← List.length_map (fun e => E.count e), sum_eq_length_iff hge, List.forall_mem_map,
      List.nodup_iff_count_eq_one]
  have h3 : (E.flatMap fun e => E.flatMap fun f =>
      if decide (f.1 = e.2) && decide (f.2 = e.1) then [0] else []).length = 0 ↔
      ∀ e ∈ E, (e.2, e.1) ∉ E := by
    rw [List.length_flatMap]
    have hc : ∀ e : ℕ × ℕ, (E.flatMap fun f =>
        if decide (f.1 = e.2) && decide (f.2 = e.1) then [0] else []).length = E.count (e.2, e.1) :=
      fun e => hcount (e.2, e.1)
    simp only [hc, List.sum_eq_zero_iff, List.forall_mem_map, List.count_eq_zero]
  unfold wfTest
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, h1, h2, h3]
  simp only [HamiltonianPathUndirected.WellFormed]
  constructor
  · rintro ⟨hn, hr, hnd, hrev⟩
    exact ⟨Nat.pos_of_ne_zero hn, hnd, fun e he => ⟨(hr e he).1, (hr e he).2.1, (hr e he).2.2,
      hrev e he⟩⟩
  · rintro ⟨hn, hnd, hr⟩
    exact ⟨Nat.pos_iff_ne_zero.1 hn, fun e he => ⟨(hr e he).1, (hr e he).2.1, (hr e he).2.2.1⟩,
      hnd, fun e he => (hr e he).2.2.2⟩

/-! ### The instance -/

-- The weight of the pair `(u, v)`: `1` when `u ≠ v` and one of them is the apex `n` or they are
-- joined in `E`, and `2` otherwise.
private def entry (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  if u ≠ v ∧ (u = n ∨ v = n ∨ (u, v) ∈ E ∨ (v, u) ∈ E) then 1 else 2

-- The `(n + 1) × (n + 1)` matrix of the weights.
private def weights (n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range (n + 1)).map fun u => (List.range (n + 1)).map fun v => entry n E u v

-- The instance on the vertices of the graph and an apex `n`: no arcs, the weights `weights n E`,
-- and the bound `n + 1`.
private def build (n : ℕ) (E : List (ℕ × ℕ)) : StrongConnectivityAugmentationInstance :=
  (n + 1, [], weights n E, n + 1)

private theorem weight_weights {n : ℕ} {E : List (ℕ × ℕ)} {u v : ℕ} (hu : u < n + 1)
    (hv : v < n + 1) : weight (weights n E) u v = entry n E u v := by
  simp [weight, weights, hu, hv]

private theorem entry_pos (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    entry n E u v = 1 ∨ entry n E u v = 2 := by
  by_cases h : u ≠ v ∧ (u = n ∨ v = n ∨ (u, v) ∈ E ∨ (v, u) ∈ E)
  · exact Or.inl (ite_eq_left_of_eq_true _ _ (eq_true h))
  · exact Or.inr (ite_eq_right_of_eq_false _ _ (eq_false h))

private theorem wellFormed_build (n : ℕ) (E : List (ℕ × ℕ)) : WellFormed (build n E) := by
  refine ⟨⟨fun a ha => by simp [build] at ha, by simp [build, weights], fun row hrow => ?_,
    fun u hu v hv => ?_, by simp [build]⟩, rfl, fun u hu v hv => ?_⟩
  · simp only [build, weights, List.mem_map, List.mem_range] at hrow
    obtain ⟨u, -, rfl⟩ := hrow
    simp [build]
  · change 0 < weight (weights n E) u v
    rw [weight_weights hu hv]
    rcases entry_pos n E u v with h | h <;> omega
  · change weight (weights n E) u v = 1 ∨ weight (weights n E) u v = 2
    rw [weight_weights hu hv]
    exact entry_pos n E u v

/-! ### Graphs with a Hamiltonian path have at least `n - 1` edges -/

private theorem le_length_add_one {n : ℕ} {E : List (ℕ × ℕ)}
    (h : HamiltonianPathUndirectedFeasible (n, E)) : n ≤ E.length + 1 := by
  classical
  obtain ⟨p, -, hlen, hall, hadj⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set G := HamiltonianPathUndirected.Graph (n, E)
  have hreach : ∀ j (hj : j < p.length), G.Reachable (p[0]'(by omega)) p[j] := by
    intro j
    induction j with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ j ih => intro hj; exact (ih (by omega)).trans (hadj j hj).reachable
  have hconn : G.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall u)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hall v)
    exact (hreach j hj).symm.trans (hreach k hk)
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  let g : ℕ × ℕ → Sym2 (Fin n) := fun e =>
    if h : e.1 < n ∧ e.2 < n then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else s(⟨0, hn⟩, ⟨0, hn⟩)
  have hg : ∀ a b : Fin n, g ((a : ℕ), (b : ℕ)) = s(a, b) := fun a b => by
    simp [g, a.isLt, b.isLt]
  have hsub : G.edgeSet ⊆ ↑((E.map g).toFinset) := by
    intro s hs
    induction s using Sym2.ind with
    | mk a b =>
      rw [SimpleGraph.mem_edgeSet] at hs
      obtain ⟨-, h1 | h1⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hs
      · exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨_, h1, hg a b⟩))
      · exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨_, h1,
          (hg b a).trans Sym2.eq_swap⟩))
  have h2 : Nat.card G.edgeSet ≤ E.length :=
    calc Nat.card G.edgeSet = G.edgeSet.ncard := Nat.card_coe_set_eq _
      _ ≤ (↑((E.map g).toFinset) : Set (Sym2 (Fin n))).ncard := Set.ncard_le_ncard hsub
      _ = ((E.map g).toFinset).card := Set.ncard_coe_finset _
      _ ≤ (E.map g).length := List.toFinset_card_le _
      _ = E.length := List.length_map _
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h1
  omega

/-! ### From a Hamiltonian path to an augmentation -/

private theorem feasible_of_path {n : ℕ} {E : List (ℕ × ℕ)} (hn : 0 < n)
    (h : HamiltonianPathUndirectedFeasible (n, E)) :
    StrongConnectivityAugmentationFeasible (build n E) := by
  obtain ⟨p, -, hlen, hall, hadj⟩ := h
  -- The vertex at position `j` (modulo `n + 1`) of the cycle through the apex and the path.
  let σ : ℕ → ℕ := fun j =>
    if j % (n + 1) = 0 then n else (p.map Fin.val).getD (j % (n + 1) - 1) 0
  have hlt : ∀ j, σ j < n + 1 := by
    intro j
    simp only [σ]
    split
    · omega
    · by_cases hj : j % (n + 1) - 1 < (p.map Fin.val).length
      · rw [List.getD_eq_getElem _ _ hj, List.getElem_map]
        exact Nat.lt_succ_of_lt (Fin.isLt _)
      · rw [List.getD_eq_default _ _ (by omega)]
        omega
  have hσ0 : σ 0 = n := by simp [σ]
  have hσs : ∀ j (hj : j < n), σ (j + 1) = (p[j]'(by omega) : ℕ) := by
    intro j hj
    have hmod : (j + 1) % (n + 1) = j + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [σ, hmod, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hj]), List.getElem_map]
  have hσn : σ (n + 1) = n := by simp [σ]
  have hσmod : ∀ j, σ (j % (n + 1)) = σ j := fun j => by simp [σ]
  have hσmod' : ∀ j, σ (j % (n + 1) + 1) = σ (j + 1) := fun j => by
    simp only [σ]
    rw [Nat.add_mod (j % (n + 1)), Nat.mod_mod, ← Nat.add_mod]
  have hσper : ∀ j, σ (j + (n + 1)) = σ j := fun j => by simp [σ]
  let A' : List (ℕ × ℕ) := (List.range (n + 1)).map fun j => (σ j, σ (j + 1))
  have harc : ∀ j, (σ j, σ (j + 1)) ∈ A' := by
    intro j
    refine List.mem_map.2 ⟨j % (n + 1), List.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos n)), ?_⟩
    rw [hσmod, hσmod']
  -- Every arc of the cycle has weight `1`.
  have hone : ∀ j < n + 1, weight (weights n E) (σ j) (σ (j + 1)) = 1 := by
    intro j hj
    rw [weight_weights (hlt j) (hlt (j + 1))]
    refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
    rcases j with _ | j
    · rw [hσ0, hσs 0 hn]
      exact ⟨(Nat.ne_of_lt (Fin.isLt _)).symm, Or.inl rfl⟩
    · rw [hσs j (by omega)]
      by_cases hj' : j + 1 < n
      · rw [hσs (j + 1) hj']
        obtain ⟨hne, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1
          (hadj j (by rw [hlen]; omega))
        · exact ⟨fun h' => hne (Fin.ext h'), Or.inr (Or.inr (Or.inl h))⟩
        · exact ⟨fun h' => hne (Fin.ext h'), Or.inr (Or.inr (Or.inr h))⟩
      · have : j + 1 + 1 = n + 1 := by omega
        rw [this, hσn]
        exact ⟨Nat.ne_of_lt (Fin.isLt _), Or.inr (Or.inl rfl)⟩
  -- Every vertex is on the cycle.
  have hon : ∀ u : Fin (n + 1), ∃ a ≤ n, σ a = u := by
    intro u
    by_cases hu : (u : ℕ) = n
    · exact ⟨0, Nat.zero_le _, hσ0.trans hu.symm⟩
    · have hu' : (u : ℕ) < n := by have := u.isLt; omega
      obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem (hall ⟨u, hu'⟩)
      exact ⟨k + 1, by omega, (hσs k (by omega)).trans (by rw [hpk])⟩
  have hstep : ∀ j, (arcDigraph (n + 1) ([] ++ A')).Adj ⟨σ j, hlt j⟩ ⟨σ (j + 1), hlt (j + 1)⟩ :=
    fun j => by simpa [arcDigraph] using harc j
  have hwalk : ∀ j d, Relation.ReflTransGen (arcDigraph (n + 1) ([] ++ A')).Adj ⟨σ j, hlt j⟩
      ⟨σ (j + d), hlt (j + d)⟩ := by
    intro j d
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih => exact ih.tail (hstep (j + d))
  refine ⟨A', fun a ha => ?_, ?_, fun u v => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨hlt j, hlt (j + 1)⟩
  · change (A'.map fun a => weight (weights n E) a.1 a.2).sum ≤ n + 1
    simp only [A', List.map_map, Function.comp_def]
    rw [List.map_congr_left (g := fun _ => 1) fun j hj => hone j (List.mem_range.1 hj),
      List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, mul_one]
  · obtain ⟨a, ha, hau⟩ := hon u
    obtain ⟨b, hb, hbv⟩ := hon v
    have h := hwalk a (b + (n + 1) - a)
    have he : a + (b + (n + 1) - a) = b + (n + 1) := by omega
    have hu : (⟨σ a, hlt a⟩ : Fin (n + 1)) = u := Fin.ext hau
    have hv : (⟨σ (a + (b + (n + 1) - a)), hlt _⟩ : Fin (n + 1)) = v :=
      Fin.ext (by simp only [he, hσper, hbv])
    rw [hu, hv] at h
    exact h

/-! ### From an augmentation to a Hamiltonian path -/

private theorem path_of_feasible {n : ℕ} {E : List (ℕ × ℕ)} (hn : 0 < n)
    (h : StrongConnectivityAugmentationFeasible (build n E)) :
    HamiltonianPathUndirectedFeasible (n, E) := by
  classical
  obtain ⟨A', hb, hsum, hconn⟩ := h
  change ∀ a ∈ A', a.1 < n + 1 ∧ a.2 < n + 1 at hb
  change (A'.map fun a => weight (weights n E) a.1 a.2).sum ≤ n + 1 at hsum
  change ∀ u v : Fin (n + 1), Relation.ReflTransGen (arcDigraph (n + 1) ([] ++ A')).Adj u v
    at hconn
  have hR : ∀ u v : Fin (n + 1),
      (arcDigraph (n + 1) ([] ++ A')).Adj u v ↔ ((u : ℕ), (v : ℕ)) ∈ A' := fun u v => by
    simp [arcDigraph]
  -- Every vertex has an arc to another vertex.
  have hout : ∀ u : Fin (n + 1), ∃ v : Fin (n + 1), v ≠ u ∧ ((u : ℕ), (v : ℕ)) ∈ A' := by
    intro u
    have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨w, hw⟩ := exists_ne u
    have key : ∀ a, Relation.ReflTransGen (arcDigraph (n + 1) ([] ++ A')).Adj a w → a ≠ w →
        ∃ v : Fin (n + 1), v ≠ a ∧ ((a : ℕ), (v : ℕ)) ∈ A' := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun h => absurd rfl h
      | @head a c hac _ ih =>
        intro hne
        by_cases hca : c = a
        · subst hca
          exact ih hne
        · exact ⟨c, hca, (hR a c).1 hac⟩
    exact key u (hconn u w) hw.symm
  -- So there are at least `n + 1` arcs, each of weight at least `1`; the bound makes them
  -- exactly `n + 1` arcs of weight `1`, one leaving each vertex.
  have hge : ∀ x ∈ A'.map (fun a => weight (weights n E) a.1 a.2), 1 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [weight_weights (hb a ha).1 (hb a ha).2]
    rcases entry_pos n E a.1 a.2 with h | h <;> omega
  have hcover : Finset.range (n + 1) ⊆ (A'.map Prod.fst).toFinset := by
    intro u hu
    obtain ⟨v, -, hv⟩ := hout ⟨u, Finset.mem_range.1 hu⟩
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, hv, rfl⟩)
  have hc1 := Finset.card_le_card hcover
  have hc2 := List.toFinset_card_le (A'.map Prod.fst)
  rw [Finset.card_range] at hc1
  rw [List.length_map] at hc2
  have hc3 := List.length_le_sum_of_one_le _ hge
  rw [List.length_map] at hc3
  have hone : ∀ a ∈ A', weight (weights n E) a.1 a.2 = 1 := by
    have := (sum_eq_length_iff hge).1 (by rw [List.length_map]; omega)
    exact fun a ha => this _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  have hnodup : (A'.map Prod.fst).Nodup := by
    apply List.nodup_iff_length_dedup_eq.2
    change (A'.map Prod.fst).toFinset.card = _
    rw [List.length_map]
    omega
  have hentry : ∀ u v : Fin (n + 1), ((u : ℕ), (v : ℕ)) ∈ A' → (u : ℕ) ≠ v ∧
      ((u : ℕ) = n ∨ (v : ℕ) = n ∨ ((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) := by
    intro u v huv
    have h1 := hone _ huv
    simp only at h1
    rw [weight_weights u.isLt v.isLt] at h1
    unfold entry at h1
    split at h1
    · assumption
    · omega
  -- The successor of a vertex: the head of the arc leaving it.
  choose succ hsne hsA using hout
  have huniq : ∀ u v : Fin (n + 1), ((u : ℕ), (v : ℕ)) ∈ A' → v = succ u := by
    intro u v huv
    have := List.inj_on_of_nodup_map hnodup huv (hsA u) rfl
    simp only [Prod.mk.injEq] at this
    exact Fin.ext this.2
  have hiter : ∀ a b : Fin (n + 1),
      Relation.ReflTransGen (arcDigraph (n + 1) ([] ++ A')).Adj a b → ∃ k, succ^[k] a = b := by
    intro a b hab
    induction hab with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hk]
      exact (huniq _ _ ((hR _ _).1 hbc)).symm
  -- The apex lies on a cycle of the successor map through every vertex, of length `n + 1`.
  obtain ⟨k, hk⟩ := hiter _ _ (hconn (succ (Fin.last n)) (Fin.last n))
  have hper : Function.IsPeriodicPt succ (k + 1) (Fin.last n) := by
    change succ^[k + 1] (Fin.last n) = Fin.last n
    rw [Function.iterate_succ_apply]
    exact hk
  have hP0 : 0 < Function.minimalPeriod succ (Fin.last n) :=
    hper.minimalPeriod_pos (Nat.succ_pos k)
  have hinj : Set.InjOn (fun j => succ^[j] (Fin.last n))
      (Set.Iio (Function.minimalPeriod succ (Fin.last n))) :=
    Function.iterate_injOn_Iio_minimalPeriod
  have hsurj : ∀ v : Fin (n + 1), ∃ j < Function.minimalPeriod succ (Fin.last n),
      succ^[j] (Fin.last n) = v := by
    intro v
    obtain ⟨j, hj⟩ := hiter _ _ (hconn (Fin.last n) v)
    exact ⟨j % _, Nat.mod_lt _ hP0, by rw [Function.iterate_mod_minimalPeriod_eq]; exact hj⟩
  have hPle : Function.minimalPeriod succ (Fin.last n) ≤ n + 1 := by
    have := Finset.card_le_card_of_injOn (fun j => succ^[j] (Fin.last n))
      (s := Finset.range (Function.minimalPeriod succ (Fin.last n)))
      (t := (Finset.univ : Finset (Fin (n + 1))))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun a ha b hb hab => hinj (by simpa using ha) (by simpa using hb) hab)
    simpa using this
  have hPge : n + 1 ≤ Function.minimalPeriod succ (Fin.last n) := by
    have hsub : (Finset.univ : Finset (Fin (n + 1))) ⊆
        (Finset.range (Function.minimalPeriod succ (Fin.last n))).image
          (fun j => succ^[j] (Fin.last n)) := by
      intro v _
      obtain ⟨j, hj, hjv⟩ := hsurj v
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, hjv⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    simpa using this
  have hP : Function.minimalPeriod succ (Fin.last n) = n + 1 := le_antisymm hPle hPge
  have hne : ∀ j, 0 < j → j < n + 1 → succ^[j] (Fin.last n) ≠ Fin.last n := by
    intro j hj0 hj h
    have := hinj (show j ∈ Set.Iio _ by simp [hP, hj]) (show 0 ∈ Set.Iio _ by simp [hP])
      (by simpa using h)
    omega
  have hlt : ∀ j : Fin n, ((succ^[(j : ℕ) + 1] (Fin.last n) : Fin (n + 1)) : ℕ) < n := fun j =>
    Fin.val_lt_last (hne _ (Nat.succ_pos _) (by omega))
  -- The path: the vertices after the apex on the cycle.
  refine ⟨(List.finRange n).map fun j => ⟨_, hlt j⟩, ?_, by simp, fun v => ?_, fun j hj => ?_⟩
  · refine (List.nodup_finRange n).map fun a b hab => ?_
    have h1 : succ^[(a : ℕ) + 1] (Fin.last n) = succ^[(b : ℕ) + 1] (Fin.last n) :=
      Fin.ext (Fin.mk.inj_iff.1 hab)
    have := hinj (show (a : ℕ) + 1 ∈ Set.Iio _ by simp [hP]) (show (b : ℕ) + 1 ∈ Set.Iio _ by
      simp [hP]) h1
    exact Fin.ext (by omega)
  · obtain ⟨j, hj, hjv⟩ := hsurj (Fin.castSucc v)
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact (Fin.castSucc_lt_last v).ne hjv.symm
    refine List.mem_map.2 ⟨⟨j - 1, by omega⟩, List.mem_finRange _, Fin.ext ?_⟩
    simp only [show j - 1 + 1 = j by omega, hjv, Fin.val_castSucc]
  · simp only [List.length_map, List.length_finRange] at hj
    have key : ∀ (x : Fin (n + 1)) (hx : (x : ℕ) < n) (hy : ((succ x : Fin (n + 1)) : ℕ) < n),
        (HamiltonianPathUndirected.Graph (n, E)).Adj ⟨x, hx⟩ ⟨succ x, hy⟩ := by
      intro x hx hy
      obtain ⟨hne', h⟩ := hentry _ _ (hsA x)
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h' => hne' (Fin.mk.inj_iff.1 h'), ?_⟩
      rcases h with h | h | h | h
      · omega
      · omega
      · exact Or.inl h
      · exact Or.inr h
    have hy : ((succ (succ^[j + 1] (Fin.last n)) : Fin (n + 1)) : ℕ) < n := by
      have := hlt ⟨j + 1, hj⟩
      rwa [Function.iterate_succ_apply' succ (j + 1)] at this
    have e1 : ((List.finRange n).map fun j => (⟨_, hlt j⟩ : Fin n))[j]'(by simp; omega) =
        ⟨succ^[j + 1] (Fin.last n), hlt ⟨j, by omega⟩⟩ := by
      apply Fin.ext
      simp
    have e2 : ((List.finRange n).map fun j => (⟨_, hlt j⟩ : Fin n))[j + 1]'(by simp; omega) =
        ⟨succ (succ^[j + 1] (Fin.last n)), hy⟩ := by
      apply Fin.ext
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [Function.iterate_succ_apply' succ (j + 1)]
    rw [e1, e2]
    exact key _ _ _

/-! ### The reduction from HAMILTONIAN PATH (UNDIRECTED) -/

-- A malformed graph, or one with more than `|E| + 1` vertices (so with no Hamiltonian path),
-- goes to a malformed instance with the bound `0`; the others go to `build`. The bound on the
-- vertex count keeps the `(n + 1) × (n + 1)` weight matrix polynomial in the input length.
private def toInstance (i : HamiltonianPathUndirectedInstance) :
    StrongConnectivityAugmentationInstance :=
  if wfTest i && decide (i.1 < i.2.length + 2) then build i.1 i.2 else (0, [], [], 0)

private theorem dec_eq (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathUndirectedDec (bitEncode i) =
      strongConnectivityAugmentationWeightsOneTwoDec (bitEncode (toInstance i)) := by
  obtain ⟨n, E⟩ := i
  unfold toInstance
  by_cases hg : wfTest (n, E) = true ∧ n < E.length + 2
  · have hg' : (wfTest (n, E) && decide (n < E.length + 2)) = true := by simp [hg.1, hg.2]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hg')]
    have hW := (wfTest_iff _).1 hg.1
    simp only [hamiltonianPathUndirectedDec, strongConnectivityAugmentationWeightsOneTwoDec,
      bitDecode_bitEncode]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨wellFormed_build n E, feasible_of_path hW.1 h⟩
    · rintro ⟨-, h⟩
      exact ⟨hW, path_of_feasible hW.1 h⟩
  · have hg' : ¬ (wfTest (n, E) && decide (n < E.length + 2)) = true := by
      simpa using hg
    have hm : strongConnectivityAugmentationWeightsOneTwoDec
        (bitEncode ((0, [], [], 0) : StrongConnectivityAugmentationInstance)) = false := by
      simp [strongConnectivityAugmentationWeightsOneTwoDec, WellFormed,
        StrongConnectivityAugmentation.WellFormed]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hg'), hm]
    simp only [hamiltonianPathUndirectedDec, bitDecode_bitEncode, decide_eq_false_iff_not,
      not_and]
    intro hW hF
    exact hg ⟨(wfTest_iff _).2 hW, by have := le_length_add_one hF; omega⟩

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := HamiltonianPathUndirectedInstance) x).elim (toInstance (0, []))
    toInstance)

private theorem reduce_correct (x : List Bool) :
    hamiltonianPathUndirectedDec x = strongConnectivityAugmentationWeightsOneTwoDec (reduce x) := by
  -- An undecodable bit string is rejected, as the graph with no vertices is.
  have h0 : hamiltonianPathUndirectedDec x = hamiltonianPathUndirectedDec
      (bitEncode ((bitDecode (α := HamiltonianPathUndirectedInstance) x).getD (0, []))) := by
    cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x <;>
      simp [hamiltonianPathUndirectedDec, hx, HamiltonianPathUndirected.WellFormed]
  rw [h0, dec_eq]
  unfold reduce
  cases bitDecode (α := HamiltonianPathUndirectedInstance) x <;> rfl

/-! ### Polynomial time -/

private theorem polyRaw_toInstance : PolyRaw toInstance := by
  -- The vertex count and the edge list.
  have hn : PolyRaw fun i : HamiltonianPathUndirectedInstance => i.1 := PolyRaw.fst
  have hE : PolyRaw fun i : HamiltonianPathUndirectedInstance => i.2 := PolyRaw.snd
  have hlen : PolyRaw fun i : HamiltonianPathUndirectedInstance => i.2.length :=
    hE.comp PolyRaw.length
  -- An entry `e` of the edge list, with the graph as context.
  have hn1 : PolyRaw fun p : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => p.1.1 :=
    PolyRaw.fst.comp PolyRaw.fst
  have hE1 : PolyRaw fun p : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => p.1.2 :=
    PolyRaw.fst.comp PolyRaw.snd
  have he1 : PolyRaw fun p : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => p.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have he2 : PolyRaw fun p : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => p.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  -- A second entry `f`, with the graph and `e` as context.
  have hf1 : PolyRaw fun q : (HamiltonianPathUndirectedInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have hf2 : PolyRaw fun q : (HamiltonianPathUndirectedInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  have hq1 : PolyRaw fun q : (HamiltonianPathUndirectedInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
      q.1.2.1 := PolyRaw.fst.comp he1
  have hq2 : PolyRaw fun q : (HamiltonianPathUndirectedInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
      q.1.2.2 := PolyRaw.fst.comp he2
  have hbad : PolyRaw fun i : HamiltonianPathUndirectedInstance =>
      decide ((i.2.flatMap fun e =>
        if decide (e.1 < i.1) && (decide (e.2 < i.1) && !decide (e.1 = e.2)) then [] else
          [0]).length = 0) :=
    (PolyRaw.pair ((PolyRaw.listFlatMap (f := fun (i : HamiltonianPathUndirectedInstance)
        (e : ℕ × ℕ) => if decide (e.1 < i.1) && (decide (e.2 < i.1) && !decide (e.1 = e.2))
          then ([] : List ℕ) else [0]) hE
      (PolyRaw.ite (PolyRaw.boolOp (· && ·) ((PolyRaw.pair he1 hn1).comp PolyRaw.natLt)
          (PolyRaw.boolOp (fun a b => a && !b) ((PolyRaw.pair he2 hn1).comp PolyRaw.natLt)
            ((PolyRaw.pair he1 he2).comp PolyRaw.natEq)))
        (PolyRaw.const []) (PolyRaw.const [0]))).comp PolyRaw.length)
      (PolyRaw.const 0)).comp PolyRaw.natEq
  have hdup : PolyRaw fun i : HamiltonianPathUndirectedInstance =>
      decide ((i.2.flatMap fun e => i.2.flatMap fun f =>
        if decide (f.1 = e.1) && decide (f.2 = e.2) then [0] else []).length = i.2.length) :=
    (PolyRaw.pair ((PolyRaw.listFlatMap (f := fun (i : HamiltonianPathUndirectedInstance)
        (e : ℕ × ℕ) => i.2.flatMap fun f =>
          if decide (f.1 = e.1) && decide (f.2 = e.2) then ([0] : List ℕ) else []) hE
      (PolyRaw.listFlatMap (f := fun (p : HamiltonianPathUndirectedInstance × (ℕ × ℕ))
          (f : ℕ × ℕ) => if decide (f.1 = p.2.1) && decide (f.2 = p.2.2) then ([0] : List ℕ)
            else []) hE1
        (PolyRaw.ite (PolyRaw.boolOp (· && ·) ((PolyRaw.pair hf1 hq1).comp PolyRaw.natEq)
            ((PolyRaw.pair hf2 hq2).comp PolyRaw.natEq))
          (PolyRaw.const [0]) (PolyRaw.const [])))).comp PolyRaw.length) hlen).comp
      PolyRaw.natEq
  have hrev : PolyRaw fun i : HamiltonianPathUndirectedInstance =>
      decide ((i.2.flatMap fun e => i.2.flatMap fun f =>
        if decide (f.1 = e.2) && decide (f.2 = e.1) then [0] else []).length = 0) :=
    (PolyRaw.pair ((PolyRaw.listFlatMap (f := fun (i : HamiltonianPathUndirectedInstance)
        (e : ℕ × ℕ) => i.2.flatMap fun f =>
          if decide (f.1 = e.2) && decide (f.2 = e.1) then ([0] : List ℕ) else []) hE
      (PolyRaw.listFlatMap (f := fun (p : HamiltonianPathUndirectedInstance × (ℕ × ℕ))
          (f : ℕ × ℕ) => if decide (f.1 = p.2.2) && decide (f.2 = p.2.1) then ([0] : List ℕ)
            else []) hE1
        (PolyRaw.ite (PolyRaw.boolOp (· && ·) ((PolyRaw.pair hf1 hq2).comp PolyRaw.natEq)
            ((PolyRaw.pair hf2 hq1).comp PolyRaw.natEq))
          (PolyRaw.const [0]) (PolyRaw.const [])))).comp PolyRaw.length)
      (PolyRaw.const 0)).comp PolyRaw.natEq
  have hwf : PolyRaw wfTest :=
    (PolyRaw.boolOp (fun a b => !a && b) ((PolyRaw.pair hn (PolyRaw.const 0)).comp PolyRaw.natEq)
      (PolyRaw.boolOp (· && ·) hbad (PolyRaw.boolOp (· && ·) hdup hrev))).congr fun _ => rfl
  have hguard : PolyRaw fun i : HamiltonianPathUndirectedInstance =>
      wfTest i && decide (i.1 < i.2.length + 2) :=
    PolyRaw.boolOp (· && ·) hwf
      ((PolyRaw.pair hn ((hlen.comp PolyRaw.succ).comp PolyRaw.succ)).comp PolyRaw.natLt)
  -- The vertices of the instance, cut at `|E| + 2` so that their number is polynomial.
  have hm : PolyRaw fun i : HamiltonianPathUndirectedInstance => min (i.1 + 1) (i.2.length + 2) :=
    (PolyRaw.ite ((PolyRaw.pair (hn.comp PolyRaw.succ)
        ((hlen.comp PolyRaw.succ).comp PolyRaw.succ)).comp PolyRaw.natLt)
      (hn.comp PolyRaw.succ) ((hlen.comp PolyRaw.succ).comp PolyRaw.succ)).congr fun i => by
      by_cases h : i.1 + 1 < i.2.length + 2
      · simp [h, Nat.min_eq_left h.le]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]
  have hr : PolyRaw fun i : HamiltonianPathUndirectedInstance =>
      List.range (min (i.1 + 1) (i.2.length + 2)) :=
    PolyRaw.range hm (Polynomial.X + Polynomial.C 2) fun i => by
      have h1 := PolyRaw.length_le_encode_list i.2
      have h2 : (bitEncode i.2).length ≤ (bitEncode i).length := by
        rw [PolyRaw.encode_prod]
        simp
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  -- A pair `(u, v)` of vertices, with the graph as context.
  have hu : PolyRaw fun q : (HamiltonianPathUndirectedInstance × ℕ) × ℕ => q.1.2 :=
    PolyRaw.fst.comp PolyRaw.snd
  have hv : PolyRaw fun q : (HamiltonianPathUndirectedInstance × ℕ) × ℕ => q.2 := PolyRaw.snd
  have hnq : PolyRaw fun q : (HamiltonianPathUndirectedInstance × ℕ) × ℕ => q.1.1.1 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hEq : PolyRaw fun q : (HamiltonianPathUndirectedInstance × ℕ) × ℕ => q.1.1.2 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have hr1 : PolyRaw fun r : ((HamiltonianPathUndirectedInstance × ℕ) × ℕ) × (ℕ × ℕ) =>
      r.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hr2 : PolyRaw fun r : ((HamiltonianPathUndirectedInstance × ℕ) × ℕ) × (ℕ × ℕ) =>
      r.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have hru : PolyRaw fun r : ((HamiltonianPathUndirectedInstance × ℕ) × ℕ) × (ℕ × ℕ) =>
      r.1.1.2 := PolyRaw.fst.comp hu
  have hrv : PolyRaw fun r : ((HamiltonianPathUndirectedInstance × ℕ) × ℕ) × (ℕ × ℕ) =>
      r.1.2 := PolyRaw.fst.comp hv
  -- The entries of `E` joining `u` and `v`, counted.
  have hjoin : PolyRaw fun q : (HamiltonianPathUndirectedInstance × ℕ) × ℕ =>
      (q.1.1.2.flatMap fun f => if (decide (f.1 = q.1.2) && decide (f.2 = q.2)) ||
        (decide (f.1 = q.2) && decide (f.2 = q.1.2)) then [0] else []).length :=
    (PolyRaw.listFlatMap (f := fun (q : (HamiltonianPathUndirectedInstance × ℕ) × ℕ)
        (f : ℕ × ℕ) => if (decide (f.1 = q.1.2) && decide (f.2 = q.2)) ||
          (decide (f.1 = q.2) && decide (f.2 = q.1.2)) then ([0] : List ℕ) else []) hEq
      (PolyRaw.ite (PolyRaw.boolOp (· || ·)
          (PolyRaw.boolOp (· && ·) ((PolyRaw.pair hr1 hru).comp PolyRaw.natEq)
            ((PolyRaw.pair hr2 hrv).comp PolyRaw.natEq))
          (PolyRaw.boolOp (· && ·) ((PolyRaw.pair hr1 hrv).comp PolyRaw.natEq)
            ((PolyRaw.pair hr2 hru).comp PolyRaw.natEq)))
        (PolyRaw.const [0]) (PolyRaw.const []))).comp PolyRaw.length
  have hentry : PolyRaw fun q : (HamiltonianPathUndirectedInstance × ℕ) × ℕ =>
      entry q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    (PolyRaw.ite
      (PolyRaw.boolOp (fun a b => !a && b) ((PolyRaw.pair hu hv).comp PolyRaw.natEq)
        (PolyRaw.boolOp (· || ·) ((PolyRaw.pair hu hnq).comp PolyRaw.natEq)
          (PolyRaw.boolOp (fun a b => a || !b) ((PolyRaw.pair hv hnq).comp PolyRaw.natEq)
            ((PolyRaw.pair hjoin (PolyRaw.const 0)).comp PolyRaw.natEq))))
      (PolyRaw.const 1) (PolyRaw.const 2)).congr fun q => by
      obtain ⟨⟨⟨n, E⟩, u⟩, v⟩ := q
      have hc : (E.flatMap fun f => if (decide (f.1 = u) && decide (f.2 = v)) ||
          (decide (f.1 = v) && decide (f.2 = u)) then [0] else []).length = 0 ↔
          ¬((u, v) ∈ E ∨ (v, u) ∈ E) := by
        rw [length_flatMap_ite, List.countP_eq_zero]
        constructor
        · rintro h (h' | h')
          · exact h _ h' (by simp)
          · exact h _ h' (by simp)
        · rintro h f hf hcf
          apply h
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcf
          rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (by rwa [show f = (u, v) from Prod.ext h1 h2] at hf)
          · exact Or.inr (by rwa [show f = (v, u) from Prod.ext h1 h2] at hf)
      have key : ∀ c : ℕ, (c = 0 ↔ ¬((u, v) ∈ E ∨ (v, u) ∈ E)) →
          (if (!decide (u = v) && (decide (u = n) || (decide (v = n) || !decide (c = 0)))) = true
            then 1 else 2) = entry n E u v := by
        intro c hc'
        by_cases hP : u ≠ v ∧ (u = n ∨ v = n ∨ (u, v) ∈ E ∨ (v, u) ∈ E)
        · have hb : (!decide (u = v) && (decide (u = n) || (decide (v = n) || !decide (c = 0)))) =
              true := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq, hc']
            tauto
          rw [hb]
          unfold entry
          rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
          rfl
        · have hb : (!decide (u = v) && (decide (u = n) || (decide (v = n) || !decide (c = 0)))) =
              false := by
            rw [← Bool.not_eq_true]
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq, hc']
            tauto
          rw [hb]
          unfold entry
          rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
          rfl
      exact key _ hc
  have hrow : PolyRaw fun p : HamiltonianPathUndirectedInstance × ℕ =>
      (List.range (min (p.1.1 + 1) (p.1.2.length + 2))).map fun v => entry p.1.1 p.1.2 p.2 v :=
    PolyRaw.listMap (f := fun (p : HamiltonianPathUndirectedInstance × ℕ) v =>
      entry p.1.1 p.1.2 p.2 v) (PolyRaw.fst.comp hr) hentry
  have hmat : PolyRaw fun i : HamiltonianPathUndirectedInstance =>
      (List.range (min (i.1 + 1) (i.2.length + 2))).map fun u =>
        (List.range (min (i.1 + 1) (i.2.length + 2))).map fun v => entry i.1 i.2 u v :=
    PolyRaw.listMap (f := fun (i : HamiltonianPathUndirectedInstance) u =>
      (List.range (min (i.1 + 1) (i.2.length + 2))).map fun v => entry i.1 i.2 u v) hr hrow
  have hbuild : PolyRaw fun i : HamiltonianPathUndirectedInstance =>
      ((i.1 + 1, [], (List.range (min (i.1 + 1) (i.2.length + 2))).map fun u =>
        (List.range (min (i.1 + 1) (i.2.length + 2))).map fun v => entry i.1 i.2 u v, i.1 + 1) :
        StrongConnectivityAugmentationInstance) :=
    PolyRaw.pair (hn.comp PolyRaw.succ)
      (PolyRaw.pair (PolyRaw.const []) (PolyRaw.pair hmat (hn.comp PolyRaw.succ)))
  refine (PolyRaw.ite hguard hbuild
    (PolyRaw.const ((0, [], [], 0) : StrongConnectivityAugmentationInstance))).congr fun i => ?_
  unfold toInstance
  by_cases hg : (wfTest i && decide (i.1 < i.2.length + 2)) = true
  · have hmin : min (i.1 + 1) (i.2.length + 2) = i.1 + 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact Nat.min_eq_left (by omega)
    simp only [hg, ↓reduceIte, hmin, build, weights]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]

/-- **SAT reduces to STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND19]; Eswaran and Tarjan
(1976). -/
public theorem satDec_polyManyOneRed_strongConnectivityAugmentationWeightsOneTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec strongConnectivityAugmentationWeightsOneTwoDec :=
  HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨reduce, (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat
          (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
        polyRaw_toInstance (toInstance (0, []))).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwo
