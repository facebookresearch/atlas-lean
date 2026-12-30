/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT on chordal bipartite graphs belongs to NP

The certificate gives a cyclic vertex order, one color class of a two-coloring, and cuts
excluding induced cycles of length at least six. Each cut separates the endpoints of an induced
four-vertex path after deleting vertices that could give chords or a shorter cycle.

M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996),
291-298.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open SimpleGraph

private theorem cycle_adj_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rcases lt_trichotomy u.val v.val with h | h | h
  · rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    omega
  · have he : u = v := Fin.ext h
    subst v
    exact ⟨fun h => (h.ne rfl).elim, fun h => (by omega : False).elim⟩
  · rw [cycleGraph_adj', Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    omega

private def Prefix {V : Type*} (A : V → V → Prop) (a b c d : V) : Prop :=
  A a b ∧ A b c ∧ A c d ∧ ¬ A a c ∧ ¬ A b d ∧ ¬ A a d ∧ a ≠ d

private def Allowed {V : Type*} (A : V → V → Prop) (a b c d v : V) : Prop :=
  v = a ∨ v = d ∨
    (v ≠ b ∧ v ≠ c ∧ ¬ A b v ∧ ¬ A c v ∧ ¬ (A a v ∧ A d v))

private def Cut {V : Type*} (A : V → V → Prop) (a b c d : V) (S : Set V) : Prop :=
  d ∈ S ∧ a ∉ S ∧
    ∀ u v, Allowed A a b c d u → Allowed A a b c d v → A u v → u ∈ S → v ∈ S

private def closingGraph {V : Type*} (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj u v := Allowed G.Adj a b c d u ∧ Allowed G.Adj a b c d v ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

private theorem shortest_adj_iff {V : Type*} {G : SimpleGraph V} {a d : V}
    (p : G.Walk a d) (hp : p.length = G.dist a d)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  wlog hij : i ≤ j generalizing i j
  · rw [G.adj_comm, this hj hi (by omega : j ≤ i), or_comm]
  constructor
  · intro h
    have he : i ≠ j := fun he => h.ne (congrArg p.getVert he)
    let q := (p.take i).append ((p.drop j).cons h)
    have hq : q.length = i + 1 + (p.length - j) := by
      simp [q, Walk.take_length, Walk.drop_length, min_eq_left hi]
      omega
    have hm := dist_le q
    rw [← hp, hq] at hm
    omega
  · rintro (rfl | h)
    · exact p.adj_getVert_succ (by omega)
    · omega

private theorem longCycle_of_closingPath {V : Type*} (G : SimpleGraph V) {a b c d : V}
    (hp : Prefix G.Adj a b c d) (hr : (closingGraph G a b c d).Reachable a d) :
    ∃ k, 6 ≤ k ∧ (cycleGraph k).IsIndContained G := by
  classical
  let H := closingGraph G a b c d
  obtain ⟨p, hpath, hshort⟩ := hr.exists_path_of_dist
  let m := p.length
  have hne : a ≠ d := hp.2.2.2.2.2.2
  have hpos : 0 < m :=
    Nat.pos_of_ne_zero fun hm => hne (hr.dist_eq_zero_iff.mp (hshort.symm.trans hm))
  have ha : p.getVert 0 = a := Walk.getVert_zero _
  have hd : p.getVert m = d := Walk.getVert_length _
  have hm : 3 ≤ m := by
    have h1 := p.adj_getVert_succ (i := 0) hpos
    rw [ha] at h1
    by_cases h : m = 1
    · have he : p.getVert 1 = d := by simpa only [h] using hd
      rw [he] at h1
      exact (hp.2.2.2.2.2.1 h1.2.2).elim
    by_contra! h'
    have he : m = 2 := by omega
    have h2 := p.adj_getVert_succ (i := 1) (by omega)
    have he' : p.getVert (1 + 1) = d := by simpa only [he] using hd
    rw [he'] at h2
    rcases h1.2.1 with h | h | h
    · rw [h] at h1
      exact (h1.2.2.ne rfl).elim
    · rw [h] at h2
      exact (h2.2.2.ne rfl).elim
    · exact (h.2.2.2.2 ⟨h1.2.2, h2.2.2.symm⟩).elim
  have inside {i : ℕ} (hi : 0 < i) (hj : i < m) :
      p.getVert i ≠ b ∧ p.getVert i ≠ c ∧ ¬ G.Adj b (p.getVert i) ∧
        ¬ G.Adj c (p.getVert i) := by
    rcases (p.adj_getVert_succ hj).1 with h | h | h
    · have := hpath.getVert_injOn (by omega : i ≤ p.length) (by omega : 0 ≤ p.length)
        (h.trans ha.symm)
      omega
    · have := hpath.getVert_injOn (by omega : i ≤ p.length) (le_refl p.length)
        (h.trans hd.symm)
      omega
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have allow (i : ℕ) (hi : i ≤ m) : Allowed G.Adj a b c d (p.getVert i) := by
    rcases eq_or_lt_of_le hi with rfl | h
    · exact Or.inr (Or.inl hd)
    · exact (p.adj_getVert_succ h).1
  have pathAdj (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
      G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
    have h : G.Adj (p.getVert i) (p.getVert j) ↔ H.Adj (p.getVert i) (p.getVert j) :=
      ⟨fun h => ⟨allow i hi, allow j hj, h⟩, fun h => h.2.2⟩
    exact h.trans (shortest_adj_iff p hshort hi hj)
  let f (i : Fin (m + 3)) : V :=
    if i.val ≤ m then p.getVert i.val else if i.val = m + 1 then c else b
  have outside (i : Fin (m + 3)) (hi : m < i.val) :
      i.val = m + 1 ∨ i.val = m + 2 := by omega
  have hbc : b ≠ c := hp.2.1.ne
  have hab : a ≠ b := hp.1.ne
  have hcd : c ≠ d := hp.2.2.1.ne
  have hac : a ≠ c := fun h => hp.2.2.2.2.2.1 (h.symm ▸ hp.2.2.1)
  have hbd : b ≠ d := fun h => hp.2.2.2.2.2.1 (h ▸ hp.1)
  have disjoint (i : ℕ) (hi : i ≤ m) : p.getVert i ≠ b ∧ p.getVert i ≠ c := by
    by_cases h0 : i = 0
    · simpa [h0, ha] using And.intro hab hac
    by_cases hlast : i = m
    · simpa [hlast, hd] using And.intro hbd.symm hcd.symm
    exact ⟨(inside (by omega) (by omega)).1, (inside (by omega) (by omega)).2.1⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    by_cases hi : i.val ≤ m <;> by_cases hj : j.val ≤ m
    · exact hpath.getVert_injOn hi hj (by simpa [f, hi, hj] using h)
    · rcases outside j (by omega) with he | he
      · exact ((disjoint i.val hi).2 (by simpa [f, hi, hj, he] using h)).elim
      · exact ((disjoint i.val hi).1 (by simpa [f, hi, hj, he] using h)).elim
    · rcases outside i (by omega) with he | he
      · exact ((disjoint j.val hj).2 (by simpa [f, hi, hj, he] using h.symm)).elim
      · exact ((disjoint j.val hj).1 (by simpa [f, hi, hj, he] using h.symm)).elim
    · rcases outside i (by omega) with hei | hei <;>
        rcases outside j (by omega) with hej | hej
      · omega
      · exact (hbc.symm (by simpa [f, hi, hj, hei, hej] using h)).elim
      · exact (hbc (by simpa [f, hi, hj, hei, hej] using h)).elim
      · omega
  refine ⟨m + 3, by omega, ⟨⟨⟨f, hinj⟩, ?_⟩⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (cycleGraph (m + 3)).Adj i j
  rw [cycle_adj_iff (by omega)]
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [G.adj_comm, this (by omega : j.val ≤ i.val)]
    tauto
  by_cases hj : j.val ≤ m
  · have hi : i.val ≤ m := hij.trans hj
    simp only [f, hi, hj, ite_true, pathAdj _ _ hi hj]
    omega
  by_cases hi : i.val ≤ m
  · have hc : G.Adj (p.getVert i.val) c ↔ i.val = m := by
      by_cases h0 : i.val = 0
      · simp [h0, ha, hp.2.2.2.1, show 0 ≠ m by omega]
      by_cases hlast : i.val = m
      · simp [hlast, hd, hp.2.2.1.symm]
      have h := (inside (i := i.val) (by omega) (by omega)).2.2.2
      simpa [hlast, G.adj_comm] using h
    have hb : G.Adj (p.getVert i.val) b ↔ i.val = 0 := by
      by_cases h0 : i.val = 0
      · simp [h0, ha, hp.1]
      by_cases hlast : i.val = m
      · simp [hlast, hd, G.adj_comm, hp.2.2.2.2.1, show m ≠ 0 by omega]
      have h := (inside (i := i.val) (by omega) (by omega)).2.2.1
      simpa [h0, G.adj_comm] using h
    have hfi : f i = p.getVert i.val := ite_eq_left hi
    rcases outside j (by omega) with he | he
    · have hfj : f j = c := by
        unfold f
        rw [ite_eq_right hj, ite_eq_left he]
      rw [hfi, hfj, hc]
      omega
    · have hn : j.val ≠ m + 1 := by omega
      have hfj : f j = b := by
        unfold f
        rw [ite_eq_right hj, ite_eq_right hn]
      rw [hfi, hfj, hb]
      omega
  rcases outside i (by omega) with hei | hei <;> rcases outside j (by omega) with hej | hej
  · simp [f, hei, hej]
  · simp [f, hei, hej, hp.2.1.symm]
  · omega
  · simp [f, hei, hej]

private theorem cuts_iff {V : Type*} (G : SimpleGraph V) :
    (∀ a b c d, Prefix G.Adj a b c d → ∃ S, Cut G.Adj a b c d S) ↔
      ∀ k, 6 ≤ k → ¬ (cycleGraph k).IsIndContained G := by
  constructor
  · intro hc k hk ⟨f⟩
    let v (i : ℕ) (hi : i < k) : V := f ⟨i, hi⟩
    have hv (i j : ℕ) (hi : i < k) (hj : j < k) :
        G.Adj (v i hi) (v j hj) ↔
          i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k) :=
      f.map_adj_iff.trans (cycle_adj_iff (by omega) _ _)
    have hvne (i j : ℕ) (hi : i < k) (hj : j < k) (h : i ≠ j) :
        v i hi ≠ v j hj := fun he => h (congrArg Fin.val (f.injective he))
    have hp : Prefix G.Adj (v 0 (by omega)) (v 1 (by omega)) (v 2 (by omega))
        (v 3 (by omega)) := by
      unfold Prefix
      simp only [hv]
      exact ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial, by omega, by omega, by omega,
        hvne _ _ _ _ (by omega)⟩
    obtain ⟨S, hd, ha, hs⟩ := hc _ _ _ _ hp
    have hallow (i : ℕ) (hi : i < k) (h : 3 ≤ i) :
        Allowed G.Adj (v 0 (by omega)) (v 1 (by omega)) (v 2 (by omega))
          (v 3 (by omega)) (v i hi) := by
      rcases eq_or_lt_of_le h with rfl | h
      · exact Or.inr (Or.inl rfl)
      right
      right
      simp only [hv]
      exact ⟨hvne _ _ _ _ (by omega), hvne _ _ _ _ (by omega), by omega, by omega, by omega⟩
    have hmem (t : ℕ) (ht : t + 3 < k) : v (t + 3) ht ∈ S := by
      induction t with
      | zero => exact hd
      | succ t ih =>
        apply hs _ _ (hallow (t + 3) (by omega) (by omega))
          (hallow _ ht (by omega)) ((hv _ _ _ _).mpr (by omega))
        exact ih (by omega)
    apply ha
    apply hs _ _ (hallow (k - 4 + 3) (by omega) (by omega)) (Or.inl rfl)
      ((hv _ _ _ _).mpr (by omega))
    exact hmem (k - 4) (by omega)
  · intro hc a b c d hp
    let H := closingGraph G a b c d
    have hr : ¬ H.Reachable a d := fun h => by
      obtain ⟨k, hk, hf⟩ := longCycle_of_closingPath G hp h
      exact hc k hk hf
    exact ⟨{v | H.Reachable d v}, Reachable.refl _, fun h => hr h.symm,
      fun _ _ hu hv huv h => h.trans (Adj.reachable (G := H) ⟨hu, hv, huv⟩)⟩

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Certificates -/

/-- One color class `S` of a two-coloring, a cyclic order `W` of the vertices and a list `R` of
cuts, each given by the vertices on one side. -/
private abbrev Certificate := List ℕ × List ℕ × List (List ℕ)

/-- Adjacency in the graph with the edge list `es`: `u` and `v` are distinct, and `(u, v)` or
`(v, u)` is in `es`. -/
private def Edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)

private theorem edge_fin {i : HamiltonianCycleUndirectedInstance} (u v : Fin i.1) :
    Edge i.2 u.val v.val ↔ (Graph i).Adj u v := by
  simp [Edge, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]

private theorem prefix_fin {i : HamiltonianCycleUndirectedInstance} {a b c d : Fin i.1} :
    Prefix (Edge i.2) a.val b c d ↔ Prefix (Graph i).Adj a b c d := by
  simp only [Prefix, edge_fin, ne_eq, Fin.val_inj]

private theorem allowed_fin {i : HamiltonianCycleUndirectedInstance} {a b c d v : Fin i.1} :
    Allowed (Edge i.2) a.val b c d v ↔ Allowed (Graph i).Adj a b c d v := by
  simp only [Allowed, edge_fin, ne_eq, Fin.val_inj]

/-- The certificate `(S, W, R)` is valid for the instance `(n, E)` when
* `n ≥ 3`, the list `E` has no repeated entries, and every `(u, v)` in `E` satisfies `u < n` and
  `v < n`, has exactly one of `u` and `v` in `S`, and has its reversal `(v, u)` outside `E`;
* `W` consists of `n` distinct numbers below `n`, each related by `Edge E` to the next one, and the
  last one to the first one;
* for all `a`, `b`, `c`, `d` in `W` with `Prefix (Edge E) a b c d` there is a `T` in `R` with
  `d ∈ T` and `a ∉ T` that contains both or neither of `u` and `v` for every `(u, v)` in `E` such
  that `Allowed (Edge E) a b c d` holds for `u` and for `v`. -/
private def Valid (i : HamiltonianCycleUndirectedInstance) : Certificate → Prop
  | (S, W, R) =>
    (2 < i.1 ∧ i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ (e.2, e.1) ∉ i.2 ∧
      (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    (W.Nodup ∧ W.length = i.1 ∧ ∀ v ∈ W, v < i.1) ∧
    (∀ e ∈ W.zip (W.drop 1 ++ W.take 1), Edge i.2 e.1 e.2) ∧
    ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, Prefix (Edge i.2) a b c d →
      ∃ T ∈ R, d ∈ T ∧ a ∉ T ∧ ∀ e ∈ i.2, Allowed (Edge i.2) a b c d e.1 →
        Allowed (Edge i.2) a b c d e.2 → (e.1 ∈ T ↔ e.2 ∈ T)

/-! ### Polynomial time -/

open Classical in
/-- The test whether a certificate is valid for an instance is raw polynomial-time. -/
private theorem polyRaw_valid :
    PolyRaw fun z : HamiltonianCycleUndirectedInstance × Certificate =>
      decide (Valid z.1 z.2) := by
  have hz : PolyRaw fun z : HamiltonianCycleUndirectedInstance × Certificate =>
      z.2.2.1.zip (z.2.2.1.drop 1 ++ z.2.2.1.take 1) :=
    PolyRaw.comp (f := fun z : HamiltonianCycleUndirectedInstance × Certificate =>
      (z.2.2.1, z.2.2.1.drop 1 ++ z.2.2.1.take 1)) (by fun_prop) PolyRaw.zip
  have himp {p q : Prop} [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by by_cases p <;> simp [*]
  simp only [Valid, Prefix, Allowed, Edge, himp, ne_eq, ← List.dedup_eq_self, ← decide_eq_decide,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or]
  fun_prop

/-! ### Soundness -/

private theorem sound {i : HamiltonianCycleUndirectedInstance} {C : Certificate}
    (h : Valid i C) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨S, W, R⟩ := C
  obtain ⟨⟨h3, hnd, hes⟩, ⟨hW, hlen, hlt⟩, htour, hcuts⟩ := h
  lift W to List (Fin i.1) using hlt
  replace hW := hW.of_map
  rw [List.length_map] at hlen
  have hall (v : Fin i.1) : v ∈ W := by
    have h := Finset.eq_univ_of_card W.toFinset
      (by rw [List.toFinset_card_of_nodup hW, hlen, Fintype.card_fin])
    exact List.mem_toFinset.mp (h ▸ Finset.mem_univ v)
  have hmem (v : Fin i.1) : v.val ∈ W.map Fin.val := List.mem_map_of_mem (hall v)
  have hne (e) (he : e ∈ i.2) : e.1 ≠ e.2 := fun h => by
    have := (hes e he).2.2.2
    rw [h] at this
    tauto
  refine ⟨⟨⟨by omega, hnd, fun e he => ⟨(hes e he).1, (hes e he).2.1, hne e he,
    (hes e he).2.2.1⟩⟩, ?_, (cuts_iff (Graph i)).mp fun a b c d hp => ?_⟩, h3, ?_⟩
  · refine (Coloring.mk (fun v => decide (v.val ∈ S)) fun {u v} h => ?_ :
      (Graph i).Coloring Bool).colorable
    rcases ((edge_fin u v).mpr h).2 with h | h <;> have := (hes _ h).2.2.2 <;>
      simp only [ne_eq, decide_eq_decide] <;> tauto
  · obtain ⟨T, -, hd, ha, hT⟩ :=
      hcuts _ (hmem a) _ (hmem b) _ (hmem c) _ (hmem d) (prefix_fin.mpr hp)
    refine ⟨{v | v.val ∈ T}, hd, ha, fun u v hu hv huv => ?_⟩
    rw [← allowed_fin] at hu hv
    rcases ((edge_fin u v).mpr huv).2 with h | h
    · exact (hT _ h hu hv).mp
    · exact (hT _ h hv hu).mpr
  · cases W with
    | nil => simp at hlen; omega
    | cons a l =>
      have hp := List.perm_append_singleton a l
      refine IsHamiltonian.of_cyclic_list _ (a :: l ++ [a]) (by simp) (by simp)
        (List.isChain_cons_append_singleton_iff_forall₂.mpr (List.forall₂_iff_zip.mpr
          ⟨by simp, fun {u v} h => (edge_fin u v).mp (htour (u.val, v.val) ?_)⟩))
        (hp.nodup_iff.mpr hW) (fun v => hp.mem_iff.mpr (hall v)) (by simp at hlen ⊢; omega)
      have := List.mem_map_of_mem (f := Prod.map Fin.val Fin.val) h
      simpa [← List.zip_map] using this

/-! ### Completeness -/

/-- The list of the values of the elements of `A`. -/
private noncomputable def row {n : ℕ} (A : Set (Fin n)) : List ℕ :=
  open Classical in ((List.finRange n).filter (· ∈ A)).map Fin.val

private theorem mem_row {n : ℕ} {A : Set (Fin n)} {v : Fin n} : v.val ∈ row A ↔ v ∈ A := by
  simp [row, Fin.val_inj]

private theorem vertices_bound {i : HamiltonianCycleUndirectedInstance}
    (h : HamiltonianCycleUndirectedFeasible i) : i.1 ≤ 2 * i.2.length := by
  classical
  have : Nontrivial (Fin i.1) := Fin.nontrivial_iff_two_le.mpr (by have := h.1; omega)
  obtain ⟨a, p, hp⟩ := h.2 (by have := h.1; simp; omega)
  have hsub : (List.finRange i.1).map Fin.val ⊆ i.2.flatMap fun e => [e.1, e.2] := by
    intro v hv
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, hu⟩ := (degree_pos_iff_exists_adj _ v).mp
      (hp.isHamiltonian_dropLast.connected.preconnected.degree_pos_of_nontrivial v)
    rcases ((edge_fin v u).mpr hu).2 with h | h <;>
      exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
  simpa [List.length_flatMap, Nat.mul_comm] using
    (((List.nodup_finRange _).map Fin.val_injective).subperm hsub).length_le

/-- A well-formed feasible instance has a valid certificate of encoded length at most
`21 * (2 * N + 1) ^ 6`, where `N` is the length of the encoding of the instance. -/
private theorem complete {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed i)
    (hf : HamiltonianCycleUndirectedFeasible i) :
    ∃ C : Certificate, Valid i C ∧
      (bitEncode C).length ≤ 21 * (2 * (bitEncode i).length + 1) ^ 6 := by
  classical
  obtain ⟨⟨-, hnd, hes⟩, ⟨col⟩, hcyc⟩ := hw
  choose! K hK using (cuts_iff (Graph i)).mpr hcyc
  obtain ⟨a, p, hp⟩ := hf.2 (by have := hf.1; simp; omega)
  have hq := hp.isHamiltonian_dropLast
  obtain ⟨l, hl⟩ : ∃ l, p.dropLast.support = a :: l := ⟨_, (Walk.cons_tail_support _).symm⟩
  have hlen : (a :: l).length = i.1 := by
    rw [← hl, Walk.length_support, Walk.length_dropLast, hp.length_eq, Fintype.card_fin]
    have := hf.1
    omega
  have hchain := p.isChain_adj_support
  rw [← Walk.support_dropLast_concat hp.not_nil, hl,
    List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip] at hchain
  let Quad := Fin i.1 × Fin i.1 × Fin i.1 × Fin i.1
  let rows := (Finset.univ.toList : List Quad).map fun q => row (K q.1 q.2.1 q.2.2.1 q.2.2.2)
  refine ⟨(row {v | col v = 0}, (a :: l).map Fin.val, rows), ⟨⟨hf.1, hnd, fun e he => ?_⟩,
    ⟨(hl ▸ hq.isPath.support_nodup).map Fin.val_injective, by simpa using hlen, ?_⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h, h'⟩ := hes e he
    have hc := col.valid ((edge_fin ⟨e.1, h₁⟩ ⟨e.2, h₂⟩).mp ⟨h, .inl he⟩)
    refine ⟨h₁, h₂, h', ?_⟩
    rw [mem_row (v := ⟨e.1, h₁⟩), mem_row (v := ⟨e.2, h₂⟩)]
    simp only [Set.mem_ofPred_eq]
    omega
  · simp
  · intro e he
    have he : e ∈ ((a :: l).map Fin.val).zip ((l ++ [a]).map Fin.val) := by simpa using he
    rw [List.zip_map] at he
    obtain ⟨⟨u, v⟩, h, rfl⟩ := List.mem_map.mp he
    exact (edge_fin u v).mpr (hchain.2 h)
  · simp only [List.forall_mem_map]
    intro a _ b _ c _ d _ h
    obtain ⟨hd, ha, hS⟩ := hK a b c d (prefix_fin.mp h)
    refine ⟨_, List.mem_map.mpr ⟨(a, b, c, d), by simp, rfl⟩, mem_row.mpr hd,
      fun h => ha (mem_row.mp h), fun e he hu hv => ?_⟩
    obtain ⟨u, v⟩ := e
    obtain ⟨h₁, h₂, h, -⟩ := hes _ he
    lift u to Fin i.1 using h₁
    lift v to Fin i.1 using h₂
    have huv := (edge_fin u v).mp ⟨h, .inl he⟩
    rw [allowed_fin] at hu hv
    exact mem_row.trans (.trans ⟨hS u v hu hv huv, hS v u hv hu huv.symm⟩ mem_row.symm)
  · obtain ⟨t, ht⟩ : ∃ t, t = 2 * (bitEncode i).length + 1 := ⟨_, rfl⟩
    have hn : i.1 < t := by
      have := vertices_bound hf
      have := PolyRaw.length_le_encode_list i.2
      have := PolyRaw.length_encode_snd_le i
      omega
    have hbound (L : List (Fin i.1)) (hL : L.length ≤ i.1) :
        (bitEncode (L.map Fin.val)).length ≤ 3 * t ^ 2 := by
      refine (bounded_nat_list_encode_length_le _ t (by simpa using hL.trans hn.le) ?_).trans
        (by nlinarith)
      simp only [List.forall_mem_map]
      exact fun v _ => v.isLt.trans hn
    have hrow (A : Set (Fin i.1)) : (bitEncode (row A)).length ≤ 3 * t ^ 2 :=
      hbound _ ((List.length_filter_le _ _).trans (by simp))
    have hrows : (bitEncode rows).length ≤ 7 * t ^ 6 := by
      refine (PolyRaw.length_encode_list_le rows (3 * t ^ 2) fun T hT => ?_).trans ?_
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hT
        exact hrow _
      · have h : rows.length = i.1 ^ 4 := by simp [rows, Quad, pow_succ, Nat.mul_comm]
        calc
          _ ≤ t ^ 4 * (7 * t ^ 2) := Nat.mul_le_mul (h ▸ Nat.pow_le_pow_left hn.le 4) (by nlinarith)
          _ = _ := by ring
    have hS := hrow {v | col v = 0}
    have hW := hbound _ hlen.le
    have hpow : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpos : 1 ≤ t ^ 6 := Nat.one_le_pow 6 t (by omega)
    rw [← ht, PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    dsimp only
    omega

/-- **HAMILTONIAN CIRCUIT on chordal bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chordalBipartiteHamiltonianCircuit_mem_NP :
    chordalBipartiteHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  have hNN := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hN := polyCanonical_list polyCanonical_nat
  have hNN' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hN' := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (α := HamiltonianCycleUndirectedInstance) (β := Certificate)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hNN))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hNN'))
    (polyCanonical_prod hN (polyCanonical_prod hN (polyCanonical_list hN)))
    (polyDecodable_prod hN' (polyDecodable_prod hN' (polyDecodable_list hN')))
    (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i) (fun x => ?_)
    polyRaw_valid (fun i C h => sound (of_decide_eq_true h))
    (Polynomial.C 21 * (Polynomial.C 2 * Polynomial.X + 1) ^ 6) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [chordalBipartiteHamiltonianCircuitDec, h]
  · obtain ⟨C, hC, hlen⟩ := complete hw hf
    exact ⟨C, decide_eq_true hC, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit
