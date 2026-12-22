/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# Verifying a Hamiltonian circuit in a 3-connected cubic bipartite graph

The certificate gives a two-colouring and a numbered tour. Removing two vertices from the
cycle leaves at most two arcs. When both are nonempty, connectivity is equivalent to the
existence of an edge between them. Thus even the connectivity check uses only a fixed number
of nested loops over explicit lists, never a loop up to an unchecked binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open SimpleGraph
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)

/-! ### The two arcs of a punctured tour -/

variable {n : ℕ} {G : SimpleGraph (Fin n)} {f : Equiv.Perm (Fin n)}

private def Step (n i j : ℕ) : Prop := i + 1 = j ∨ (i + 1 = n ∧ j = 0)

private def Tour (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, Step n i.val j.val → G.Adj (f i) (f j)

private def Crosses (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a < b → (∃ x, a < x ∧ x < b) → (∃ y, y < a ∨ b < y) →
    ∃ x y, (a < x ∧ x < b) ∧ (y < a ∨ b < y) ∧ G.Adj (f x) (f y)

private theorem tour_iff (hn : 3 < n) : G.IsHamiltonian ↔ ∃ f, Tour G f := by
  rw [isHamiltonian_iff_cycleGraph_isContained (by simp; omega), Fintype.card_fin]
  have sub (i j : Fin n) : (j - i).val = 1 ↔ Step n i.val j.val := by
    unfold Step
    rcases lt_or_ge j i with h | h
    · rw [Fin.coe_sub_iff_lt.mpr h]
      omega
    · rw [Fin.sub_val_of_le h]
      omega
  constructor
  · rintro ⟨c⟩
    refine ⟨Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective'), ?_⟩
    exact fun i j h => c.toHom.map_rel' (cycleGraph_adj'.mpr (.inr ((sub i j).mpr h)))
  · rintro ⟨e, he⟩
    refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    intro i j h
    rcases cycleGraph_adj'.mp h with h | h
    · exact (he j i ((sub j i).mp h)).symm
    · exact he i j ((sub i j).mp h)

private theorem crosses_of_connected (hc : G.IsVertexConnected 3) : Crosses G f := by
  classical
  rintro a b hab ⟨x, hx⟩ ⟨y, hy⟩
  let S : Finset (Fin n) := {f a, f b}
  have hS : S.card < 3 := by
    unfold S
    rw [Finset.card_pair (f.injective.ne hab.ne)]
    decide
  let T := (S : Set (Fin n))ᶜ
  have valid (z : Fin n) : f z ∈ T ↔ z ≠ a ∧ z ≠ b := by simp [T, S]
  let X : T := ⟨f x, (valid x).mpr (by omega)⟩
  let Y : T := ⟨f y, (valid y).mpr (by omega)⟩
  have hr := (hc.2 S hS).preconnected X Y
  let inside (z : T) := a < f.symm z ∧ f.symm z < b
  by_contra h
  have step (u v : T) (he : (G.induce T).Adj u v) (hu : inside u) : inside v := by
    have hv := (valid (f.symm v)).mp (by simp)
    by_contra hn
    apply h
    refine ⟨f.symm u, f.symm v, hu, ?_, ?_⟩
    · unfold inside at hn
      omega
    · simpa using (induce_adj.mp he)
  have carry {u v : T} (p : (G.induce T).Walk u v) : inside u → inside v := by
    induction p with
    | nil => exact id
    | cons he _ ih => exact ih ∘ step _ _ he
  have hi := hr.elim fun p => carry p (by simpa [inside, X] using hx)
  simp only [inside, Y, Equiv.symm_apply_apply] at hi
  omega

/-- On each interval avoiding the deleted indices an edge-invariant label is constant. -/
private theorem interval_const (P : Fin n → Prop) (a b i j : Fin n)
    (step : ∀ u v : Fin n, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      Step n u.val v.val → (P u ↔ P v))
    (h : i ≤ j) (ha : a < i ∨ j < a) (hb : b < i ∨ j < b) : P i ↔ P j := by
  by_cases hij : i = j
  · rw [hij]
  let k : Fin n := ⟨j.val - 1, by omega⟩
  have hk : k.val = j.val - 1 := rfl
  exact (interval_const P a b i k step (by omega) (by omega) (by omega)).trans
    (step k j (by omega) (by omega) (by omega) (by omega) (.inl (by omega)))
termination_by j.val
decreasing_by omega

private theorem punctured (ht : Tour G f) (hc : Crosses G f) (hn : 3 < n)
    (a b : Fin n) (hab : a ≤ b) :
    (G.induce (↑({f a, f b} : Finset (Fin n)) : Set (Fin n))ᶜ).Connected := by
  classical
  let S : Finset (Fin n) := {f a, f b}
  let T := (S : Set (Fin n))ᶜ
  have valid (z : Fin n) : f z ∈ T ↔ z ≠ a ∧ z ≠ b := by simp [T, S]
  have hS : S.card < (Finset.univ : Finset (Fin n)).card := by
    have hi := Finset.card_insert_le (f a) ({f b} : Finset (Fin n))
    simp only [Finset.card_univ, Fintype.card_fin, S, Finset.card_singleton] at *
    omega
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  let : Nonempty T := ⟨⟨z, hz⟩⟩
  change (G.induce T).Connected
  refine ⟨?_⟩
  intro u v
  let P (i : Fin n) := ∃ h : f i ∈ T, (G.induce T).Reachable u ⟨f i, h⟩
  have link (i j : Fin n) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
      (he : G.Adj (f i) (f j)) : P i ↔ P j := by
    have hi := (valid i).mpr ⟨hia, hib⟩
    have hj := (valid j).mpr ⟨hja, hjb⟩
    have e : (G.induce T).Adj ⟨f i, hi⟩ ⟨f j, hj⟩ := he
    exact ⟨fun ⟨_, h⟩ => ⟨hj, h.trans e.reachable⟩, fun ⟨_, h⟩ => ⟨hi, h.trans e.symm.reachable⟩⟩
  have step (i j : Fin n) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
      (he : Step n i.val j.val) : P i ↔ P j := link i j hia hib hja hjb (ht i j he)
  have middle (i j : Fin n) (hi : a < i ∧ i < b) (hj : a < j ∧ j < b) : P i ↔ P j := by
    rcases le_total i j with h | h
    · exact interval_const P a b i j step h (by omega) (by omega)
    · exact (interval_const P a b j i step h (by omega) (by omega)).symm
  have outer (i j : Fin n) (hi : i < a ∨ b < i) (hj : j < a ∨ b < j) : P i ↔ P j := by
    wlog h : i ≤ j generalizing i j
    · exact (this j i hj hi (by omega)).symm
    by_cases h' : j < a ∨ b < i
    · exact interval_const P a b i j step h (by omega) (by omega)
    let l : Fin n := ⟨0, by omega⟩
    let r : Fin n := ⟨n - 1, by omega⟩
    have hl : l.val = 0 := rfl
    have hr : r.val = n - 1 := rfl
    exact ((interval_const P a b l i step (by omega) (by omega) (by omega)).symm.trans
      (step r l (by omega) (by omega) (by omega) (by omega) (.inr ⟨by omega, hl⟩)).symm).trans
      (interval_const P a b j r step (by omega) (by omega) (by omega)).symm
  have bridge (i j : Fin n) (hi : a < i ∧ i < b) (hj : j < a ∨ b < j) : P i ↔ P j := by
    obtain ⟨x, y, hx, hy, he⟩ := hc a b (by omega) ⟨i, hi⟩ ⟨j, hj⟩
    exact ((middle i x hi hx).trans (link x y (by omega) (by omega) (by omega) (by omega)
      he)).trans (outer y j hy hj)
  have split (w : T) : (a < f.symm w ∧ f.symm w < b) ∨ (f.symm w < a ∨ b < f.symm w) := by
    have := (valid (f.symm w)).mp (by simp)
    omega
  have eq : P (f.symm u) ↔ P (f.symm v) := by
    rcases split u with hu | hu <;> rcases split v with hv | hv
    · exact middle _ _ hu hv
    · exact bridge _ _ hu hv
    · exact (bridge _ _ hv hu).symm
    · exact outer _ _ hu hv
  have result := eq.mp (by simp [P])
  simpa [P] using result

private theorem connected_of_crosses (ht : Tour G f) (hc : Crosses G f) (hn : 3 < n) :
    G.IsVertexConnected 3 := by
  refine ⟨by simpa using hn, fun S hs => ?_⟩
  have pair (u v : Fin n) : (G.induce (↑({u, v} : Finset (Fin n)) : Set (Fin n))ᶜ).Connected := by
    obtain ⟨a, rfl⟩ := f.surjective u
    obtain ⟨b, rfl⟩ := f.surjective v
    rcases le_total a b with h | h
    · exact punctured ht hc hn a b h
    · rw [Finset.pair_comm]
      exact punctured ht hc hn b a h
  have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases this with h | h | h
  · rw [Finset.card_eq_zero.mp h, Finset.coe_empty, Set.compl_empty]
    exact G.induceUnivIso.connected_iff.mpr ((tour_iff hn).mpr ⟨f, ht⟩).connected
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h
    have hpair : ({u, u} : Finset (Fin n)) = {u} := Finset.insert_eq_of_mem (by simp)
    exact (congrArg (fun W : Finset (Fin n) => (G.induce (W : Set (Fin n))ᶜ).Connected)
      hpair).mp (pair u u)
  · obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.mp h
    exact pair u v

/-! ### The certificate, on decoded data -/

private abbrev Row := ℕ × ℕ
private abbrev Rows := List Row
private abbrev Cert := Rows × Rows

private def numbered (f : Equiv.Perm (Fin n)) : Rows := List.ofFn fun i => (i.val, (f i).val)

private def Ordered (n : ℕ) (p : Rows) : Prop :=
  List.Forall₂ (fun r s : Row => r.1 = n ∨ r.1 < s.1) ((n, 0) :: p) (p ++ [(n, 0)])

private def Permutation (n : ℕ) (p : Rows) : Prop :=
  p.length = n ∧ Ordered n p ∧ (∀ r ∈ p, r.1 < n ∧ r.2 < n) ∧
    ∀ r ∈ p, ∀ s ∈ p, r.2 = s.2 → r.1 = s.1

private def Edge (es : Rows) (r s : Row) : Prop :=
  r.2 ≠ s.2 ∧ ∃ e ∈ es, (e.1 = r.2 ∧ e.2 = s.2) ∨ (e.1 = s.2 ∧ e.2 = r.2)

private def Circuit (es p : Rows) : Prop :=
  ∀ r ∈ p, ∀ s ∈ p,
    ((r.1 < s.1 ∧ ¬ ∃ t ∈ p, r.1 < t.1 ∧ t.1 < s.1) ∨
      (s.1 = 0 ∧ ¬ ∃ t ∈ p, r.1 < t.1)) → Edge es r s

private def Chords (es p : Rows) : Prop :=
  ∀ a ∈ p, ∀ b ∈ p, a.1 < b.1 → (∃ x ∈ p, a.1 < x.1 ∧ x.1 < b.1) →
    (∃ y ∈ p, y.1 < a.1 ∨ b.1 < y.1) →
    ∃ x ∈ p, ∃ y ∈ p, (a.1 < x.1 ∧ x.1 < b.1) ∧ (y.1 < a.1 ∨ b.1 < y.1) ∧ Edge es x y

private def Cubic (es p : Rows) : Prop :=
  ∀ r ∈ p, ∃ x ∈ p, ∃ y ∈ p, ∃ z ∈ p,
    x.2 ≠ y.2 ∧ x.2 ≠ z.2 ∧ y.2 ≠ z.2 ∧
      ∀ s ∈ p, (Edge es r s ↔ s.2 = x.2 ∨ s.2 = y.2 ∨ s.2 = z.2)

private def Check (i : HamiltonianCycleUndirectedInstance) (c : Cert) : Prop :=
  3 < i.1 ∧ GraphColoring.Verification.ok i.1 2 i.2 c.1 = true ∧
    Permutation i.1 c.2 ∧ Circuit i.2 c.2 ∧ Chords i.2 c.2 ∧ Cubic i.2 c.2

private theorem ordered_iff {p : Rows} (hb : ∀ r ∈ p, r.1 < n ∧ r.2 < n) :
    Ordered n p ↔ (p.map Prod.fst).Pairwise (· < ·) := by
  have rel (r s : Row) (hr : r ∈ p) : (r.1 = n ∨ r.1 < s.1) ↔ r.1 < s.1 := by
    have := (hb r hr).1
    omega
  rw [Ordered, ← List.isChain_cons_append_singleton_iff_forall₂]
  have iff : ((n, 0) :: p ++ [(n, 0)]).IsChain (fun r s : Row => r.1 = n ∨ r.1 < s.1) ↔
      ((p ++ [(n, 0)]).map Prod.fst).IsChain (· < ·) := by
    rw [List.isChain_map]
    cases p with
    | nil => simp
    | cons r p =>
      simp only [List.cons_append, List.isChain_cons_cons, true_or, true_and]
      clear hb
      induction p generalizing r with
      | nil => simp [rel r (n, 0) (by simp)]
      | cons s p ih =>
        rw [List.cons_append, List.isChain_cons_cons, List.isChain_cons_cons, rel r s (by simp)]
        exact and_congr_right' (ih s (fun u v hu => rel u v (by simp [hu])))
  rw [iff, List.isChain_iff_pairwise, List.map_append, List.pairwise_append]
  simp only [List.map_singleton, List.pairwise_singleton, true_and, List.forall_mem_map,
    List.mem_singleton, forall_eq]
  exact and_iff_left (fun r hr => (hb r hr).1)

private theorem perm_iff {p : Rows} :
    Permutation n p ↔ ∃ e : Equiv.Perm (Fin n), p = numbered e := by
  constructor
  · rintro ⟨hl, ho, hb, hi⟩
    have hp := (ordered_iff hb).mp ho
    have hsub : p.map Prod.fst ⊆ List.range n := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hb r hr).1
    have heq := List.Perm.eq_of_pairwise' hp List.pairwise_lt_range
      ((List.subperm_of_subset (hp.imp ne_of_lt) hsub).perm_of_length_le (by simp [hl]))
    let row (i : Fin n) := p[i.val]'(by omega)
    have hr (i : Fin n) : row i ∈ p := List.getElem_mem _
    have key (i : Fin n) : (row i).1 = i.val := by
      have h : i.val < (p.map Prod.fst).length := by simp [hl]
      simpa [row] using List.getElem_of_eq heq h
    let g (i : Fin n) : Fin n := ⟨(row i).2, (hb _ (hr i)).2⟩
    have inj : Function.Injective g := by
      intro i j h
      exact Fin.ext ((key i).symm.trans ((hi _ (hr i) _ (hr j) (congrArg Fin.val h)).trans (key j)))
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), ?_⟩
    refine List.ext_get (by simp [numbered, hl]) fun i h _ => ?_
    simp only [numbered, List.get_eq_getElem, List.getElem_ofFn]
    exact Prod.ext (key ⟨i, by omega⟩) rfl
  · rintro ⟨e, rfl⟩
    have hb : ∀ r ∈ numbered e, r.1 < n ∧ r.2 < n := by
      simp [numbered]
    refine ⟨by simp [numbered], (ordered_iff hb).mpr ?_, hb, ?_⟩
    · have h : (numbered e).map Prod.fst = List.range n := by
        apply List.ext_get (by simp [numbered])
        simp [numbered]
      rw [h]
      exact List.pairwise_lt_range
    · simp [numbered, ← Fin.ext_iff]

private theorem ex_row {P : Row → Prop} :
    (∃ r ∈ numbered f, P r) ↔ ∃ i : Fin n, P (i.val, (f i).val) := by
  simp [numbered, List.mem_ofFn]

private theorem all_rows {P : Row → Prop} :
    (∀ r ∈ numbered f, P r) ↔ ∀ i : Fin n, P (i.val, (f i).val) :=
  List.forall_mem_ofFn_iff

variable {es : Rows}

private theorem edge_iff {i j : Fin n} {a b : ℕ} :
    Edge es (a, i.val) (b, j.val) ↔ (Graph (n, es)).Adj i j := by
  simp only [Edge, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨hne, ⟨u, v⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne, .inl he⟩
    · exact ⟨hne, .inr he⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, _, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, _, h, .inr ⟨rfl, rfl⟩⟩

private theorem circuit_iff : Circuit es (numbered f) ↔ Tour (Graph (n, es)) f := by
  simp only [Circuit, all_rows, ex_row, edge_iff, Tour]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_left ?_
  unfold Step
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · left
      by_contra hn
      exact h' ⟨⟨i.val + 1, by omega⟩, by simp; omega⟩
    · right
      refine ⟨?_, h⟩
      by_contra hn
      exact h' ⟨⟨i.val + 1, by omega⟩, by simp⟩
  · rintro (h | ⟨h, h'⟩)
    · exact .inl ⟨by omega, fun ⟨_, h₁, h₂⟩ => by omega⟩
    · exact .inr ⟨h', fun ⟨_, h₁⟩ => by omega⟩

private theorem chords_iff : Chords es (numbered f) ↔ Crosses (Graph (n, es)) f := by
  simp only [Chords, all_rows, ex_row, edge_iff, Crosses, Fin.lt_def]

open Classical in
private theorem cubic_iff : Cubic es (numbered f) ↔ (Graph (n, es)).IsRegularOfDegree 3 := by
  simp only [Cubic, all_rows, ex_row, edge_iff, ← Fin.ext_iff, IsRegularOfDegree,
    ← card_neighborFinset_eq_degree, Finset.card_eq_three, Finset.ext_iff,
    mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  conv_rhs => rw [f.surjective.forall]
  refine forall_congr' fun r => ?_
  conv_rhs => rw [f.surjective.exists]
  refine exists_congr fun x => ?_
  conv_rhs => rw [f.surjective.exists]
  refine exists_congr fun y => ?_
  conv_rhs => rw [f.surjective.exists]
  refine exists_congr fun z => ?_
  simp only [ne_eq, ← Fin.ext_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
  conv_rhs => rw [f.surjective.forall]

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private theorem check_sound {i : HamiltonianCycleUndirectedInstance} {c : Cert} (h : Check i c) :
    WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨cs, p⟩ := c
  obtain ⟨hn, hcol, hp, ht, hc, hr⟩ := h
  change 3 < n at hn
  obtain ⟨hw, hb⟩ := GraphColoring.Verification.sound hcol
  obtain ⟨e, rfl⟩ := perm_iff.mp hp
  have tour := circuit_iff.mp ht
  exact ⟨⟨⟨by omega, hw⟩, connected_of_crosses tour (chords_iff.mp hc) hn, cubic_iff.mp hr, hb⟩,
    by omega, (tour_iff hn).mpr ⟨e, tour⟩⟩

/-- Every vertex occurs as an endpoint, so the binary order cannot dwarf the edge list. -/
private theorem order_bound (hn : 3 < n) (ht : Tour (Graph (n, es)) f) : n ≤ 2 * es.length := by
  have cover : List.range n ⊆ es.map Prod.fst ++ es.map Prod.snd := by
    intro v hv
    obtain ⟨i, hi⟩ := f.surjective ⟨v, List.mem_range.mp hv⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin n, Step n i.val j.val := by
      by_cases h : i.val + 1 < n
      · exact ⟨⟨_, h⟩, .inl rfl⟩
      · exact ⟨⟨0, by omega⟩, .inr ⟨by omega, rfl⟩⟩
    have he := ht i j hj
    rw [hi] at he
    change _ ∧ ((v, (f j).val) ∈ es ∨ ((f j).val, v) ∈ es) at he
    rcases he.2 with h | h
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, h, rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, h, rfl⟩))
  simpa [two_mul] using (List.subperm_of_subset List.nodup_range cover).length_le

private theorem check_complete {x : List Bool} {i : HamiltonianCycleUndirectedInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : HamiltonianCycleUndirectedFeasible i) :
    ∃ c : Cert, Check i c ∧ (bitEncode c).length ≤ 60 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es⟩ := i
  obtain ⟨⟨-, he⟩, hc, hr, hb⟩ := hw
  have hn : 3 < n := by simpa using hc.card_gt
  obtain ⟨cs, hcs, hl, hbcs⟩ := GraphColoring.Verification.complete (n := n) (es := es)
    (K := 2) he hb
  obtain ⟨e, ht⟩ := (tour_iff (G := Graph (n, es)) hn).mp hf.2
  refine ⟨(cs, numbered e), ⟨hn, hcs, perm_iff.mpr ⟨e, rfl⟩, circuit_iff.mpr ht,
    chords_iff.mpr (crosses_of_connected hc), cubic_iff.mpr hr⟩, ?_⟩
  have hlen := decoded_snd_list_length_le hx
  have horder := order_bound hn ht
  have h₁ := GraphColoring.Verification.witness_length_le cs (2 * es.length) hbcs
  have h₂ := GraphColoring.Verification.witness_length_le (numbered e) n (by simp [numbered])
  rw [hl] at h₁
  rw [show (numbered e).length = n by simp [numbered]] at h₂
  change (delimit (bitEncode cs) ++ bitEncode (numbered e)).length ≤ _
  rw [List.length_append, length_delimit]
  have : n ≤ 2 * x.length := by omega
  nlinarith [Nat.mul_self_le_mul_self hlen, Nat.mul_self_le_mul_self this]

/-! ### Compiling bounded tests to frame loops

A field carries a raw string decoding to the indicated value; it need not be canonical.
A test need only be correct when its environment decodes, but its machine must run in
polynomial time on *all* bit strings. A nested loop extends the environment with one row.
-/

open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

section Tests

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (v : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (v a)

private def Tests (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ P a)

private theorem Reads.input : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Reads.left {v : A → B × C} (h : Reads v) : Reads (fun a => (v a).1) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a hs => (decode_pair_fields (h s a hs)).1⟩

private theorem Reads.right {v : A → B × C} (h : Reads v) : Reads (fun a => (v a).2) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a hs => (decode_pair_fields (h s a hs)).2⟩

private theorem Reads.weaken {v : A → B} (h : Reads v) : Reads (fun a : A × Row => v a.1) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun s a hs => h _ _ (decode_pair_fields hs).1⟩

private theorem Reads.lt {v w : A → ℕ} (hv : Reads v) (hw : Reads w) :
    Tests (fun a => v a < w a) := by
  obtain ⟨g, hg, hv⟩ := hv
  obtain ⟨k, hk, hw⟩ := hw
  refine ⟨_, polyNatLt hg hk, fun s a hs => ?_⟩
  simp only [Option.some.inj (hv s a hs), Option.some.inj (hw s a hs), decide_eq_true_eq]

private theorem Reads.eq {v w : A → ℕ} (hv : Reads v) (hw : Reads w) :
    Tests (fun a => v a = w a) := by
  obtain ⟨g, hg, hv⟩ := hv
  obtain ⟨k, hk, hw⟩ := hw
  refine ⟨_, polyNatEq hg hk, fun s a hs => ?_⟩
  simp only [Option.some.inj (hv s a hs), Option.some.inj (hw s a hs), decide_eq_true_eq]

variable {P Q : A → Prop}

private theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨g, hg, hp⟩ := hp
  obtain ⟨k, hk, hq⟩ := hq
  refine ⟨_, combine Bool.and hg hk, fun s a hs => ?_⟩
  rw [Bool.and_eq_true, hp s a hs, hq s a hs]

private theorem Tests.not (hp : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨g, hg, hp⟩ := hp
  refine ⟨_, polyNotB hg, fun s a hs => ?_⟩
  simp [← hp s a hs]

private theorem Tests.or (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∨ Q a) := by
  obtain ⟨g, hg, hp⟩ := hp
  obtain ⟨k, hk, hq⟩ := hq
  refine ⟨_, combine Bool.or hg hk, fun s a hs => ?_⟩
  rw [Bool.or_eq_true, hp s a hs, hq s a hs]

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [← imp_iff_not_or] using hp.not.or hq

private theorem Tests.iff (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ↔ Q a) := by
  simpa only [iff_iff_implies_and_implies] using (hp.imp hq).and (hq.imp hp)

private theorem pair_decode {s t : Bits} {a : A} {b : B}
    (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [hs, ht]

private theorem Reads.all {xs : A → Rows} {p : A → Row → Prop} (hx : Reads xs)
    (hp : Tests (fun a : A × Row => p a.1 a.2)) : Tests (fun a => ∀ r ∈ xs a, p a r) := by
  classical
  obtain ⟨g, hg, hx⟩ := hx
  obtain ⟨k, hk, hp⟩ := hp
  let loop (s t : Bits) := k (delimit s ++ t)
  have hl : IsPolyTime (fun s => loop (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hk
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAllF (P := loop) hl hi hg, fun s a hs => ?_⟩
  rw [allF_decode (Q := fun r => decide (p a r)) (hx s a hs) (fun t r ht => ?_),
    List.all_eq_true]
  · simp
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hp _ _ (pair_decode hs ht)

private theorem Reads.someRow {xs : A → Rows} {p : A → Row → Prop} (hx : Reads xs)
    (hp : Tests (fun a : A × Row => p a.1 a.2)) : Tests (fun a => ∃ r ∈ xs a, p a r) := by
  simpa only [not_forall, exists_prop, not_not] using (hx.all (p := fun a r => ¬p a r) hp.not).not

private theorem Reads.count {m : A → ℕ} {p : A → Rows} (hm : Reads m) (hp : Reads p) :
    Tests (fun a => (p a).length = m a) := by
  obtain ⟨g, hg, hm⟩ := hm
  obtain ⟨k, hk, hp⟩ := hp
  refine ⟨_, polyFrameCountEq hg hk, fun s a hs => ?_⟩
  rw [frameCountEq_decode (hp s a hs), Option.some.inj (hm s a hs), decide_eq_true_eq]

/-- The two lists for the lockstep comparison are obtained by adding the same delimiter-framed
row on opposite ends; the original row encodings need not be canonical. -/
private theorem bookends {p : Rows} {r : Row} {xs t : Bits}
    (hx : bitDecode xs = some p) (ht : bitDecode t = some r) :
    bitDecode (delimit t ++ xs) = some (r :: p) ∧
      bitDecode (xs ++ delimit t) = some (p ++ [r]) := by
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hx
  have dec (u : List Bits) (l : Rows) (h : List.Forall₂ (fun b a => bitDecode b = some a) u l) :
      bitDecode (u.map delimit).flatten = some l := by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr h
  rw [blocks_decode_sound hb]
  have h := List.mapM_eq_some_iff_forall₂.mp hd
  constructor
  · exact dec (t :: bs) _ (.cons ht h)
  · simpa using dec (bs ++ [t]) _ (List.rel_append h (.cons ht .nil))

private theorem Reads.ordered {m : A → ℕ} {p : A → Rows} (hm : Reads m) (hp : Reads p) :
    Tests (fun a => Ordered (m a) (p a)) := by
  obtain ⟨g, hg, hm⟩ := hm
  obtain ⟨k, hk, hp⟩ := hp
  let cmp (d x y : Bits) := decide (decodeNat (firstFrame x) = decodeNat d) ||
    decide (decodeNat (firstFrame x) < decodeNat (firstFrame y))
  have hcmp : IsPolyTime (fun s => cmp (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) := by
    have hx := (polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame
    exact combine Bool.or (polyNatEq hx polyFirstFrame)
      (polyNatLt hx ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))
  have hd := polyPack hg (polyConst (bitEncode (0 : ℕ)))
  refine ⟨_, polyAll2 (P := cmp) hcmp hg (polyPack hd hk) (polyAppend hk (hd.comp polyDelimit)),
    fun s a hs => ?_⟩
  obtain ⟨h₁, h₂⟩ := bookends (hp s a hs) (pair_decode (hm s a hs) (bitDecode_bitEncode (0 : ℕ)))
  dsimp only [Function.comp_apply]
  rw [all2_decode (Q := fun r t : Row => decide (r.1 = m a ∨ r.1 < t.1)) h₁ h₂
    (fun x y r t hx hy => ?_), Ordered, List.forall₂_iff_zip]
  · simp [List.all_eq_true]
  · simp only [cmp, Option.some.inj (decode_pair_fields hx).1,
      Option.some.inj (decode_pair_fields hy).1, Option.some.inj (hm s a hs), Bool.decide_or]

private theorem Reads.colours {m : A → ℕ} {es cs : A → Rows} (hm : Reads m) (he : Reads es)
    (hc : Reads cs) :
    Tests (fun a => GraphColoring.Verification.ok (m a) 2 (es a) (cs a) = true) := by
  obtain ⟨g, hg, hm⟩ := hm
  obtain ⟨k, hk, he⟩ := he
  obtain ⟨l, hl, hc⟩ := hc
  have h := polyPair (polyPack hg (polyPack hk (polyConst (bitEncode (2 : ℕ))))) hl
  refine ⟨_, h.comp GraphColoring.Verification.isPolyTime_gcCheck, fun s a hs => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck,
    pair_decode (hm s a hs) (pair_decode (he s a hs) (bitDecode_bitEncode (2 : ℕ))), hc s a hs]

private theorem Reads.edge {es : A → Rows} {r t : A → Row} (he : Reads es) (hr : Reads r)
    (ht : Reads t) : Tests (fun a => Edge (es a) (r a) (t a)) := by
  unfold Edge
  refine (hr.right.eq ht.right).not.and ?_
  apply he.someRow
  have e : Reads (fun a : A × Row => a.2) := Reads.input.right
  exact ((e.left.eq hr.weaken.right).and (e.right.eq ht.weaken.right)).or
    ((e.left.eq ht.weaken.right).and (e.right.eq hr.weaken.right))

private theorem Reads.permutation {m : A → ℕ} {p : A → Rows} (hm : Reads m) (hp : Reads p) :
    Tests (fun a => Permutation (m a) (p a)) := by
  unfold Permutation
  refine (hm.count hp).and ((hm.ordered hp).and (Tests.and ?_ ?_))
  · apply hp.all
    have r : Reads (fun a : A × Row => a.2) := Reads.input.right
    exact (r.left.lt hm.weaken).and (r.right.lt hm.weaken)
  · apply hp.all
    apply hp.weaken.all
    have x : Reads (fun a : (A × Row) × Row => a.1.2) := Reads.input.left.right
    have y : Reads (fun a : (A × Row) × Row => a.2) := Reads.input.right
    exact (x.right.eq y.right).imp (x.left.eq y.left)

variable {edges p : A → Rows}

private theorem Reads.circuit (he : Reads edges) (hp : Reads p) :
    Tests (fun a => Circuit (edges a) (p a)) := by
  unfold Circuit
  apply hp.all
  apply hp.weaken.all
  have r : Reads (fun a : (A × Row) × Row => a.1.2) := Reads.input.left.right
  have s : Reads (fun a : (A × Row) × Row => a.2) := Reads.input.right
  have t : Reads (fun a : ((A × Row) × Row) × Row => a.2) := Reads.input.right
  refine Tests.imp (Tests.or ((r.left.lt s.left).and (Tests.not ?_))
    ((s.left.eq (Reads.const 0)).and (Tests.not ?_))) (he.weaken.weaken.edge r s)
  · apply hp.weaken.weaken.someRow
    exact (r.weaken.left.lt t.left).and (t.left.lt s.weaken.left)
  · apply hp.weaken.weaken.someRow
    exact r.weaken.left.lt t.left

private theorem Reads.chords (he : Reads edges) (hp : Reads p) :
    Tests (fun a => Chords (edges a) (p a)) := by
  unfold Chords
  apply hp.all
  apply hp.weaken.all
  have i : Reads (fun a : (A × Row) × Row => a.1.2.1) := Reads.input.left.right.left
  have j : Reads (fun a : (A × Row) × Row => a.2.1) := Reads.input.right.left
  have x : Reads (fun a : ((A × Row) × Row) × Row => a.2) := Reads.input.right
  have y : Reads (fun a : (((A × Row) × Row) × Row) × Row => a.2) := Reads.input.right
  refine (i.lt j).imp (Tests.imp ?_ (Tests.imp ?_ ?_))
  · apply hp.weaken.weaken.someRow
    exact (i.weaken.lt x.left).and (x.left.lt j.weaken)
  · apply hp.weaken.weaken.someRow
    exact (x.left.lt i.weaken).or (j.weaken.lt x.left)
  · apply hp.weaken.weaken.someRow
    apply hp.weaken.weaken.weaken.someRow
    exact ((i.weaken.weaken.lt x.weaken.left).and (x.weaken.left.lt j.weaken.weaken)).and
      (((y.left.lt i.weaken.weaken).or (j.weaken.weaken.lt y.left)).and
        (he.weaken.weaken.weaken.weaken.edge x.weaken y))

private theorem Reads.cubic (he : Reads edges) (hp : Reads p) :
    Tests (fun a => Cubic (edges a) (p a)) := by
  unfold Cubic
  apply hp.all
  apply hp.weaken.someRow
  apply hp.weaken.weaken.someRow
  apply hp.weaken.weaken.weaken.someRow
  have r : Reads (fun a : A × Row => a.2) := Reads.input.right
  have x : Reads (fun a : (A × Row) × Row => a.2.2) := Reads.input.right.right
  have y : Reads (fun a : ((A × Row) × Row) × Row => a.2.2) := Reads.input.right.right
  have z : Reads (fun a : (((A × Row) × Row) × Row) × Row => a.2.2) := Reads.input.right.right
  have s : Reads (fun a : ((((A × Row) × Row) × Row) × Row) × Row => a.2) := Reads.input.right
  refine (x.weaken.weaken.eq y.weaken).not.and ((x.weaken.weaken.eq z).not.and
    ((y.weaken.eq z).not.and ?_))
  apply hp.weaken.weaken.weaken.weaken.all
  exact (he.weaken.weaken.weaken.weaken.weaken.edge r.weaken.weaken.weaken.weaken s).iff
    ((s.right.eq x.weaken.weaken.weaken).or
      ((s.right.eq y.weaken.weaken).or (s.right.eq z.weaken)))

end Tests

private theorem tests_check : Tests (fun a : HamiltonianCycleUndirectedInstance × Cert =>
    Check a.1 a.2) := by
  have h : Reads (fun a : HamiltonianCycleUndirectedInstance × Cert => a) := Reads.input
  have m := h.left.left
  have e := h.left.right
  have p := h.right.right
  exact ((Reads.const 3).lt m).and ((m.colours e h.right.left).and
    ((m.permutation p).and ((e.circuit p).and ((e.chords p).and (e.cubic p)))))

/-- **HAMILTONIAN CIRCUIT on 3-connected cubic bipartite graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitThreeConnectedCubicBipartite_mem_NP :
    hamiltonianCircuitThreeConnectedCubicBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨test, ht, spec⟩ := tests_check
  let run (s : Bits) := (bitDecode (α := HamiltonianCycleUndirectedInstance × Cert) s).isSome &&
    test s
  let verify (q : Bits × Bits) := run (delimit q.1 ++ q.2)
  have poly : IsPolyTime verify := by
    have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have data := polyDecodable_prod (polyDecodable_prod polyDecodable_nat rows)
      (polyDecodable_prod rows rows)
    have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
    have pack := polyPack (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe)
    refine polyFromRaw (combine Bool.and (data _ pack) (pack.comp ht)) ?_
    rintro ⟨x, w⟩
    have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, verify, run]
  have accepted (x w : Bits) : verify (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
    unfold verify run
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some]
    cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
    | none => simp
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp
      | some c => simpa using spec _ _ (pair_decode hx hw)
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verify, poly, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitThreeConnectedCubicBipartiteDec, hx, accepted]
  | some i =>
    simp only [hamiltonianCircuitThreeConnectedCubicBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl,
        (accepted _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨j, c, hj, -, hc⟩ := (accepted _ _).mp hv
      have := Option.some.inj (hj.symm.trans hx)
      subst j
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
