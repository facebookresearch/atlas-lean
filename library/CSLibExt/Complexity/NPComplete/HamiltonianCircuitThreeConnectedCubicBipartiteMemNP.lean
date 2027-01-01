/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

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

private theorem ordered_iff_chain {p : Rows} (hb : ∀ r ∈ p, r.1 < n ∧ r.2 < n) :
    Ordered n p ↔ ((p ++ [(n, 0)]).map Prod.fst).IsChain (· < ·) := by
  have rel (r s : Row) (hr : r ∈ p) : (r.1 = n ∨ r.1 < s.1) ↔ r.1 < s.1 := by
    have := (hb r hr).1
    omega
  rw [Ordered, ← List.isChain_cons_append_singleton_iff_forall₂, List.isChain_map]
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

private theorem ordered_iff {p : Rows} (hb : ∀ r ∈ p, r.1 < n ∧ r.2 < n) :
    Ordered n p ↔ (p.map Prod.fst).Pairwise (· < ·) := by
  rw [ordered_iff_chain hb, List.isChain_iff_pairwise, List.map_append, List.pairwise_append]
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

open FrameLoop StreamScan DecodedInputTests

section Tests

variable {A : Type} [BitstringEncoding A]

private theorem Checks.colours {m : A → ℕ} {es cs : A → Rows} (hm : Reads m) (he : Reads es)
    (hc : Reads cs) :
    Checks (fun a => GraphColoring.Verification.ok (m a) 2 (es a) (cs a) = true) := by
  obtain ⟨_, hi, ei⟩ := hm.pair (he.pair (Reads.const (2 : ℕ)))
  obtain ⟨_, hw, ew⟩ := hc
  refine ⟨_, (polyPair hi hw).comp GraphColoring.Verification.isPolyTime_gcCheck, fun h => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, ei h, ew h]

private theorem Checks.tourEdge {es : A → Rows} {r t : A → Row} (he : Reads es) (hr : Reads r)
    (ht : Reads t) : Checks (fun a => Edge (es a) (r a) (t a)) := by
  simpa [Edge, joins, ← Prod.ext_iff, and_or_left, exists_or] using Checks.joins he hr.snd ht.snd

private theorem Checks.permutation {m : A → ℕ} {p : A → Rows} (hm : Reads m) (hp : Reads p) :
    Checks (fun a => Permutation (m a) (p a)) := by
  unfold Permutation
  apply Checks.and (Checks.lengthEq hp hm)
  have hb : Checks (fun a => ∀ r ∈ p a, r.1 < m a ∧ r.2 < m a) := by
    apply Checks.all hp
    exact (Checks.lt Reads.self.snd.fst hm.lift).and (Checks.lt Reads.self.snd.snd hm.lift)
  -- The shared order check rejects the empty list. Otherwise the endpoint bounds
  -- rule out the sentinel among the rows, so it suffices to compare successive keys.
  have ho := (Checks.lengthEq hp (Reads.const 0)).or (Checks.ordered (d := (0 : ℕ)) hp hm)
  simp only [← and_assoc]
  apply Checks.and
  · convert ho.and hb using 1
    funext a
    apply propext
    refine and_congr_left fun h => ?_
    rw [ordered_iff_chain h, List.isChain_map]
    cases p a with
    | nil => simp
    | cons r l =>
      rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
      simp only [List.length_cons, Nat.succ_ne_zero, false_or]
      change _ ↔ (_ && _) = true
      simp
  · apply Checks.all hp
    apply Checks.all hp.lift
    exact (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd).imp
      (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst)

variable {edges p : A → Rows}

private theorem Checks.circuit (he : Reads edges) (hp : Reads p) :
    Checks (fun a => Circuit (edges a) (p a)) := by
  unfold Circuit
  apply Checks.all hp
  apply Checks.all hp.lift
  have r : Reads (fun a : (A × Row) × Row => a.1.2) := Reads.self.fst.snd
  have s : Reads (fun a : (A × Row) × Row => a.2) := Reads.self.snd
  have t : Reads (fun a : ((A × Row) × Row) × Row => a.2) := Reads.self.snd
  refine Checks.imp (Checks.or ((Checks.lt r.fst s.fst).and (Checks.not ?_))
    ((Checks.eq s.fst (Reads.const 0)).and (Checks.not ?_))) (Checks.tourEdge he.lift.lift r s)
  · apply Checks.any hp.lift.lift
    exact (Checks.lt r.fst.lift t.fst).and (Checks.lt t.fst s.fst.lift)
  · apply Checks.any hp.lift.lift
    exact Checks.lt r.fst.lift t.fst

private theorem Checks.chords (he : Reads edges) (hp : Reads p) :
    Checks (fun a => Chords (edges a) (p a)) := by
  unfold Chords
  apply Checks.all hp
  apply Checks.all hp.lift
  have i : Reads (fun a : (A × Row) × Row => a.1.2.1) := Reads.self.fst.snd.fst
  have j : Reads (fun a : (A × Row) × Row => a.2.1) := Reads.self.snd.fst
  have x : Reads (fun a : ((A × Row) × Row) × Row => a.2) := Reads.self.snd
  have y : Reads (fun a : (((A × Row) × Row) × Row) × Row => a.2) := Reads.self.snd
  refine (Checks.lt i j).imp (Checks.imp ?_ (Checks.imp ?_ ?_))
  · apply Checks.any hp.lift.lift
    exact (Checks.lt i.lift x.fst).and (Checks.lt x.fst j.lift)
  · apply Checks.any hp.lift.lift
    exact (Checks.lt x.fst i.lift).or (Checks.lt j.lift x.fst)
  · apply Checks.any hp.lift.lift
    apply Checks.any hp.lift.lift.lift
    exact ((Checks.lt i.lift.lift x.fst.lift).and (Checks.lt x.fst.lift j.lift.lift)).and
      (((Checks.lt y.fst i.lift.lift).or (Checks.lt j.lift.lift y.fst)).and
        (Checks.tourEdge he.lift.lift.lift.lift x.lift y))

private theorem Checks.cubic (he : Reads edges) (hp : Reads p) :
    Checks (fun a => Cubic (edges a) (p a)) := by
  unfold Cubic
  apply Checks.all hp
  apply Checks.any hp.lift
  apply Checks.any hp.lift.lift
  apply Checks.any hp.lift.lift.lift
  have r : Reads (fun a : A × Row => a.2) := Reads.self.snd
  have x : Reads (fun a : (A × Row) × Row => a.2.2) := Reads.self.snd.snd
  have y : Reads (fun a : ((A × Row) × Row) × Row => a.2.2) := Reads.self.snd.snd
  have z : Reads (fun a : (((A × Row) × Row) × Row) × Row => a.2.2) := Reads.self.snd.snd
  have s : Reads (fun a : ((((A × Row) × Row) × Row) × Row) × Row => a.2) := Reads.self.snd
  apply Checks.and (Checks.eq x.lift.lift y.lift).not
  apply Checks.and (Checks.eq x.lift.lift z).not
  apply Checks.and (Checks.eq y.lift z).not
  apply Checks.all hp.lift.lift.lift.lift
  have edge := Checks.tourEdge he.lift.lift.lift.lift.lift r.lift.lift.lift.lift s
  have neighbour := (Checks.eq s.snd x.lift.lift.lift).or
    ((Checks.eq s.snd y.lift.lift).or (Checks.eq s.snd z.lift))
  simpa only [iff_iff_implies_and_implies] using (edge.imp neighbour).and (neighbour.imp edge)

end Tests

private theorem tests_check : Checks (fun a : HamiltonianCycleUndirectedInstance × Cert =>
    Check a.1 a.2) := by
  have h := Reads.self (α := HamiltonianCycleUndirectedInstance × Cert)
  have m := h.fst.fst
  have e := h.fst.snd
  have p := h.snd.snd
  exact (Checks.lt (Reads.const 3) m).and <| (Checks.colours m e h.snd.fst).and <|
    (Checks.permutation m p).and <| (Checks.circuit e p).and <|
    (Checks.chords e p).and (Checks.cubic e p)

/-- **HAMILTONIAN CIRCUIT on 3-connected cubic bipartite graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitThreeConnectedCubicBipartite_mem_NP :
    hamiltonianCircuitThreeConnectedCubicBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input := polyDecodable_prod polyDecodable_nat rows
  have cert := polyDecodable_prod rows rows
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (check := Check) input cert (Polynomial.C 60 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    tests_check (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCircuitThreeConnectedCubicBipartiteDec, hx]
  · obtain ⟨c, hc, hl⟩ := check_complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
