/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuitDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7 belongs to NP

This module proves `locallyConnectedHamiltonianCircuit_mem_NP`. A yes-instance has a certificate
listing all vertices in cyclic order. The verifier checks that the list is a permutation of the
vertices and uses it to enumerate them instead of expanding the binary vertex count. For each
vertex it filters the list for neighbors, checks that there are one to seven of them, and tests
each pair for a walk of length at most six inside the neighborhood.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

private abbrev Edges := List (ℕ × ℕ)

private def adjacent (es : Edges) (a b : ℕ) : Bool :=
  !decide (a = b) && (decide ((a, b) ∈ es) || decide ((b, a) ∈ es))

-- The list of possible intermediate vertices is the neighborhood itself.
private def walkWithin (es : Edges) (ns : List ℕ) (z : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (a = z)
  | k + 1, a => decide (a = z) || ns.any fun b => adjacent es a b && walkWithin es ns z k b

private def testCenter (es : Edges) (vs : List ℕ) (c : ℕ) : Bool :=
  let ns := vs.filter (adjacent es c)
  decide (0 < ns.length) && decide (ns.length < 8) &&
    ns.all fun a => ns.all fun b => walkWithin es ns b 6 a

private def enumerates (n : ℕ) (vs : List ℕ) : Bool :=
  decide (vs.dedup = vs) && decide (vs.length = n) && vs.all fun v => decide (v < n)

private def cycle (es : Edges) (vs : List ℕ) : Bool :=
  ListChecks.chainTo (adjacent es) vs (vs.headD 0)

private def check (z : (ℕ × Edges) × List ℕ) : Bool :=
  let n := z.1.1
  let es := z.1.2
  let vs := z.2
  decide (2 < n) && decide (es.dedup = es) &&
    (es.all fun e => decide (e.1 < n) && decide (e.2 < n) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ es)) &&
    enumerates n vs && cycle es vs && vs.all (testCenter es vs)

-- The depth is fixed, independently of the input and certificate.
private theorem polyWalkWithin (k : ℕ) {α : Type} [BitstringEncoding α]
    {es : α → Edges} {ns : α → List ℕ} {z a : α → ℕ}
    (he : PolyRaw es) (hn : PolyRaw ns) (hz : PolyRaw z) (ha : PolyRaw a) :
    PolyRaw (fun p => walkWithin (es p) (ns p) (z p) k (a p)) := by
  induction k generalizing α with
  | zero => simp only [walkWithin]; fun_prop
  | succ k ih =>
    simp only [walkWithin]
    apply PolyRaw.or_comp (by fun_prop)
    apply PolyRaw.any_comp hn
    apply PolyRaw.and_comp
    · unfold adjacent; fun_prop
    · apply ih <;> fun_prop

attribute [local fun_prop] polyWalkWithin PolyRaw.zip PolyRaw.tail

private theorem polyCheck : PolyRaw check := by
  unfold check enumerates cycle testCenter
  simp only [ListChecks.chainTo_def]
  unfold adjacent
  fun_prop

private theorem enumerates_iff {n : ℕ} {vs : List ℕ} :
    enumerates n vs = true ↔ vs.Perm (List.range n) := by
  simp only [enumerates, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true]
  refine ⟨fun ⟨⟨hd, hl⟩, hb⟩ => ?_, fun hp => ?_⟩
  · apply (List.subperm_of_subset hd (fun v h => List.mem_range.2 (hb v h))).perm_of_length_le
    simp [hl]
  · exact ⟨⟨hp.nodup_iff.2 List.nodup_range, by simpa using hp.length_eq⟩,
      fun v h => List.mem_range.1 (hp.mem_iff.1 h)⟩

private theorem check_iff {n : ℕ} {es : Edges} {vs : List ℕ} :
    check ((n, es), vs) = true ↔
      3 ≤ n ∧ es.Nodup ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
      vs.Perm (List.range n) ∧ cycle es vs = true ∧ vs.all (testCenter es vs) = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true, enumerates_iff, and_assoc]
  rfl

-- Interpret the bounded search on a list of labels of the vertices of a graph.
private theorem walkWithin_iff {V : Type} {G : SimpleGraph V} {f : V → ℕ} {es : Edges}
    {ns : List ℕ} (hf : Function.Injective f) (hm : ∀ i, i ∈ ns ↔ ∃ v, f v = i)
    (hadj : ∀ u v, adjacent es (f u) (f v) = true ↔ G.Adj u v) (k : ℕ) (a z : V) :
    walkWithin es ns (f z) k (f a) = true ↔ ∃ p : G.Walk a z, p.length ≤ k := by
  induction k generalizing a with
  | zero =>
    rw [walkWithin, decide_eq_true_eq, hf.eq_iff]
    constructor
    · rintro rfl
      exact ⟨.nil, le_rfl⟩
    · rintro ⟨p, h⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at h
  | succ k ih =>
    simp only [walkWithin, Bool.or_eq_true, decide_eq_true_eq, hf.eq_iff, List.any_eq_true,
      hm, Bool.and_eq_true]
    constructor
    · rintro (rfl | ⟨_, ⟨b, rfl⟩, hab, h⟩)
      · exact ⟨.nil, Nat.zero_le _⟩
      · obtain ⟨p, hl⟩ := (ih b).1 h
        exact ⟨.cons ((hadj a b).1 hab) p, Nat.add_le_add_right hl 1⟩
    · rintro ⟨p, hl⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ b _ h p =>
        exact Or.inr ⟨_, ⟨b, rfl⟩, (hadj a b).2 h, (ih b).2 ⟨p, Nat.le_of_succ_le_succ hl⟩⟩

variable {n : ℕ} {es : Edges} {G : SimpleGraph (Fin n)}
  (hadj : ∀ a b, adjacent es a.val b.val = true ↔ G.Adj a b)

include hadj

open Classical in
private theorem testCenter_iff {vs : List ℕ} (hp : vs.Perm (List.range n)) (c : Fin n) :
    testCenter es vs c.val = true ↔ G.degree c ≤ 7 ∧ (G.induce (G.neighborSet c)).Connected := by
  classical
  let ns := vs.filter (adjacent es c.val)
  let f := fun v : G.neighborSet c => v.val.val
  have hf : Function.Injective f := Fin.val_injective.comp Subtype.val_injective
  have hm (i : ℕ) : i ∈ ns ↔ ∃ v, f v = i := by
    rw [List.mem_filter, hp.mem_iff, List.mem_range]
    exact ⟨fun ⟨hi, ha⟩ => ⟨⟨⟨i, hi⟩, (hadj c ⟨i, hi⟩).1 ha⟩, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨v.val.isLt, (hadj c v.val).2 v.property⟩⟩
  have hd : ns.length = G.degree c := by
    have he : ns.toFinset = Finset.univ.image f := by ext i; simp [hm]
    have hnd : ns.Nodup := (hp.nodup_iff.2 List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd, he, Finset.card_image_of_injective _ hf,
      Finset.card_univ, SimpleGraph.card_neighborSet_eq_degree]
  have hw (a b : G.neighborSet c) : walkWithin es ns (f b) 6 (f a) = true ↔
      ∃ p : (G.induce (G.neighborSet c)).Walk a b, p.length ≤ 6 :=
    walkWithin_iff hf hm (fun u v => (hadj u.val v.val).trans SimpleGraph.induce_adj.symm) 6 a b
  change (decide (0 < ns.length) && decide (ns.length < 8) &&
    ns.all fun a => ns.all fun b => walkWithin es ns b 6 a) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, hd, List.all_eq_true, hm]
  constructor
  · rintro ⟨⟨hpos, hdeg⟩, h⟩
    have : Nonempty (G.neighborSet c) := Fintype.card_pos_iff.1 (by
      rwa [SimpleGraph.card_neighborSet_eq_degree])
    exact ⟨Nat.le_of_lt_succ hdeg, ⟨fun a b => ⟨((hw a b).1 (h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩)).choose⟩⟩⟩
  · rintro ⟨hdeg, conn⟩
    have hpos := Fintype.card_pos_iff.2 conn.nonempty
    rw [SimpleGraph.card_neighborSet_eq_degree] at hpos
    refine ⟨⟨hpos, Nat.lt_succ_of_le hdeg⟩, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨p, hp'⟩ := (conn.preconnected a b).exists_isPath
    have hlen := hp'.length_lt
    rw [SimpleGraph.card_neighborSet_eq_degree] at hlen
    exact (hw a b).2 ⟨p, Nat.le_of_lt_succ (hlen.trans_le hdeg)⟩

open Classical in
private theorem localCheck_iff {vs : List ℕ} (hp : vs.Perm (List.range n)) :
    vs.all (testCenter es vs) = true ↔ (∀ c, G.degree c ≤ 7) ∧
      ∀ c, (G.induce (G.neighborSet c)).Connected := by
  rw [List.all_eq_true, ← forall_and]
  exact ⟨fun h c => (testCenter_iff hadj hp c).1 (h _ (hp.mem_iff.2 (List.mem_range.2 c.isLt))),
    fun h i hi => (testCenter_iff hadj hp ⟨i, List.mem_range.1 (hp.mem_iff.1 hi)⟩).2 (h _)⟩

private theorem cycle_iff (v : Fin n) (l : List (Fin n)) :
    cycle es ((v :: l).map Fin.val) = true ↔ (v :: l ++ [v]).IsChain G.Adj := by
  have rel : (fun a b : Fin n => adjacent es a.val b.val = true) = G.Adj := by
    funext a b
    exact propext (hadj a b)
  rw [← rel, ← List.isChain_map (R := fun a b => adjacent es a b = true)]
  simp only [List.map_append, List.map_cons, List.map_nil, cycle, ListChecks.chainTo_def,
    List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp

private theorem sound {l : List ℕ} (hn : 3 ≤ n) (hp : l.Perm (List.range n))
    (ht : cycle es l = true) : G.IsHamiltonian := by
  let vs : List (Fin n) := l.attach.map fun a => ⟨a.val, List.mem_range.1 (hp.mem_iff.1 a.2)⟩
  have hmap : vs.map Fin.val = l := by simp [vs, Function.comp_def]
  have hlen : vs.length = n := by
    rw [← List.length_map Fin.val, hmap, hp.length_eq, List.length_range]
  have hnodup : vs.Nodup := List.Nodup.of_map Fin.val (hmap ▸ hp.nodup_iff.2 List.nodup_range)
  have hall (v : Fin n) : v ∈ vs := by
    rw [← List.mem_map_of_injective Fin.val_injective, hmap, hp.mem_iff]
    exact List.mem_range.2 v.isLt
  cases hvs : vs with
  | nil => simp [hvs] at hlen; omega
  | cons v tail =>
    have ht' := (cycle_iff hadj v tail).1 (by rwa [← hvs, hmap])
    let p := SimpleGraph.Walk.ofSupport (v :: tail) (by simp) (ht'.left_of_append)
    have hs : p.support = v :: tail := SimpleGraph.Walk.support_ofSupport ..
    have ham : p.IsHamiltonian := by
      apply SimpleGraph.Walk.IsPath.isHamiltonian_of_mem
      · rw [SimpleGraph.Walk.isPath_def, hs, ← hvs]
        exact hnodup
      · rwa [hs, ← hvs]
    apply ham.isHamiltonian_of_adj
    · exact (ht'.rel_getLast_head_of_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).symm
    · rw [ham.length_eq, Fintype.card_fin]
      omega

private theorem complete (hn : 3 ≤ n) (hg : G.IsHamiltonian) :
    ∃ l, l.Perm (List.range n) ∧ cycle es l = true := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨a, b, p, hab, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.1 hg
  refine ⟨p.support.map Fin.val, ?_, ?_⟩
  · have hnd := hp.isPath.support_nodup.map Fin.val_injective
    apply (hnd.subperm ?_).perm_of_length_le
    · simp [hp.length_support]
    · intro i hi
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hi
      exact List.mem_range.2 v.isLt
  · cases hs : p.support with
    | nil => exact (p.support_ne_nil hs).elim
    | cons v tail =>
      have hv : v = a := by simpa [hs] using p.head_support
      apply (cycle_iff hadj v tail).2
      rw [← hs, hv]
      refine List.isChain_append.2 ⟨p.isChain_adj_support, .singleton _, ?_⟩
      simpa [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support] using hab.symm

-- A connected neighborhood is nonempty, so every vertex occurs among the edge endpoints.
omit hadj in
private theorem certificateBound {l : List ℕ} (hw : WellFormed (n, es))
    (hp : l.Perm (List.range n)) :
    (bitEncode l).length ≤
      2 * (bitEncode (n, es)).length * (2 * (bitEncode (n, es)).length + 1) := by
  let ends := es.flatMap fun e => [e.1, e.2]
  have hsub : List.range n ⊆ ends := by
    intro a ha
    let v : Fin n := ⟨a, List.mem_range.1 ha⟩
    obtain ⟨⟨b, hb⟩⟩ := (hw.2.2 v).nonempty
    change v ≠ b ∧ ((a, b.val) ∈ es ∨ (b.val, a) ∈ es) at hb
    rcases hb.2 with h | h
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
  have hvertices : n ≤ 2 * es.length := by
    simpa [ends, List.length_flatMap, Nat.mul_comm] using (List.nodup_range.subperm hsub).length_le
  let m := (bitEncode (n, es)).length
  have hedges : es.length ≤ m :=
    (PolyRaw.length_le_encode_list es).trans (PolyRaw.length_encode_snd_le (n, es))
  calc
    _ ≤ l.length * (2 * m + 1) := PolyRaw.length_encode_list_le l m fun i hi =>
      (PolyRaw.length_encode_nat_mono (List.mem_range.1 (hp.mem_iff.1 hi)).le).trans
        (PolyRaw.length_encode_fst_le (n, es))
    _ ≤ 2 * m * (2 * m + 1) := by
      rw [hp.length_eq, List.length_range]
      exact Nat.mul_le_mul_right _ (hvertices.trans (Nat.mul_le_mul_left 2 hedges))

end Helpers

@[expose] public section

/-- **HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem locallyConnectedHamiltonianCircuit_mem_NP :
    locallyConnectedHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  let graph (i : ℕ × Edges) := SimpleGraph.fromRel fun a b : Fin i.1 => (a.val, b.val) ∈ i.2
  have hadj (n : ℕ) (es : Edges) (a b : Fin n) :
      adjacent es a.val b.val = true ↔ (graph (n, es)).Adj a b := by
    simp only [adjacent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj]
    rfl
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ 3 ≤ i.1 ∧ (graph i).IsHamiltonian)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck ?_ (Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := ℕ × Edges) x with
    | none => simp [locallyConnectedHamiltonianCircuitDec, hx]
    | some i =>
      simp only [locallyConnectedHamiltonianCircuitDec, hx, decide_eq_true_eq,
        Option.some.injEq, exists_eq_left']
      rfl
  · rintro ⟨n, es⟩ l h
    obtain ⟨hn, hd, hb, hp, ht, hl⟩ := check_iff.1 h
    exact ⟨⟨⟨by change 0 < n; omega, hd, hb⟩, (localCheck_iff (hadj n es) hp).1 hl⟩,
      hn, sound (hadj n es) hn hp ht⟩
  · rintro ⟨n, es⟩ ⟨hw, hn, hg⟩
    obtain ⟨l, hp, ht⟩ := complete (hadj n es) hn hg
    exact ⟨l, check_iff.2 ⟨hn, hw.1.2.1, hw.1.2.2, hp, ht, (localCheck_iff (hadj n es) hp).2 hw.2⟩,
      by simpa using certificateBound hw hp⟩

end

end MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit
