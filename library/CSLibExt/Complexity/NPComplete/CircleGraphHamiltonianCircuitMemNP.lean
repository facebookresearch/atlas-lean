/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import MathlibExt.Computability.TuringMachine.Composition

/-!
# HAMILTONIAN CIRCUIT on circle graphs belongs to NP

* `circleGraphHamiltonianCircuit_mem_NP`: HAMILTONIAN CIRCUIT on circle graphs belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph)

-- The certificate lists the vertices of a Hamiltonian cycle in cyclic order, as numbers below the
-- number `n` of chords. The verifier checks the chord conditions of `WellFormed`, that `n ≥ 3`,
-- that the list has `n` entries, each below `n` and occurring once, and that the chords of every
-- entry and of the next one, cyclically, cross. Such a list visits every vertex, so it closes up
-- to a Hamiltonian cycle; conversely, the vertices after the start of a Hamiltonian cycle form
-- such a list. The checks are programs over decoded data, polynomial-time by `PolyRaw`.

/-! ### The check on decoded data -/

-- The entries of `l` equal to `a`.
private def copiesOf (l : List ℕ) (a : ℕ) : List ℕ :=
  l.flatMap fun b => if decide (b = a) then [b] else []

-- The two endpoints of every chord, in order.
private def ends (C : CircleGraphHamiltonianCircuitInstance) : List ℕ :=
  C.flatMap fun c => [c.1, c.2]

-- The chord conditions of `WellFormed`: increasing endpoints, and each endpoint used once.
private def chordsOk (C : CircleGraphHamiltonianCircuitInstance) : Bool :=
  decide ((C.flatMap fun c => if decide (c.1 < c.2) then [] else [c]).length = 0) &&
    decide (((ends C).flatMap fun a =>
      if decide ((copiesOf (ends C) a).length = 1) then [] else [a]).length = 0)

-- The endpoints of `p` and `q` interleave as `p.1 < q.1 < p.2 < q.2`.
private def interleave (p q : ℕ × ℕ) : Bool :=
  decide (p.1 < q.1) && decide (q.1 < p.2) && decide (p.2 < q.2)

-- The chords numbered `a` and `b` are different chords of `C` that cross.
private def crosses (C : CircleGraphHamiltonianCircuitInstance) (a b : ℕ) : Bool :=
  !decide (a = b) && !decide ((((C.drop a).take 1).flatMap fun p =>
    ((C.drop b).take 1).flatMap fun q =>
      if interleave p q || interleave q p then [true] else []).length = 0)

-- The entry after position `j` of `c`, cyclically, as a list of at most one entry.
private def nextOf (c : List ℕ) (j : ℕ) : List ℕ :=
  (c.drop (j + 1)).take 1 ++ if decide (j + 1 = c.length) then c.take 1 else []

-- The positions whose entry and next entry are not crossing chords.
private def gaps (C : CircleGraphHamiltonianCircuitInstance) (c : List ℕ) : List ℕ :=
  c.zipIdx.flatMap fun p => (nextOf c p.2).flatMap fun v => if crosses C p.1 v then [] else [p.2]

-- The verifier's test on a decoded instance and certificate.
private def check (q : CircleGraphHamiltonianCircuitInstance × List ℕ) : Bool :=
  chordsOk q.1 && decide (2 < q.1.length) && decide (q.2.length = q.1.length) &&
    decide ((q.2.flatMap fun a => if decide (a < q.1.length) &&
      decide ((copiesOf q.2 a).length = 1) then [] else [a]).length = 0) &&
    decide ((gaps q.1 q.2).length = 0)

-- The verifier: the instance and the certificate decode, and `check` passes.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode (α := CircleGraphHamiltonianCircuitInstance) q.1,
    bitDecode (α := List ℕ) q.2 with
  | some C, some c => check (C, c)
  | _, _ => false

/-! ### What the check means -/

private theorem length_copiesOf (l : List ℕ) (a : ℕ) : (copiesOf l a).length = l.count a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [copiesOf] at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih, List.count_cons]
    by_cases h : b = a
    · simp [h, Nat.add_comm]
    · simp [h]

private theorem chordsOk_iff (C : CircleGraphHamiltonianCircuitInstance) :
    chordsOk C = true ↔ WellFormed C := by
  simp only [chordsOk, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
    List.flatMap_eq_nil_iff, length_copiesOf, ends, List.nodup_iff_count_eq_one]
  refine and_congr (forall₂_congr fun c _ => ?_) (forall₂_congr fun a _ => ?_)
  · by_cases h : c.1 < c.2 <;> simp [h]
  · by_cases h : List.count a (C.flatMap fun c => [c.1, c.2]) = 1 <;> simp [h]

private theorem crosses_iff {C : CircleGraphHamiltonianCircuitInstance} {a b : ℕ}
    (ha : a < C.length) (hb : b < C.length) :
    crosses C a b = true ↔ (circleGraph C).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [crosses, List.take_one_drop_eq_of_lt_length ha, List.take_one_drop_eq_of_lt_length hb,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, circleGraph, SimpleGraph.fromRel_adj,
    ne_eq, Fin.mk.injEq, interleave, List.get_eq_getElem, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  by_cases h : (C[a].1 < C[b].1 ∧ C[b].1 < C[a].2 ∧ C[a].2 < C[b].2) ∨
      (C[b].1 < C[a].1 ∧ C[a].1 < C[b].2 ∧ C[b].2 < C[a].2)
  · have h' : (decide (C[a].1 < C[b].1) && decide (C[b].1 < C[a].2) && decide (C[a].2 < C[b].2) ||
        decide (C[b].1 < C[a].1) && decide (C[a].1 < C[b].2) && decide (C[b].2 < C[a].2)) =
        true := by
      simpa [Bool.and_assoc] using h
    simp [h', h]
  · have h' : (decide (C[a].1 < C[b].1) && decide (C[b].1 < C[a].2) && decide (C[a].2 < C[b].2) ||
        decide (C[b].1 < C[a].1) && decide (C[a].1 < C[b].2) && decide (C[b].2 < C[a].2)) =
        false := by
      simpa [Bool.and_assoc] using h
    simp [h', h]

private theorem nextOf_eq {c : List ℕ} {j : ℕ} (hj : j < c.length) :
    nextOf c j = [c[(j + 1) % c.length]'(Nat.mod_lt _ (by omega))] := by
  unfold nextOf
  rcases Nat.lt_or_ge (j + 1) c.length with h | h
  · rw [List.take_one_drop_eq_of_lt_length h]
    simp [Nat.mod_eq_of_lt h, show j + 1 ≠ c.length by omega]
  · have h' : j + 1 = c.length := by omega
    obtain ⟨x, t, rfl⟩ : ∃ x t, c = x :: t := List.exists_cons_of_ne_nil (by rintro rfl; simp at hj)
    rw [List.drop_of_length_le (by omega)]
    simp [h']

private theorem gaps_eq_nil_iff {C : CircleGraphHamiltonianCircuitInstance} {c : List ℕ} :
    gaps C c = [] ↔ ∀ j (hj : j < c.length),
      crosses C c[j] (c[(j + 1) % c.length]'(Nat.mod_lt _ (by omega))) = true := by
  simp only [gaps, List.flatMap_eq_nil_iff]
  constructor
  · intro h j hj
    have hm : (c[j], j) ∈ c.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by simp [hj])
    have h₁ := h _ hm
    rw [nextOf_eq hj] at h₁
    by_contra hc
    simp [hc] at h₁
  · rintro h ⟨u, j⟩ hm
    obtain ⟨-, hj, hu⟩ := List.mem_zipIdx hm
    simp only [Nat.zero_add] at hj
    simp only [Nat.sub_zero] at hu
    intro v hv
    simp only at hv ⊢
    rw [nextOf_eq hj, List.mem_singleton] at hv
    simp [hv, hu, h j hj]

private theorem check_iff (C : CircleGraphHamiltonianCircuitInstance) (c : List ℕ) :
    check (C, c) = true ↔ WellFormed C ∧ 2 < C.length ∧ c.length = C.length ∧
      (∀ a ∈ c, a < C.length) ∧ c.Nodup ∧ ∀ j (hj : j < c.length),
        crosses C c[j] (c[(j + 1) % c.length]'(Nat.mod_lt _ (by omega))) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, chordsOk_iff, List.length_eq_zero_iff,
    gaps_eq_nil_iff, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [← and_assoc]
  refine and_congr ?_ Iff.rfl
  simp only [List.flatMap_eq_nil_iff, length_copiesOf, List.nodup_iff_count_eq_one]
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
    · have := h a ha
      split at this
      · simp_all
      · exact absurd this (List.cons_ne_nil _ _)
  · rintro ⟨h₁, h₂⟩ a ha
    simp [h₁ a ha, h₂ a ha]

/-! ### Soundness and completeness -/

private theorem feasible_of_check {C : CircleGraphHamiltonianCircuitInstance} {c : List ℕ}
    (h : check (C, c) = true) : WellFormed C ∧ CircleGraphHamiltonianCircuitFeasible C := by
  obtain ⟨hw, h2, hlen, hlt, hnd, hcr⟩ := (check_iff C c).1 h
  refine ⟨hw, by omega, ?_⟩
  -- the certificate as vertices, closed up by its last entry
  set l : List (Fin C.length) := c.pmap Fin.mk hlt with hl
  have hll : l.length = C.length := by simp [hl, hlen]
  have hl0 : l ≠ [] := by
    intro h0
    rw [h0] at hll
    simp at hll
    omega
  have hget : ∀ j (hj : j < l.length), ((l[j]'hj : Fin C.length) : ℕ) = c[j]'(by
      simpa [hl] using hj) := by
    intro j hj
    simp [hl, List.getElem_pmap]
  have hadj : ∀ j (hj : j < l.length), (circleGraph C).Adj (l[j]'hj)
      (l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
    intro j hj
    have hj' : j < c.length := by simpa [hl] using hj
    have := hcr j hj'
    have e₁ := hget j hj
    have e₂ := hget ((j + 1) % l.length) (Nat.mod_lt _ (by omega))
    rw [crosses_iff (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _))] at this
    convert this using 1 <;> apply Fin.ext
    · exact e₁
    · rw [e₂]
      simp only [hll, hlen]
  have hnodup : l.Nodup := hnd.pmap fun a _ b _ h => by simpa using h
  have hall : ∀ v, v ∈ l := by
    intro v
    have hu : l.toFinset = Finset.univ := Finset.eq_univ_of_card _
      (by rw [List.toFinset_card_of_nodup hnodup, hll, Fintype.card_fin])
    rw [← List.mem_toFinset, hu]
    exact Finset.mem_univ v
  refine SimpleGraph.IsHamiltonian.of_cyclic_list (circleGraph C) (l.getLast hl0 :: l)
    (List.cons_ne_nil _ _) (List.getLast_cons hl0).symm ?_ hnodup hall (by simp; omega)
  rw [List.isChain_cons]
  refine ⟨fun y hy => ?_, List.isChain_iff_getElem.2 fun i hi => ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
    obtain rfl := Option.some.inj hy
    have := hadj (l.length - 1) (by omega)
    rw [List.getLast_eq_getElem]
    convert this using 2
    simp only [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
  · have := hadj i (by omega)
    convert this using 2
    rw [Nat.mod_eq_of_lt hi]

private theorem certificate_of_feasible {C : CircleGraphHamiltonianCircuitInstance}
    (hw : WellFormed C) (hf : CircleGraphHamiltonianCircuitFeasible C) :
    ∃ c : List ℕ, c.length = C.length ∧ (∀ a ∈ c, a < C.length) ∧ check (C, c) = true := by
  obtain ⟨h3, hH⟩ := hf
  obtain ⟨a, p, hp⟩ := hH (by rw [Fintype.card_fin]; omega)
  have hnil : ¬ p.Nil := hp.isCycle.not_nil
  set L := p.support.tail with hL
  have hcount : ∀ v, L.count v = 1 :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.1 hp).2
  have hnd : L.Nodup := List.nodup_iff_count_eq_one.2 fun v _ => hcount v
  have hmem : ∀ v, v ∈ L := fun v => List.count_pos_iff.1 (by rw [hcount v]; omega)
  have hlen : L.length = C.length := by
    have h₁ := hnd.length_le_card
    have h₂ : (Finset.univ : Finset (Fin C.length)).card ≤ L.toFinset.card :=
      Finset.card_le_card fun v _ => List.mem_toFinset.2 (hmem v)
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at h₂
    rw [Fintype.card_fin] at h₁
    omega
  have hs : p.support = a :: L := by
    rw [hL, ← SimpleGraph.Walk.support_tail_of_not_nil p hnil,
      SimpleGraph.Walk.cons_support_tail hnil]
  have hchain : (a :: L).IsChain (circleGraph C).Adj := hs ▸ p.isChain_adj_support
  have hL0 : L ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp at hlen
    omega
  have hlast : L.getLast hL0 = a := by
    have h₁ := p.getLast_support
    simp only [hs, List.getLast_cons hL0] at h₁
    exact h₁
  rw [List.isChain_cons] at hchain
  obtain ⟨hhead, hL⟩ := hchain
  rw [List.isChain_iff_getElem] at hL
  refine ⟨L.map Fin.val, by simp [hlen], fun b hb => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
    exact v.isLt
  refine (check_iff C _).2 ⟨hw, by omega, by simp [hlen], fun b hb => ?_,
    hnd.map Fin.val_injective, fun j hj => ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
    exact v.isLt
  simp only [List.length_map] at hj ⊢
  rw [crosses_iff (by simp) (by simp)]
  rcases Nat.lt_or_ge (j + 1) L.length with h | h
  · convert hL j h using 2 <;> simp [Nat.mod_eq_of_lt h]
  · have hj' : j = L.length - 1 := by omega
    have h₁ := hhead (L[0]'(by omega)) (by simp [List.head?_eq_getElem?])
    have e : L[j]'(by omega) = a := by
      rw [← hlast, List.getLast_eq_getElem]
      simp only [hj']
    convert h₁ using 2
    · simp [← e]
    · simp [show j + 1 = L.length by omega, Nat.mod_self]

/-! ### The verifier runs in polynomial time -/

-- Decoding `δ(p) r` as a pair decodes `p` and `r`.
private theorem decode_pair_iff {p r : List Bool} {C : CircleGraphHamiltonianCircuitInstance}
    {c : List ℕ} :
    bitDecode (α := CircleGraphHamiltonianCircuitInstance × List ℕ) (delimit p ++ r) =
        some (C, c) ↔
      bitDecode (α := CircleGraphHamiltonianCircuitInstance) p = some C ∧
        bitDecode (α := List ℕ) r = some c := by
  constructor
  · intro h
    have := FrameLoop.decode_pair_fields h
    rwa [FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit] at this
  · rintro ⟨hp, hr⟩
    have hs := FrameLoop.decode_pair_isSome (α := CircleGraphHamiltonianCircuitInstance)
      (β := List ℕ) (delimit p ++ r)
    have hu : undelimit (delimit p ++ r) = some (p, r) :=
      (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr rfl
    rw [hu, FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit, hp, hr] at hs
    obtain ⟨⟨C', c'⟩, h'⟩ := Option.isSome_iff_exists.1 (by simpa using hs)
    have := FrameLoop.decode_pair_fields h'
    rw [FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit, hp, hr] at this
    rw [h', Option.some.inj this.1, Option.some.inj this.2]

private theorem verify_eq (q : List Bool × List Bool) :
    verify q = (bitDecode (α := CircleGraphHamiltonianCircuitInstance × List ℕ)
      (delimit q.1 ++ q.2)).elim false check := by
  unfold verify
  cases hp : bitDecode (α := CircleGraphHamiltonianCircuitInstance) q.1 with
  | some C =>
    cases hr : bitDecode (α := List ℕ) q.2 with
    | some c => rw [decode_pair_iff.2 ⟨hp, hr⟩]; rfl
    | none =>
      cases h : bitDecode (α := CircleGraphHamiltonianCircuitInstance × List ℕ)
          (delimit q.1 ++ q.2) with
      | none => rfl
      | some x => simp [(decode_pair_iff.1 h).2] at hr
  | none =>
    cases h : bitDecode (α := CircleGraphHamiltonianCircuitInstance × List ℕ)
        (delimit q.1 ++ q.2) with
    | none => rfl
    | some x => simp [(decode_pair_iff.1 h).1] at hp

private theorem polyCopiesOf : PolyRaw (fun r : List ℕ × ℕ => copiesOf r.1 r.2) := by
  have hb : PolyRaw (fun s : (List ℕ × ℕ) × ℕ => decide (s.2 = s.1.2)) :=
    (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd))
      PolyRaw.natEq).congr fun _ => rfl
  exact PolyRaw.listFlatMap (h := fun r : List ℕ × ℕ => r.1)
    (f := fun (r : List ℕ × ℕ) (b : ℕ) => if decide (b = r.2) then [b] else []) PolyRaw.fst
    (PolyRaw.ite hb (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)

private theorem polyEnds : PolyRaw ends :=
  PolyRaw.listFlatMap (h := fun C : CircleGraphHamiltonianCircuitInstance => C)
    (f := fun (_ : CircleGraphHamiltonianCircuitInstance) (c : ℕ × ℕ) => [c.1, c.2]) PolyRaw.id
    (PolyRaw.cons (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.snd)))

private theorem polyChordsOk : PolyRaw chordsOk := by
  have hinc : PolyRaw (fun s : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ) =>
      if decide (s.2.1 < s.2.2) then [] else [s.2]) :=
    PolyRaw.ite ((PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) PolyRaw.natLt).congr fun _ => rfl) PolyRaw.nil
      (PolyRaw.singleton PolyRaw.snd)
  have h₁ : PolyRaw (fun C : CircleGraphHamiltonianCircuitInstance =>
      decide ((C.flatMap fun c => if decide (c.1 < c.2) then [] else [c]).length = 0)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.listFlatMap
      (h := fun C : CircleGraphHamiltonianCircuitInstance => C)
      (f := fun (_ : CircleGraphHamiltonianCircuitInstance) (c : ℕ × ℕ) =>
        if decide (c.1 < c.2) then [] else [c]) PolyRaw.id hinc) PolyRaw.length)
      (PolyRaw.const 0)) PolyRaw.natEq).congr fun _ => rfl
  have hcnt : PolyRaw (fun s : CircleGraphHamiltonianCircuitInstance × ℕ =>
      decide ((copiesOf (ends s.1) s.2).length = 1)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair
      (PolyRaw.comp PolyRaw.fst polyEnds) PolyRaw.snd) polyCopiesOf) PolyRaw.length)
      (PolyRaw.const 1)) PolyRaw.natEq).congr fun _ => rfl
  have h₂ : PolyRaw (fun C : CircleGraphHamiltonianCircuitInstance =>
      decide (((ends C).flatMap fun a =>
        if decide ((copiesOf (ends C) a).length = 1) then [] else [a]).length = 0)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.listFlatMap (h := ends)
      (f := fun (C : CircleGraphHamiltonianCircuitInstance) (a : ℕ) =>
        if decide ((copiesOf (ends C) a).length = 1) then [] else [a]) polyEnds
      (PolyRaw.ite hcnt PolyRaw.nil (PolyRaw.singleton PolyRaw.snd))) PolyRaw.length)
      (PolyRaw.const 0)) PolyRaw.natEq).congr fun _ => rfl
  exact PolyRaw.boolOp (· && ·) h₁ h₂

private theorem polyInterleave : PolyRaw (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => interleave pq.1 pq.2) := by
  have l₁ : PolyRaw (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => decide (pq.1.1 < pq.2.1)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
      (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) PolyRaw.natLt).congr fun _ => rfl
  have l₂ : PolyRaw (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => decide (pq.2.1 < pq.1.2)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natLt).congr fun _ => rfl
  have l₃ : PolyRaw (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => decide (pq.1.2 < pq.2.2)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) PolyRaw.natLt).congr fun _ => rfl
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) l₁ l₂) l₃

private theorem polyCrosses :
    PolyRaw (fun t : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ) =>
      crosses t.1 t.2.1 t.2.2) := by
  have hA : PolyRaw (fun t : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ) =>
      (t.1.drop t.2.1).take 1) :=
    (PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.fst))
      PolyRaw.dropTakeOne).congr fun _ => rfl
  have hB : PolyRaw (fun t : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ) =>
      (t.1.drop t.2.2).take 1) :=
    (PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.snd))
      PolyRaw.dropTakeOne).congr fun _ => rfl
  have hIL : PolyRaw (fun u : ((CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ)) × (ℕ × ℕ)) ×
      (ℕ × ℕ) => if interleave u.1.2 u.2 || interleave u.2 u.1.2 then [true] else []) :=
    PolyRaw.ite (PolyRaw.boolOp (· || ·)
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)
        polyInterleave)
      (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd))
        polyInterleave))
      (PolyRaw.singleton (PolyRaw.const true)) PolyRaw.nil
  have hIn : PolyRaw (fun s : (CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
      ((s.1.1.drop s.1.2.2).take 1).flatMap fun q =>
        if interleave s.2 q || interleave q s.2 then [true] else []) :=
    PolyRaw.listFlatMap
      (h := fun s : (CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (s.1.1.drop s.1.2.2).take 1)
      (f := fun (s : (CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ)) × (ℕ × ℕ)) (q : ℕ × ℕ) =>
        if interleave s.2 q || interleave q s.2 then [true] else [])
      ((PolyRaw.comp PolyRaw.fst hB).congr fun _ => rfl) hIL
  have hlist : PolyRaw (fun t : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ) =>
      ((t.1.drop t.2.1).take 1).flatMap fun p => ((t.1.drop t.2.2).take 1).flatMap fun q =>
        if interleave p q || interleave q p then [true] else []) :=
    PolyRaw.listFlatMap (h := fun t : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ) =>
      (t.1.drop t.2.1).take 1)
      (f := fun (t : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ)) (p : ℕ × ℕ) =>
        ((t.1.drop t.2.2).take 1).flatMap fun q =>
          if interleave p q || interleave q p then [true] else []) hA hIn
  have hsame : PolyRaw (fun t : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ) =>
      decide (t.2.1 = t.2.2)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) PolyRaw.natEq).congr fun _ => rfl
  have hempty : PolyRaw (fun t : CircleGraphHamiltonianCircuitInstance × (ℕ × ℕ) =>
      decide ((((t.1.drop t.2.1).take 1).flatMap fun p => ((t.1.drop t.2.2).take 1).flatMap
        fun q => if interleave p q || interleave q p then [true] else []).length = 0)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hlist PolyRaw.length) (PolyRaw.const 0))
      PolyRaw.natEq).congr fun _ => rfl
  exact PolyRaw.boolOp (fun x y => !x && !y) hsame hempty

private theorem polyNextOf : PolyRaw (fun r : List ℕ × ℕ => nextOf r.1 r.2) := by
  have hj : PolyRaw (fun r : List ℕ × ℕ => r.2 + 1) := PolyRaw.comp PolyRaw.snd PolyRaw.succ
  have hfirst : PolyRaw (fun r : List ℕ × ℕ => r.1.take 1) :=
    (PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.const 0)) PolyRaw.dropTakeOne).congr
      fun _ => by simp
  have hrest : PolyRaw (fun r : List ℕ × ℕ => (r.1.drop (r.2 + 1)).take 1) :=
    (PolyRaw.comp (PolyRaw.pair PolyRaw.fst hj) PolyRaw.dropTakeOne).congr fun _ => rfl
  exact (PolyRaw.append hrest
    (PolyRaw.ite ((PolyRaw.comp (PolyRaw.pair hj (PolyRaw.comp PolyRaw.fst PolyRaw.length))
      PolyRaw.natEq).congr fun _ => rfl) hfirst PolyRaw.nil)).congr fun _ => rfl

private theorem polyGaps :
    PolyRaw (fun q : CircleGraphHamiltonianCircuitInstance × List ℕ => gaps q.1 q.2) := by
  have hnext : PolyRaw (fun s : (CircleGraphHamiltonianCircuitInstance × List ℕ) × (ℕ × ℕ) =>
      nextOf s.1.2 s.2.2) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) polyNextOf).congr fun _ => rfl
  have htest : PolyRaw (fun s : ((CircleGraphHamiltonianCircuitInstance × List ℕ) × (ℕ × ℕ)) × ℕ =>
      if crosses s.1.1.1 s.1.2.1 s.2 then [] else [s.1.2.2]) :=
    PolyRaw.ite ((PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst
      (PolyRaw.comp PolyRaw.fst PolyRaw.fst)) (PolyRaw.pair (PolyRaw.comp PolyRaw.fst
        (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) PolyRaw.snd)) polyCrosses).congr fun _ => rfl)
      PolyRaw.nil (PolyRaw.singleton ((PolyRaw.comp PolyRaw.fst
        (PolyRaw.comp PolyRaw.snd PolyRaw.snd)).congr fun _ => rfl))
  have hinner : PolyRaw (fun s : (CircleGraphHamiltonianCircuitInstance × List ℕ) × (ℕ × ℕ) =>
      (nextOf s.1.2 s.2.2).flatMap fun v => if crosses s.1.1 s.2.1 v then [] else [s.2.2]) :=
    PolyRaw.listFlatMap
      (h := fun s : (CircleGraphHamiltonianCircuitInstance × List ℕ) × (ℕ × ℕ) =>
        nextOf s.1.2 s.2.2)
      (f := fun (s : (CircleGraphHamiltonianCircuitInstance × List ℕ) × (ℕ × ℕ)) (v : ℕ) =>
        if crosses s.1.1 s.2.1 v then [] else [s.2.2]) hnext htest
  exact PolyRaw.listFlatMapIdx (h := fun q : CircleGraphHamiltonianCircuitInstance × List ℕ => q.2)
    (f := fun (q : CircleGraphHamiltonianCircuitInstance × List ℕ) (p : ℕ × ℕ) =>
      (nextOf q.2 p.2).flatMap fun v => if crosses q.1 p.1 v then [] else [p.2])
    PolyRaw.snd hinner

private theorem polyCheck : PolyRaw check := by
  have h₂ : PolyRaw (fun q : CircleGraphHamiltonianCircuitInstance × List ℕ =>
      decide (2 < q.1.length)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 2) (PolyRaw.comp PolyRaw.fst PolyRaw.length))
      PolyRaw.natLt).congr fun _ => rfl
  have hlen : PolyRaw (fun q : CircleGraphHamiltonianCircuitInstance × List ℕ =>
      decide (q.2.length = q.1.length)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.length)
      (PolyRaw.comp PolyRaw.fst PolyRaw.length)) PolyRaw.natEq).congr fun _ => rfl
  have hentry : PolyRaw (fun s : (CircleGraphHamiltonianCircuitInstance × List ℕ) × ℕ =>
      if decide (s.2 < s.1.1.length) && decide ((copiesOf s.1.2 s.2).length = 1) then []
      else [s.2]) :=
    PolyRaw.ite (PolyRaw.boolOp (· && ·)
      ((PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst
        (PolyRaw.comp PolyRaw.fst PolyRaw.length))) PolyRaw.natLt).congr fun _ => rfl)
      ((PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair
        (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd) polyCopiesOf) PolyRaw.length)
        (PolyRaw.const 1)) PolyRaw.natEq).congr fun _ => rfl))
      PolyRaw.nil (PolyRaw.singleton PolyRaw.snd)
  have hent : PolyRaw (fun q : CircleGraphHamiltonianCircuitInstance × List ℕ =>
      decide ((q.2.flatMap fun a => if decide (a < q.1.length) &&
        decide ((copiesOf q.2 a).length = 1) then [] else [a]).length = 0)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.listFlatMap
      (h := fun q : CircleGraphHamiltonianCircuitInstance × List ℕ => q.2)
      (f := fun (q : CircleGraphHamiltonianCircuitInstance × List ℕ) (a : ℕ) =>
        if decide (a < q.1.length) && decide ((copiesOf q.2 a).length = 1) then [] else [a])
      PolyRaw.snd hentry) PolyRaw.length) (PolyRaw.const 0)) PolyRaw.natEq).congr fun _ => rfl
  have hgap : PolyRaw (fun q : CircleGraphHamiltonianCircuitInstance × List ℕ =>
      decide ((gaps q.1 q.2).length = 0)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp polyGaps PolyRaw.length) (PolyRaw.const 0))
      PolyRaw.natEq).congr fun _ => rfl
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    (PolyRaw.boolOp (· && ·) (PolyRaw.comp PolyRaw.fst polyChordsOk) h₂) hlen) hent) hgap

private theorem polyVerify : IsPolyTime verify := by
  have hc : PolyCanonical (CircleGraphHamiltonianCircuitInstance × List ℕ) :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)) (polyCanonical_list polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable (CircleGraphHamiltonianCircuitInstance × List ℕ) :=
    FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod
      FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
      (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
  have hpack : PolyRaw (fun q : List Bool × List Bool => delimit q.1 ++ q.2) :=
    PolyRaw.append (PolyRaw.comp PolyRaw.fst (PolyRaw.of_bits StreamScan.polyDelimit))
      PolyRaw.snd
  rw [show verify = fun q => (bitDecode (α := CircleGraphHamiltonianCircuitInstance × List ℕ)
      (delimit q.1 ++ q.2)).elim false check from funext verify_eq]
  exact IsPolyTime.comp (PolyRaw.isPolyTime hpack) (PolyRaw.decodeElim hc hd polyCheck false)

/-! ### Membership in NP -/

/-- **HAMILTONIAN CIRCUIT on circle graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem circleGraphHamiltonianCircuit_mem_NP :
    circleGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro hx
    cases hd : bitDecode (α := CircleGraphHamiltonianCircuitInstance) x with
    | none => simp [circleGraphHamiltonianCircuitDec, hd] at hx
    | some C =>
      simp only [circleGraphHamiltonianCircuitDec, hd, decide_eq_true_eq] at hx
      obtain ⟨c, hlen, hlt, hc⟩ := certificate_of_feasible hx.1 hx.2
      -- the certificate has `n` entries below `n`, and `n` is at most the length of `x`
      have hn := decoded_list_length_le hd
      refine ⟨bitEncode c, ?_, ?_⟩
      · have hb := bounded_nat_list_encode_length_le c C.length hlen.le hlt
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        nlinarith
      · simp [verify, hd, bitDecode_bitEncode, hc]
  · rintro ⟨w, -, hv⟩
    unfold verify at hv
    cases hd : bitDecode (α := CircleGraphHamiltonianCircuitInstance) x with
    | none => simp [hd] at hv
    | some C =>
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [hd, hw] at hv
      | some c =>
        simp only [hd, hw] at hv
        obtain ⟨hwf, hf⟩ := feasible_of_check hv
        simp [circleGraphHamiltonianCircuitDec, hd, hwf, hf]

end MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit
