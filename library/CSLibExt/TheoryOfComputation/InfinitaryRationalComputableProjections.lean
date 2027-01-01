/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational
public import CSLibExt.Computability.Decidability.Basic
import Cslib.Foundations.Data.OmegaSequence.Flatten

/-!
# Computable projections of infinitary rational relations

The domain and the image of the relation realized by a finite two-tape Büchi transducer are
regular ω-languages, and finite Büchi automata for both are produced from the table by one
computable map (`Cslib.Automata.BuchiTransducer.computable_projections`).

The construction first adds a bit to every state, so that accepting runs must also write
infinitely often on the other tape. It then reads the input blocks of the transducer one letter
at a time. Paths whose input blocks are all empty are summarized by a closure computed in a
bounded number of rounds; the bound comes from counting the finitely many possible triples.
The image is the domain of the transducer with its two tapes exchanged.

Source: O. Finkel, “Three applications to rational relations of the high undecidability of the
infinite Post correspondence problem in a regular ω-language”, *Int. J. Found. Comput. Sci.*
23 (2012), 1481–1497, §4.1 after Definition 4.1, <https://arxiv.org/abs/1107.5886v1>.
-/

@[expose] public section

namespace Cslib.Automata.BuchiTransducer

open Encodable Filter

/-- An edge of a two-tape table over natural-number letters. -/
private abbrev Edge := ℕ × (List ℕ × List ℕ) × ℕ

/-- Whether a state name is listed as final. -/
private def isFin (F : List ℕ) (p : ℕ) : Bool := F.any fun r => r == p

/-- Exchange the two tapes of an edge. -/
private def swapE (e : Edge) : Edge := (e.1, (e.2.1.2, e.2.1.1), e.2.2)

/-- Exchange the two tapes of a transducer. -/
private def swapT (t : BuchiTransducer ℕ ℕ) : BuchiTransducer ℕ ℕ :=
  ⟨t.initial, t.finalStates, t.edges.map swapE⟩

/-- The bit of the degeneralized transducer: `false` waits for a final state, `true` waits for
an edge with nonempty output. -/
private def nxt (F : List ℕ) (c : Bool) (e : Edge) : Bool :=
  bif c then e.2.1.2.length == 0 else isFin F e.1

/-- The copy of an edge in the degeneralized transducer, with source bit `c`. -/
private def dEdge (F : List ℕ) (e : Edge) (c : Bool) : Edge :=
  (encode (e.1, c), e.2.1, encode (e.2.2, nxt F c e))

/-- The transducer whose accepting runs are the accepting runs of `t` with infinitely many
nonempty output blocks. -/
private def degen (t : BuchiTransducer ℕ ℕ) : BuchiTransducer ℕ ℕ :=
  ⟨encode (t.initial, false), t.finalStates.map fun p => encode (p, false),
    t.edges.flatMap fun e => [dEdge t.finalStates e false, dEdge t.finalStates e true]⟩

/-- All state names mentioned by a table, with repetitions. -/
private def stateList (t : BuchiTransducer ℕ ℕ) : List ℕ :=
  t.initial :: (t.finalStates ++ t.edges.map Prod.fst ++ t.edges.map fun e => e.2.2)

/-- Extend a closure triple backwards along an edge without input. -/
private def clExt (F : List ℕ) (c : ℕ × Bool × ℕ) (e : Edge) : List (ℕ × Bool × ℕ) :=
  bif (e.2.2 == c.1) && (e.2.1.1.length == 0) then [(e.1, isFin F e.1 || c.2.1, c.2.2)] else []

/-- One round of the closure computation. -/
private def clStep (t : BuchiTransducer ℕ ℕ) (C : List (ℕ × Bool × ℕ)) :
    List (ℕ × Bool × ℕ) :=
  C ++ C.flatMap fun c => t.edges.flatMap fun e => clExt t.finalStates c e

/-- The starting triples of the closure computation. -/
private def clBase (t : BuchiTransducer ℕ ℕ) : List (ℕ × Bool × ℕ) :=
  (stateList t).map fun p => (p, isFin t.finalStates p, p)

/-- The number of rounds after which membership of each triple is stable;
the list may still gain repeated entries. -/
private def clBound (t : BuchiTransducer ℕ ℕ) : ℕ :=
  2 * (stateList t).length * (stateList t).length

/-- Iterated closure rounds. -/
private def clIter (t : BuchiTransducer ℕ ℕ) (n : ℕ) : List (ℕ × Bool × ℕ) :=
  (clStep t)^[n] (clBase t)

/-- Triples `(p, f, q)`: a path without input from `p` to `q`; `f` records a final state on it. -/
private def closure (t : BuchiTransducer ℕ ℕ) : List (ℕ × Bool × ℕ) :=
  clIter t (clBound t)

/-- The name of the state of the projection automaton. -/
private def st (q : ℕ) (w : List ℕ) (b : Bool) : ℕ := encode (q, w, b)

/-- Edges of the projection automaton that start a new edge of the transducer. -/
private def macroOf (c : ℕ × Bool × ℕ) (e : Edge) : List (ℕ × ℕ × ℕ) :=
  bif (e.1 == c.2.2) && !(e.2.1.1.length == 0) then
    [(st c.1 [] false, e.2.1.1.headI, st e.2.2 e.2.1.1.tail c.2.1),
      (st c.1 [] true, e.2.1.1.headI, st e.2.2 e.2.1.1.tail c.2.1)]
  else []

/-- Edges of the projection automaton reading the rest of an input block. -/
private def midOf (e : Edge) (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(st e.2.2 (e.2.1.1.drop j) false, e.2.1.1.getD j 0, st e.2.2 (e.2.1.1.drop (j + 1)) false),
    (st e.2.2 (e.2.1.1.drop j) true, e.2.1.1.getD j 0, st e.2.2 (e.2.1.1.drop (j + 1)) true)]

/-- All edges of the projection automaton. -/
private def projEdges (t : BuchiTransducer ℕ ℕ) : List (ℕ × ℕ × ℕ) :=
  ((closure t).flatMap fun c => t.edges.flatMap fun e => macroOf c e) ++
    t.edges.flatMap fun e => (List.range e.2.1.1.length).flatMap fun j => midOf e j

/-- Accepting states of the projection automaton. -/
private def projAcc (t : BuchiTransducer ℕ ℕ) : List ℕ :=
  (stateList t).map (fun p => st p [] true) ++
    t.edges.flatMap fun e => (List.range (e.2.1.1.length + 1)).map fun j =>
      st e.2.2 (e.2.1.1.drop j) true

/-- The Büchi automaton on letters of the input projection of an accepting run. -/
private def proj (t : BuchiTransducer ℕ ℕ) : BuchiTable ℕ :=
  ⟨st t.initial [] false, projAcc t, projEdges t⟩

/-! ### Primitive recursiveness -/

section Prim

variable {α : Type*} [Primcodable α]

private theorem prim_table {L : Type*} [Primcodable L] {f : α → BuchiTable L}
    (h : Primrec fun a => ((f a).initial, (f a).finalStates, (f a).edges)) : Primrec f :=
  Primrec.of_equiv_symm.comp h

private theorem prim_initial {L : Type*} [Primcodable L] :
    Primrec (BuchiTable.initial : BuchiTable L → ℕ) :=
  Primrec.fst.comp Primrec.of_equiv

private theorem prim_final {L : Type*} [Primcodable L] :
    Primrec (BuchiTable.finalStates : BuchiTable L → List ℕ) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

private theorem prim_edges {L : Type*} [Primcodable L] :
    Primrec (BuchiTable.edges : BuchiTable L → List (ℕ × L × ℕ)) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)

private theorem prim_isFin : Primrec₂ isFin :=
  Primrec.list_any Primrec.fst (Primrec.beq.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left))

private theorem prim_e1 : Primrec fun e : Edge => e.1 := Primrec.fst
private theorem prim_eu : Primrec fun e : Edge => e.2.1.1 :=
  Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
private theorem prim_ev : Primrec fun e : Edge => e.2.1.2 :=
  Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
private theorem prim_el : Primrec fun e : Edge => e.2.1 := Primrec.fst.comp Primrec.snd
private theorem prim_e2 : Primrec fun e : Edge => e.2.2 := Primrec.snd.comp Primrec.snd

private theorem prim_swapE : Primrec swapE :=
  Primrec.pair prim_e1 (Primrec.pair (Primrec.pair prim_ev prim_eu) prim_e2)

private theorem prim_swapT : Primrec swapT :=
  prim_table (Primrec.pair prim_initial (Primrec.pair prim_final
    (Primrec.list_map prim_edges (prim_swapE.comp Primrec.snd).to₂)))

private theorem prim_nxt : Primrec fun p : (List ℕ × Edge) × Bool => nxt p.1.1 p.2 p.1.2 :=
  Primrec.cond Primrec.snd
    (Primrec.beq.comp (Primrec.list_length.comp (prim_ev.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const 0))
    (prim_isFin.comp (Primrec.fst.comp Primrec.fst) (prim_e1.comp (Primrec.snd.comp Primrec.fst)))

private theorem prim_dEdge : Primrec fun p : (List ℕ × Edge) × Bool => dEdge p.1.1 p.1.2 p.2 :=
  Primrec.pair
    (Primrec.encode.comp (Primrec.pair (prim_e1.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd))
    (Primrec.pair (prim_el.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.encode.comp (Primrec.pair (prim_e2.comp (Primrec.snd.comp Primrec.fst))
        prim_nxt)))

private theorem prim_degen : Primrec degen := by
  refine prim_table (Primrec.pair (Primrec.encode.comp (Primrec.pair prim_initial
    (Primrec.const false))) (Primrec.pair (Primrec.list_map prim_final
      (Primrec.encode.comp (Primrec.pair Primrec.snd (Primrec.const false))).to₂)
      (Primrec.list_flatMap prim_edges ?_)))
  have h : ∀ c : Bool, Primrec fun p : BuchiTransducer ℕ ℕ × Edge =>
      dEdge p.1.finalStates p.2 c := fun c =>
    prim_dEdge.comp (Primrec.pair (Primrec.pair (prim_final.comp Primrec.fst) Primrec.snd)
      (Primrec.const c))
  exact (Primrec.list_cons.comp (h false)
    (Primrec.list_cons.comp (h true) (Primrec.const []))).to₂

private theorem prim_stateList : Primrec stateList :=
  Primrec.list_cons.comp prim_initial (Primrec.list_append.comp
    (Primrec.list_append.comp prim_final
      (Primrec.list_map prim_edges (prim_e1.comp Primrec.snd).to₂))
    (Primrec.list_map prim_edges (prim_e2.comp Primrec.snd).to₂))

private theorem prim_clExt :
    Primrec fun p : (List ℕ × (ℕ × Bool × ℕ)) × Edge => clExt p.1.1 p.1.2 p.2 := by
  have he : Primrec fun p : (List ℕ × (ℕ × Bool × ℕ)) × Edge => p.2 := Primrec.snd
  have hc : Primrec fun p : (List ℕ × (ℕ × Bool × ℕ)) × Edge => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  refine Primrec.cond (Primrec.and.comp (Primrec.beq.comp (prim_e2.comp he)
    (Primrec.fst.comp hc)) (Primrec.beq.comp (Primrec.list_length.comp (prim_eu.comp he))
      (Primrec.const 0))) (Primrec.list_cons.comp (Primrec.pair (prim_e1.comp he)
        (Primrec.pair (Primrec.or.comp (prim_isFin.comp (Primrec.fst.comp Primrec.fst)
          (prim_e1.comp he)) (Primrec.fst.comp (Primrec.snd.comp hc)))
          (Primrec.snd.comp (Primrec.snd.comp hc)))) (Primrec.const [])) (Primrec.const [])

private theorem prim_clStep : Primrec₂ clStep := by
  refine Primrec.list_append.comp Primrec.snd (Primrec.list_flatMap Primrec.snd ?_)
  refine Primrec.list_flatMap (prim_edges.comp (Primrec.fst.comp Primrec.fst)) ?_
  exact (prim_clExt.comp (Primrec.pair (Primrec.pair
    (prim_final.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂

private theorem prim_closure : Primrec closure := by
  refine Primrec.nat_iterate ?_ ?_ prim_clStep
  · exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.list_length.comp prim_stateList)) (Primrec.list_length.comp prim_stateList)
  · exact Primrec.list_map prim_stateList (Primrec.pair Primrec.snd (Primrec.pair
      (prim_isFin.comp (prim_final.comp Primrec.fst) Primrec.snd) Primrec.snd)).to₂

private theorem prim_st : Primrec fun p : ℕ × List ℕ × Bool => st p.1 p.2.1 p.2.2 :=
  Primrec.encode

private theorem prim_macroOf :
    Primrec fun p : (ℕ × Bool × ℕ) × Edge => macroOf p.1 p.2 := by
  have he : Primrec fun p : (ℕ × Bool × ℕ) × Edge => p.2 := Primrec.snd
  have hc : Primrec fun p : (ℕ × Bool × ℕ) × Edge => p.1 := Primrec.fst
  have hm : ∀ b : Bool, Primrec fun p : (ℕ × Bool × ℕ) × Edge =>
      (st p.1.1 [] b, p.2.2.1.1.headI, st p.2.2.2 p.2.2.1.1.tail p.1.2.1) := fun b =>
    Primrec.pair (prim_st.comp (Primrec.pair (Primrec.fst.comp hc) (Primrec.const ([], b))))
      (Primrec.pair (Primrec.list_headI.comp (prim_eu.comp he))
        (prim_st.comp (Primrec.pair (prim_e2.comp he) (Primrec.pair
          (Primrec.list_tail.comp (prim_eu.comp he)) (Primrec.fst.comp (Primrec.snd.comp hc))))))
  exact Primrec.cond (Primrec.and.comp (Primrec.beq.comp (prim_e1.comp he)
    (Primrec.snd.comp (Primrec.snd.comp hc))) (Primrec.not.comp (Primrec.beq.comp
      (Primrec.list_length.comp (prim_eu.comp he)) (Primrec.const 0))))
    (Primrec.list_cons.comp (hm false) (Primrec.list_cons.comp (hm true) (Primrec.const [])))
    (Primrec.const [])

private theorem prim_midOf : Primrec fun p : Edge × ℕ => midOf p.1 p.2 := by
  have he : Primrec fun p : Edge × ℕ => p.1 := Primrec.fst
  have hm : ∀ b : Bool, Primrec fun p : Edge × ℕ =>
      (st p.1.2.2 (p.1.2.1.1.drop p.2) b, p.1.2.1.1.getD p.2 0,
        st p.1.2.2 (p.1.2.1.1.drop (p.2 + 1)) b) := fun b =>
    Primrec.pair (prim_st.comp (Primrec.pair (prim_e2.comp he) (Primrec.pair
      (Primrec.list_drop.comp Primrec.snd (prim_eu.comp he)) (Primrec.const b))))
      (Primrec.pair ((Primrec.list_getD 0).comp (prim_eu.comp he) Primrec.snd)
        (prim_st.comp (Primrec.pair (prim_e2.comp he) (Primrec.pair
          (Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) (prim_eu.comp he))
          (Primrec.const b)))))
  exact Primrec.list_cons.comp (hm false) (Primrec.list_cons.comp (hm true) (Primrec.const []))

private theorem prim_proj : Primrec proj := by
  refine prim_table (Primrec.pair (prim_st.comp (Primrec.pair prim_initial
    (Primrec.const ([], false)))) (Primrec.pair ?_ ?_))
  · refine Primrec.list_append.comp (Primrec.list_map prim_stateList
      (prim_st.comp (Primrec.pair Primrec.snd (Primrec.const ([], true)))).to₂)
      (Primrec.list_flatMap prim_edges ?_)
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.list_length.comp (prim_eu.comp Primrec.snd)))) ?_
    exact (prim_st.comp (Primrec.pair (prim_e2.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.list_drop.comp Primrec.snd
        (prim_eu.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const true)))).to₂
  · refine Primrec.list_append.comp (Primrec.list_flatMap prim_closure ?_)
      (Primrec.list_flatMap prim_edges ?_)
    · exact (Primrec.list_flatMap (prim_edges.comp Primrec.fst)
        (prim_macroOf.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂
    · exact (Primrec.list_flatMap (Primrec.list_range.comp
        (Primrec.list_length.comp (prim_eu.comp Primrec.snd)))
        (prim_midOf.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂

private theorem computable_project :
    Computable fun t : BuchiTransducer ℕ ℕ => (proj (degen t), proj (degen (swapT t))) :=
  (Primrec.pair (prim_proj.comp prim_degen)
    (prim_proj.comp (prim_degen.comp prim_swapT))).to_comp

end Prim

/-! ### Runs as sequences of edges -/

section Runs

/-- A sequence of edges of a table forming a path from the initial state. -/
private def IsRun {L : Type*} (t : BuchiTable L) (es : ωSequence (ℕ × L × ℕ)) : Prop :=
  (es 0).1 = t.initial ∧ (∀ i, es i ∈ t.edges) ∧ ∀ i, (es (i + 1)).1 = (es i).2.2

/-- An accepting path: some final state is the source of infinitely many of its edges. -/
private def Good {L : Type*} (t : BuchiTable L) (es : ωSequence (ℕ × L × ℕ)) : Prop :=
  IsRun t es ∧ ∃ᶠ i in atTop, (es i).1 ∈ t.finalStates

private theorem mem_states_fst {L : Type*} {t : BuchiTable L} {e : ℕ × L × ℕ}
    (h : e ∈ t.edges) : e.1 ∈ t.states := by
  simp only [BuchiTable.states, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl (Or.inr ⟨e, h, rfl⟩))

private theorem accepts_iff {L : Type*} (t : BuchiTable L) (l : ωSequence L) :
    ωAcceptor.Accepts t.toBuchi l ↔ ∃ es, Good t es ∧ es.map (fun e => e.2.1) = l := by
  constructor
  · rintro ⟨ss, hrun, hinf⟩
    exact ⟨⟨fun i => ((ss i).val, l i, (ss (i + 1)).val)⟩,
      ⟨⟨hrun.start, fun i => hrun.trans i, fun _ => rfl⟩, hinf⟩, rfl⟩
  · rintro ⟨es, ⟨⟨h0, hE, hc⟩, hinf⟩, rfl⟩
    refine ⟨⟨fun i => ⟨(es i).1, mem_states_fst (hE i)⟩⟩, ⟨h0, fun i => ?_⟩, hinf⟩
    change ((es i).1, (es i).2.1, (es (i + 1)).1) ∈ t.edges
    rw [hc i]
    exact hE i

end Runs

/-! ### Words spelled by blocks -/

section Spelling

open ωSequence

private theorem prefix_of_append {α : Type*} {l m : List α} {x : ωSequence α} {L : ℕ}
    (h : l ++ m = x.take L) : l = x.take l.length := by
  have hL : l.length ≤ L := by
    have := congrArg List.length h
    rw [List.length_append, length_take] at this
    omega
  have := congrArg (List.take l.length) h
  rwa [List.take_left, take_take, Nat.min_eq_right hL] at this

private theorem length_flatten_take_mono {α : Type*} (b : ωSequence (List α)) {n m : ℕ}
    (h : n ≤ m) : (b.take n).flatten.length ≤ (b.take m).flatten.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [take_add, List.flatten_append, List.length_append]
  omega

private theorem spells_map {α β : Type*} (g : α → β) {b : ωSequence (List α)}
    {x : ωSequence α} (h : b.Spells x) : (b.map (List.map g)).Spells (x.map g) := by
  have hl : ∀ n, ((b.map (List.map g)).take n).flatten = ((b.take n).flatten).map g := by
    intro n
    rw [← map_take, ← List.map_flatten]
  refine ⟨fun n => ?_, fun k => ?_⟩
  · rw [hl, List.length_map, ← map_take, ← h.1 n]
  · obtain ⟨n, hn⟩ := h.2 k
    exact ⟨n, by rw [hl, List.length_map]; exact hn⟩

private theorem spells_flatten {α : Type*} [Inhabited α] {b : ωSequence (List α)}
    (hb : ∀ k, 0 < (b k).length) : b.Spells b.flatten := by
  have hlen : ∀ n, (b.take n).flatten.length = b.cumLen n := by
    intro n
    rw [List.length_flatten, map_length_take_sum]
  refine ⟨fun n => ?_, fun k => ⟨k, ?_⟩⟩
  · rw [hlen, flatten_take hb]
  · rw [hlen]
    exact (cumLen_strictMono hb).id_le k

private theorem flatten_map {α β : Type*} [Inhabited α] [Inhabited β] (g : α → β)
    {G : ωSequence (List α)} (hpos : ∀ k, 0 < (G k).length) :
    (G.map (List.map g)).flatten = G.flatten.map g := by
  have hpos' : ∀ k, 0 < ((G.map (List.map g)) k).length := by
    intro k
    simpa [get_map] using hpos k
  exact (spells_flatten hpos').eq_of_spells (spells_map g (spells_flatten hpos))

private theorem spells_productive {α : Type*} {b : ωSequence (List α)} {x : ωSequence α}
    (h : b.Spells x) : ∀ N, ∃ n, N ≤ n ∧ b n ≠ [] := by
  intro N
  by_contra hne
  simp only [not_exists, not_and, ne_eq, not_not] at hne
  have hconst : ∀ d, (b.take (N + d)).flatten = (b.take N).flatten := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, take_succ', List.flatten_append, ih, hne _ (by omega)]
      simp
  obtain ⟨n, hn⟩ := h.2 ((b.take N).flatten.length + 1)
  rcases le_or_gt n N with hle | hlt
  · have := length_flatten_take_mono b hle
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    rw [hconst] at hn
    omega

private theorem exists_seg {f : ℕ → ℕ} (hm : StrictMono f) (h0 : f 0 = 0) (n : ℕ) :
    ∃ k, f k ≤ n ∧ n < f (k + 1) :=
  ⟨Nat.segment f n, Nat.segment_lower_bound hm h0 n, Nat.segment_upper_bound hm h0 n⟩

private theorem take_flatten_add {α : Type*} [Inhabited α] {G : ωSequence (List α)}
    (hpos : ∀ k, 0 < (G k).length) (k j : ℕ) (hj : j ≤ (G k).length) :
    G.flatten.take (G.cumLen k + j) = G.flatten.take (G.cumLen k) ++ (G k).take j := by
  rw [take_add]
  congr 1
  have he := extract_flatten hpos k
  rw [extract_eq_drop_take, cumLen_succ, Nat.add_sub_cancel_left] at he
  rw [← he, take_take, Nat.min_eq_right hj]

private theorem flatten_take_group {α : Type*} [Inhabited α] {G : ωSequence (List (List α))}
    (hpos : ∀ k, 0 < (G k).length) (k : ℕ) :
    ((G.map List.flatten).take k).flatten = (G.flatten.take (G.cumLen k)).flatten := by
  rw [← map_take, ← List.flatten_flatten, flatten_take hpos]

private theorem spells_group {α : Type*} [Inhabited α] {G : ωSequence (List (List α))}
    (hpos : ∀ k, 0 < (G k).length) {x : ωSequence α} :
    G.flatten.Spells x ↔ (G.map List.flatten).Spells x := by
  have hm := cumLen_strictMono hpos
  constructor
  · intro h
    refine ⟨fun k => ?_, fun m => ?_⟩
    · rw [flatten_take_group hpos]
      exact h.1 _
    · obtain ⟨n, hn⟩ := h.2 m
      refine ⟨n, ?_⟩
      rw [flatten_take_group hpos]
      exact hn.trans (length_flatten_take_mono _ (hm.id_le n))
  · intro h
    refine ⟨fun n => ?_, fun m => ?_⟩
    · obtain ⟨k, lb, ub⟩ := exists_seg hm cumLen_zero n
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lb
      rw [cumLen_succ] at ub
      have hfull := h.1 (k + 1)
      rw [flatten_take_group hpos, cumLen_succ, take_flatten_add hpos k _ le_rfl,
        List.take_length] at hfull
      rw [take_flatten_add hpos k j (by omega)]
      have key : (G.flatten.take (G.cumLen k) ++ (G k).take j).flatten ++ ((G k).drop j).flatten =
          x.take (G.flatten.take (G.cumLen k) ++ G k).flatten.length := by
        rw [← List.flatten_append, List.append_assoc, List.take_append_drop]
        exact hfull
      exact prefix_of_append key
    · obtain ⟨k, hk⟩ := h.2 m
      exact ⟨G.cumLen k, by rwa [← flatten_take_group hpos]⟩

end Spelling

/-! ### Cutting a sequence after each occurrence of a predicate -/

section Cut

/-- `cut P h (k + 1) - 1` is the first index at or after `cut P h k` satisfying `P`. -/
private noncomputable def cut (P : ℕ → Prop) (h : ∀ N, ∃ n, N ≤ n ∧ P n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => @Nat.find _ (Classical.decPred _) (h (cut P h k)) + 1

private theorem cut_spec (P : ℕ → Prop) (h : ∀ N, ∃ n, N ≤ n ∧ P n) (k : ℕ) :
    cut P h k < cut P h (k + 1) ∧ P (cut P h (k + 1) - 1) ∧
      ∀ i, cut P h k ≤ i → i < cut P h (k + 1) - 1 → ¬ P i := by
  have hs := @Nat.find_spec _ (Classical.decPred _) (h (cut P h k))
  have hc : cut P h (k + 1) = @Nat.find _ (Classical.decPred _) (h (cut P h k)) + 1 := rfl
  refine ⟨by omega, by rw [hc, Nat.add_sub_cancel]; exact hs.2, fun i hi1 hi2 hP => ?_⟩
  rw [hc, Nat.add_sub_cancel] at hi2
  exact @Nat.find_min _ (Classical.decPred _) (h (cut P h k)) _ hi2 ⟨hi1, hP⟩

private theorem cut_strictMono (P : ℕ → Prop) (h : ∀ N, ∃ n, N ≤ n ∧ P n) :
    StrictMono (cut P h) :=
  strictMono_nat_of_lt_succ fun k => (cut_spec P h k).1

private theorem exists_cut (P : ℕ → Prop) (h : ∀ N, ∃ n, N ≤ n ∧ P n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧ ∀ k, f k < f (k + 1) ∧ P (f (k + 1) - 1) ∧
      ∀ i, f k ≤ i → i < f (k + 1) - 1 → ¬ P i :=
  ⟨cut P h, cut_strictMono P h, rfl, cut_spec P h⟩

private theorem mem_extract' {α : Type*} (xs : ωSequence α) {m n : ℕ} {a : α}
    (h : a ∈ xs.extract m n) : ∃ i, m ≤ i ∧ i < n ∧ a = xs i := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  rw [ωSequence.length_extract] at hk
  exact ⟨m + k, by omega, by omega, ωSequence.get_extract hk⟩

private theorem mem_extract {α : Type*} (xs : ωSequence α) {m n i : ℕ} (h1 : m ≤ i)
    (h2 : i < n) : xs i ∈ xs.extract m n := by
  rw [List.mem_iff_getElem]
  refine ⟨i - m, by rw [ωSequence.length_extract]; omega, ?_⟩
  rw [ωSequence.get_extract (by omega)]
  congr 1
  omega

private theorem exists_spells {α : Type*} [Inhabited α] {b : ωSequence (List α)}
    (h : ∀ N, ∃ n, N ≤ n ∧ b n ≠ []) : ∃ x, b.Spells x := by
  have hm := cut_strictMono _ h
  have hbG : (b.toSegs (cut _ h)).flatten = b := ωSequence.strictMono_flatten hm rfl b
  have hpos : ∀ k, 0 < ((b.toSegs (cut _ h)) k).length := by
    intro k
    rw [ωSequence.toSegs_def, ωSequence.length_extract]
    have := hm (Nat.lt_add_one k)
    omega
  have hCpos : ∀ k, 0 < (((b.toSegs (cut _ h)).map List.flatten) k).length := by
    intro k
    rw [ωSequence.get_map, List.length_pos_iff, Ne, List.flatten_eq_nil_iff]
    intro hall
    obtain ⟨hlt, hP, -⟩ := cut_spec _ h k
    exact hP (hall _ (mem_extract b (by omega) (by omega)))
  have hs := (spells_group hpos).2 (spells_flatten hCpos)
  rw [hbG] at hs
  exact ⟨_, hs⟩

end Cut

/-! ### Flattening sequences of finite paths -/

section Flatten

open ωSequence

private theorem frequently_flatten {α : Type*} [Inhabited α] {G : ωSequence (List α)}
    (hpos : ∀ k, 0 < (G k).length) (P : α → Prop) :
    (∃ᶠ n in atTop, P (G.flatten n)) ↔ ∃ᶠ k in atTop, ∃ a ∈ G k, P a := by
  have hm := cumLen_strictMono hpos
  simp only [Filter.frequently_atTop]
  constructor
  · intro h K
    obtain ⟨n, hn, hP⟩ := h (G.cumLen K)
    obtain ⟨k, lb, ub⟩ := exists_seg hm cumLen_zero n
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lb
    rw [cumLen_succ] at ub
    have hj : j < (G k).length := by omega
    refine ⟨k, ?_, _, List.getElem_mem hj, ?_⟩
    · have : K < k + 1 := hm.lt_iff_lt.mp (by rw [cumLen_succ]; omega)
      omega
    · rwa [flatten_get_add _ hj hpos] at hP
  · intro h N
    obtain ⟨k, hk, a, ha, hP⟩ := h N
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    refine ⟨G.cumLen k + j, ?_, by rwa [flatten_get_add _ hj hpos]⟩
    have : k ≤ G.cumLen k := hm.id_le k
    omega

private theorem flatten_chain {α : Type*} [Inhabited α] (R : α → α → Prop)
    {G : ωSequence (List α)} (hpos : ∀ k, 0 < (G k).length)
    (hin : ∀ k j (h : j + 1 < (G k).length), R (G k)[j] (G k)[j + 1])
    (hcross : ∀ k, R ((G k)[(G k).length - 1]'(Nat.sub_lt (hpos k) Nat.one_pos))
      ((G (k + 1))[0]'(hpos _))) (n : ℕ) :
    R (G.flatten n) (G.flatten (n + 1)) := by
  have hm := cumLen_strictMono hpos
  obtain ⟨k, lb, ub⟩ := exists_seg hm cumLen_zero n
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lb
  rw [cumLen_succ] at ub
  have hj : j < (G k).length := by omega
  rw [flatten_get_add _ hj hpos]
  by_cases hj1 : j + 1 < (G k).length
  · rw [Nat.add_assoc, flatten_get_add _ hj1 hpos]
    exact hin k j hj1
  · have he : G.cumLen k + j + 1 = G.cumLen (k + 1) + 0 := by
      rw [cumLen_succ]
      omega
    rw [he, flatten_get_add _ (hpos _) hpos]
    have hj' : j = (G k).length - 1 := by omega
    subst hj'
    exact hcross k

/-- A finite path from `p` to `q`. -/
private def Walk {L : Type*} : ℕ → List (ℕ × L × ℕ) → ℕ → Prop
  | p, [], q => p = q
  | p, e :: l, q => e.1 = p ∧ Walk e.2.2 l q

private theorem walk_append {L : Type*} {p q : ℕ} {l₁ l₂ : List (ℕ × L × ℕ)} :
    Walk p (l₁ ++ l₂) q ↔ ∃ m, Walk p l₁ m ∧ Walk m l₂ q := by
  induction l₁ generalizing p with
  | nil => exact ⟨fun h => ⟨p, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
  | cons e l ih =>
    simp only [List.cons_append, Walk, ih]
    exact ⟨fun ⟨h1, m, h2, h3⟩ => ⟨m, ⟨h1, h2⟩, h3⟩, fun ⟨m, ⟨h1, h2⟩, h3⟩ => ⟨h1, m, h2, h3⟩⟩

private theorem walk_singleton {L : Type*} {p q : ℕ} {e : ℕ × L × ℕ} :
    Walk p [e] q ↔ e.1 = p ∧ e.2.2 = q := Iff.rfl

private theorem walk_get {L : Type*} {p q : ℕ} {l : List (ℕ × L × ℕ)} (h : Walk p l q)
    (j : ℕ) (hj : j + 1 < l.length) : l[j + 1].1 = l[j].2.2 := by
  induction l generalizing p j with
  | nil => simp at hj
  | cons e l ih =>
    cases l with
    | nil => simp at hj
    | cons e' l' =>
      cases j with
      | zero => exact h.2.1
      | succ j => exact ih h.2 j (by simpa using hj)

private theorem walk_head {L : Type*} {p q : ℕ} {l : List (ℕ × L × ℕ)} (h : Walk p l q)
    (hl : 0 < l.length) : l[0].1 = p := by
  cases l with
  | nil => simp at hl
  | cons e l => exact h.1

private theorem walk_last {L : Type*} {p q : ℕ} {l : List (ℕ × L × ℕ)} (h : Walk p l q)
    (hl : 0 < l.length) : l[l.length - 1].2.2 = q := by
  induction l generalizing p with
  | nil => simp at hl
  | cons e l ih =>
    cases l with
    | nil => exact h.2
    | cons e' l' => simpa using ih h.2 (by simp)

private theorem walk_extract {L : Type*} {es : ωSequence (ℕ × L × ℕ)}
    (hc : ∀ i, (es (i + 1)).1 = (es i).2.2) (m d : ℕ) :
    Walk (es m).1 (es.extract m (m + d)) (es (m + d)).1 := by
  induction d with
  | zero => simp [Walk]
  | succ d ih =>
    rw [← Nat.add_assoc, extract_succ_right (by omega), walk_append]
    exact ⟨_, ih, rfl, (hc _).symm⟩

end Flatten

/-! ### Degeneralization and the exchange of tapes -/

section Degen

private theorem isFin_iff {F : List ℕ} {p : ℕ} : isFin F p = true ↔ p ∈ F := by
  simp [isFin]

private theorem mem_degen {t : BuchiTransducer ℕ ℕ} {d : Edge} :
    d ∈ (degen t).edges ↔ ∃ e ∈ t.edges, ∃ c, d = dEdge t.finalStates e c := by
  simp only [degen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact ⟨e, he, _, h⟩
    · exact ⟨e, he, _, h⟩
  · rintro ⟨e, he, c, rfl⟩
    refine ⟨e, he, ?_⟩
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The bits of the degeneralized run over a run of the transducer. -/
private def bits (F : List ℕ) (es : ωSequence Edge) : ℕ → Bool
  | 0 => false
  | i + 1 => nxt F (bits F es i) (es i)

private theorem exists_switch (c : ℕ → Bool) (a d : ℕ) (ha : c a = true) (hb : c (a + d) = false) :
    ∃ m, a ≤ m ∧ m < a + d ∧ c m = true ∧ c (m + 1) = false := by
  induction d with
  | zero => simp [ha] at hb
  | succ d ih =>
    cases h : c (a + d) with
    | true => exact ⟨a + d, by omega, by omega, h, hb⟩
    | false =>
      obtain ⟨m, h1, h2, h3, h4⟩ := ih h
      exact ⟨m, h1, by omega, h3, h4⟩

private theorem degen_iff (t : BuchiTransducer ℕ ℕ) (x : ωSequence ℕ) :
    (∃ es, Good (degen t) es ∧ (es.map fun e => e.2.1.1).Spells x) ↔
      ∃ es, Good t es ∧ (∀ N, ∃ n, N ≤ n ∧ (es n).2.1.2 ≠ []) ∧
        (es.map fun e => e.2.1.1).Spells x := by
  constructor
  · rintro ⟨es1, ⟨⟨h0, hE, hc⟩, hinf⟩, hx⟩
    have hmem : ∀ i, ∃ e ∈ t.edges, ∃ c, es1 i = dEdge t.finalStates e c :=
      fun i => mem_degen.1 (hE i)
    choose e he c hec using hmem
    have hch : ∀ i, (e (i + 1)).1 = (e i).2.2 ∧ c (i + 1) = nxt t.finalStates (c i) (e i) := by
      intro i
      have := hc i
      rw [hec (i + 1), hec i] at this
      simpa only [dEdge, Encodable.encode_inj, Prod.mk.injEq] using this
    have hst : (e 0).1 = t.initial ∧ c 0 = false := by
      have := h0
      rw [hec 0] at this
      simpa only [degen, dEdge, Encodable.encode_inj, Prod.mk.injEq] using this
    have hacc : ∃ᶠ i in atTop, (e i).1 ∈ t.finalStates ∧ c i = false := by
      refine hinf.mono fun i hi => ?_
      rw [hec i] at hi
      simp only [degen, dEdge, List.mem_map, Encodable.encode_inj, Prod.mk.injEq] at hi
      obtain ⟨p, hp, h1, h2⟩ := hi
      exact ⟨h1 ▸ hp, h2.symm⟩
    refine ⟨⟨e⟩, ⟨⟨hst.1, he, fun i => (hch i).1⟩, hacc.mono fun i hi => hi.1⟩, ?_, ?_⟩
    · intro N
      obtain ⟨i, hi, hiF, hic⟩ := Filter.frequently_atTop.1 hacc N
      have hc1 : c (i + 1) = true := by
        rw [(hch i).2, hic]
        exact isFin_iff.2 hiF
      obtain ⟨j, hj, -, hjc⟩ := Filter.frequently_atTop.1 hacc (i + 1)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      obtain ⟨m, hm1, -, hm3, hm4⟩ := exists_switch c (i + 1) d hc1 hjc
      refine ⟨m, by omega, fun hv => ?_⟩
      rw [(hch m).2, hm3] at hm4
      have hv0 : (e m).2.1.2.length = 0 := List.length_eq_zero_iff.2 hv
      simp [nxt, hv0] at hm4
    · have hmap : (es1.map fun e => e.2.1.1) = (ωSequence.mk e).map fun e => e.2.1.1 := by
        refine ωSequence.ext fun i => ?_
        simp only [ωSequence.get_map, hec, dEdge]
        rfl
      rwa [hmap] at hx
  · rintro ⟨es, ⟨⟨h0, hE, hc⟩, hinf⟩, hv, hx⟩
    refine ⟨⟨fun i => dEdge t.finalStates (es i) (bits t.finalStates es i)⟩,
      ⟨⟨?_, fun i => mem_degen.2 ⟨es i, hE i, _, rfl⟩, fun i => ?_⟩, ?_⟩, hx⟩
    · change encode ((es 0).1, false) = encode (t.initial, false)
      rw [h0]
    · change encode ((es (i + 1)).1, bits t.finalStates es (i + 1)) =
        encode ((es i).2.2, nxt t.finalStates (bits t.finalStates es i) (es i))
      rw [hc i]
      rfl
    · have h1 : ∀ N, ∃ i, N ≤ i ∧ bits t.finalStates es i = false := by
        intro N
        obtain ⟨m, hm, hvm⟩ := hv N
        cases h : bits t.finalStates es m with
        | false => exact ⟨m, hm, h⟩
        | true =>
          refine ⟨m + 1, by omega, ?_⟩
          change nxt t.finalStates (bits t.finalStates es m) (es m) = false
          simp [nxt, h, hvm]
      have h2 : ∀ d a, bits t.finalStates es a = false → (es (a + d)).1 ∈ t.finalStates →
          ∃ i, a ≤ i ∧ bits t.finalStates es i = false ∧ (es i).1 ∈ t.finalStates := by
        intro d
        induction d with
        | zero => exact fun a ha hF => ⟨a, le_rfl, ha, hF⟩
        | succ d ih =>
          intro a ha hF
          by_cases haF : (es a).1 ∈ t.finalStates
          · exact ⟨a, le_rfl, ha, haF⟩
          · have ha1 : bits t.finalStates es (a + 1) = false := by
              change nxt t.finalStates (bits t.finalStates es a) (es a) = false
              rw [ha]
              cases h : isFin t.finalStates (es a).1 with
              | false => simp [nxt, h]
              | true => exact absurd (isFin_iff.1 h) haF
            obtain ⟨i, hi, h3, h4⟩ := ih (a + 1) ha1 (by rwa [Nat.add_right_comm, Nat.add_assoc])
            exact ⟨i, by omega, h3, h4⟩
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨a, ha, hab⟩ := h1 N
      obtain ⟨j, hj, hjF⟩ := Filter.frequently_atTop.1 hinf a
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      obtain ⟨i, hi, hib, hiF⟩ := h2 d a hab hjF
      refine ⟨i, by omega, ?_⟩
      change encode ((es i).1, bits t.finalStates es i) ∈
        t.finalStates.map fun p => encode (p, false)
      rw [hib]
      exact List.mem_map_of_mem hiF

private theorem realizes_iff (t : BuchiTransducer ℕ ℕ) (x y : ωSequence ℕ) :
    t.Realizes x y ↔ ∃ es, Good t es ∧ (es.map fun e => e.2.1.1).Spells x ∧
      (es.map fun e => e.2.1.2).Spells y := by
  constructor
  · rintro ⟨labels, hacc, hx, hy⟩
    obtain ⟨es, hg, rfl⟩ := (accepts_iff t labels).1 hacc
    exact ⟨es, hg, hx, hy⟩
  · rintro ⟨es, hg, hx, hy⟩
    exact ⟨_, (accepts_iff t _).2 ⟨es, hg, rfl⟩, hx, hy⟩

private theorem mem_domain_iff (t : BuchiTransducer ℕ ℕ) (x : ωSequence ℕ) :
    x ∈ t.domain ↔ ∃ es, Good t es ∧ (∀ N, ∃ n, N ≤ n ∧ (es n).2.1.2 ≠ []) ∧
      (es.map fun e => e.2.1.1).Spells x := by
  constructor
  · rintro ⟨y, hxy⟩
    obtain ⟨es, hg, hx, hy⟩ := (realizes_iff t x y).1 hxy
    exact ⟨es, hg, spells_productive hy, hx⟩
  · rintro ⟨es, hg, hv, hx⟩
    obtain ⟨y, hy⟩ := exists_spells (b := es.map fun e : Edge => e.2.1.2) hv
    exact ⟨y, (realizes_iff t x y).2 ⟨es, hg, hx, hy⟩⟩

private theorem good_swap {t : BuchiTransducer ℕ ℕ} {es : ωSequence Edge} (h : Good t es) :
    Good (swapT t) (es.map swapE) := by
  obtain ⟨⟨h0, hE, hc⟩, hinf⟩ := h
  exact ⟨⟨h0, fun i => List.mem_map_of_mem (hE i), hc⟩, hinf⟩

private theorem good_unswap {t : BuchiTransducer ℕ ℕ} {es : ωSequence Edge}
    (h : Good (swapT t) es) : Good t (es.map swapE) := by
  obtain ⟨⟨h0, hE, hc⟩, hinf⟩ := h
  refine ⟨⟨h0, fun i => ?_, hc⟩, hinf⟩
  obtain ⟨e, he, hee⟩ := List.mem_map.1 (hE i)
  change swapE (es i) ∈ t.edges
  rw [← hee]
  exact he

private theorem mem_image_iff (t : BuchiTransducer ℕ ℕ) (y : ωSequence ℕ) :
    y ∈ t.image ↔ y ∈ (swapT t).domain := by
  constructor
  · rintro ⟨x, hxy⟩
    obtain ⟨es, hg, hx, hy⟩ := (realizes_iff t x y).1 hxy
    exact ⟨x, (realizes_iff _ y x).2 ⟨es.map swapE, good_swap hg, hy, hx⟩⟩
  · rintro ⟨x, hxy⟩
    obtain ⟨es, hg, hy, hx⟩ := (realizes_iff _ y x).1 hxy
    exact ⟨x, (realizes_iff t x y).2 ⟨es.map swapE, good_unswap hg, hx, hy⟩⟩

end Degen

/-! ### The closure of paths without input -/

section Closure

private theorem mem_stateList_fst {t : BuchiTransducer ℕ ℕ} {e : Edge} (h : e ∈ t.edges) :
    e.1 ∈ stateList t := by
  simp only [stateList, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl (Or.inr ⟨e, h, rfl⟩))

private theorem mem_stateList_snd {t : BuchiTransducer ℕ ℕ} {e : Edge} (h : e ∈ t.edges) :
    e.2.2 ∈ stateList t := by
  simp only [stateList, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr (Or.inr ⟨e, h, rfl⟩)

private theorem mem_clStep {t : BuchiTransducer ℕ ℕ} {C : List (ℕ × Bool × ℕ)}
    {a : ℕ × Bool × ℕ} : a ∈ clStep t C ↔ a ∈ C ∨ ∃ c ∈ C, ∃ e ∈ t.edges,
      e.2.2 = c.1 ∧ e.2.1.1 = [] ∧ a = (e.1, isFin t.finalStates e.1 || c.2.1, c.2.2) := by
  simp only [clStep, List.mem_append, List.mem_flatMap, clExt]
  apply or_congr_right
  constructor
  · rintro ⟨c, hc, e, he, ha⟩
    cases h : ((e.2.2 == c.1) && (e.2.1.1.length == 0)) with
    | false => simp [h] at ha
    | true =>
      simp only [h, Bool.cond_true, List.mem_singleton] at ha
      simp only [Bool.and_eq_true, beq_iff_eq, List.length_eq_zero_iff] at h
      exact ⟨c, hc, e, he, h.1, h.2, ha⟩
  · rintro ⟨c, hc, e, he, h1, h2, rfl⟩
    refine ⟨c, hc, e, he, ?_⟩
    simp [h1, h2]

private theorem clIter_succ (t : BuchiTransducer ℕ ℕ) (n : ℕ) :
    clIter t (n + 1) = clStep t (clIter t n) :=
  Function.iterate_succ_apply' _ _ _

/-- The meaning of a closure triple. -/
private def ClSem (t : BuchiTransducer ℕ ℕ) (c : ℕ × Bool × ℕ) : Prop :=
  ∃ l : List Edge, Walk c.1 l c.2.2 ∧ (∀ e ∈ l, e ∈ t.edges ∧ e.2.1.1 = []) ∧
    c.2.2 ∈ stateList t ∧
      c.2.1 = (l.any (fun e => isFin t.finalStates e.1) || isFin t.finalStates c.2.2)

private theorem clIter_sound (t : BuchiTransducer ℕ ℕ) (n : ℕ) :
    ∀ c ∈ clIter t n, ClSem t c := by
  induction n with
  | zero =>
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact ⟨[], rfl, by simp, hp, by simp⟩
  | succ n ih =>
    intro a ha
    rw [clIter_succ, mem_clStep] at ha
    rcases ha with ha | ⟨c, hc, e, he, h1, h2, rfl⟩
    · exact ih a ha
    · obtain ⟨l, hw, hl, hq, hf⟩ := ih c hc
      refine ⟨e :: l, ⟨rfl, h1 ▸ hw⟩, ?_, hq, ?_⟩
      · intro e' he'
        rcases List.mem_cons.1 he' with rfl | he'
        · exact ⟨he, h2⟩
        · exact hl e' he'
      · simp only [List.any_cons, hf, Bool.or_assoc]

private theorem clIter_complete (t : BuchiTransducer ℕ ℕ) (l : List Edge) :
    ∀ p q, Walk p l q → (∀ e ∈ l, e ∈ t.edges ∧ e.2.1.1 = []) → q ∈ stateList t →
      (p, l.any (fun e => isFin t.finalStates e.1) || isFin t.finalStates q, q) ∈
        clIter t l.length := by
  induction l with
  | nil =>
    intro p q hw _ hq
    have hpq : p = q := hw
    subst hpq
    exact List.mem_map.2 ⟨p, hq, by simp⟩
  | cons e l ih =>
    intro p q hw hl hq
    obtain ⟨he1, hw⟩ := hw
    have hm := ih _ _ hw (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) hq
    rw [List.length_cons, clIter_succ, mem_clStep]
    refine Or.inr ⟨_, hm, e, (hl e List.mem_cons_self).1, rfl,
      (hl e List.mem_cons_self).2, ?_⟩
    simp [he1, Bool.or_assoc]

private theorem stab {α : Type*} (s : ℕ → List α) (U : Finset α)
    (hU : ∀ n, ∀ a ∈ s n, a ∈ U) (hmono : ∀ n, ∀ a ∈ s n, a ∈ s (n + 1))
    (hstep : ∀ n, (∀ a ∈ s (n + 1), a ∈ s n) → ∀ a ∈ s (n + 2), a ∈ s (n + 1))
    (N : ℕ) (hN : U.card ≤ N) (m : ℕ) : ∀ a ∈ s m, a ∈ s N := by
  classical
  have hmono' : ∀ n d, ∀ a ∈ s n, a ∈ s (n + d) := by
    intro n d
    induction d with
    | zero => exact fun a ha => ha
    | succ d ih => exact fun a ha => hmono _ a (ih a ha)
  have hex : ∃ k, k ≤ U.card ∧ ∀ a ∈ s (k + 1), a ∈ s k := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hgrow : ∀ k, k ≤ U.card + 1 → k ≤ (s k).toFinset.card := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        have hk' : ¬ ∀ a ∈ s (k + 1), a ∈ s k := hno k (by omega)
        have hlt : (s k).toFinset ⊂ (s (k + 1)).toFinset := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => hk' fun a ha => ?_⟩
          · rw [List.mem_toFinset] at ha ⊢
            exact hmono k a ha
          · rw [← List.mem_toFinset, he, List.mem_toFinset]
            exact ha
        have := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
    have h1 := hgrow (U.card + 1) le_rfl
    have h2 : (s (U.card + 1)).toFinset.card ≤ U.card :=
      Finset.card_le_card fun a ha => hU _ a (List.mem_toFinset.1 ha)
    omega
  obtain ⟨k, hk, hks⟩ := hex
  have hstable : ∀ d, ∀ a ∈ s (k + d + 1), a ∈ s (k + d) := by
    intro d
    induction d with
    | zero => exact hks
    | succ d ih => exact hstep (k + d) ih
  have hback : ∀ d, ∀ a ∈ s (k + d), a ∈ s k := by
    intro d
    induction d with
    | zero => exact fun a ha => ha
    | succ d ih => exact fun a ha => ih a (hstable d a ha)
  intro a ha
  rcases le_or_gt m N with hmN | hmN
  · have := hmono' m (N - m) a ha
    rwa [Nat.add_sub_cancel' hmN] at this
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
    have := hmono' k (N - k) a (hback d a ha)
    rwa [Nat.add_sub_cancel' (by omega)] at this

private theorem clStep_mono (t : BuchiTransducer ℕ ℕ) {C C' : List (ℕ × Bool × ℕ)}
    (h : ∀ a ∈ C, a ∈ C') : ∀ a ∈ clStep t C, a ∈ clStep t C' := by
  intro a ha
  rw [mem_clStep] at ha ⊢
  rcases ha with ha | ⟨c, hc, e, he, h1, h2, h3⟩
  · exact Or.inl (h a ha)
  · exact Or.inr ⟨c, h c hc, e, he, h1, h2, h3⟩

private theorem clIter_bound (t : BuchiTransducer ℕ ℕ) (n : ℕ) :
    ∀ c ∈ clIter t n, c.1 ∈ stateList t ∧ c.2.2 ∈ stateList t := by
  induction n with
  | zero =>
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact ⟨hp, hp⟩
  | succ n ih =>
    intro a ha
    rw [clIter_succ, mem_clStep] at ha
    rcases ha with ha | ⟨c, hc, e, he, -, -, rfl⟩
    · exact ih a ha
    · exact ⟨mem_stateList_fst he, (ih c hc).2⟩

private theorem closure_complete (t : BuchiTransducer ℕ ℕ) {c : ℕ × Bool × ℕ}
    (h : ClSem t c) : c ∈ closure t := by
  obtain ⟨l, hw, hl, hq, hf⟩ := h
  have hc := clIter_complete t l _ _ hw hl hq
  rw [← hf] at hc
  refine stab (clIter t) ((stateList t).toFinset ×ˢ (Finset.univ ×ˢ (stateList t).toFinset))
    (fun n a ha => ?_) (fun n a ha => ?_) (fun n h => ?_) (clBound t) ?_ l.length c hc
  · obtain ⟨h1, h2⟩ := clIter_bound t n a ha
    simp [Finset.mem_product, h1, h2]
  · rw [clIter_succ, mem_clStep]
    exact Or.inl ha
  · rw [clIter_succ, clIter_succ]
    rw [clIter_succ] at h
    exact clStep_mono t h
  · rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have := List.toFinset_card_le (stateList t)
    unfold clBound
    nlinarith

private theorem closure_sound (t : BuchiTransducer ℕ ℕ) {c : ℕ × Bool × ℕ}
    (h : c ∈ closure t) : ClSem t c :=
  clIter_sound t _ c h

end Closure

/-! ### Correctness of the projection automaton -/

section Proj

private theorem st_inj {q q' : ℕ} {w w' : List ℕ} {b b' : Bool} :
    st q w b = st q' w' b' ↔ q = q' ∧ w = w' ∧ b = b' := by
  simp only [st, Encodable.encode_inj, Prod.mk.injEq]

private theorem mem_macroOf {c : ℕ × Bool × ℕ} {e : Edge} {d : ℕ × ℕ × ℕ} :
    d ∈ macroOf c e ↔ e.1 = c.2.2 ∧ e.2.1.1 ≠ [] ∧
      ∃ b, d = (st c.1 [] b, e.2.1.1.headI, st e.2.2 e.2.1.1.tail c.2.1) := by
  unfold macroOf
  cases h : ((e.1 == c.2.2) && !(e.2.1.1.length == 0)) with
  | false =>
    have h' : e.1 = c.2.2 → e.2.1.1 = [] := by simpa using h
    simp only [Bool.cond_false, List.not_mem_nil, false_iff]
    rintro ⟨h1, h2, -⟩
    exact h2 (h' h1)
  | true =>
    have h' : e.1 = c.2.2 ∧ e.2.1.1 ≠ [] := by simpa using h
    simp only [Bool.cond_true, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (hd | hd)
      · exact ⟨h'.1, h'.2, false, hd⟩
      · exact ⟨h'.1, h'.2, true, hd⟩
    · rintro ⟨-, -, b, hd⟩
      cases b
      · exact Or.inl hd
      · exact Or.inr hd

private theorem mem_midOf {e : Edge} {j : ℕ} {d : ℕ × ℕ × ℕ} :
    d ∈ midOf e j ↔ ∃ b, d = (st e.2.2 (e.2.1.1.drop j) b, e.2.1.1.getD j 0,
      st e.2.2 (e.2.1.1.drop (j + 1)) b) := by
  simp only [midOf, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (hd | hd)
    · exact ⟨false, hd⟩
    · exact ⟨true, hd⟩
  · rintro ⟨b, hd⟩
    cases b
    · exact Or.inl hd
    · exact Or.inr hd

private theorem mem_projEdges {t : BuchiTransducer ℕ ℕ} {d : ℕ × ℕ × ℕ} :
    d ∈ (proj t).edges ↔ (∃ c ∈ closure t, ∃ e ∈ t.edges, d ∈ macroOf c e) ∨
      ∃ e ∈ t.edges, ∃ j, j < e.2.1.1.length ∧ d ∈ midOf e j := by
  simp only [proj, projEdges, List.mem_append, List.mem_flatMap, List.mem_range]

private theorem tgt_shape {t : BuchiTransducer ℕ ℕ} {d : ℕ × ℕ × ℕ}
    (h : d ∈ (proj t).edges) : ∃ q w b, d.2.2 = st q w b := by
  rcases mem_projEdges.1 h with ⟨c, -, e, -, hd⟩ | ⟨e, -, j, -, hd⟩
  · obtain ⟨-, -, b, rfl⟩ := mem_macroOf.1 hd
    exact ⟨_, _, _, rfl⟩
  · obtain ⟨b, rfl⟩ := mem_midOf.1 hd
    exact ⟨_, _, _, rfl⟩

private theorem from_boundary {t : BuchiTransducer ℕ ℕ} {d : ℕ × ℕ × ℕ} {p : ℕ} {b : Bool}
    (h : d ∈ (proj t).edges) (hs : d.1 = st p [] b) :
    ∃ c ∈ closure t, ∃ e ∈ t.edges, c.1 = p ∧ e.1 = c.2.2 ∧ e.2.1.1 ≠ [] ∧
      d.2.1 = e.2.1.1.headI ∧ d.2.2 = st e.2.2 e.2.1.1.tail c.2.1 := by
  rcases mem_projEdges.1 h with ⟨c, hc, e, he, hd⟩ | ⟨e, -, j, hj, hd⟩
  · obtain ⟨h1, h2, b', rfl⟩ := mem_macroOf.1 hd
    exact ⟨c, hc, e, he, (st_inj.1 hs).1, h1, h2, rfl, rfl⟩
  · obtain ⟨b', rfl⟩ := mem_midOf.1 hd
    have := List.drop_eq_nil_iff.1 (st_inj.1 hs).2.1
    omega

private theorem from_mid {t : BuchiTransducer ℕ ℕ} {d : ℕ × ℕ × ℕ} {q a : ℕ} {w : List ℕ}
    {b : Bool} (h : d ∈ (proj t).edges) (hs : d.1 = st q (a :: w) b) :
    d.2.1 = a ∧ d.2.2 = st q w b := by
  rcases mem_projEdges.1 h with ⟨c, -, e, -, hd⟩ | ⟨e, -, j, hj, hd⟩
  · obtain ⟨-, -, b', rfl⟩ := mem_macroOf.1 hd
    exact absurd (st_inj.1 hs).2.1 (List.cons_ne_nil a w).symm
  · obtain ⟨b', rfl⟩ := mem_midOf.1 hd
    obtain ⟨h1, h2, h3⟩ := st_inj.1 hs
    rw [List.drop_eq_getElem_cons hj] at h2
    obtain ⟨h4, h5⟩ := List.cons.inj h2
    refine ⟨?_, ?_⟩
    · change e.2.1.1.getD j 0 = a
      rw [List.getD_eq_getElem _ _ hj]
      exact h4
    · change st e.2.2 (e.2.1.1.drop (j + 1)) b' = st q w b
      rw [h1, h5, h3]

private theorem headI_eq {l : List ℕ} (h : 0 < l.length) : l.headI = l[0] := by
  cases l with
  | nil => simp at h
  | cons a w => rfl

private theorem macro_mem {t : BuchiTransducer ℕ ℕ} {c : ℕ × Bool × ℕ} {e : Edge} {a : ℕ}
    {w : List ℕ} (b : Bool) (hc : c ∈ closure t) (he : e ∈ t.edges) (h1 : e.1 = c.2.2)
    (hu : e.2.1.1 = a :: w) : (st c.1 [] b, a, st e.2.2 w c.2.1) ∈ (proj t).edges :=
  mem_projEdges.2 (Or.inl ⟨c, hc, e, he, mem_macroOf.2 ⟨h1, by simp [hu], b, by rw [hu]; rfl⟩⟩)

private theorem mid_mem {t : BuchiTransducer ℕ ℕ} {e : Edge} {j : ℕ} (b : Bool)
    (he : e ∈ t.edges) (hj : j < e.2.1.1.length) :
    (st e.2.2 (e.2.1.1.drop j) b, e.2.1.1.getD j 0, st e.2.2 (e.2.1.1.drop (j + 1)) b) ∈
      (proj t).edges :=
  mem_projEdges.2 (Or.inr ⟨e, he, j, hj, mem_midOf.2 ⟨b, rfl⟩⟩)

private theorem acc_flag {t : BuchiTransducer ℕ ℕ} {n : ℕ} (h : n ∈ (proj t).finalStates) :
    ∃ q w, n = st q w true := by
  simp only [proj, projAcc, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with ⟨p, -, rfl⟩ | ⟨e, -, j, -, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

private theorem acc_mem_boundary {t : BuchiTransducer ℕ ℕ} {p : ℕ} (hp : p ∈ stateList t) :
    st p [] true ∈ (proj t).finalStates :=
  List.mem_append_left _ (List.mem_map_of_mem hp)

/-- The edges of the projection automaton along one input block `u` of a transducer edge
ending in `q`, entered from the state `p` with flag `pf`. -/
private def dSeg (p q : ℕ) (pf fl : Bool) (u : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range u.length).map fun j =>
    (if j = 0 then st p [] pf else st q (u.drop j) fl, u.getD j 0, st q (u.drop (j + 1)) fl)

private theorem length_dSeg (p q : ℕ) (pf fl : Bool) (u : List ℕ) :
    (dSeg p q pf fl u).length = u.length := by
  simp [dSeg]

private theorem getElem_dSeg (p q : ℕ) (pf fl : Bool) (u : List ℕ) (j : ℕ)
    (hj : j < (dSeg p q pf fl u).length) : (dSeg p q pf fl u)[j] =
      (if j = 0 then st p [] pf else st q (u.drop j) fl, u.getD j 0, st q (u.drop (j + 1)) fl) := by
  simp [dSeg]

private theorem map_dSeg (p q : ℕ) (pf fl : Bool) (u : List ℕ) :
    (dSeg p q pf fl u).map (fun d => d.2.1) = u := by
  apply List.ext_getElem (by simp [dSeg])
  intro j h1 h2
  simp [dSeg, List.getElem?_eq_getElem h2]

private theorem proj_of_run (t : BuchiTransducer ℕ ℕ) (x : ωSequence ℕ) (es : ωSequence Edge)
    (hg : Good t es) (hx : (es.map fun e => e.2.1.1).Spells x) :
    ωAcceptor.Accepts (proj t).toBuchi x := by
  obtain ⟨⟨h0, hE, hc⟩, hinf⟩ := hg
  obtain ⟨f, hm, hf0, hspec⟩ := exists_cut _ (spells_productive hx)
  have hseg : ∀ k, f k ≤ f (k + 1) - 1 ∧ f (k + 1) - 1 + 1 = f (k + 1) := fun k => by
    have := (hspec k).1
    omega
  have hlet : ∀ k, (es (f (k + 1) - 1)).2.1.1 ≠ [] := fun k => (hspec k).2.1
  have heps : ∀ k i, f k ≤ i → i < f (k + 1) - 1 → (es i).2.1.1 = [] := fun k i h1 h2 =>
    not_not.1 ((hspec k).2.2 i h1 h2)
  obtain ⟨G, hG⟩ : ∃ G : ωSequence (List Edge), G = es.toSegs f := ⟨_, rfl⟩
  have hGf : G.flatten = es := by
    rw [hG]
    exact ωSequence.strictMono_flatten hm hf0 es
  have hGk : ∀ k, G k = es.extract (f k) (f (k + 1) - 1) ++ [es (f (k + 1) - 1)] := by
    intro k
    rw [hG, ωSequence.toSegs_def, ← ωSequence.extract_succ_right (hseg k).1, (hseg k).2]
  have hpos : ∀ k, 0 < (G k).length := fun k => by
    rw [hGk]
    simp
  obtain ⟨U, hU⟩ : ∃ U : ωSequence (List ℕ), ∀ k, U k = (es (f (k + 1) - 1)).2.1.1 :=
    ⟨⟨fun k => _⟩, fun _ => rfl⟩
  have hUpos : ∀ k, 0 < (U k).length := fun k => by
    rw [hU]
    exact List.length_pos_iff.2 (hlet k)
  have hblock : ∀ k, ((G k).map fun e : Edge => e.2.1.1).flatten = U k := by
    intro k
    rw [hGk, hU, List.map_append, List.flatten_append, List.flatten_eq_nil_iff.2, List.nil_append]
    · simp
    · intro l hl
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hl
      obtain ⟨i, hi1, hi2, rfl⟩ := mem_extract' es he'
      exact heps k i hi1 hi2
  have hUx : U.Spells x := by
    have hpos' : ∀ k, 0 < ((G.map (List.map fun e : Edge => e.2.1.1)) k).length := by
      intro k
      simpa [ωSequence.get_map] using hpos k
    have h1 := hx
    rw [← hGf, ← flatten_map _ hpos] at h1
    have h2 := (spells_group hpos').1 h1
    have h3 : (G.map (List.map fun e : Edge => e.2.1.1)).map List.flatten = U := by
      refine ωSequence.ext fun k => ?_
      rw [ωSequence.get_map, ωSequence.get_map, hblock]
    rwa [h3] at h2
  obtain ⟨fl, hfl⟩ : ∃ fl : ℕ → Bool, ∀ k, fl k = (G k).any fun e => isFin t.finalStates e.1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Dg, hDg⟩ : ∃ Dg : ωSequence (List (ℕ × ℕ × ℕ)), ∀ k, Dg k =
      dSeg (es (f k)).1 (es (f (k + 1) - 1)).2.2 (if k = 0 then false else fl (k - 1)) (fl k)
        (U k) := ⟨⟨fun k => _⟩, fun _ => rfl⟩
  have hDpos : ∀ k, 0 < (Dg k).length := fun k => by
    rw [hDg, length_dSeg]
    exact hUpos k
  have hq : ∀ k, (es (f (k + 1) - 1)).2.2 = (es (f (k + 1))).1 := fun k => by
    rw [← hc, (hseg k).2]
  refine (accepts_iff (proj t) x).2 ⟨Dg.flatten, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · have h00 := ωSequence.flatten_get_cumLen Dg (n := 0) hDpos
    rw [ωSequence.cumLen_zero] at h00
    rw [h00]
    simp only [hDg, getElem_dSeg, ite_true, hf0, h0]
    rfl
  · refine (ωSequence.forall_flatten_iff hDpos (· ∈ (proj t).edges)).2 fun k => ?_
    rw [List.forall_iff_forall_mem, hDg]
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    rw [List.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨a, w, haw⟩ := List.exists_cons_of_ne_nil (hlet k)
      have hcl : ((es (f k)).1, fl k, (es (f (k + 1) - 1)).1) ∈ closure t := by
        refine closure_complete t ⟨es.extract (f k) (f (k + 1) - 1), ?_, ?_,
          mem_stateList_fst (hE _), ?_⟩
        · have := walk_extract hc (f k) (f (k + 1) - 1 - f k)
          rwa [Nat.add_sub_cancel' (hseg k).1] at this
        · intro e' he'
          obtain ⟨i, hi1, hi2, rfl⟩ := mem_extract' es he'
          exact ⟨hE i, heps k i hi1 hi2⟩
        · change fl k = _
          rw [hfl, hGk, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      have := macro_mem (if k = 0 then false else fl (k - 1)) hcl (hE (f (k + 1) - 1)) rfl haw
      simp only [ite_true]
      rw [hU, haw]
      exact this
    · simp only [Nat.pos_iff_ne_zero.1 hj0, ite_false]
      rw [hU] at hj ⊢
      exact mid_mem _ (hE _) hj
  · intro n
    refine flatten_chain (fun d d' : ℕ × ℕ × ℕ => d'.1 = d.2.2) hDpos (fun k j hj => ?_)
      (fun k => ?_) n
    · simp only [hDg, getElem_dSeg, Nat.add_one_ne_zero, ite_false]
    · simp only [hDg, getElem_dSeg, ite_true, Nat.add_one_ne_zero, ite_false,
        Nat.add_sub_cancel, length_dSeg]
      rw [Nat.sub_add_cancel (hUpos k), List.drop_length, hq]
  · rw [frequently_flatten hDpos (fun d => d.1 ∈ (proj t).finalStates)]
    have hinf' : ∃ᶠ i in atTop, (G.flatten i).1 ∈ t.finalStates := by
      rw [hGf]
      exact hinf
    have hfr : ∃ᶠ k in atTop, fl k = true := by
      refine ((frequently_flatten hpos (fun e => e.1 ∈ t.finalStates)).1 hinf').mono
        fun k ⟨e', he', hF⟩ => ?_
      rw [hfl, List.any_eq_true]
      exact ⟨e', he', isFin_iff.2 hF⟩
    rw [Filter.frequently_atTop] at hfr ⊢
    intro K
    obtain ⟨k, hk, hflk⟩ := hfr K
    refine ⟨k + 1, by omega, (Dg (k + 1))[0]'(hDpos _), List.getElem_mem _, ?_⟩
    simp only [hDg, getElem_dSeg, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      hflk]
    exact acc_mem_boundary (mem_stateList_fst (hE _))
  · have h1 : Dg.map (List.map fun d : ℕ × ℕ × ℕ => d.2.1) = U := by
      refine ωSequence.ext fun k => ?_
      rw [ωSequence.get_map, hDg, map_dSeg]
    rw [← flatten_map _ hDpos, h1]
    exact (hUx.eq_of_spells (spells_flatten hUpos)).symm

private theorem run_of_proj (t : BuchiTransducer ℕ ℕ) (x : ωSequence ℕ)
    (ds : ωSequence (ℕ × ℕ × ℕ)) (hg : Good (proj t) ds) (hx : ds.map (fun d => d.2.1) = x) :
    ∃ es, Good t es ∧ (es.map fun e => e.2.1.1).Spells x := by
  obtain ⟨⟨h0, hE, hc⟩, hinf⟩ := hg
  have h0' : (ds 0).1 = st t.initial [] false := h0
  have hB : ∀ m n, (∃ q w b, (ds n).2.2 = st q w b ∧ w.length = m) →
      ∃ n', n ≤ n' ∧ ∃ q b, (ds n').2.2 = st q [] b := by
    intro m
    induction m with
    | zero =>
      rintro n ⟨q, w, b, h, hw⟩
      exact ⟨n, le_rfl, q, b, by rw [h, List.length_eq_zero_iff.1 hw]⟩
    | succ m ih =>
      rintro n ⟨q, w, b, h, hw⟩
      obtain ⟨a, w', rfl⟩ := List.exists_cons_of_length_eq_add_one hw
      have := from_mid (hE (n + 1)) (by rw [hc n, h])
      obtain ⟨n', hn', hb⟩ := ih (n + 1) ⟨q, w', b, this.2, by simpa using hw⟩
      exact ⟨n', by omega, hb⟩
  have hBd : ∀ N, ∃ n, N ≤ n ∧ ∃ q b, (ds n).2.2 = st q [] b := by
    intro N
    obtain ⟨q, w, b, h⟩ := tgt_shape (hE N)
    exact hB _ N ⟨q, w, b, h, rfl⟩
  obtain ⟨f, hm, hf0, hspec⟩ := exists_cut _ hBd
  have hsrc : ∀ k, ∃ p b, (ds (f k)).1 = st p [] b := by
    intro k
    cases k with
    | zero => exact ⟨t.initial, false, by rw [hf0]; exact h0'⟩
    | succ k =>
      obtain ⟨hlt, ⟨q, b, hqb⟩, -⟩ := hspec k
      refine ⟨q, b, ?_⟩
      have := hc (f (k + 1) - 1)
      rw [Nat.sub_add_cancel (by omega)] at this
      rw [this, hqb]
  have hmac : ∀ k, ∃ c ∈ closure t, ∃ e ∈ t.edges, ∃ b, (ds (f k)).1 = st c.1 [] b ∧
      e.1 = c.2.2 ∧ e.2.1.1 ≠ [] ∧ (ds (f k)).2.1 = e.2.1.1.headI ∧
        (ds (f k)).2.2 = st e.2.2 e.2.1.1.tail c.2.1 := by
    intro k
    obtain ⟨p, b, hp⟩ := hsrc k
    obtain ⟨c, hc', e, he, h1, h2, h3, h4, h5⟩ := from_boundary (hE (f k)) hp
    exact ⟨c, hc', e, he, b, by rw [h1]; exact hp, h2, h3, h4, h5⟩
  choose c hcl e hEe bb hsk he1 hne hlab htgt using hmac
  have hin : ∀ k j (hj : j < (e k).2.1.1.length), (ds (f k + j)).2.1 = (e k).2.1.1[j] ∧
      (ds (f k + j)).2.2 = st (e k).2.2 ((e k).2.1.1.drop (j + 1)) (c k).2.1 := by
    intro k j
    induction j with
    | zero =>
      intro hj
      refine ⟨?_, by rw [Nat.add_zero, htgt k, List.drop_one]⟩
      rw [Nat.add_zero, hlab k]
      exact headI_eq hj
    | succ j ih =>
      intro hj
      obtain ⟨-, ht⟩ := ih (by omega)
      have hs : (ds (f k + (j + 1))).1 = st (e k).2.2
          ((e k).2.1.1[j + 1] :: (e k).2.1.1.drop (j + 1 + 1)) (c k).2.1 := by
        rw [← Nat.add_assoc, hc, ht, List.drop_eq_getElem_cons hj]
      exact from_mid (hE _) hs
  have hlen : ∀ k, f (k + 1) = f k + (e k).2.1.1.length := by
    intro k
    obtain ⟨hlt, hBz, hnot⟩ := hspec k
    have hL := List.length_pos_iff.2 (hne k)
    have hBL : ∃ q b, (ds (f k + ((e k).2.1.1.length - 1))).2.2 = st q [] b :=
      ⟨_, _, by rw [(hin k _ (by omega)).2, Nat.sub_add_cancel hL, List.drop_length]⟩
    have hnB : ∀ j, j < (e k).2.1.1.length - 1 →
        ¬ ∃ q b, (ds (f k + j)).2.2 = st q [] b := by
      rintro j hj ⟨q, b, hqb⟩
      rw [(hin k j (by omega)).2, st_inj] at hqb
      have := List.drop_eq_nil_iff.1 hqb.2.1
      omega
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hnB (f (k + 1) - 1 - f k) (by omega) (by rwa [Nat.add_sub_cancel' (by omega)])
    · exact hnot (f k + ((e k).2.1.1.length - 1)) (by omega) (by omega) hBL
  have hcross : ∀ k, (ds (f (k + 1))).1 = st (e k).2.2 [] (c k).2.1 := by
    intro k
    have hL := List.length_pos_iff.2 (hne k)
    have := hc (f k + ((e k).2.1.1.length - 1))
    rw [(hin k _ (by omega)).2, Nat.sub_add_cancel hL, List.drop_length] at this
    rw [hlen, ← this]
    congr 2
    omega
  have hnext : ∀ k, (c (k + 1)).1 = (e k).2.2 ∧ bb (k + 1) = (c k).2.1 := fun k => by
    have := hsk (k + 1)
    rw [hcross, st_inj] at this
    exact ⟨this.1.symm, this.2.2.symm⟩
  have hsem : ∀ k, ∃ l : List Edge, Walk (c k).1 l (c k).2.2 ∧
      (∀ e ∈ l, e ∈ t.edges ∧ e.2.1.1 = []) ∧ (c k).2.2 ∈ stateList t ∧
        (c k).2.1 = (l.any (fun e => isFin t.finalStates e.1) ||
          isFin t.finalStates (c k).2.2) := fun k => closure_sound t (hcl k)
  choose l hlw hle _ hlf using hsem
  obtain ⟨Tg, hTg⟩ : ∃ Tg : ωSequence (List Edge), ∀ k, Tg k = l k ++ [e k] :=
    ⟨⟨fun k => _⟩, fun _ => rfl⟩
  have hTpos : ∀ k, 0 < (Tg k).length := fun k => by
    rw [hTg]
    simp
  have hTw : ∀ k, Walk (c k).1 (Tg k) (e k).2.2 := fun k => by
    rw [hTg, walk_append]
    exact ⟨_, hlw k, he1 k, rfl⟩
  obtain ⟨Uq, hUq⟩ : ∃ Uq : ωSequence (List ℕ), ∀ k, Uq k = (e k).2.1.1 :=
    ⟨⟨fun k => _⟩, fun _ => rfl⟩
  have hUqpos : ∀ k, 0 < (Uq k).length := fun k => by
    rw [hUq]
    exact List.length_pos_iff.2 (hne k)
  obtain ⟨Dg, hDg⟩ : ∃ Dg : ωSequence (List (ℕ × ℕ × ℕ)), Dg = ds.toSegs f := ⟨_, rfl⟩
  have hDf : Dg.flatten = ds := by
    rw [hDg]
    exact ωSequence.strictMono_flatten hm hf0 ds
  have hDk : ∀ k, Dg k = ds.extract (f k) (f k + (e k).2.1.1.length) := fun k => by
    rw [hDg, ωSequence.toSegs_def, hlen]
  have hDpos : ∀ k, 0 < (Dg k).length := fun k => by
    rw [hDk, ωSequence.length_extract]
    have := List.length_pos_iff.2 (hne k)
    omega
  have hUqx : Uq.Spells x := by
    have h1 : Dg.map (List.map fun d : ℕ × ℕ × ℕ => d.2.1) = Uq := by
      refine ωSequence.ext fun k => ?_
      rw [ωSequence.get_map, hDk, hUq]
      apply List.ext_getElem (by simp)
      intro j h1 h2
      rw [List.getElem_map, ωSequence.get_extract (by simpa using h2)]
      exact (hin k j h2).1
    have h2 : x = Uq.flatten := by
      rw [← hx, ← hDf, ← flatten_map _ hDpos, h1]
    rw [h2]
    exact spells_flatten hUqpos
  refine ⟨Tg.flatten, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · have h00 := ωSequence.flatten_get_cumLen Tg (n := 0) hTpos
    rw [ωSequence.cumLen_zero] at h00
    rw [h00, walk_head (hTw 0) (hTpos 0)]
    have := hsk 0
    rw [hf0, h0', st_inj] at this
    exact this.1.symm
  · refine (ωSequence.forall_flatten_iff hTpos (· ∈ t.edges)).2 fun k => ?_
    rw [List.forall_iff_forall_mem, hTg]
    intro e' he'
    rcases List.mem_append.1 he' with he' | he'
    · exact (hle k e' he').1
    · rw [List.mem_singleton.1 he']
      exact hEe k
  · intro n
    refine flatten_chain (fun d d' : Edge => d'.1 = d.2.2) hTpos
      (fun k j hj => walk_get (hTw k) j hj) (fun k => ?_) n
    rw [walk_head (hTw (k + 1)) (hTpos _), walk_last (hTw k) (hTpos k)]
    exact (hnext k).1
  · rw [frequently_flatten hTpos (fun e => e.1 ∈ t.finalStates)]
    have hinf' : ∃ᶠ n in atTop, (Dg.flatten n).1 ∈ (proj t).finalStates := by
      rw [hDf]
      exact hinf
    have hQ := (frequently_flatten hDpos (fun d => d.1 ∈ (proj t).finalStates)).1 hinf'
    have hfr : ∃ᶠ k in atTop, (c k).2.1 = true := by
      rw [Filter.frequently_atTop] at hQ ⊢
      intro K
      obtain ⟨k, hk, d, hd, hacc⟩ := hQ (K + 1)
      rw [hDk] at hd
      obtain ⟨i, hi1, hi2, rfl⟩ := mem_extract' ds hd
      obtain ⟨q, w, hqw⟩ := acc_flag hacc
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
      · rw [hsk, st_inj] at hqw
        cases k with
        | zero =>
          have h00 := hsk 0
          rw [hf0, h0', st_inj] at h00
          rw [← h00.2.2] at hqw
          exact absurd hqw.2.2 Bool.false_ne_true
        | succ k =>
          refine ⟨k, by omega, ?_⟩
          rw [← (hnext k).2]
          exact hqw.2.2
      · refine ⟨k, by omega, ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        rw [hc, (hin k j (by omega)).2, st_inj] at hqw
        exact hqw.2.2
    refine hfr.mono fun k hk => ?_
    have hany : (Tg k).any (fun e => isFin t.finalStates e.1) = true := by
      rw [hTg, List.any_append, List.any_cons, List.any_nil, Bool.or_false, he1, ← hlf k]
      exact hk
    obtain ⟨e', he', hF⟩ := List.any_eq_true.1 hany
    exact ⟨e', he', isFin_iff.1 hF⟩
  · have hTupos : ∀ k, 0 < ((Tg.map (List.map fun e : Edge => e.2.1.1)) k).length := by
      intro k
      simpa [ωSequence.get_map] using hTpos k
    rw [← flatten_map _ hTpos]
    refine (spells_group hTupos).2 ?_
    have h1 : (Tg.map (List.map fun e : Edge => e.2.1.1)).map List.flatten = Uq := by
      refine ωSequence.ext fun k => ?_
      rw [ωSequence.get_map, ωSequence.get_map, hTg, hUq, List.map_append, List.flatten_append,
        List.flatten_eq_nil_iff.2, List.nil_append]
      · simp
      · intro u hu
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hu
        exact (hle k e' he').2
    rw [h1]
    exact hUqx

private theorem proj_iff (t : BuchiTransducer ℕ ℕ) (x : ωSequence ℕ) :
    ωAcceptor.Accepts (proj t).toBuchi x ↔
      ∃ es, Good t es ∧ (es.map fun e => e.2.1.1).Spells x := by
  constructor
  · intro h
    obtain ⟨ds, hg, hx⟩ := (accepts_iff _ _).1 h
    exact run_of_proj t x ds hg hx
  · rintro ⟨es, hg, hx⟩
    exact proj_of_run t x es hg hx

end Proj

/-- The domain and image of the accepted relation are regular ω-languages, effectively:
a single computable transformation constructs two finite Büchi automata for them. -/
public theorem computable_projections :
    ∃ project : BuchiTransducer ℕ ℕ → BuchiTable ℕ × BuchiTable ℕ, Computable project ∧
      ∀ t, (∀ x, ωAcceptor.Accepts (project t).1.toBuchi x ↔ x ∈ t.domain) ∧
        (∀ y, ωAcceptor.Accepts (project t).2.toBuchi y ↔ y ∈ t.image) := by
  refine ⟨_, computable_project, fun t => ⟨fun x => ?_, fun y => ?_⟩⟩
  · change ωAcceptor.Accepts (proj (degen t)).toBuchi x ↔ x ∈ t.domain
    rw [proj_iff, degen_iff, mem_domain_iff]
  · change ωAcceptor.Accepts (proj (degen (swapT t))).toBuchi y ↔ y ∈ t.image
    rw [proj_iff, degen_iff, mem_image_iff, mem_domain_iff]

end Cslib.Automata.BuchiTransducer
