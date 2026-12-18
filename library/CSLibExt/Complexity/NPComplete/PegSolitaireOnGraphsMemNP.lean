/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SOLVABILITY OF PEG SOLITAIRE ON GRAPHS belongs to NP

An instance gives the number `n` of vertices and the edge list `E`. A certificate gives the
initial hole `s`, the number `M` of edges with the list `I` of the indices `0, …, M - 1`, and the
records of a solution: for each position, the strictly increasing list of the vertices with a peg
and the jump `x → y → z` made from it, the last record being flagged as having no jump.

The check `check i w` asks that the instance is well formed (the indices let every two entries of
`E` be compared, which shows that `E` has no repeated edge), that the first record is the initial
position for the hole `s`, that the jump of each record leads to the position of the next record,
and that the position of the last record has one peg. The records are paired cyclically, the last
with the first, so that consecutive records are compared by the lockstep loop over two lists of
frames.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, solvable instance,
  and a well-formed, solvable instance passes the certificate of a solution. Since every jump
  removes one peg, the cyclic pairs cannot all be jumps (`solvable_or_card`).
* `vertex_bound`: a vertex on no edge keeps its contents, so a solvable graph has
  `n ≤ 2 |E| + 2`, and the certificate of a solution has at most `200 (|x| + 1)³` bits on an
  encoding `x` (`length_cert_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `pegSolitaireOnGraphs_mem_NP`: SOLVABILITY OF PEG SOLITAIRE ON GRAPHS belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory

/-! ### The check on decoded instances -/

/-- A record: the vertices with a peg in a position, and the jump `x → y → z` made from it; the
flag `b` is `false` on the last record, whose jump fields are ignored. -/
private abbrev Rec := List ℕ × Bool × ℕ × ℕ × ℕ

/-- The certificate: the initial hole `s`, the number `M` of edges, the list `I` of the edge
indices `0, …, M - 1`, and the records of the positions of a solution. -/
private abbrev Certificate := ℕ × ℕ × List ℕ × List Rec

private def recDefault : Rec := ([], false, 0, 0, 0)

/-- Membership of a vertex in a list. -/
private def memB (v : ℕ) (l : List ℕ) : Bool := l.any fun a => decide (a = v)

private theorem memB_iff {v : ℕ} {l : List ℕ} : memB v l = true ↔ v ∈ l := by
  simp [memB]

/-- Distinct vertices `u` and `v` joined by an edge of `E`, in either orientation. -/
private def adjB (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  !decide (u = v) && E.any fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private theorem adjB_iff {E : List (ℕ × ℕ)} {u v : ℕ} :
    adjB E u v = true ↔ u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E) := by
  simp only [adjB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, e, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨h, Or.inl he⟩
    · exact ⟨h, Or.inr he⟩
  · rintro ⟨h, he | he⟩
    · exact ⟨h, _, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨h, _, he, Or.inr ⟨rfl, rfl⟩⟩

/-- The jump `x → y → z` from the position `P` to the position `P'`, positions given by the
vertices with a peg. -/
private def jumpB (E : List (ℕ × ℕ)) (P : List ℕ) (x y z : ℕ) (P' : List ℕ) : Bool :=
  adjB E x y && adjB E y z && memB x P && memB y P && !memB z P && memB z P' &&
    P'.all (fun v => decide (v = z) || (memB v P && !decide (v = x) && !decide (v = y))) &&
    P.all (fun v => decide (v = x) || decide (v = y) || memB v P')

/-- The pairs of each entry of a list with the next one, the last entry paired with the first. -/
private def cyc {α : Type} (l : List α) (d : α) : List (α × α) := l.zip (l.tail ++ [l.headD d])

/-- A strictly increasing list of numbers below `N`: each entry of `l ++ [N]` is below the next
one, cyclically, except `N`. -/
private def sortedBelow (N : ℕ) (l : List ℕ) : Bool :=
  l.all (fun a => decide (a < N)) &&
    (cyc (l ++ [N]) 0).all fun p => decide (p.1 < p.2) || decide (p.1 = N)

/-- A record and the next one: the jump of the first leads to the position of the second, or the
first is the last record and its position has one peg. -/
private def pairOK (E : List (ℕ × ℕ)) (p : Rec × Rec) : Bool :=
  if p.1.2.1 then jumpB E p.1.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1
  else decide (p.1.1.length = 1)

/-- An edge with distinct endpoints below `n`, whose reversal is not in `E`. -/
private def edgeOK (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !E.any fun e' => decide (e'.1 = e.2) && decide (e'.2 = e.1)

/-- Distinct indices in `I` carry distinct edges of `E`. -/
private def nodupB (E : List (ℕ × ℕ)) (I : List ℕ) : Bool :=
  I.all fun a => I.all fun b =>
    !(decide (a < E.length) && decide (b < E.length) &&
      decide (E.getD a (0, 0) = E.getD b (0, 0))) || decide (a = b)

/-- The check of a certificate against a decoded instance. -/
private def check (i : PegSolitaireOnGraphsInstance) (w : Certificate) : Bool :=
  i.2.all (edgeOK i.1 i.2) && decide (i.2.length = w.2.1) && decide (w.2.2.1.length = w.2.1) &&
    sortedBelow w.2.1 w.2.2.1 && nodupB i.2 w.2.2.1 && !w.2.2.2.isEmpty && decide (w.1 < i.1) &&
    !memB w.1 (w.2.2.2.headD recDefault).1 &&
    decide ((w.2.2.2.headD recDefault).1.length + 1 = i.1) &&
    w.2.2.2.all (fun r => sortedBelow i.1 r.1) && (cyc w.2.2.2 recDefault).all (pairOK i.2)

/-! ### Soundness -/

/-- The vertices of `Fin n` whose number is in `l`. -/
private def toFin (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ l

private theorem mem_toFin {n : ℕ} {l : List ℕ} {v : Fin n} : v ∈ toFin n l ↔ v.val ∈ l := by
  simp [toFin]

private theorem card_toFin {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < n) (hnd : l.Nodup) :
    (toFin n l).card = l.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  have h : (toFin n l).map Fin.valEmbedding = l.toFinset := by
    ext a
    simp only [Finset.mem_map, mem_toFin, Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro ha
      exact ⟨⟨a, hl a ha⟩, ha, rfl⟩
  rw [← h, Finset.card_map]

-- The pairs of `l` with its successors, the last paired with `h`, give a chain.
private theorem isChain_of_zip {α : Type} {R : α → α → Prop} {f : α × α → Bool}
    (hf : ∀ a b, f (a, b) = true → R a b) :
    ∀ (l : List α) (h : α), (l.zip (l.tail ++ [h])).all f = true → List.IsChain R l
  | [], _, _ => .nil
  | [a], _, _ => .singleton a
  | a :: b :: t, h, hall => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true] at hall
    exact .cons_cons (hf a b hall.1) (isChain_of_zip hf (b :: t) h (by simpa using hall.2))

private theorem isChain_lt_of {N : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a < N) →
    List.IsChain (fun a b => a < b ∨ a = N) (l ++ [N]) → List.IsChain (· < ·) l
  | [], _, _ => .nil
  | [a], _, _ => .singleton a
  | a :: b :: t, hl, hc => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
    refine .cons_cons ?_ (isChain_lt_of (b :: t) (fun x hx => hl x (by simp [hx]))
      (by simpa using hc.2))
    rcases hc.1 with h | h
    · exact h
    · exact absurd h (hl a (by simp)).ne

private theorem of_sortedBelow {N : ℕ} {l : List ℕ} (h : sortedBelow N l = true) :
    (∀ a ∈ l, a < N) ∧ l.Nodup := by
  simp only [sortedBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have hc := isChain_of_zip (R := fun a b => a < b ∨ a = N)
    (f := fun p => decide (p.1 < p.2) || decide (p.1 = N)) (fun a b hab => by simpa using hab)
    (l ++ [N]) _ (List.all_eq_true.2 h.2)
  exact (List.sortedLT_iff_isChain.2 (isChain_lt_of l h.1 hc)).nodup

private theorem jump_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P Q : Finset V}
    (h : Jump G P Q) : Q.card + 1 = P.card := by
  obtain ⟨x, y, z, hxy, -, hx, hy, hz, rfl⟩ := h
  have hne : x ≠ y := hxy.ne
  have hy' : y ∈ P.erase x := Finset.mem_erase.2 ⟨hne.symm, hy⟩
  have hz' : z ∉ (P.erase x).erase y := fun h => hz (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase h))
  have h2 : 1 < P.card := Finset.one_lt_card.2 ⟨x, hx, y, hy, hne⟩
  rw [Finset.card_insert_of_notMem hz', Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
  omega

private theorem graph_adj {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, E)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

private theorem jump_of_jumpB {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    {P P' : List ℕ} {x y z : ℕ} (h : jumpB E P x y z P' = true) :
    Jump (Graph (n, E)) (toFin n P) (toFin n P') := by
  simp only [jumpB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hxy, hyz⟩, hx⟩, hy⟩, hz⟩, hz'⟩, h₁⟩, h₂⟩ := h
  rw [adjB_iff] at hxy hyz
  rw [memB_iff] at hx hy hz'
  have hz0 : z ∉ P := fun h => by simp [memB_iff.2 h] at hz
  have bound : ∀ {a b : ℕ}, (a, b) ∈ E ∨ (b, a) ∈ E → a < n ∧ b < n := by
    rintro a b (h | h)
    · exact hE _ h
    · exact (hE _ h).symm
  obtain ⟨hxn, hyn⟩ := bound hxy.2
  have hzn := (bound hyz.2).2
  refine ⟨⟨x, hxn⟩, ⟨y, hyn⟩, ⟨z, hzn⟩, ?_, ?_, mem_toFin.2 hx, mem_toFin.2 hy,
    fun h => hz0 (mem_toFin.1 h), ?_⟩
  · exact graph_adj.2 ⟨fun h => hxy.1 (congrArg Fin.val h), hxy.2⟩
  · exact graph_adj.2 ⟨fun h => hyz.1 (congrArg Fin.val h), hyz.2⟩
  · ext v
    simp only [mem_toFin, Finset.mem_insert, Finset.mem_erase, ne_eq, Fin.ext_iff]
    constructor
    · intro hv
      rcases h₁ v.val hv with h | ⟨⟨h, hvx⟩, hvy⟩
      · exact Or.inl h
      · exact Or.inr ⟨by simpa using hvy, by simpa using hvx, memB_iff.1 h⟩
    · rintro (h | ⟨hvy, hvx, hv⟩)
      · rw [h]; exact hz'
      · rcases h₂ v.val hv with (h | h) | h
        · exact absurd h hvx
        · exact absurd h hvy
        · exact memB_iff.1 h

-- A cyclic list of records whose pairs are jumps or end in a one-peg position: some record's
-- position reaches one peg, or the jumps never stop and lose one peg each.
private theorem solvable_or_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {ρ : Type}
    (S : ρ → Finset V) (b : ρ → Bool) (h0 : ρ) :
    ∀ (a : ρ) (l : List ρ),
      (∀ p ∈ (a :: l).zip (l ++ [h0]),
        if b p.1 then Jump G (S p.1) (S p.2) else (S p.1).card = 1) →
      (∃ Q, Relation.ReflTransGen (Jump G) (S a) Q ∧ Q.card = 1) ∨
        (S h0).card + (l.length + 1) = (S a).card
  | a, [], H => by
    have h := H (a, h0) (by simp)
    by_cases hb : b a
    · simp only [hb, ite_true] at h
      exact Or.inr (by simpa using jump_card h)
    · simp only [hb, Bool.false_eq_true, ite_false] at h
      exact Or.inl ⟨S a, .refl, h⟩
  | a, a' :: l, H => by
    have h := H (a, a') (by simp)
    have ih := solvable_or_card S b h0 a' l fun p hp => H p (by
      simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
      exact Or.inr hp)
    by_cases hb : b a
    · simp only [hb, ite_true] at h
      rcases ih with ⟨Q, hQ, hc⟩ | hc
      · exact Or.inl ⟨Q, .head h hQ, hc⟩
      · have := jump_card h
        exact Or.inr (by simp only [List.length_cons]; omega)
    · simp only [hb, Bool.false_eq_true, ite_false] at h
      exact Or.inl ⟨S a, .refl, h⟩

private theorem mem_of_cover {M : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < M) (hnd : l.Nodup)
    (hlen : l.length = M) {k : ℕ} (hk : k < M) : k ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range M := fun a ha =>
    Finset.mem_range.2 (hl a (List.mem_toFinset.1 ha))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen])
  exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hk)

/-- **Soundness.** A passing certificate gives a well-formed, solvable instance. -/
private theorem check_sound {i : PegSolitaireOnGraphsInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ PegSolitaireOnGraphsFeasible i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨s, M, I, R⟩ := w
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hedge, hEM⟩, hIM⟩, hI⟩, hnd⟩, hR⟩, hs⟩, hs0⟩, hlen⟩, hsort⟩, hcyc⟩ := h
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
    intro e he
    have := hedge e he
    simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_false, Bool.and_eq_true, not_and] at this
    refine ⟨this.1.1.1, this.1.1.2, this.1.2, fun hr => ?_⟩
    exact this.2 _ hr rfl rfl
  -- Well-formedness: the indices cover all edges, and distinct indices carry distinct edges.
  have hwf : WellFormed (n, E) := by
    refine ⟨?_, fun e he => hE e he⟩
    obtain ⟨hIl, hInd⟩ := of_sortedBelow hI
    rw [List.nodup_iff_injective_get]
    intro a b hab
    have ha : a.val ∈ I := mem_of_cover hIl hInd hIM (hEM ▸ a.isLt)
    have hb : b.val ∈ I := mem_of_cover hIl hInd hIM (hEM ▸ b.isLt)
    simp only [nodupB, List.all_eq_true] at hnd
    have := hnd a.val ha b.val hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    rcases this with ((h | h) | h) | h
    · exact absurd a.isLt h
    · exact absurd b.isLt h
    · exact absurd (by simpa [List.getD_eq_getElem, List.get_eq_getElem] using hab) h
    · exact Fin.ext h
  refine ⟨hwf, ?_⟩
  -- Solvability: the records form a chain of jumps from the initial position.
  obtain ⟨h0, t, rfl⟩ := List.exists_cons_of_ne_nil hR
  have hsortR : ∀ r ∈ h0 :: t, (∀ a ∈ r.1, a < n) ∧ r.1.Nodup := fun r hr =>
    of_sortedBelow (hsort r hr)
  have hEb : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e he => ⟨(hE e he).1, (hE e he).2.1⟩
  have hsteps : ∀ p ∈ (h0 :: t).zip (t ++ [h0]),
      if p.1.2.1 then Jump (Graph (n, E)) (toFin n p.1.1) (toFin n p.2.1)
      else (toFin n p.1.1).card = 1 := by
    intro p hp
    have hp1 : p.1 ∈ h0 :: t := (List.of_mem_zip hp).1
    have hpk := hcyc p (by simpa [cyc] using hp)
    by_cases hb : p.1.2.1
    · simp only [pairOK, hb, ite_true] at hpk ⊢
      exact jump_of_jumpB hEb hpk
    · simp only [pairOK, hb, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hpk ⊢
      rw [card_toFin (hsortR _ hp1).1 (hsortR _ hp1).2, hpk]
  rcases solvable_or_card (G := Graph (n, E)) (fun r => toFin n r.1) (fun r => r.2.1) h0 h0 t
      hsteps with ⟨Q, hQ, hc⟩ | hc
  · refine ⟨⟨s, hs⟩, Q, ?_, hc⟩
    have hinit : toFin n h0.1 = Finset.univ.erase ⟨s, hs⟩ := by
      obtain ⟨hl, hnd0⟩ := hsortR h0 (by simp)
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · refine Finset.mem_erase.2 ⟨fun hvs => ?_, Finset.mem_univ _⟩
        rw [hvs, mem_toFin] at hv
        have hs0' : memB s h0.1 = false := by simpa using hs0
        rw [memB_iff.2 hv] at hs0'
        exact Bool.noConfusion hs0'
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          card_toFin hl hnd0]
        simp only [List.headD_cons] at hlen
        omega
    simpa [hinit] using hQ
  · omega

/-! ### Completeness -/

/-- The numbers of the vertices of a position, in increasing order. -/
private def sortL {n : ℕ} (P : Finset (Fin n)) : List ℕ := (P.map Fin.valEmbedding).sort

private theorem mem_sortL {n : ℕ} {P : Finset (Fin n)} {a : ℕ} :
    a ∈ sortL P ↔ ∃ v ∈ P, v.val = a := by
  simp [sortL, Finset.mem_sort]

private theorem val_mem_sortL {n : ℕ} {P : Finset (Fin n)} {v : Fin n} :
    v.val ∈ sortL P ↔ v ∈ P := by
  rw [mem_sortL]
  constructor
  · rintro ⟨w, hw, h⟩
    rwa [← Fin.ext h]
  · intro hv
    exact ⟨v, hv, rfl⟩

private theorem lt_of_mem_sortL {n : ℕ} {P : Finset (Fin n)} {a : ℕ} (h : a ∈ sortL P) : a < n := by
  obtain ⟨v, -, rfl⟩ := mem_sortL.1 h
  exact v.isLt

private theorem length_sortL {n : ℕ} (P : Finset (Fin n)) : (sortL P).length = P.card := by
  simp [sortL, Finset.length_sort]

private theorem zip_append_all {N : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a < N) →
    List.IsChain (· < ·) l → ∀ h : ℕ,
      ((l ++ [N]).zip ((l ++ [N]).tail ++ [h])).all
        (fun p => decide (p.1 < p.2) || decide (p.1 = N)) = true
  | [], _, _, h => by simp
  | [a], hl, _, h => by simp [hl a (by simp)]
  | a :: b :: t, hl, hc, h => by
    rw [List.isChain_cons_cons] at hc
    have ih := zip_append_all (b :: t) (fun x hx => hl x (by simp [hx])) hc.2 h
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.all_cons] at ih ⊢
    simp only [Bool.and_eq_true]
    exact ⟨by simp [hc.1], ih⟩

private theorem sortedBelow_of {N : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < N) (hs : l.SortedLT) :
    sortedBelow N l = true := by
  simp only [sortedBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨hl, List.all_eq_true.1 (zip_append_all l hl (List.sortedLT_iff_isChain.1 hs) _)⟩

private theorem sortedBelow_sortL {n : ℕ} (P : Finset (Fin n)) : sortedBelow n (sortL P) = true :=
  sortedBelow_of (fun _ ha => lt_of_mem_sortL ha) (Finset.sortedLT_sort _)

private theorem jumpB_of_jump {n : ℕ} {E : List (ℕ × ℕ)} {P P' : Finset (Fin n)}
    (h : Jump (Graph (n, E)) P P') :
    ∃ t : ℕ × ℕ × ℕ, jumpB E (sortL P) t.1 t.2.1 t.2.2 (sortL P') = true ∧
      t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := by
  obtain ⟨x, y, z, hxy, hyz, hx, hy, hz, rfl⟩ := h
  refine ⟨(x.val, y.val, z.val), ?_, x.isLt, y.isLt, z.isLt⟩
  rw [graph_adj] at hxy hyz
  have hzx : z ≠ x := fun h => hz (h ▸ hx)
  have hzy : z ≠ y := fun h => hz (h ▸ hy)
  simp only [jumpB, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨adjB_iff.2 ⟨fun h => hxy.1 (Fin.ext h), hxy.2⟩,
    adjB_iff.2 ⟨fun h => hyz.1 (Fin.ext h), hyz.2⟩⟩, memB_iff.2 (val_mem_sortL.2 hx)⟩,
    memB_iff.2 (val_mem_sortL.2 hy)⟩, ?_⟩,
    memB_iff.2 (val_mem_sortL.2 (Finset.mem_insert_self _ _))⟩,
    List.all_eq_true.2 fun v hv => ?_⟩, List.all_eq_true.2 fun v hv => ?_⟩
  · cases h : memB z.val (sortL P) with
    | false => rfl
    | true => exact absurd (val_mem_sortL.1 (memB_iff.1 h)) hz
  · obtain ⟨w, hw, rfl⟩ := mem_sortL.1 hv
    simp only [Finset.mem_insert, Finset.mem_erase] at hw
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases hw with rfl | ⟨hwy, hwx, hw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨memB_iff.2 (val_mem_sortL.2 hw), fun h => hwx (Fin.ext h)⟩,
        fun h => hwy (Fin.ext h)⟩
  · obtain ⟨w, hw, rfl⟩ := mem_sortL.1 hv
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hwx : w = x
    · exact Or.inl (Or.inl (congrArg Fin.val hwx))
    by_cases hwy : w = y
    · exact Or.inl (Or.inr (congrArg Fin.val hwy))
    · refine Or.inr (memB_iff.2 (val_mem_sortL.2 ?_))
      simp [Finset.mem_insert, Finset.mem_erase, hwx, hwy, hw]

open Classical in
/-- The fields `(x, y, z)` of a jump from `P` to `P'`. -/
private noncomputable def jumpData {n : ℕ} (E : List (ℕ × ℕ)) (P P' : Finset (Fin n)) :
    ℕ × ℕ × ℕ :=
  if h : Jump (Graph (n, E)) P P' then Classical.choose (jumpB_of_jump h) else (0, 0, 0)

/-- The records of a sequence of positions: each position with the jump to the next one, and the
last position with the flag `false`. -/
private noncomputable def mkRecs {n : ℕ} (E : List (ℕ × ℕ)) :
    Finset (Fin n) → List (Finset (Fin n)) → List Rec
  | P, [] => [(sortL P, false, 0, 0, 0)]
  | P, P' :: ps => (sortL P, true, jumpData E P P') :: mkRecs E P' ps

private theorem mkRecs_cons {n : ℕ} (E : List (ℕ × ℕ)) (P : Finset (Fin n))
    (ps : List (Finset (Fin n))) : ∃ r R, mkRecs E P ps = r :: R ∧ r.1 = sortL P := by
  cases ps with
  | nil => exact ⟨_, _, rfl, rfl⟩
  | cons P' ps => exact ⟨_, _, rfl, rfl⟩

private theorem mem_mkRecs {n : ℕ} {E : List (ℕ × ℕ)} :
    ∀ {P : Finset (Fin n)} {ps : List (Finset (Fin n))} {r : Rec}, r ∈ mkRecs E P ps →
      ∃ S : Finset (Fin n), r.1 = sortL S
  | P, [], r, h => by
    simp only [mkRecs, List.mem_singleton] at h
    exact ⟨P, by rw [h]⟩
  | P, P' :: ps, r, h => by
    simp only [mkRecs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨P, rfl⟩
    · exact mem_mkRecs h

private theorem length_mkRecs {n : ℕ} (E : List (ℕ × ℕ)) :
    ∀ (P : Finset (Fin n)) (ps : List (Finset (Fin n))), (mkRecs E P ps).length = ps.length + 1
  | _, [] => rfl
  | _, P' :: ps => by simp [mkRecs, length_mkRecs E P' ps]

private theorem mkRecs_pairs {n : ℕ} {E : List (ℕ × ℕ)} (h0 : Rec) :
    ∀ (P : Finset (Fin n)) (ps : List (Finset (Fin n))),
      List.IsChain (Jump (Graph (n, E))) (P :: ps) →
      ((P :: ps).getLast (List.cons_ne_nil _ _)).card = 1 →
      ((mkRecs E P ps).zip ((mkRecs E P ps).tail ++ [h0])).all (pairOK E) = true
  | P, [], _, hc => by
    simp only [List.getLast_singleton] at hc
    simp [mkRecs, pairOK, length_sortL, hc]
  | P, P' :: ps, hch, hc => by
    rw [List.isChain_cons_cons] at hch
    have ih := mkRecs_pairs h0 P' ps hch.2 (by simpa [List.getLast_cons_cons] using hc)
    obtain ⟨r', R, hR, hr'⟩ := mkRecs_cons E P' ps
    rw [hR] at ih
    simp only [mkRecs, hR, List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true]
    refine ⟨?_, ih⟩
    have hj := hch.1
    simp only [pairOK, ite_true, hr', jumpData, hj, ↓reduceDIte]
    exact (Classical.choose_spec (jumpB_of_jump hj)).1

/-- **Completeness.** A well-formed instance with a sequence of jumps from the initial position for
the hole `s` to one peg passes the certificate of that sequence. -/
private theorem check_complete {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E)) {s : Fin n}
    {ps : List (Finset (Fin n))}
    (hch : List.IsChain (Jump (Graph (n, E))) (Finset.univ.erase s :: ps))
    (hQ : ((Finset.univ.erase s :: ps).getLast (List.cons_ne_nil _ _)).card = 1) :
    check (n, E) (s.val, E.length, List.range E.length, mkRecs E (Finset.univ.erase s) ps) =
      true := by
  obtain ⟨hnd, hE⟩ := hw
  obtain ⟨r0, R, hR, hr0⟩ := mkRecs_cons E (Finset.univ.erase s) ps
  have hpairs := mkRecs_pairs r0 _ ps hch hQ
  rw [hR] at hpairs
  simp only [check, hR, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    List.isEmpty_cons, List.headD_cons, hr0, List.length_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun e he => ?_, trivial⟩, trivial⟩, ?_⟩, ?_⟩, trivial⟩, s.isLt⟩, ?_⟩, ?_⟩,
    fun r hr => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hE e he
    simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_false, not_and]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, fun e' he' h5 h6 => h4 (by rw [← h5, ← h6]; exact he')⟩
  · exact sortedBelow_of (fun a ha => List.mem_range.1 ha) (List.sortedLT_range _)
  · simp only [nodupB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
    intro a ha b hb
    by_cases hab : a = b
    · exact Or.inr hab
    · refine Or.inl (Or.inr fun h => hab ?_)
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
      exact (hnd.getElem_inj_iff).1 h
  · cases h : memB s.val (sortL (Finset.univ.erase s)) with
    | false => rfl
    | true => exact absurd (val_mem_sortL.1 (memB_iff.1 h)) (by simp)
  · rw [length_sortL, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    have := s.isLt
    omega
  · have hr' : r ∈ mkRecs E (Finset.univ.erase s) ps := by rw [hR]; exact hr
    obtain ⟨S, hS⟩ := mem_mkRecs hr'
    rw [hS]
    exact sortedBelow_sortL S
  · intro p hp
    exact List.all_eq_true.1 hpairs p (by simpa [cyc] using hp)

/-! ### The check on raw bit strings -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The frames of a raw list with the first frame moved to the end. -/
private def rot (L : List Bool) : List Bool := afterFrame L ++ delimit (firstFrame L)

/-- A vertex `v` in a list `L`, read on `delimit v ++ L`. -/
private def memRaw (v L : List Bool) : Bool :=
  anyF (fun v a => decide (decodeNat a = decodeNat v)) v L

/-- An edge `e` that joins the pair `c`, in either orientation, read on `delimit c ++ e`. -/
private def joinsRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

/-- Distinct vertices `u` and `v` joined by an edge of the list `E`. -/
private def adjRaw (E u v : List Bool) : Bool :=
  !decide (decodeNat u = decodeNat v) && anyF joinsRaw (delimit u ++ v) E

/-- A vertex `v` of the new position, read on
`delimit (delimit P ++ delimit x ++ delimit y ++ z) ++ v`. -/
private def newRaw (c v : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (afterFrame (afterFrame (afterFrame c)))) ||
    (memRaw v (firstFrame c) && !decide (decodeNat v = decodeNat (firstFrame (afterFrame c))) &&
      !decide (decodeNat v = decodeNat (firstFrame (afterFrame (afterFrame c)))))

/-- A vertex `v` of the old position, read on `delimit (delimit x ++ delimit y ++ P') ++ v`. -/
private def oldRaw (c v : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame c)) ||
    decide (decodeNat v = decodeNat (firstFrame (afterFrame c))) ||
    memRaw v (afterFrame (afterFrame c))

/-- The jump `x → y → z` from the position `P` to the position `P'`, on raw bit strings. -/
private def jumpRaw (E P x y z P' : List Bool) : Bool :=
  adjRaw E x y && adjRaw E y z && memRaw x P && memRaw y P && !memRaw z P && memRaw z P' &&
    allF newRaw (delimit P ++ (delimit x ++ (delimit y ++ z))) P' &&
    allF oldRaw (delimit x ++ (delimit y ++ P')) P

/-- A record `r` and the next record `r'`, read on `delimit E ++ delimit r ++ r'`. -/
private def pairRaw (E r r' : List Bool) : Bool :=
  if (firstFrame (afterFrame r)).headD false then
    jumpRaw E (firstFrame r) (firstFrame (afterFrame (afterFrame r)))
      (firstFrame (afterFrame (afterFrame (afterFrame r))))
      (afterFrame (afterFrame (afterFrame (afterFrame r)))) (firstFrame r')
  else frameCountEq (bitEncode (1 : ℕ)) (firstFrame r)

/-- A strictly increasing list `L` of numbers below `N`, read on `delimit N ++ L`. -/
private def sortedRaw (N L : List Bool) : Bool :=
  allF (fun N a => decide (decodeNat a < decodeNat N)) N L &&
    all2 (fun N a b => decide (decodeNat a < decodeNat b) || decide (decodeNat a = decodeNat N)) N
      (L ++ delimit N) (rot (L ++ delimit N))

/-- An edge `e` of the edge list, read on `delimit (delimit N ++ E) ++ e`. -/
private def edgeRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    !anyF (fun e e' => decide (decodeNat (firstFrame e') = decodeNat (afterFrame e)) &&
      decide (decodeNat (afterFrame e') = decodeNat (firstFrame e))) e (afterFrame c)

/-- Indices `a` and `b` that carry the same edge are equal, read on
`delimit (delimit E ++ a) ++ b`. -/
private def nodupInner (c b : List Bool) : Bool :=
  !(frameLt (afterFrame c) (firstFrame c) && frameLt b (firstFrame c) &&
      (decide (decodeNat (firstFrame (frameAt (afterFrame c) (firstFrame c))) =
          decodeNat (firstFrame (frameAt b (firstFrame c)))) &&
        decide (decodeNat (afterFrame (frameAt (afterFrame c) (firstFrame c))) =
          decodeNat (afterFrame (frameAt b (firstFrame c)))))) ||
    decide (decodeNat (afterFrame c) = decodeNat b)

/-- The index `a` against every index, read on `delimit (delimit E ++ I) ++ a`. -/
private def nodupOuter (c a : List Bool) : Bool :=
  allF nodupInner (delimit (firstFrame c) ++ a) (afterFrame c)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF edgeRaw (delimit (firstFrame x) ++ afterFrame x) (afterFrame x) &&
    frameCountEq (firstFrame (afterFrame w)) (afterFrame x) &&
    frameCountEq (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w))) &&
    sortedRaw (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w))) &&
    allF nodupOuter (delimit (afterFrame x) ++ firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame w))) &&
    !(afterFrame (afterFrame (afterFrame w))).isEmpty &&
    decide (decodeNat (firstFrame w) < decodeNat (firstFrame x)) &&
    !memRaw (firstFrame w) (firstFrame (firstFrame (afterFrame (afterFrame (afterFrame w))))) &&
    frameCountEq (firstFrame x)
      (firstFrame (firstFrame (afterFrame (afterFrame (afterFrame w)))) ++
        delimit (firstFrame w)) &&
    allF (fun N r => sortedRaw N (firstFrame r)) (firstFrame x)
      (afterFrame (afterFrame (afterFrame w))) &&
    all2 pairRaw (afterFrame x) (afterFrame (afterFrame (afterFrame w)))
      (rot (afterFrame (afterFrame (afterFrame w))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PegSolitaireOnGraphsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem blocks_of_decode' {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧ bs.mapM (bitDecode (α := α)) = some as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, hm⟩

private theorem decode_flatten {α : Type} [BitstringEncoding α] {bs : List (List Bool)}
    {as : List α} (h : bs.mapM (bitDecode (α := α)) = some as) :
    bitDecode (α := List α) (bs.map delimit).flatten = some as := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, h]

private theorem decode_append_frame {α : Type} [BitstringEncoding α] {L B : List Bool}
    {l : List α} {b : α} (hL : bitDecode (α := List α) L = some l)
    (hB : bitDecode (α := α) B = some b) :
    bitDecode (α := List α) (L ++ delimit B) = some (l ++ [b]) := by
  obtain ⟨bs, hbs, hm⟩ := blocks_of_decode' hL
  have hLe : L = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  have h : L ++ delimit B = ((bs ++ [B]).map delimit).flatten := by simp [hLe]
  rw [h]
  exact decode_flatten (by simp [List.mapM_append, hm, hB])

private theorem decode_rot {α : Type} [BitstringEncoding α] {L : List Bool} {a : α} {l : List α}
    (hL : bitDecode (α := List α) L = some (a :: l)) :
    bitDecode (α := List α) (rot L) = some (l ++ [a]) ∧
      bitDecode (α := α) (firstFrame L) = some a := by
  obtain ⟨bs, hbs, hm⟩ := blocks_of_decode' hL
  have hLe : L = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  cases bs with
  | nil => simp at hm
  | cons b bs =>
    rw [List.mapM_cons] at hm
    cases hb : bitDecode (α := α) b with
    | none => simp [hb] at hm
    | some a' =>
      cases hr : bs.mapM (bitDecode (α := α)) with
      | none => simp [hb, hr] at hm
      | some l' =>
        simp only [hb, hr, Option.pure_def] at hm
        obtain ⟨rfl, rfl⟩ := hm
        subst hLe
        simp only [List.map_cons, List.flatten_cons, rot, firstFrame_delimit, afterFrame_delimit]
        exact ⟨decode_append_frame (decode_flatten hr) hb, hb⟩

private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {L : List Bool} {l : List α}
    (hL : bitDecode (α := List α) L = some l) : L.isEmpty = l.isEmpty := by
  obtain ⟨bs, hbs, hm⟩ := blocks_of_decode' hL
  have hLe : L = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
  subst hLe
  cases bs with
  | nil => cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b bs => cases l with
    | nil => simp at hlen
    | cons _ _ =>
      have hne : delimit b ≠ [] := fun h => by simpa [length_delimit] using congrArg List.length h
      cases h : delimit b with
      | nil => exact absurd h hne
      | cons c cs => simp [h]

private theorem memRaw_eq {v L : List Bool} {l : List ℕ} (hL : bitDecode L = some l) :
    memRaw v L = memB (decodeNat v) l := by
  simp only [memRaw, memB]
  exact anyF_decode hL fun b a hb => by rw [decodeNat_eq_of_decode hb]

private theorem adjRaw_eq {Er u v : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E) :
    adjRaw Er u v = adjB E (decodeNat u) (decodeNat v) := by
  simp only [adjRaw, adjB]
  congr 1
  refine anyF_decode hE fun e p he => ?_
  obtain ⟨h1, h2⟩ := decode_pair_fields (a := p.1) (b := p.2) he
  simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode h1,
    decodeNat_eq_of_decode h2]

private theorem jumpRaw_eq {Er P x y z P' : List Bool} {E : List (ℕ × ℕ)} {l l' : List ℕ}
    (hE : bitDecode Er = some E) (hP : bitDecode P = some l) (hP' : bitDecode P' = some l') :
    jumpRaw Er P x y z P' = jumpB E l (decodeNat x) (decodeNat y) (decodeNat z) l' := by
  have h₁ : allF newRaw (delimit P ++ (delimit x ++ (delimit y ++ z))) P' =
      l'.all fun v => decide (v = decodeNat z) ||
        (memB v l && !decide (v = decodeNat x) && !decide (v = decodeNat y)) :=
    allF_decode hP' fun b a hb => by
      simp only [newRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq hP,
        decodeNat_eq_of_decode hb]
  have h₂ : allF oldRaw (delimit x ++ (delimit y ++ P')) P =
      l.all fun v => decide (v = decodeNat x) || decide (v = decodeNat y) || memB v l' :=
    allF_decode hP fun b a hb => by
      simp only [oldRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq hP',
        decodeNat_eq_of_decode hb]
  simp only [jumpRaw, jumpB, adjRaw_eq hE, memRaw_eq hP, memRaw_eq hP', h₁, h₂]

private theorem pairRaw_eq {Er r r' : List Bool} {E : List (ℕ × ℕ)} {p p' : Rec}
    (hE : bitDecode Er = some E) (hr : bitDecode r = some p) (hr' : bitDecode r' = some p') :
    pairRaw Er r r' = pairOK E (p, p') := by
  obtain ⟨l, b, x, y, z⟩ := p
  obtain ⟨hl, hj⟩ := decode_pair_fields hr
  obtain ⟨hb, hj₁⟩ := decode_pair_fields hj
  obtain ⟨hx, hj₂⟩ := decode_pair_fields hj₁
  obtain ⟨hy, hz⟩ := decode_pair_fields hj₂
  obtain ⟨hl', -⟩ := decode_pair_fields (a := p'.1) (b := p'.2) hr'
  simp only [pairRaw, pairOK, bool_eq_of_decode hb, List.headD_cons]
  cases b with
  | true =>
    simp only [ite_true]
    rw [jumpRaw_eq hE hl hl', decodeNat_eq_of_decode hx, decodeNat_eq_of_decode hy,
      decodeNat_eq_of_decode hz]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [frameCountEq_decode hl, decodeNat_eq_of_decode (bitDecode_bitEncode (1 : ℕ))]

private theorem appendCount_eq {N L B : List Bool} {l : List ℕ} (hL : bitDecode L = some l) :
    frameCountEq N (L ++ delimit B) = decide (l.length + 1 = decodeNat N) := by
  rw [frameCountEq_decode
    (decode_append_frame hL (rfl : bitDecode (α := ℕ) B = some (decodeNat B)))]
  simp

private theorem sortedRaw_eq {N L : List Bool} {l : List ℕ} (hL : bitDecode L = some l) :
    sortedRaw N L = sortedBelow (decodeNat N) l := by
  have hA := decode_append_frame hL (rfl : bitDecode (α := ℕ) N = some (decodeNat N))
  obtain ⟨a, l', hal⟩ : ∃ a l', l ++ [decodeNat N] = a :: l' := List.exists_cons_of_ne_nil (by simp)
  rw [hal] at hA
  have hR := (decode_rot hA).1
  simp only [sortedRaw, sortedBelow, cyc, hal, List.tail_cons, List.headD_cons]
  rw [allF_decode hL fun b a hb => by rw [decodeNat_eq_of_decode hb],
    all2_decode hA hR fun u v a b hu hv => by
      rw [decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv]]
  simp

private theorem edgeRaw_eq {N Er e : List Bool} {E : List (ℕ × ℕ)} {ed : ℕ × ℕ}
    (hE : bitDecode Er = some E) (he : bitDecode e = some ed) :
    edgeRaw (delimit N ++ Er) e = edgeOK (decodeNat N) E ed := by
  obtain ⟨h1, h2⟩ := decode_pair_fields (a := ed.1) (b := ed.2) he
  simp only [edgeRaw, edgeOK, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode h1,
    decodeNat_eq_of_decode h2]
  congr 2
  refine anyF_decode hE fun e' p hp => ?_
  obtain ⟨h1', h2'⟩ := decode_pair_fields (a := p.1) (b := p.2) hp
  rw [decodeNat_eq_of_decode h1', decodeNat_eq_of_decode h2', decodeNat_eq_of_decode h1,
    decodeNat_eq_of_decode h2]

private theorem nodupRaw_eq {Er Ir : List Bool} {E : List (ℕ × ℕ)} {I : List ℕ}
    (hE : bitDecode Er = some E) (hI : bitDecode Ir = some I) :
    allF nodupOuter (delimit Er ++ Ir) Ir = nodupB E I := by
  simp only [nodupB]
  refine allF_decode hI fun a' a ha => ?_
  simp only [nodupOuter, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hI fun b' b hb => ?_
  obtain rfl := decodeNat_eq_of_decode ha
  obtain rfl := decodeNat_eq_of_decode hb
  simp only [nodupInner, firstFrame_delimit, afterFrame_delimit, frameLt_decode hE]
  by_cases hla : decodeNat a' < E.length
  · by_cases hlb : decodeNat b' < E.length
    · have hfa := frameAt_decode hE hla
      have hfb := frameAt_decode hE hlb
      obtain ⟨fa1, fa2⟩ := decode_pair_fields (a := E[decodeNat a'].1) (b := E[decodeNat a'].2) hfa
      obtain ⟨fb1, fb2⟩ := decode_pair_fields (a := E[decodeNat b'].1) (b := E[decodeNat b'].2) hfb
      simp only [decodeNat_eq_of_decode fa1, decodeNat_eq_of_decode fa2,
        decodeNat_eq_of_decode fb1, decodeNat_eq_of_decode fb2, hla, hlb, decide_true,
        Bool.true_and, List.getD_eq_getElem _ _ hla, List.getD_eq_getElem _ _ hlb, Prod.ext_iff]
      rfl
    · simp [hlb]
  · simp [hla]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PegSolitaireOnGraphsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E⟩ := i
  obtain ⟨s, M, I, R⟩ := c
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hS, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hM, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hI, hR⟩ := decode_pair_fields hw₂
  have en := decodeNat_eq_of_decode hN
  have es := decodeNat_eq_of_decode hS
  have em := decodeNat_eq_of_decode hM
  cases R with
  | nil =>
    have he := isEmpty_of_decode hR
    simp only [List.isEmpty_nil] at he
    simp [checkRaw, check, he]
  | cons h0 t =>
    obtain ⟨hrot, hh0⟩ := decode_rot hR
    obtain ⟨hP0, -⟩ := decode_pair_fields (a := h0.1) (b := h0.2) hh0
    simp only [checkRaw, check]
    rw [allF_decode hE fun e ed he => edgeRaw_eq hE he, frameCountEq_decode hE,
      frameCountEq_decode hI, sortedRaw_eq hI, nodupRaw_eq hE hI, isEmpty_of_decode hR,
      memRaw_eq hP0, appendCount_eq hP0,
      allF_decode hR fun r p hr => by
        obtain ⟨hl, -⟩ := decode_pair_fields (a := p.1) (b := p.2) hr
        exact sortedRaw_eq hl,
      all2_decode hR hrot fun r r' p p' hr hr' => pairRaw_eq hE hr hr', en, es, em]
    simp [cyc]

private theorem verify_of_decode {x w : List Bool} {i : PegSolitaireOnGraphsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := PegSolitaireOnGraphsInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)

private theorem polyRot {L : List Bool → List Bool} (hL : IsPolyTime L) :
    IsPolyTime fun s => rot (L s) :=
  polyAppend (hL.comp polyAfterFrame) ((hL.comp polyFirstFrame).comp polyDelimit)

private theorem polyMemRaw {V L : List Bool → List Bool} (hV : IsPolyTime V) (hL : IsPolyTime L) :
    IsPolyTime fun s => memRaw (V s) (L s) :=
  polyAnyF (P := fun v a => decide (decodeNat a = decodeNat v))
    (polyNatEq polyAfterFrame polyFirstFrame) hV hL

private theorem polyAdjRaw {E U V : List Bool → List Bool} (hE : IsPolyTime E) (hU : IsPolyTime U)
    (hV : IsPolyTime V) : IsPolyTime fun s => adjRaw (E s) (U s) (V s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hJ : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  exact combine Bool.and (polyNotB (polyNatEq hU hV)) (polyAnyF hJ (polyPack hU hV) hE)

private theorem polyJumpRaw {E P X Y Z P' : List Bool → List Bool} (hE : IsPolyTime E)
    (hP : IsPolyTime P) (hX : IsPolyTime X) (hY : IsPolyTime Y) (hZ : IsPolyTime Z)
    (hP' : IsPolyTime P') :
    IsPolyTime fun s => jumpRaw (E s) (P s) (X s) (Y s) (Z s) (P' s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNew : IsPolyTime fun s => newRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hA (((hF.comp hA).comp hA).comp hA))
      (combine Bool.and (combine Bool.and (polyMemRaw hA (hF.comp hF))
        (polyNotB (polyNatEq hA ((hF.comp hA).comp hF))))
        (polyNotB (polyNatEq hA (((hF.comp hA).comp hA).comp hF))))
  have hOld : IsPolyTime fun s => oldRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq hA (hF.comp hF))
      (polyNatEq hA ((hF.comp hA).comp hF))) (polyMemRaw hA ((hF.comp hA).comp hA))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyAdjRaw hE hX hY) (polyAdjRaw hE hY hZ))
      (polyMemRaw hX hP)) (polyMemRaw hY hP)) (polyNotB (polyMemRaw hZ hP)))
      (polyMemRaw hZ hP'))
    (polyAllF hNew (polyPack hP (polyPack hX (polyPack hY hZ))) hP'))
    (polyAllF hOld (polyPack hX (polyPack hY hP')) hP)

private theorem polyPairRaw :
    IsPolyTime fun s => pairRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hr := hA.comp hF
  have hr' := hA.comp hA
  have hrA := hr.comp hA
  have hrAA := hrA.comp hA
  have hrAAA := hrAA.comp hA
  exact polyIteB (polyHead (hrA.comp hF))
    (polyJumpRaw hF (hr.comp hF) (hrAA.comp hF) (hrAAA.comp hF) (hrAAA.comp hA) (hr'.comp hF))
    (polyFrameCountEq (polyConst (bitEncode (1 : ℕ))) (hr.comp hF))

private theorem polySortedRaw {N L : List Bool → List Bool} (hN : IsPolyTime N)
    (hL : IsPolyTime L) :
    IsPolyTime fun s => sortedRaw (N s) (L s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hL' : IsPolyTime fun s => L s ++ delimit (N s) := polyAppend hL (hN.comp polyDelimit)
  have hStep : IsPolyTime fun s => (fun N a b => decide (decodeNat a < decodeNat b) ||
      decide (decodeNat a = decodeNat N)) (firstFrame s) (firstFrame (afterFrame s))
        (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatLt (hA.comp hF) (hA.comp hA)) (polyNatEq (hA.comp hF) hF)
  exact combine Bool.and (polyAllF (P := fun N a => decide (decodeNat a < decodeNat N))
    (polyNatLt hA hF) hN hL) (polyAll2 hStep hN hL' (polyRot hL'))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) := by
    have hRev : IsPolyTime fun s => (fun e e' => decide (decodeNat (firstFrame e') =
        decodeNat (afterFrame e)) && decide (decodeNat (afterFrame e') =
          decodeNat (firstFrame e))) (firstFrame s) (afterFrame s) :=
      combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF))
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hF)))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (polyNotB (polyAnyF hRev hA (hF.comp hA)))
  have hInner : IsPolyTime fun s => nodupInner (firstFrame s) (afterFrame s) := by
    have hE := hF.comp hF
    have ha := hF.comp hA
    have hfa := polyFrameAt ha hE
    have hfb := polyFrameAt hA hE
    exact combine Bool.or (polyNotB (combine Bool.and (combine Bool.and (polyFrameLt ha hE)
      (polyFrameLt hA hE)) (combine Bool.and (polyNatEq (hfa.comp hF) (hfb.comp hF))
        (polyNatEq (hfa.comp hA) (hfb.comp hA))))) (polyNatEq ha hA)
  have hOuter : IsPolyTime fun s => nodupOuter (firstFrame s) (afterFrame s) :=
    polyAllF hInner (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hRec : IsPolyTime fun s => (fun N r => sortedRaw N (firstFrame r)) (firstFrame s)
      (afterFrame s) := polySortedRaw hF (hA.comp hF)
  have hN := hX.comp hF
  have hE := hX.comp hA
  have hS := hW.comp hF
  have hM := (hW.comp hA).comp hF
  have hI := ((hW.comp hA).comp hA).comp hF
  have hR := ((hW.comp hA).comp hA).comp hA
  have hP0 := (hR.comp hF).comp hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF hEdge (polyPack hN hE) hE) (polyFrameCountEq hM hE)) (polyFrameCountEq hM hI))
      (polySortedRaw hM hI)) (polyAllF hOuter (polyPack hE hI) hI))
      (polyNotB (hR.comp polyIsEmpty))) (polyNatLt hS hN)) (polyNotB (polyMemRaw hS hP0)))
      (polyFrameCountEq hN (polyAppend hP0 (hS.comp polyDelimit))))
      (polyAllF hRec hN hR)) (polyAll2 polyPairRaw hE hR (polyRot hR))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PegSolitaireOnGraphsInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod polyDecodable_bool (polyDecodable_prod polyDecodable_nat
            (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem card_toFin_le {n : ℕ} (l : List ℕ) : (toFin n l).card ≤ l.length := by
  have h : (toFin n l).map Fin.valEmbedding ⊆ l.toFinset := by
    intro a ha
    simp only [Finset.mem_map, mem_toFin, Fin.valEmbedding_apply] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    exact List.mem_toFinset.2 hv
  calc (toFin n l).card = ((toFin n l).map Fin.valEmbedding).card := (Finset.card_map _).symm
    _ ≤ l.toFinset.card := Finset.card_le_card h
    _ ≤ l.length := List.toFinset_card_le l

-- A vertex on no edge keeps its contents along jumps.
private theorem keep_of_isolated {n : ℕ} {E : List (ℕ × ℕ)} {v : Fin n}
    (hv : v ∉ toFin n (E.map Prod.fst ++ E.map Prod.snd)) {P P' : Finset (Fin n)}
    (h : Relation.ReflTransGen (Jump (Graph (n, E))) P P') : v ∈ P ↔ v ∈ P' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hj ih =>
    rw [ih]
    obtain ⟨x, y, z, hxy, hyz, -, -, -, rfl⟩ := hj
    have hT : ∀ {a b : Fin n}, (Graph (n, E)).Adj a b →
        a ∈ toFin n (E.map Prod.fst ++ E.map Prod.snd) := by
      intro a b hab
      rw [graph_adj] at hab
      rw [mem_toFin]
      rcases hab.2 with h | h
      · exact List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
    have hvx : v ≠ x := fun h => hv (h ▸ hT hxy)
    have hvy : v ≠ y := fun h => hv (h ▸ hT hyz)
    have hvz : v ≠ z := fun h => hv (h ▸ hT hyz.symm)
    simp [Finset.mem_insert, Finset.mem_erase, hvx, hvy, hvz]

/-- **A solvable graph has at most two isolated vertices.** Every vertex on no edge keeps its
contents, so it is the initial hole or carries the last peg; hence `n ≤ 2 |E| + 2`. -/
private theorem vertex_bound {n : ℕ} {E : List (ℕ × ℕ)} {s : Fin n} {Q : Finset (Fin n)}
    (hQ : Relation.ReflTransGen (Jump (Graph (n, E))) (Finset.univ.erase s) Q)
    (hc : Q.card = 1) : n ≤ 2 * E.length + 2 := by
  have hT : (toFin n (E.map Prod.fst ++ E.map Prod.snd)).card ≤ 2 * E.length := by
    have := card_toFin_le (n := n) (E.map Prod.fst ++ E.map Prod.snd)
    simp only [List.length_append, List.length_map] at this
    omega
  set T := toFin n (E.map Prod.fst ++ E.map Prod.snd)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ T ∪ ({s} ∪ Q) := by
    intro v _
    by_cases hv : v ∈ T
    · exact Finset.mem_union_left _ hv
    · by_cases hvs : v = s
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton.2 hvs))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          ((keep_of_isolated hv hQ).1 (Finset.mem_erase.2 ⟨hvs, Finset.mem_univ _⟩)))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le T ({s} ∪ Q)
  have h3 := Finset.card_union_le ({s} : Finset (Fin n)) Q
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.card_singleton] at h3
  omega

private theorem chain_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (P : Finset V) (ps : List (Finset V)), List.IsChain (Jump G) (P :: ps) →
      ((P :: ps).getLast (List.cons_ne_nil _ _)).card + ps.length = P.card
  | P, [], _ => by simp
  | P, P' :: ps, h => by
    rw [List.isChain_cons_cons] at h
    have h₁ := chain_card P' ps h.2
    have h₂ := jump_card h.1
    rw [List.getLast_cons_cons, List.length_cons]
    omega

private theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

-- The encoding of a list whose entries have encodings of length at most `k`.
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (k : ℕ) :
    ∀ (as : List α), (∀ a ∈ as, (bitEncode a).length ≤ k) →
      (bitEncode as).length ≤ as.length * (2 * k + 1)
  | [], _ => by change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | a :: as, h => by
    have ha := h a (by simp)
    have hs := length_bitEncode_list_le k as fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_bitEncode_nat_le {a n : ℕ} (h : a ≤ n) : (bitEncode a).length ≤ n := by
  have hs : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self
  have hv : (bitEncode a).length = a.size := BinaryNatEncoding.length_encodeNat a
  omega

private theorem jumpData_le {n : ℕ} (E : List (ℕ × ℕ)) (P P' : Finset (Fin n)) :
    (jumpData E P P').1 ≤ n ∧ (jumpData E P P').2.1 ≤ n ∧ (jumpData E P P').2.2 ≤ n := by
  unfold jumpData
  split
  · next h =>
    obtain ⟨-, h1, h2, h3⟩ := Classical.choose_spec (jumpB_of_jump h)
    exact ⟨h1.le, h2.le, h3.le⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem length_rec_le {n : ℕ} {r : Rec} (hl : ∃ S : Finset (Fin n), r.1 = sortL S)
    (hx : r.2.2.1 ≤ n) (hy : r.2.2.2.1 ≤ n) (hz : r.2.2.2.2 ≤ n) :
    (bitEncode r).length ≤ 4 * n * n + 7 * n + 6 := by
  obtain ⟨l, b, x, y, z⟩ := r
  obtain ⟨S, hS⟩ := hl
  dsimp only at hS hx hy hz
  have hlen : l.length ≤ n := by
    rw [hS, length_sortL]
    simpa using Finset.card_le_univ S
  have hl : (bitEncode l).length ≤ l.length * (2 * n + 1) :=
    length_bitEncode_list_le n l fun a ha => length_bitEncode_nat_le
      (lt_of_mem_sortL (hS ▸ ha)).le
  have hl' : l.length * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ hlen
  have hb : (bitEncode b).length = 1 := rfl
  rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair,
    hb]
  have := length_bitEncode_nat_le hx
  have := length_bitEncode_nat_le hy
  have := length_bitEncode_nat_le hz
  nlinarith

private theorem mem_mkRecs_le {n : ℕ} {E : List (ℕ × ℕ)} :
    ∀ {P : Finset (Fin n)} {ps : List (Finset (Fin n))} {r : Rec}, r ∈ mkRecs E P ps →
      r.2.2.1 ≤ n ∧ r.2.2.2.1 ≤ n ∧ r.2.2.2.2 ≤ n
  | P, [], r, h => by
    simp only [mkRecs, List.mem_singleton] at h
    subst h
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | P, P' :: ps, r, h => by
    simp only [mkRecs, List.mem_cons] at h
    rcases h with rfl | h
    · exact jumpData_le E P P'
    · exact mem_mkRecs_le h

/-- **The certificate is short.** The certificate of a solution of a solvable instance is at most
`200 (|x| + 1)³` bits long on an encoding `x`. -/
private theorem length_cert_le {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, E) : PegSolitaireOnGraphsInstance)) {s : Fin n}
    {Q : Finset (Fin n)} {ps : List (Finset (Fin n))}
    (hQ : Relation.ReflTransGen (Jump (Graph (n, E))) (Finset.univ.erase s) Q) (hc : Q.card = 1)
    (hch : List.IsChain (Jump (Graph (n, E))) (Finset.univ.erase s :: ps))
    (hlast : (Finset.univ.erase s :: ps).getLast (List.cons_ne_nil _ _) = Q) :
    (bitEncode ((s.val, E.length, List.range E.length, mkRecs E (Finset.univ.erase s) ps) :
      Certificate)).length ≤ 200 * (x.length + 1) ^ 3 := by
  have hm : E.length ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  have hn : n ≤ 2 * E.length + 2 := vertex_bound hQ hc
  have hps : ps.length + 1 ≤ n := by
    have h := chain_card _ ps hch
    rw [hlast, hc, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at h
    have := s.isLt
    omega
  set m := E.length
  set R := mkRecs E (Finset.univ.erase s) ps
  have hR : (bitEncode R).length ≤ R.length * (2 * (4 * n * n + 7 * n + 6) + 1) :=
    length_bitEncode_list_le _ R fun r hr => by
      obtain ⟨h1, h2, h3⟩ := mem_mkRecs_le hr
      exact length_rec_le (mem_mkRecs hr) h1 h2 h3
  have hRl : R.length ≤ n := by rw [length_mkRecs]; exact hps
  have hR' : R.length * (2 * (4 * n * n + 7 * n + 6) + 1) ≤ n * (8 * n * n + 14 * n + 13) :=
    (Nat.mul_le_mul_right _ hRl).trans (by ring_nf; exact le_rfl)
  have hI : (bitEncode (List.range m)).length ≤ m * (2 * m + 1) := by
    have := length_bitEncode_list_le m (List.range m) fun a ha =>
      length_bitEncode_nat_le (List.mem_range.1 ha).le
    simpa using this
  have hs : (bitEncode s.val).length ≤ n := length_bitEncode_nat_le s.isLt.le
  have hM : (bitEncode m).length ≤ m := length_bitEncode_nat_le le_rfl
  rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair]
  set L := x.length
  set u := L + 1
  have hu : 1 ≤ u := Nat.le_add_left 1 L
  have hnu : n ≤ 2 * u := by omega
  have hmu : m ≤ u := by omega
  have h1 : n * (8 * n * n + 14 * n + 13) ≤ 2 * u * (8 * (2 * u) * (2 * u) + 14 * (2 * u) + 13) :=
    Nat.mul_le_mul hnu (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hnu) hnu) (Nat.mul_le_mul_left _ hnu)) le_rfl)
  have h2 : m * (2 * m + 1) ≤ u * (2 * u + 1) := Nat.mul_le_mul hmu (by omega)
  have h3 : u ≤ u * u := Nat.le_mul_of_pos_left u hu
  have h4 : u * u ≤ u * u * u := Nat.le_mul_of_pos_right _ hu
  have h5 : u ^ 3 = u * u * u := by ring
  rw [h5]
  nlinarith

/-- **SOLVABILITY OF PEG SOLITAIRE ON GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem pegSolitaireOnGraphs_mem_NP :
    pegSolitaireOnGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PegSolitaireOnGraphsInstance) x with
  | none =>
    simp [pegSolitaireOnGraphsDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [pegSolitaireOnGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, Q, hQ, hc⟩
      obtain ⟨ps, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hQ
      refine ⟨bitEncode ((s.val, E.length, List.range E.length,
        mkRecs E (Finset.univ.erase s) ps) : Certificate), ?_, ?_⟩
      · simpa using length_cert_le hx hQ hc hch hlast
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hch (hlast ▸ hc)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs
