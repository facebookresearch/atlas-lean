/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingDefs
import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MULTIPLE CHOICE MATCHING

The target asks for a matching of at least `K` edges with at most one edge of each class.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MultipleChoiceMatchingBipartite (multipleChoiceMatchingBipartiteDec)

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Row := ℕ × ℕ × Bool
private abbrev State := Bool × List Row

-- Each row prescribes the xor of two vertex colours. Eliminate the larger endpoint so
-- substituting its partner never increases the length of a vertex encoding.
private def holds (f : ℕ → Bool) (e : Row) : Prop := (f e.1 ^^ f e.2.1) = e.2.2

private def orient (e : Row) : Row :=
  if decide (e.1 < e.2.1) then (e.2.1, e.1, e.2.2) else e

private def replaceVar (a : Row) (x : ℕ) : ℕ := if decide (x = a.1) then a.2.1 else x

private def flipAt (a : Row) (x : ℕ) : Bool := decide (x = a.1) && a.2.2

private def rewriteRow (a e : Row) : Row :=
  (replaceVar a e.1, replaceVar a e.2.1, e.2.2 ^^ flipAt a e.1 ^^ flipAt a e.2.1)

private def consistent (a : Row) : Bool := !(decide (a.1 = a.2.1) && a.2.2)

private def step (s : State) : State :=
  let a := orient (s.2.headD (0, 0, false))
  (s.1 && consistent a, s.2.tail.map (rewriteRow a))

private def solution (s : State) : Prop := s.1 = true ∧ ∃ f, ∀ e ∈ s.2, holds f e

private def extend (a : Row) (f : ℕ → Bool) (x : ℕ) : Bool :=
  f (replaceVar a x) ^^ flipAt a x

private theorem holds_rewrite (a e : Row) (f : ℕ → Bool) :
    holds f (rewriteRow a e) ↔ holds (extend a f) e := by
  have xor : ∀ u v b p q : Bool, (u ^^ v) = (b ^^ p ^^ q) ↔ (u ^^ p ^^ (v ^^ q)) = b :=
    by decide
  exact xor _ _ _ _ _

private theorem holds_extend {a : Row} (h : consistent a = true) (f : ℕ → Bool) :
    holds (extend a f) a := by
  by_cases he : a.1 = a.2.1
  · simp [consistent, he] at h
    simp [holds, he, h]
  · simp [holds, extend, replaceVar, flipAt, Ne.symm he]
    cases f a.2.1 <;> cases a.2.2 <;> rfl

private theorem extend_eq {a : Row} {f : ℕ → Bool} (h : holds f a) :
    consistent a = true ∧ extend a f = f := by
  unfold holds at h
  constructor
  · by_cases he : a.1 = a.2.1 <;> simp [consistent, ← h, he]
  · funext x
    by_cases hx : x = a.1 <;> simp [extend, replaceVar, flipAt, hx, ← h, Bool.xor_left_comm]

private theorem solution_step (s : State) : solution (step s) ↔ solution s := by
  obtain ⟨ok, _ | ⟨⟨u, v, b⟩, es⟩⟩ := s
  · simp [solution, step, orient, consistent]
  let a := orient (u, v, b)
  have ha (f : ℕ → Bool) : holds f a ↔ holds f (u, v, b) := by
    unfold a orient
    split <;> simp [holds, Bool.xor_comm]
  change solution (ok && consistent a, es.map (rewriteRow a)) ↔ _
  simp only [solution, Bool.and_eq_true, List.forall_mem_map, holds_rewrite,
    List.forall_mem_cons, ← ha]
  constructor
  · rintro ⟨⟨hok, hc⟩, f, hf⟩
    exact ⟨hok, extend a f, holds_extend hc f, hf⟩
  · rintro ⟨hok, f, h, hf⟩
    obtain ⟨hc, he⟩ := extend_eq h
    exact ⟨⟨hok, hc⟩, f, by rwa [he]⟩

private theorem iterate_correct (n : ℕ) (s : State) (h : s.2.length = n) :
    (step^[n] s).1 = true ↔ solution s := by
  induction n generalizing s with
  | zero => simp [solution, List.length_eq_zero_iff.mp h]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih _ (by simp [step, h]), solution_step]

private def constraints (es : List Edge) : List Row := es.map fun e => (e.1, e.2.1, true)

private def twoColour (es : List Edge) : Bool :=
  (step^[es.length] (true, constraints es)).1

private theorem twoColour_iff {i : MultipleChoiceMatchingInstance} (hw : WellFormed i) :
    twoColour i.2.1 = true ↔ (Graph i).IsBipartite := by
  have xor : ∀ a b : Bool, (a ^^ b) = true ↔ a ≠ b := by decide
  unfold twoColour
  rw [iterate_correct _ _ (by simp [constraints])]
  simp only [solution, constraints, List.forall_mem_map, holds, xor, true_and]
  constructor
  · rintro ⟨f, hf⟩
    have proper (e : ℕ × ℕ) (he : e ∈ edgeList i) : f e.1 ≠ f e.2 := by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact hf t ht
    refine ⟨SimpleGraph.Coloring.mk (fun x => finTwoEquiv.symm (f x.val)) ?_⟩
    intro x y hxy he
    have he' := finTwoEquiv.symm.injective he
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hxy with ⟨-, h | h⟩
    · exact proper _ h he'
    · exact proper _ h he'.symm
  · rintro ⟨c⟩
    refine ⟨fun x => if hx : x < i.1 then finTwoEquiv (c ⟨x, hx⟩) else false, fun e he => ?_⟩
    have hm : (e.1, e.2.1) ∈ edgeList i := List.mem_map_of_mem he
    obtain ⟨hu, hv, hne, -⟩ := hw.2.1 _ hm
    simp only [hu, hv, dite_true]
    exact finTwoEquiv.injective.ne (c.valid ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h => hne (congrArg Fin.val h), Or.inl hm⟩))

-- Polynomial time for one simultaneous substitution and for the whole elimination.
private theorem polyRewrite : PolyRaw (fun p : Row × Row => rewriteRow p.1 p.2) := by
  open PolyRaw in
    have left : PolyRaw (fun p : Row × Row => p.1.1) := fst.comp fst
    have right : PolyRaw (fun p : Row × Row => p.1.2.1) := fst.comp (snd.comp fst)
    have bit : PolyRaw (fun p : Row × Row => p.1.2.2) := fst.comp (snd.comp snd)
    have u : PolyRaw (fun p : Row × Row => p.2.1) := snd.comp fst
    have v : PolyRaw (fun p : Row × Row => p.2.2.1) := snd.comp (snd.comp fst)
    have b : PolyRaw (fun p : Row × Row => p.2.2.2) := snd.comp (snd.comp snd)
    have hu := (u.pair left).comp natEq
    have hv := (v.pair left).comp natEq
    exact pair (ite hu right u) (pair (ite hv right v)
      (boolOp Bool.xor (boolOp Bool.xor b (boolOp Bool.and hu bit)) (boolOp Bool.and hv bit)))

private theorem polyStep : IsPolyTime step := by
  have ho : PolyRaw orient := by
    open PolyRaw in
      exact ite ((pair fst (snd.comp fst)).comp natLt)
        (pair (snd.comp fst) (pair fst (snd.comp snd))) PolyRaw.id
  have hc : PolyRaw consistent := by
    open PolyRaw in
      exact boolOp (fun x y => !(x && y)) ((pair fst (snd.comp fst)).comp natEq) (snd.comp snd)
  have hm : PolyRaw (fun p : Row × List Row => p.2.map (rewriteRow p.1)) :=
    PolyRaw.listMap (f := fun p e => rewriteRow p.1 e) PolyRaw.snd
      ((PolyRaw.pair (PolyRaw.fst.comp PolyRaw.fst) PolyRaw.snd).comp polyRewrite)
  have ha : IsPolyTime (fun s : State => orient (s.2.headD (0, 0, false))) :=
    (PolyTime.snd.comp (PolyTime.headD _)).comp ho.isPolyTime
  exact PolyTime.pair (PolyTime.comp2 PolyTime.fst (ha.comp hc.isPolyTime) PolyTime.band)
    (PolyTime.comp2 ha (PolyTime.snd.comp PolyTime.tail) hm.isPolyTime)

private theorem step_length (s : State) : (bitEncode (step s)).length ≤ (bitEncode s).length := by
  obtain ⟨ok, es⟩ := s
  let a := orient (es.headD (0, 0, false))
  have hle : a.2.1 ≤ a.1 := by
    unfold a orient
    split <;> simp_all
    omega
  have hsize (x : ℕ) : (replaceVar a x).size ≤ x.size := by
    apply Nat.size_le_size
    unfold replaceVar
    split
    · rename_i hx
      rw [of_decide_eq_true hx]
      exact hle
    · exact le_rfl
  have hmap (l : List Row) : (bitEncode (l.map (rewriteRow a))).length ≤
      (bitEncode l).length := by
    induction l with
    | nil => exact le_rfl
    | cons e l ih =>
      obtain ⟨x, y, b⟩ := e
      rw [List.map_cons, PolyTime.len_cons, PolyTime.len_cons]
      simp only [rewriteRow, PolyTime.len_pair, PolyTime.len_bool,
        BinaryNatEncoding.length_bitEncode]
      have := hsize x
      have := hsize y
      omega
  change (bitEncode (ok && consistent a, es.tail.map (rewriteRow a))).length ≤ _
  rw [PolyTime.len_pair, PolyTime.len_pair, PolyTime.len_bool, PolyTime.len_bool]
  apply Nat.add_le_add_left
  apply (hmap es.tail).trans
  cases es <;> simp [PolyTime.len_cons]

private theorem polyTwoColour : IsPolyTime twoColour := by
  have init : PolyRaw constraints := PolyRaw.listMap
    (f := fun (_ : List Edge) (e : Edge) => (e.1, e.2.1, true))
    PolyRaw.id (PolyRaw.snd.comp (PolyRaw.pair PolyRaw.fst
      (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.const true))))
  have hf := PolyTime.foldl (fun p : Edge × State => step p.2) (PolyTime.snd.comp polyStep) 0
    (fun _ s => (step_length s).trans (by omega))
  refine PolyTime.of_eq ((PolyTime.comp2 PolyTime.polyId
    (PolyTime.pair (PolyTime.const true) init.isPolyTime) hf).comp PolyTime.fst) fun es => ?_
  simp only [Function.comp_apply, PolyTime.foldl_iterate, twoColour]

-- Each nonempty class is tested at one of its edges.
private def classesOK (es : List Edge) : Bool :=
  decide ((es.filter fun e => decide (2 < (es.filter fun t => t.2.2 = e.2.2).length)).length = 0)

private theorem classesOK_iff (es : List Edge) : classesOK es = true ↔
    ∀ c, (es.filter fun t => t.2.2 = c).length ≤ 2 := by
  simp only [classesOK, decide_eq_true_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    Nat.not_lt]
  constructor
  · intro h c
    by_contra! hbad
    obtain ⟨e, he, hc⟩ := List.length_filter_pos_iff.mp (Nat.lt_trans (by decide : 0 < 2) hbad)
    rw [← of_decide_eq_true hc] at hbad
    exact (Nat.not_lt.mpr (h e he)) hbad
  · exact fun h e _ => h e.2.2

private theorem rawFilter {α : Type} [BitstringEncoding α] {l : α → List Edge}
    {p : α → Edge → Bool} (hl : PolyRaw l) (hp : PolyRaw (fun z : α × Edge => p z.1 z.2)) :
    PolyRaw (fun x => (l x).filter (p x)) := by
  refine (PolyRaw.listFlatMap (f := fun x e => if p x e then [e] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons e es ih => cases h : p x e <;> simp [h, ih]

private theorem polyClasses : PolyRaw classesOK := by
  open PolyRaw in
    have count : PolyRaw (fun z : List Edge × Edge =>
        (z.1.filter fun t => t.2.2 = z.2.2.2).length) :=
      (rawFilter (p := fun (z : List Edge × Edge) t => decide (t.2.2 = z.2.2.2)) fst
        ((pair (snd.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd)))).comp natEq)).comp
          PolyRaw.length
    have bad := (pair (const 2) count).comp natLt
    have large := rawFilter (l := fun es : List Edge => es)
      (p := fun es e => decide (2 < (es.filter fun t => t.2.2 = e.2.2).length)) PolyRaw.id bad
    exact (pair (large.comp PolyRaw.length) (const 0)).comp natEq

private def extra (i : MultipleChoiceMatchingInstance) : Bool :=
  twoColour i.2.1 && classesOK i.2.1 && decide (i.2.2 + i.2.2 = i.1)

private theorem polyExtra : IsPolyTime extra := by
  have es : IsPolyTime (fun i : MultipleChoiceMatchingInstance => i.2.1) :=
    PolyTime.snd.comp PolyTime.fst
  have k : IsPolyTime (fun i : MultipleChoiceMatchingInstance => i.2.2) :=
    PolyTime.snd.comp PolyTime.snd
  exact PolyTime.comp2
    (PolyTime.comp2 (es.comp polyTwoColour) (es.comp polyClasses.isPolyTime) PolyTime.band)
    (PolyTime.comp2 (PolyTime.comp2 k k PolyTime.natAdd) PolyTime.fst PolyRaw.natEq.isPolyTime)
    PolyTime.band

private def restrictInput (x : List Bool) : List Bool :=
  if extra ((bitDecode x).elim (0, [], 0) id) then x else []

private theorem polyRestrictInput : IsPolyTime restrictInput := by
  have cc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
    polyCanonical_nat)
  have dc := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have hc : PolyCanonical MultipleChoiceMatchingInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list cc)
      polyCanonical_nat)
  have hd : PolyDecodable MultipleChoiceMatchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dc)
      polyDecodable_nat)
  exact PolyTime.ite ((PolyRaw.decodeElim hc hd PolyRaw.id (0, [], 0)).comp polyExtra)
    PolyTime.polyId (PolyTime.const [])

private theorem restrictInput_correct (x : List Bool) :
    multipleChoiceMatchingBipartiteDec x = multipleChoiceMatchingDec (restrictInput x) := by
  have hnil : bitDecode (α := MultipleChoiceMatchingInstance) [] = none := by rfl
  rw [Bool.eq_iff_iff]
  unfold restrictInput multipleChoiceMatchingBipartiteDec
  cases hx : bitDecode (α := MultipleChoiceMatchingInstance) x with
  | none => simp [multipleChoiceMatchingDec, hx, show extra (0, [], 0) = true by decide]
  | some i =>
    have hw : MultipleChoiceMatchingBipartite.WellFormed i ↔ WellFormed i ∧ extra i = true := by
      unfold MultipleChoiceMatchingBipartite.WellFormed
      apply and_congr_right
      intro hi
      simp only [extra, Bool.and_eq_true, twoColour_iff hi, classesOK_iff, decide_eq_true_eq,
        two_mul, and_assoc]
    cases h : extra i <;>
      simp [multipleChoiceMatchingDec, hx, hnil, hw, h]

/-- **SAT reduces to MULTIPLE CHOICE MATCHING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT55]; Itai, Rodeh and Tanimoto
(1978); Itai and Rodeh (1977). -/
public theorem satDec_polyManyOneRed_multipleChoiceMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipleChoiceMatchingDec :=
  MultipleChoiceMatchingBipartite.satDec_polyManyOneRed_multipleChoiceMatchingBipartite.trans
    ⟨restrictInput, polyRestrictInput, restrictInput_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching
