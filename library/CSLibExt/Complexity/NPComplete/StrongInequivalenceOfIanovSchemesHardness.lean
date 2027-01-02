/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemesDefs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-hardness of STRONG INEQUIVALENCE OF IANOV SCHEMES

The reduction from 3SAT factors through Monotone 3-SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes

open Cslib.Logic.LegacyPL Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_bool polyDecodable_list polyDecodable_nat polyDecodable_prod)
open Complexity.KeyTheorems.PHCollapse (polyEncode)
open BitstringEncoding
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

private abbrev Instruction := ℕ × ℕ × ℕ × ℕ

-- The arguments `yes` and `no` are zero-based instruction indices.
private def test (l : (ℕ × Bool)) (yes no : ℕ) : Instruction :=
  if l.2 then (1, l.1, yes + 1, no + 1) else (1, l.1, no + 1, yes + 1)

private def jump (pc : ℕ) : Instruction := test (0, true) pc pc

private abbrev halt : Instruction := (2, 0, 0, 0)

private def clauseCode (i : ℕ) (c : CNFClause) : IanovScheme :=
  c.zipIdx.map fun (l, j) => test l (3 * i + 5) (if j = 2 then 1 else 3 * i + 3 + j)

private def body (cs : CNF) (i : ℕ) : IanovScheme :=
  (cs.zipIdx i).flatMap fun (c, j) => clauseCode j c

private def program (cs : CNF) : IanovScheme := [jump 2, jump 1] ++ (body cs 0 ++ [halt])

private def instanceOf (i : MonotoneThreeSatInstance) : StrongInequivalenceOfIanovSchemesInstance :=
  (0, i.1 + 1, program i.2, [jump 0])

private theorem body_cons (c : CNFClause) (cs : CNF) (i : ℕ) :
    body (c :: cs) i = clauseCode i c ++ body cs (i + 1) := by
  simp only [body, List.zipIdx_cons, List.flatMap_cons]

private theorem body_length (cs : CNF) (i : ℕ) (h : ∀ c ∈ cs, c.length = 3) :
    (body cs i).length = 3 * cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [body_cons, List.length_append, ih (i + 1) (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    simp only [clauseCode, List.length_map, List.length_zipIdx, h c (List.mem_cons_self ..),
      List.length_cons]
    omega

private theorem test_valid {l : (ℕ × Bool)} {n m yes no : ℕ}
    (hl : l.1 < n) (hy : yes < m) (hn : no < m) :
    ∃ r < n, ∃ j k, test l yes no = (1, r, j, k) ∧ 1 ≤ j ∧ j ≤ m ∧ 1 ≤ k ∧ k ≤ m := by
  cases h : l.2
  · exact ⟨l.1, hl, no + 1, yes + 1, by simp [test, h], by omega, hn, by omega, hy⟩
  · exact ⟨l.1, hl, yes + 1, no + 1, by simp [test, h], by omega, hy, by omega, hn⟩

private theorem scheme_of_mem {S : IanovScheme} {n : ℕ} (hn : S ≠ [])
    (h : ∀ I ∈ S, (∃ r < n, ∃ j k, I = (1, r, j, k) ∧
      1 ≤ j ∧ j ≤ S.length ∧ 1 ≤ k ∧ k ≤ S.length) ∨ I = halt) : IsScheme 0 n S := by
  refine ⟨hn, fun pc hc => Or.inr ?_⟩
  rcases h S[pc] (List.getElem_mem hc) with ⟨r, hr, j, k, he, hj, hj', hk, hk'⟩ | he
  · exact Or.inl ⟨r, hr, j, k, by rwa [List.getElem?_eq_getElem hc, Option.some.injEq],
      hj, hj', hk, hk'⟩
  · exact Or.inr (by rwa [List.getElem?_eq_getElem hc, Option.some.injEq])

private theorem instanceOf_wellFormed {i : MonotoneThreeSatInstance}
    (hw : MonotoneThreeSat.WellFormed i) : WellFormed (instanceOf i) := by
  refine ⟨scheme_of_mem (by simp [instanceOf, program]) ?_,
    scheme_of_mem (by simp [instanceOf]) ?_⟩
  · simp only [instanceOf]
    have hlen : (program i.2).length = 3 * i.2.length + 3 := by
      simp only [program, List.length_append, body_length _ _ (fun c h => (hw c h).1)]
      simp
      omega
    intro I hI
    simp only [program, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | hI | rfl
    · exact Or.inl (test_valid (l := (0, true)) (by simp) (by omega) (by omega))
    · exact Or.inl (test_valid (l := (0, true)) (by simp) (by omega) (by omega))
    · obtain ⟨⟨c, k⟩, hk, hI⟩ := List.mem_flatMap.mp hI
      obtain ⟨⟨l, j⟩, hj, rfl⟩ := List.mem_map.mp hI
      have hk' := List.mem_zipIdx_iff_getElem?.mp hk
      have hj' := List.mem_zipIdx_iff_getElem?.mp hj
      obtain ⟨hklt, _⟩ := List.getElem?_eq_some_iff.mp hk'
      obtain ⟨hjlt, _⟩ := List.getElem?_eq_some_iff.mp hj'
      have hclause := hw c (List.mem_of_getElem? hk')
      have hvar := hclause.2.1 l (List.mem_of_getElem? hj')
      rw [hclause.1] at hjlt
      exact Or.inl (test_valid (by omega) (by omega) (by split <;> omega))
    · exact Or.inr rfl
  · intro I hI
    simp only [instanceOf, List.mem_singleton] at hI
    subst I
    exact Or.inl (test_valid (l := (0, true)) (by simp [instanceOf]) (by simp [instanceOf])
      (by simp [instanceOf]))

private def ReachesHalt {D : Type} (S : IanovScheme) (F : ℕ → D → D) (P : ℕ → D → Bool)
    (x : D) (pc : ℕ) : Prop :=
  ∃ n : ℕ, S[((step S F P)^[n] (pc, x)).1]? = some halt

private theorem haltsWith_iff {D : Type} {S : IanovScheme} {F : ℕ → D → D}
    {P : ℕ → D → Bool} {x : D} : (∃ v, HaltsWith S F P x v) ↔ ReachesHalt S F P x 0 := by
  constructor
  · rintro ⟨v, n, hn, _⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, n, hn, rfl⟩

private theorem step_test {D : Type} {S : IanovScheme} {F : ℕ → D → D} {P : ℕ → D → Bool}
    {x : D} {pc yes no : ℕ} {l : (ℕ × Bool)} (h : S[pc]? = some (test l yes no)) :
    step S F P (pc, x) = (if P l.1 x = l.2 then yes else no, x) := by
  cases hl : l.2 <;> cases hp : P l.1 x <;> simp [step, h, test, hl, hp]

private theorem reaches_test {D : Type} {S : IanovScheme} {F : ℕ → D → D} {P : ℕ → D → Bool}
    {x : D} {pc yes no : ℕ} {l : (ℕ × Bool)} (h : S[pc]? = some (test l yes no)) :
    ReachesHalt S F P x pc ↔ ReachesHalt S F P x (if P l.1 x = l.2 then yes else no) := by
  have hstep := step_test (F := F) (P := P) (x := x) h
  constructor
  · rintro ⟨_ | n, hn⟩
    · cases hl : l.2 <;> simp [h, test, hl] at hn
    · exact ⟨n, by rwa [Function.iterate_succ_apply, hstep] at hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply, hstep]⟩

private theorem not_reaches_loop {D : Type} {S : IanovScheme} {F : ℕ → D → D}
    {P : ℕ → D → Bool} {x : D} {pc : ℕ} (h : S[pc]? = some (jump pc)) :
    ¬ ReachesHalt S F P x pc := by
  have hs : step S F P (pc, x) = (pc, x) := by
    rw [step_test (l := (0, true)) h, ite_self]
  rintro ⟨n, hn⟩
  rw [Function.iterate_fixed hs n] at hn
  simp [h, jump, test] at hn

private theorem reaches_body {D : Type} (S : IanovScheme) (F : ℕ → D → D) (P : ℕ → D → Bool)
    (x : D) (hloop : ¬ ReachesHalt S F P x 1) (cs : CNF) (i : ℕ) (pre : IanovScheme)
    (hlen : pre.length = 3 * i + 2) (hS : S = pre ++ (body cs i ++ [halt]))
    (hcs : ∀ c ∈ cs, c.length = 3) :
    ReachesHalt S F P x (3 * i + 2) ↔ cs.Satisfies (fun r => P r x) := by
  induction cs generalizing i pre with
  | nil =>
    simp only [CNF.satisfies_nil, iff_true]
    refine ⟨0, ?_⟩
    change S[3 * i + 2]? = some halt
    rw [hS, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at hc <;> try omega
    have ha : S[3 * i + 2]? = some (test a (3 * i + 5) (3 * i + 3)) := by
      rw [hS, body_cons, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have hb : S[3 * i + 3]? = some (test b (3 * i + 5) (3 * i + 4)) := by
      rw [hS, body_cons, show 3 * i + 3 = pre.length + 1 by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rfl
    have hc' : S[3 * i + 4]? = some (test c (3 * i + 5) 1) := by
      rw [hS, body_cons, show 3 * i + 4 = pre.length + 2 by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rfl
    have ht := ih (i + 1) (pre ++ clauseCode i [a, b, c])
      (by simp [hlen, clauseCode]; omega)
      (by simpa only [body_cons, List.append_assoc] using hS)
      (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
    rw [show 3 * (i + 1) + 2 = 3 * i + 5 by omega] at ht
    simp only [CNF.satisfies_cons, CNFClause.satisfies_cons, CNFLiteral.satisfies_def,
      CNFClause.satisfies_nil, or_false]
    rw [reaches_test ha]
    by_cases a' : P a.1 x = a.2
    · simp only [a', ↓reduceIte, true_or, true_and, ht]
    simp only [a', ↓reduceIte, false_or]
    rw [reaches_test hb]
    by_cases b' : P b.1 x = b.2
    · simp only [b', ↓reduceIte, true_or, true_and, ht]
    simp only [b', ↓reduceIte, false_or]
    rw [reaches_test hc']
    by_cases c' : P c.1 x = c.2
    · simp only [c', ↓reduceIte, true_and, ht]
    · simp only [c', ↓reduceIte, false_and, hloop]

private theorem program_halts_iff {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x : D)
    (cs : CNF) (hcs : ∀ c ∈ cs, c.length = 3) :
    (∃ v, HaltsWith (program cs) F P x v) ↔ cs.Satisfies (fun r => P r x) := by
  rw [haltsWith_iff, reaches_test (l := (0, true)) (yes := 2) (no := 2) (pc := 0) rfl, ite_self]
  exact reaches_body _ _ _ _ (not_reaches_loop (pc := 1) rfl) cs 0 [jump 2, jump 1] rfl rfl hcs

private theorem feasible_iff {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    StrongInequivalenceOfIanovSchemesFeasible (instanceOf i) ↔ MonotoneThreeSatFeasible i := by
  have hlength : ∀ c ∈ i.2, c.length = 3 := fun c hc => (hw c hc).1
  have hloop {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x : D) :
      ¬ ∃ v, HaltsWith [jump 0] F P x v :=
    fun h => not_reaches_loop (pc := 0) rfl (haltsWith_iff.mp h)
  constructor
  · rintro ⟨D, F, P, x, ⟨_, w, _, h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
    · exact (hloop F P x ⟨w, h⟩).elim
    · have hs := (program_halts_iff F P x i.2 hlength).mp h
      refine ⟨List.ofFn (fun r : Fin i.1 => P r x), List.length_ofFn, ?_⟩
      intro c hc
      obtain ⟨l, hl, he⟩ := hs c hc
      have hr := (hw c hc).2.1 l hl
      exact ⟨l, hl, by simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr] using he⟩
    · exact (hloop F P x h).elim
  · rintro ⟨a, _, hs⟩
    let P : ℕ → Unit → Bool := fun r _ => a.getD r false
    exact ⟨Unit, fun _ x => x, P, (), Or.inr (Or.inl
      ⟨(program_halts_iff _ P () i.2 hlength).mpr hs, hloop _ P ()⟩)⟩

private def valid (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun c => decide (c.length = 3) &&
    c.all (fun l => decide (l.1 < i.1)) && (c.all Prod.snd || c.all (fun l => !l.2))

private theorem valid_iff {i : MonotoneThreeSatInstance} :
    valid i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [valid, MonotoneThreeSat.WellFormed, and_assoc]

private def encodeInstance (i : MonotoneThreeSatInstance) : List Bool :=
  if valid i then bitEncode (instanceOf i) else []

private def reduce (x : List Bool) : List Bool :=
  (bitDecode (α := MonotoneThreeSatInstance) x).elim [] encodeInstance

private theorem reduce_correct (x : List Bool) :
    monotoneThreeSatDec x = strongInequivalenceOfIanovSchemesDec (reduce x) := by
  have hnil : bitDecode (α := StrongInequivalenceOfIanovSchemesInstance) [] = none := rfl
  cases hd : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, strongInequivalenceOfIanovSchemesDec, reduce, hd, hnil]
  | some i =>
    by_cases h : valid i = true
    · have hw := valid_iff.mp h
      simp [monotoneThreeSatDec, strongInequivalenceOfIanovSchemesDec, reduce, encodeInstance, hd,
        h, hw, bitDecode_bitEncode, instanceOf_wellFormed hw, feasible_iff hw]
    · simp [monotoneThreeSatDec, strongInequivalenceOfIanovSchemesDec, reduce, encodeInstance, hd,
        h, ← valid_iff, hnil]

private theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {ls : α → List β} {p : α → β → Bool} (hl : PolyRaw ls)
    (hp : PolyRaw (fun t : α × β => p t.1 t.2)) : PolyRaw (fun a => (ls a).all (p a)) := by
  have h := PolyRaw.listFlatMap (f := fun a b => if p a b then [] else [true]) hl
    (PolyRaw.ite hp PolyRaw.nil (PolyRaw.const [true]))
  refine (((h.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, List.all_eq_true]
  simp +contextual

private theorem polyValid : PolyRaw valid := by
  have hlen : PolyRaw (fun t : MonotoneThreeSatInstance × CNFClause => decide (t.2.length = 3)) :=
    (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq)
  have hvars : PolyRaw (fun t : MonotoneThreeSatInstance × CNFClause =>
      t.2.all fun l => decide (l.1 < t.1.1)) :=
    rawAll PolyRaw.snd (((PolyRaw.snd.comp PolyRaw.fst).pair
      ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst)).comp PolyRaw.natLt)
  have hpos : PolyRaw (fun t : MonotoneThreeSatInstance × CNFClause => t.2.all Prod.snd) :=
    rawAll PolyRaw.snd (PolyRaw.snd.comp PolyRaw.snd)
  have hneg : PolyRaw (fun t : MonotoneThreeSatInstance × CNFClause => t.2.all fun l => !l.2) :=
    rawAll PolyRaw.snd (PolyRaw.boolOp (fun b _ => !b) (PolyRaw.snd.comp PolyRaw.snd)
      (PolyRaw.const false))
  exact rawAll PolyRaw.snd (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hlen hvars)
    (PolyRaw.boolOp (· || ·) hpos hneg))

private theorem polyClauseCode : PolyRaw (fun p : ℕ × CNFClause => clauseCode p.1 p.2) := by
  apply PolyRaw.listMapIdx PolyRaw.snd
  let α := (ℕ × CNFClause) × ((ℕ × Bool) × ℕ)
  have hi : PolyRaw (fun p : α => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hj : PolyRaw (fun p : α => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hbase : PolyRaw (fun p : α => 3 * p.1.1) :=
    ((PolyRaw.const 3).pair hi).comp BinaryNatArith.natMul_raw
  have hy : PolyRaw (fun p : α => 3 * p.1.1 + 5 + 1) :=
    (hbase.pair (PolyRaw.const 6)).comp BinaryNatArith.natAdd_raw
  have hno : PolyRaw (fun p : α => (if p.2.2 = 2 then 1 else 3 * p.1.1 + 3 + p.2.2) + 1) := by
    have hfall := ((hbase.pair (PolyRaw.const 3)).comp BinaryNatArith.natAdd_raw).pair hj
      |>.comp BinaryNatArith.natAdd_raw
    refine ((PolyRaw.ite ((hj.pair (PolyRaw.const 2)).comp PolyRaw.natEq)
      (PolyRaw.const 1) hfall).comp PolyRaw.succ).congr fun p => ?_
    simp
  have hl : PolyRaw (fun p : α => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  exact PolyRaw.ite (hl.comp PolyRaw.snd)
    ((PolyRaw.const 1).pair ((hl.comp PolyRaw.fst).pair (hy.pair hno)))
    ((PolyRaw.const 1).pair ((hl.comp PolyRaw.fst).pair (hno.pair hy)))

private theorem polyProgram : PolyRaw program := by
  have hb : PolyRaw (fun cs : CNF => body cs 0) :=
    PolyRaw.listFlatMapIdx PolyRaw.id
      (((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.fst)).comp polyClauseCode)
  exact PolyRaw.append (PolyRaw.const [jump 2, jump 1]) (hb.append (PolyRaw.const [halt]))

private theorem polyEncodeInstance : PolyRaw encodeInstance := by
  have h : PolyRaw instanceOf :=
    (PolyRaw.const 0).pair ((PolyRaw.fst.comp PolyRaw.succ).pair
      ((PolyRaw.snd.comp polyProgram).pair (PolyRaw.const [jump 0])))
  have he : PolyRaw (bitEncode (α := StrongInequivalenceOfIanovSchemesInstance)) :=
    ⟨bitEncode (α := List Bool), polyEncode, fun _ => rfl⟩
  exact PolyRaw.ite polyValid (h.comp he) PolyRaw.nil

private theorem polyReduce : IsPolyTime reduce :=
  PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_bool))))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool))))
    polyEncodeInstance []

/-- **3SAT reduces to STRONG INEQUIVALENCE OF IANOV SCHEMES.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO16]; Constable, Hunt and Sahni
(1980). -/
public theorem sat3Dec_polyManyOneRed_strongInequivalenceOfIanovSchemes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec strongInequivalenceOfIanovSchemesDec :=
  PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    SatVerifier.Machine.sat3Dec_mem_NP) ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes
