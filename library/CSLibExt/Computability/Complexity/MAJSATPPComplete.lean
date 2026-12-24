/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Propositional.CNF.Semantics
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Logic.Equiv.Fin.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Algorithms.SAT.SchoeningTrial
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# PP-completeness of strict-majority satisfiability

For CNF formulas with a unary variable count, deciding whether strictly more than half of the
assignments satisfy the formula is PP-complete. Malformed inputs and out-of-range indices reject.

## References

* [S. Akmal and R. Williams, *MAJORITY-3SAT (and Related Problems) in Polynomial Time*
  (abstract and §I, GtMajority-SAT)][akmalWilliams2021majority].
* [J. Gill, *Computational Complexity of Probabilistic Turing Machines*
  (pp. 675–695)][gill1977probabilistic] (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MAJSATPPComplete

open Cslib.Complexity.Classes (PP)
open MetaMathlibExt.ComplexityTheory

open Classical in
/-- **The MAJSAT language.** MAJSAT is the decision problem that accepts a bitstring $x$ exactly
when $x$ decodes, under the canonical bitstring encoding of pairs, to a pair $(u, \varphi)$ of a
bitstring $u$ and a CNF formula $\varphi$ such that, with $n = |u|$, every literal of $\varphi$
has variable index less than $n$, and more than half of the $2^n$ assignments
$a : \{0, \dots, n-1\} \to \{\mathrm{true}, \mathrm{false}\}$ satisfy $\varphi$, that is, twice
their number exceeds $2^n$. Only the length of $u$ matters, and a bitstring that does not decode
is rejected. -/
noncomputable def majSatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := List Bool × Cslib.Logic.LegacyPL.CNF) x with
  | some i => decide (
      (∀ clause ∈ i.2, ∀ l ∈ clause, l.1 < i.1.length) ∧
      2 * Set.ncard {a : Fin i.1.length → Bool |
        Cslib.Logic.LegacyPL.CNF.Satisfies
          (fun v => if h : v < i.1.length then a ⟨v, h⟩ else false) i.2} > 2 ^ i.1.length)
  | none => false

end MetaMathlibExt.Complexity.KeyTheorems.MAJSATPPComplete
end

namespace MetaMathlibExt.Complexity.KeyTheorems.MAJSATPPComplete
open Cslib.Complexity.Classes (PP)
open MetaMathlibExt.ComplexityTheory
open BitstringEncoding Cslib.Logic.LegacyPL Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan

private abbrev Input := List Bool × CNF

-- A malformed word is treated as a formula containing one empty clause.
private def parse (x : List Bool) : Input := (bitDecode x).elim ([], [[]]) id

private theorem polyParse : PolyRaw parse := by
  apply PolyRaw.of_bits
  exact PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_list (polyCanonical_list
        (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
    PolyRaw.id ([], [[]])

private theorem rawAny : PolyRaw (fun l : List Bool => l.any id) := by
  let step (q b : Bool) : Bool × List Bool := (q || b, [])
  have h (q : Bool) (l : List Bool) : scan step (fun b => [b]) q l = [q || l.any id] := by
    induction l generalizing q with
    | nil => simp [scan]
    | cons b l ih => simp [step, scan, ih, Bool.or_assoc]
  exact PolyRaw.of_bits (by simpa [h] using polyHead (polyScan step (fun b => [b]) false))

private theorem rawAll : PolyRaw (fun l : List Bool => l.all id) := by
  let step (q b : Bool) : Bool × List Bool := (q && b, [])
  have h (q : Bool) (l : List Bool) : scan step (fun b => [b]) q l = [q && l.all id] := by
    induction l generalizing q with
    | nil => simp [scan]
    | cons b l ih => simp [step, scan, ih, Bool.and_assoc]
  exact PolyRaw.of_bits (by simpa [h] using polyHead (polyScan step (fun b => [b]) true))

private theorem rawListAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) : PolyRaw (fun a => (l a).all (f a)) :=
  ((PolyRaw.listMap (f := f) hl hf).comp rawAll).congr fun _ => by simp

private theorem rawListAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) : PolyRaw (fun a => (l a).any (f a)) :=
  ((PolyRaw.listMap (f := f) hl hf).comp rawAny).congr fun _ => by simp

private theorem rawLookup : PolyRaw (fun p : List Bool × ℕ => p.1.getD p.2 false) := by
  have hh := PolyRaw.of_bits (polyHead polyId)
  refine (PolyRaw.dropTakeOne.comp hh).congr fun ⟨r, i⟩ => ?_
  induction r generalizing i with
  | nil => simp
  | cons b r ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private def verify (q : Input × List Bool) : Bool :=
  (q.1.2.all fun c => c.all fun l => decide (l.1 < q.1.1.length)) &&
    q.1.2.all fun c => c.any fun l => q.2.getD l.1 false == l.2

private theorem rawVerify : PolyRaw verify := by
  apply PolyRaw.boolOp Bool.and
  · apply rawListAll (PolyRaw.fst.comp PolyRaw.snd)
    apply rawListAll PolyRaw.snd
    exact ((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp (PolyRaw.fst.comp
      (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.length))))).comp PolyRaw.natLt
  · apply rawListAll (PolyRaw.fst.comp PolyRaw.snd)
    apply rawListAny PolyRaw.snd
    exact PolyRaw.boolOp (· == ·) (((PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)).pair
      (PolyRaw.snd.comp PolyRaw.fst)).comp rawLookup) (PolyRaw.snd.comp PolyRaw.snd)

private def verifier (q : List Bool × List Bool) : Bool := verify (parse q.1, q.2)

private theorem verifier_poly : IsPolyTime verifier :=
  (((PolyRaw.fst.comp polyParse).pair PolyRaw.snd).comp rawVerify).isPolyTime

private theorem prefix_count {n m : ℕ} (h : n ≤ m) (s : Set (Fin n → Bool)) :
    {r : Fin m → Bool | (fun i => r (Fin.castLE h i)) ∈ s}.ncard = s.ncard * 2 ^ (m - n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  let e : (Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) :=
    (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
      (Equiv.sumPiEquivProdPi (fun _ => Bool))
  have hs : {r : Fin (n + k) → Bool | (fun i => r (Fin.castLE h i)) ∈ s} =
      e ⁻¹' (s ×ˢ (Set.univ : Set (Fin k → Bool))) := by
    ext r
    change _ ↔ _ ∧ True
    exact ⟨fun h => ⟨h, trivial⟩, And.left⟩
  rw [hs, Set.ncard_preimage_of_injective_subset_range e.injective
    (by simp [e.surjective.range_eq]), Set.ncard_prod]
  simp

private theorem mem_pp : majSatDec ∈ PP := by
  classical
  refine ⟨Polynomial.X, verifier, verifier_poly, fun x => ?_⟩
  rw [Polynomial.eval_X]
  cases hd : bitDecode (α := Input) x with
  | none => simp [majSatDec, verifier, parse, hd, verify]
  | some i =>
    obtain ⟨u, φ⟩ := i
    have hn := decoded_fst_list_length_le hd
    by_cases hw : ∀ c ∈ φ, ∀ l ∈ c, l.1 < u.length
    · let s : Set (Fin u.length → Bool) := {a | CNF.Satisfies
          (fun v => if h : v < u.length then a ⟨v, h⟩ else false) φ}
      have hs : {r : Fin x.length → Bool | verifier (x, List.ofFn r) = true} =
          {r | (fun i => r (Fin.castLE hn i)) ∈ s} := by
        ext r
        simp only [verifier, parse, hd, Option.elim_some, id_eq, verify, Bool.and_eq_true,
          List.all_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq, Set.mem_ofPred_eq,
          s, CNF.satisfies_def, CNFClause.satisfies_def]
        rw [and_iff_right hw]
        apply forall₂_congr
        intro c hc
        apply exists_congr
        intro l
        apply and_congr_right
        intro hl
        have h := hw c hc l hl
        rw [dite_eq_left h, List.getD_eq_getElem _ _ (by simpa using h.trans_le hn),
          List.getElem_ofFn]
        rfl
      rw [hs, prefix_count]
      have hpow : 2 ^ x.length = 2 ^ u.length * 2 ^ (x.length - u.length) := by
        rw [← pow_add, Nat.add_sub_of_le hn]
      have hmaj : majSatDec x = true ↔ 2 ^ u.length < 2 * s.ncard := by
        simp only [majSatDec, hd, decide_eq_true_eq]
        exact and_iff_right hw
      rw [hpow, ← Nat.mul_assoc]
      have hpos : 0 < 2 ^ (x.length - u.length) := by positivity
      constructor
      · exact fun h => Nat.mul_lt_mul_of_pos_right (hmaj.mp h) hpos
      · intro h
        apply Nat.mul_le_mul_right
        exact le_of_not_gt (fun e => Bool.noConfusion (h.symm.trans (hmaj.mpr e)))
    · simp only [majSatDec, verifier, parse, hd, Option.elim_some, id_eq, verify, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq, hw, false_and]
      simp

private def within (v : ℕ) (φ : CNF) : Prop := ∀ c ∈ φ, ∀ l ∈ c, l.1 < v

open CNF.Schoening (extendAssignment)

private def models (v : ℕ) (φ : CNF) : Set (Fin v → Bool) :=
  {a | φ.Satisfies (extendAssignment a)}

-- Coordinate v is a dummy; coordinate v + 1 selects the branch.
private def pad (v m : ℕ) (φ : CNF) : CNF :=
  ((v + 1, false) :: (((List.range (v + 1)).filter (m ≤ ·)).map (·, true))) ::
    φ.map ((v + 1, true) :: ·)

private theorem pad_within {v : ℕ} {φ : CNF} (hφ : within v φ) (m : ℕ) :
    within (v + 2) (pad v m φ) := by
  intro c hc l hl
  rcases List.mem_cons.mp hc with rfl | hc
  · rcases List.mem_cons.mp hl with rfl | hl
    · omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      exact (List.mem_range.mp (List.mem_filter.mp hi).1).trans (Nat.lt_succ_self _)
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hl with rfl | hl
    · omega
    · exact (hφ c hc' l hl).trans (by omega)

private theorem pad_spec {v m : ℕ} {φ : CNF} (hφ : within v φ) (r : Fin (v + 1) → Bool)
    (b : Bool) : Fin.snoc r b ∈ models (v + 2) (pad v m φ) ↔
      if b then ∃ i : Fin (v + 1), m ≤ i.val ∧ r i = true else Fin.init r ∈ models v φ := by
  have hsel : extendAssignment (Fin.snoc r b) (v + 1) = b := by
    rw [extendAssignment, dite_eq_left (Nat.lt_succ_self _)]
    exact Fin.snoc_last ..
  have hbit (i : Fin (v + 1)) : extendAssignment (Fin.snoc r b) i = r i := by
    rw [extendAssignment, dite_eq_left (Nat.lt_succ_of_lt i.isLt)]
    exact Fin.snoc_castSucc ..
  have heq (c : CNFClause) (hc : c ∈ φ) : c.Satisfies (extendAssignment (Fin.snoc r b)) ↔
      c.Satisfies (extendAssignment (Fin.init r)) := by
    apply exists_congr
    intro l
    apply and_congr_right
    intro hl
    have h := hφ c hc l hl
    change extendAssignment (Fin.snoc r b) l.1 = l.2 ↔ extendAssignment (Fin.init r) l.1 = l.2
    have hk := Nat.lt_succ_of_lt (hφ c hc l hl)
    rw [show extendAssignment (Fin.snoc r b) l.1 = r ⟨l.1, hk⟩ from hbit ⟨l.1, hk⟩,
      extendAssignment, dite_eq_left h]
    rfl
  change ((pad v m φ).Satisfies _) ↔ _
  rw [pad, CNF.satisfies_cons, CNFClause.satisfies_cons, CNFLiteral.satisfies_def, hsel]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_or, true_and, CNF.satisfies_def,
      List.forall_mem_map, CNFClause.satisfies_cons, CNFLiteral.satisfies_def, hsel, false_or]
    exact forall₂_congr heq
  | true =>
    simp only [ite_true, Bool.true_eq_false, false_or, CNF.satisfies_def, List.forall_mem_map,
      CNFClause.satisfies_cons, CNFLiteral.satisfies_def, hsel, true_or, implies_true, and_true]
    rw [CNFClause.satisfies_def]
    constructor
    · rintro ⟨l, hl, hb⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      have hz := List.mem_filter.mp hi
      exact ⟨⟨i, List.mem_range.mp hz.1⟩, of_decide_eq_true hz.2,
        (hbit ⟨i, List.mem_range.mp hz.1⟩).symm.trans hb⟩
    · rintro ⟨i, hm, hb⟩
      exact ⟨(i.val, true), List.mem_map.mpr ⟨i.val,
        List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, decide_eq_true hm⟩, rfl⟩,
        (hbit i).trans hb⟩

-- Count the two disjoint branches selected by the last bit.
private theorem split_card {n : ℕ} (s : Set (Fin (n + 1) → Bool)) :
    s.ncard = {r : Fin n → Bool | Fin.snoc r false ∈ s}.ncard +
      {r : Fin n → Bool | Fin.snoc r true ∈ s}.ncard := by
  let push (b : Bool) (r : Fin n → Bool) : Fin (n + 1) → Bool := Fin.snoc r b
  let side (b : Bool) := push b '' (push b ⁻¹' s)
  have hs : s = side false ∪ side true := by
    ext a
    constructor
    · intro ha
      have he := Fin.snoc_init_self (α := fun _ => Bool) a
      cases hb : a (Fin.last n) with
      | false =>
        rw [hb] at he
        exact Or.inl ⟨Fin.init a, (show push false (Fin.init a) ∈ s by
          rwa [show push false (Fin.init a) = a from he]), he⟩
      | true =>
        rw [hb] at he
        exact Or.inr ⟨Fin.init a, (show push true (Fin.init a) ∈ s by
          rwa [show push true (Fin.init a) = a from he]), he⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> exact hr
  have hdis : Disjoint (side false) (side true) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, _, rfl⟩ ⟨q, _, he⟩
    have := congrFun he (Fin.last n)
    simp [push] at this
  have hcard (b : Bool) : (side b).ncard = (push b ⁻¹' s).ncard :=
    Set.ncard_image_of_injective _ (Fin.snoc_left_injective (α := fun _ => Bool) b)
  calc
    s.ncard = (side false ∪ side true).ncard := congrArg Set.ncard hs
    _ = _ := by rw [Set.ncard_union_eq hdis, hcard, hcard]; rfl

private theorem zero_suffix {m n : ℕ} (hm : m ≤ n) :
    {r : Fin n → Bool | ¬ ∃ i : Fin n, m ≤ i.val ∧ r i = true}.ncard = 2 ^ m := by
  let put (a : Fin m → Bool) (i : Fin n) := extendAssignment a i.val
  have inv (a : Fin m → Bool) (i : Fin m) : put a (Fin.castLE hm i) = a i := by
    simp [put, extendAssignment, i.isLt]
  have hinj : Function.Injective put := fun a b h => funext fun i =>
    (inv a i).symm.trans ((congrFun h (Fin.castLE hm i)).trans (inv b i))
  have he : {r : Fin n → Bool | ¬ ∃ i : Fin n, m ≤ i.val ∧ r i = true} = Set.range put := by
    ext r
    constructor
    · intro hr
      refine ⟨fun i => r (Fin.castLE hm i), funext fun i => ?_⟩
      by_cases h : i.val < m
      · simp [put, extendAssignment, h]
      · have hz : r i = false := Bool.eq_false_iff.mpr (fun hb => hr ⟨i, by omega, hb⟩)
        simp [put, extendAssignment, h, hz]
    · rintro ⟨a, rfl⟩ ⟨i, hi, he⟩
      simp [put, extendAssignment, Nat.not_lt.mpr hi] at he
  rw [he, Set.ncard_range_of_injective hinj]
  simp

private theorem pad_majority {m v : ℕ} (hm : m ≤ v + 1) {φ : CNF} (hφ : within v φ) :
    2 * (models (v + 2) (pad v m φ)).ncard > 2 ^ (v + 2) ↔
      2 * (models v φ).ncard > 2 ^ m := by
  let yes : Set (Fin (v + 1) → Bool) := {r | ∃ i : Fin (v + 1), m ≤ i.val ∧ r i = true}
  let orig := models v φ
  have h₀ : {r : Fin (v + 1) → Bool | Fin.snoc r false ∈ models (v + 2) (pad v m φ)} =
      {r : Fin (v + 1) → Bool | Fin.init (α := fun _ => Bool) r ∈ orig} :=
    Set.ext fun r => (pad_spec hφ r false)
  have h₁ : {r : Fin (v + 1) → Bool | Fin.snoc r true ∈ models (v + 2) (pad v m φ)} = yes :=
    Set.ext fun r => (pad_spec hφ r true)
  have hd : {r : Fin (v + 1) → Bool | Fin.init r ∈ orig}.ncard = orig.ncard + orig.ncard := by
    rw [split_card]
    simp [orig]
  have hc : yes.ncard + 2 ^ m = 2 ^ (v + 1) := by
    have h := yes.ncard_add_ncard_compl
    rw [show yesᶜ.ncard = 2 ^ m from zero_suffix hm] at h
    simpa using h
  rw [split_card (models (v + 2) _), h₀, h₁, hd, pow_succ (n := v + 1)]
  change 2 * (orig.ncard + orig.ncard + yes.ncard) > _ ↔ 2 * orig.ncard > _
  omega

private theorem rawPad {α : Type} [BitstringEncoding α] {u : α → List Bool} {φ : α → CNF}
    {m : α → ℕ} (hu : PolyRaw u) (hf : PolyRaw φ) (hm : PolyRaw m) :
    PolyRaw (fun x => pad (u x).length (m x) (φ x)) := by
  let v (x : α) := (u x).length + 1
  have hv : PolyRaw v := (hu.comp PolyRaw.length).comp PolyRaw.succ
  have hr : PolyRaw (fun x => List.range (v x)) := by
    have h := ((PolyRaw.const true).cons hu).comp PolyRaw.rangeLength
    exact h.congr fun _ => rfl
  have ht : PolyRaw (fun q : α × ℕ => decide (q.2 < m q.1)) :=
    (PolyRaw.snd.pair (PolyRaw.fst.comp hm)).comp PolyRaw.natLt
  have hpiece : PolyRaw (fun q : α × ℕ => if q.2 < m q.1 then ([] : CNFClause)
      else [(q.2, true)]) := by
    exact (PolyRaw.ite ht PolyRaw.nil
      (PolyRaw.singleton (PolyRaw.snd.pair (PolyRaw.const true)))).congr
      fun _ => by simp
  have htail := PolyRaw.listFlatMap (f := fun x i => if i < m x then ([] : CNFClause)
    else [(i, true)]) hr hpiece
  have he (x : α) (l : List ℕ) : (l.flatMap fun i => if i < m x then ([] : CNFClause)
      else [(i, true)]) = (l.filter (m x ≤ ·)).map (·, true) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases h : i < m x
      · simp [h, Nat.not_le.mpr h, ih]
      · simp [h, Nat.le_of_not_gt h, ih]
  have hguard := (hv.pair (PolyRaw.const false)).cons (htail.congr (fun x => he x _))
  exact hguard.cons (PolyRaw.listMap (f := fun x c => (v x, true) :: c) hf
    ((PolyRaw.fst.comp (hv.pair (PolyRaw.const true))).cons PolyRaw.snd))

private theorem reduction_of_count (L : DecisionProblem) (p : Polynomial ℕ)
    (A : List Bool → ℕ) (decides : ∀ x, L x = true ↔ 2 * A x > 2 ^ p.eval x.length)
    (f : List Bool → Input) (hf : IsPolyTime f)
    (size : ∀ x, p.eval x.length ≤ (f x).1.length + 1)
    (well : ∀ x, within (f x).1.length (f x).2)
    (count : ∀ x, (models (f x).1.length (f x).2).ncard = A x) :
    Cslib.CookLevin.PolyManyOneRed L majSatDec := by
  let g (x : List Bool) : Input :=
    (false :: false :: (f x).1, pad (f x).1.length (p.eval x.length) (f x).2)
  have hu := (PolyRaw.of_bits hf).comp PolyRaw.fst
  have hφ := (PolyRaw.of_bits hf).comp PolyRaw.snd
  have hm : PolyRaw (fun x : List Bool => p.eval x.length) :=
    ((PolyRaw.of_bits (polyReplicate p)).comp PolyRaw.length).congr (fun _ => List.length_replicate)
  have hg : PolyRaw g := ((PolyRaw.const false).cons ((PolyRaw.const false).cons hu)).pair
    (rawPad hu hφ hm)
  refine ⟨fun x => bitEncode (g x), hg.isPolyTime.comp PHCollapse.polyEncode, fun x => ?_⟩
  classical
  rw [Bool.eq_iff_iff, decides, majSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  change _ ↔ within ((f x).1.length + 2) _ ∧ 2 * (models _ _).ncard > _
  rw [and_iff_right (pad_within (well x) _), ← count]
  exact (pad_majority (size x) (well x)).symm

-- Convert the dense tableau to consecutive indices, not exponentially spaced binary names.
open Turing Cslib.Complexity.CookLevin Cslib.Complexity.CookLevin.Situation
open Cslib.Complexity Cslib.Logic.LegacyPL

private def compactClause (v : ℕ) (w : List Bool) (r : ℕ) : CNFClause :=
  (List.range v).flatMap fun j =>
    if w.getD (r * (2*v+2) + j*2) false then [(j, !(w.getD (r * (2*v+2) + j*2+1) false))] else []

private def compact (v : ℕ) (w : List Bool) : CNF :=
  (List.range (w.length / (2 * v + 2))).map (compactClause v w)

private theorem len_slots (c : DenseSAT.Clause) :
    (c.flatMap DenseSAT.encodeSlot).length = c.length * 2 := by
  induction c with
  | nil => rfl
  | cons o c ih => cases o <;> simp [DenseSAT.encodeSlot, ih, Nat.add_mul]

private theorem len_clause (c : DenseSAT.Clause) :
    (DenseSAT.encodeClause c).length = 2*c.length+2 := by
  rw [DenseSAT.encodeClause, List.length_append, len_slots, Nat.mul_comm]
  rfl

private theorem len_dense {v : ℕ} (φ : DenseSAT.CNF) (h : ∀ c ∈ φ, c.length = v) :
    (DenseSAT.encodeCNF φ).length = φ.length * (2 * v + 2) := by
  induction φ with
  | nil => simp [DenseSAT.encodeCNF]
  | cons c φ ih =>
    have h' := ih (fun c hc => h c (by simp [hc]))
    change (DenseSAT.encodeClause c ++ DenseSAT.encodeCNF φ).length = _
    rw [List.length_append, h', len_clause, h c List.mem_cons_self, List.length_cons]
    ring

private theorem slot_bits (c : DenseSAT.Clause) (tail : List Bool) (j : ℕ) (hj : j < c.length) :
    let w := c.flatMap DenseSAT.encodeSlot ++ tail
    w.getD (j*2) false = c[j].isSome ∧
      ∀ b, c[j] = some b → w.getD (j*2+1) false = !b := by
  induction c generalizing j with
  | nil => simp at hj
  | cons o c ih =>
    cases j with
    | zero => cases o <;> simp [DenseSAT.encodeSlot, List.getD_eq_getElem?_getD]
    | succ j =>
      have h := ih j (by simpa using hj)
      cases o <;> simpa [Nat.succ_mul, DenseSAT.encodeSlot, List.getD_eq_getElem?_getD,
        Nat.add_assoc] using h

private theorem tableau_bits {v : ℕ} (φ : DenseSAT.CNF) (hw : ∀ c ∈ φ, c.length = v)
    (r j : ℕ) (hr : r < φ.length) (hj : j < v) :
    let o := φ[r][j]'(by rwa [hw _ (List.getElem_mem hr)])
    let pos := r * (2 * v + 2) + j * 2
    (DenseSAT.encodeCNF φ).getD pos false = o.isSome ∧
      ∀ b, o = some b → (DenseSAT.encodeCNF φ).getD (pos+1) false = !b := by
  induction φ generalizing r with
  | nil => simp at hr
  | cons c φ ih =>
    have hc := hw c List.mem_cons_self
    have he : DenseSAT.encodeCNF (c :: φ) =
        c.flatMap DenseSAT.encodeSlot ++ ([false, false] ++ DenseSAT.encodeCNF φ) := by
      simp [DenseSAT.encodeCNF, DenseSAT.encodeClause, List.append_assoc]
    cases r with
    | zero => simpa only [he, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] using
        slot_bits c ([false, false] ++ DenseSAT.encodeCNF φ) j (by omega)
    | succ r =>
      have hs : (DenseSAT.encodeClause c).length = 2*v+2 := by
        rw [len_clause, hc]
      have h := ih (fun z hz => hw _ (List.mem_cons_of_mem _ hz)) r (by simpa using hr)
      have he' : DenseSAT.encodeCNF (c :: φ) =
          DenseSAT.encodeClause c ++ DenseSAT.encodeCNF φ := rfl
      simp only [List.getElem_cons_succ, he', Nat.succ_mul r]
      rw [List.getD_append_right _ _ _ _ (by omega), hs]
      refine ⟨by simpa only [show r*(2*v+2)+(2*v+2)+j*2-(2*v+2) = r*(2*v+2)+j*2 by omega]
        using h.1, ?_⟩
      intro b hb
      rw [List.getD_append_right _ _ _ _ (by omega), hs]
      simpa only [show r*(2*v+2)+(2*v+2)+j*2+1-(2*v+2) = r*(2*v+2)+j*2+1 by omega] using h.2 b hb

private theorem mem_compact {v : ℕ} (φ : DenseSAT.CNF) (hw : ∀ c ∈ φ, c.length = v)
    {r : ℕ} (hr : r < φ.length) (j : ℕ) (b : Bool) :
    (j,b) ∈ compactClause v (DenseSAT.encodeCNF φ) r ↔ φ[r][j]? = some (some b) := by
  rw [compactClause, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, he⟩
    have hv := List.mem_range.mp hi
    obtain ⟨hb, hp⟩ := tableau_bits φ hw r i hr hv
    rw [hb] at he
    cases ho : φ[r][i]'(by rwa [hw _ (List.getElem_mem hr)]) with
    | none => simp [ho] at he
    | some b' =>
      simp only [ho, Option.isSome_some, ite_true, List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [List.getElem?_eq_getElem (by rwa [hw _ (List.getElem_mem hr)]), ho, hp _ ho]
      simp
  · intro hj
    obtain ⟨hj', hval⟩ := List.getElem?_eq_some_iff.mp hj
    have hjv : j < v := by rwa [hw _ (List.getElem_mem hr)] at hj'
    obtain ⟨hb, hp⟩ := tableau_bits φ hw r j hr hjv
    exact ⟨j, List.mem_range.mpr hjv, by
      simp only [hb, hval, Option.isSome_some, ite_true, hp _ hval, Bool.not_not,
        List.mem_singleton]⟩

private theorem compact_correct {v : ℕ} (φ : DenseSAT.CNF) (hw : ∀ c ∈ φ, c.length = v)
    (a : Fin v → Bool) :
    CNF.Satisfies (fun j => (List.ofFn a).getD j false) (compact v (DenseSAT.encodeCNF φ)) ↔
      DenseSAT.cnfSat φ (List.ofFn a) := by
  have hlen : (DenseSAT.encodeCNF φ).length / (2*v+2) = φ.length := by
    rw [len_dense φ hw, Nat.mul_div_cancel _ (by omega)]
  change (∀ c ∈ List.map _ (List.range _), CNFClause.Satisfies _ c) ↔ _
  rw [hlen, List.forall_mem_map]
  constructor
  · intro h c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨⟨j,b⟩, hj, hv⟩ := h r (List.mem_range.mpr hr)
    have hb := (mem_compact φ hw hr j b).mp hj
    have hjv := (List.getElem?_eq_some_iff.mp hb).1
    rw [hw _ (List.getElem_mem hr)] at hjv
    rw [CNFLiteral.satisfies_def] at hv
    change (List.ofFn a).getD j false = b at hv
    have hja : j < (List.ofFn a).length := by simpa using hjv
    rw [List.getD_eq_getElem _ _ hja] at hv
    exact ⟨j, b, hb, by rw [List.getElem?_eq_getElem hja, hv]⟩
  · intro h r hr
    obtain ⟨j, b, hj, hv⟩ := h _ (List.getElem_mem (List.mem_range.mp hr))
    exact ⟨(j,b), (mem_compact φ hw (List.mem_range.mp hr) j b).mpr hj, by
      change (List.ofFn a).getD j false = b
      rw [List.getD_eq_getElem?_getD, hv]
      rfl⟩

private theorem compact_bounded {v : ℕ} (w : List Bool) :
    ∀ c ∈ compact v w, ∀ l ∈ c, l.1 < v := by
  intro c hc l hl
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp hl
  split at he
  · rw [List.mem_singleton] at he
    exact he ▸ List.mem_range.mp hi
  · simp at he

-- Each group selects at most one symbol; indices belonging to no group are false.
private def amo (g : List ℕ) : CNF :=
  g.flatMap fun i => g.flatMap fun j => if i < j then [[(i, false), (j, false)]] else []

private def covered (gs : List (List ℕ)) (i : ℕ) := gs.any (fun g => g.contains i)

private def rigid (v : ℕ) (gs : List (List ℕ)) : CNF :=
  gs.flatMap amo ++ ((List.range v).filter fun i => !(covered gs i)).map (fun i => [(i, false)])

private theorem amo_spec (f : ℕ → Bool) (g : List ℕ) : (amo g).Satisfies f ↔
    ∀ i ∈ g, ∀ j ∈ g, f i = true → f j = true → i = j := by
  have spec : (amo g).Satisfies f ↔
      ∀ i ∈ g, ∀ j ∈ g, i < j → f i = false ∨ f j = false := by
    change (∀ c ∈ List.flatMap _ g, CNFClause.Satisfies f c) ↔ _
    simp only [List.forall_mem_flatMap]
    apply forall₂_congr
    intro i hi
    apply forall₂_congr
    intro j hj
    by_cases h : i < j <;> simp [h, exists_or]
  rw [spec]
  constructor
  · intro h i hi j hj h₁ h₂
    rcases lt_trichotomy i j with hl | he | hg
    · rcases h _ hi _ hj hl with h | h <;> simp_all
    · exact he
    · rcases h _ hj _ hi hg with h | h <;> simp_all
  · intro h i hi j hj hl
    by_cases he : f i = true
    · exact Or.inr (Bool.eq_false_iff.mpr fun he' => hl.ne (h i hi j hj he he'))
    · exact Or.inl (Bool.eq_false_iff.mpr he)

private theorem rigid_spec (f : ℕ → Bool) (v : ℕ) (gs : List (List ℕ)) :
    (rigid v gs).Satisfies f ↔
      (∀ g ∈ gs, ∀ i ∈ g, ∀ j ∈ g, f i = true → f j = true → i = j) ∧
      (∀ i < v, f i = true → ∃ g ∈ gs, i ∈ g) := by
  rw [rigid, CNF.satisfies_append]
  have h₁ : CNF.Satisfies f (gs.flatMap amo) ↔ ∀ g ∈ gs, (amo g).Satisfies f := by
    simp only [CNF.satisfies_def, List.forall_mem_flatMap]
  rw [h₁]
  simp_rw [amo_spec]
  apply and_congr_right
  intro _
  simp only [CNF.satisfies_def, List.forall_mem_map, List.mem_filter, List.mem_range,
    Bool.not_eq_true', CNFClause.satisfies_cons, CNFClause.satisfies_nil,
    CNFLiteral.satisfies_def, or_false, and_imp]
  have hc (i : ℕ) : covered gs i = true ↔ ∃ g ∈ gs, i ∈ g := by simp [covered]
  constructor
  · intro h i hi hfi
    apply (hc i).mp
    by_contra! hn
    have hz := h i hi (Bool.eq_false_iff.mpr hn)
    simp [hfi] at hz
  · intro h i hi hn
    apply Bool.eq_false_iff.mpr
    intro hf
    have := (hc i).mpr (h i hi hf)
    simp [hn] at this

private def stateGroup {M : FinTM2} (E : Enc M) (H t : ℕ) :=
  (List.range E.A0).map (E.layout.xIdx H t)

private def situationGroup {M : FinTM2} (E : Enc M) (H t : ℕ) :=
  (List.range E.N).map fun i => E.layout.xIdx H (t+1) (E.sa i)

private def cellGroup {M : FinTM2} (E : Enc M) (H t k j : ℕ) :=
  (List.range E.g).map (E.layout.cIdx H t k j)

private def groups {M : FinTM2} (E : Enc M) (T H : ℕ) :=
  (List.range (T+1)).map (stateGroup E H) ++ (List.range T).map (situationGroup E H) ++
    (List.range (T+1)).flatMap fun t => (List.range E.KK).flatMap fun k =>
      (List.range H).map fun j => cellGroup E H t k j

private theorem group_cases {M : FinTM2} {E : Enc M} {T H : ℕ} {g : List ℕ} :
    g ∈ groups E T H ↔ (∃ t ≤ T, stateGroup E H t = g) ∨
      (∃ t < T, situationGroup E H t = g) ∨
      (∃ t ≤ T, ∃ k < E.KK, ∃ j < H, cellGroup E H t k j = g) := by
  simp [groups]

section
variable {M : FinTM2} (E : Enc M) (s : List (M.Γ M.k₀)) {T H : ℕ}

private theorem sole_run_bit {g : List ℕ} (hg : g ∈ groups E T H) :
    ∃ i ∈ g, E.RunLit s H i ∧ ∀ j ∈ g, E.RunLit s H j → j = i := by
  rcases group_cases.mp hg with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, k, hk, j, hj, rfl⟩
  · let u := E.code (runI M (initList M s) t)
    have hu : u < E.A0 := E.lc_lt _
    refine ⟨_, List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩, (E.lit_x s hu).mpr rfl, ?_⟩
    rintro _ hi h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    rw [(E.lit_x s (List.mem_range.mp ha)).mp h]
  · let i := E.sitIdx (runI M (initList M s) t)
    have hi : i < E.N := (E.sitIdx_spec _ (E.run_good s t)).1
    refine ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, (E.lit_s s hi).mpr rfl, ?_⟩
    rintro _ hj h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    rw [(E.lit_s s (List.mem_range.mp ha)).mp h]
  · let v := E.cell (runI M (initList M s) t) k j
    have hv : v < E.g := E.cell_lt _ (E.run_good s t) k j
    refine ⟨_, List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩, (E.lit_c s hk hj hv).mpr rfl, ?_⟩
    rintro _ hi h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    rw [(E.lit_c s hk hj (List.mem_range.mp ha)).mp h]

private theorem row_le_of_index {W T t p : ℕ} (ht : t * W ≤ p) (hp : p < (T + 1) * W) : t ≤ T := by
  by_contra! h
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right W h).trans ht)) hp

private theorem run_covered {p : ℕ} (hp : p < E.layout.numVars T H) (h : E.RunLit s H p) :
    ∃ g ∈ groups E T H, p ∈ g := by
  obtain ⟨t, ht | ⟨k, hk, j, hj, ht⟩ | ht⟩ := h
  · subst p
    have hb := row_le_of_index (Nat.le_add_right _ _) hp
    refine ⟨_, group_cases.mpr (.inl ⟨t, hb, rfl⟩), ?_⟩
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (E.lc_lt _), rfl⟩
  · subst p
    have hb := row_le_of_index (Nat.le_add_right _ _) (by rwa [cIdx_split] at hp)
    refine ⟨_, group_cases.mpr (.inr (.inr ⟨t, hb, k, hk, j, hj, rfl⟩)), ?_⟩
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (E.cell_lt _ (E.run_good s t) k j), rfl⟩
  · subst p
    have hb := row_le_of_index (Nat.le_add_right _ _) hp
    refine ⟨_, group_cases.mpr (.inr (.inl ⟨t, hb, rfl⟩)), ?_⟩
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (E.sitIdx_spec _ (E.run_good s t)).1, rfl⟩

private theorem groups_bounded {g : List ℕ} (hg : g ∈ groups E T H) {i : ℕ} (hi : i ∈ g) :
    i < E.layout.numVars T H := by
  rcases group_cases.mp hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, k, hk, j, hj, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    exact E.xIdx_lt ht (List.mem_range.mp hu)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    apply lt_numVars ht
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left ((E.sa_lt (List.mem_range.mp hu)).trans_le (A_le_rowW H)) _
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    exact E.cIdx_lt ht hk hj (List.mem_range.mp hu)

private theorem rigid_exact (f : ℕ → Bool)
    (hr : CNF.Satisfies f (rigid (E.layout.numVars T H) (groups E T H)))
    (hpos : ∀ i < E.layout.numVars T H, E.RunLit s H i → f i = true) :
    ∀ i < E.layout.numVars T H, f i = true ↔ E.RunLit s H i := by
  obtain ⟨hs, hc⟩ := (rigid_spec ..).mp hr
  intro i hi
  refine ⟨fun h => ?_, hpos i hi⟩
  obtain ⟨g, hg, hgi⟩ := hc i hi h
  obtain ⟨j, hj, hrun, _⟩ := sole_run_bit E s hg
  rwa [hs g hg i hgi j hj h (hpos j (groups_bounded E hg hj) hrun)]

private theorem rigid_real (f : ℕ → Bool)
    (h : ∀ i < E.layout.numVars T H, f i = true ↔ E.RunLit s H i) :
    CNF.Satisfies f (rigid (E.layout.numVars T H) (groups E T H)) := by
  apply (rigid_spec ..).mpr
  refine ⟨?_, fun i hi hf => run_covered E s hi ((h i hi).mp hf)⟩
  intro g hg i hi j hj hfi hfj
  obtain ⟨a, _, _, hone⟩ := sole_run_bit E s hg
  exact (hone i hi ((h i (groups_bounded E hg hi)).mp hfi)).trans
    (hone j hj ((h j (groups_bounded E hg hj)).mp hfj)).symm

private def fullInput (m H : ℕ) : CNF :=
  (List.range m).map fun j => [(E.layout.cIdx H 0 (E.kc M.k₀) j 0, false)]

private theorem fullInput_spec (f : ℕ → Bool) (m H : ℕ) :
    (fullInput E m H).Satisfies f ↔ ∀ j < m, f (E.layout.cIdx H 0 (E.kc M.k₀) j 0) = false := by
  simp only [fullInput, CNF.satisfies_def, List.forall_mem_map, List.mem_range,
    CNFClause.satisfies_cons, CNFClause.satisfies_nil, CNFLiteral.satisfies_def, or_false]

open Classical in
private noncomputable def canonical (T H : ℕ) (s : List (M.Γ M.k₀)) :
    Fin (E.layout.numVars T H) → Bool := fun i => decide (E.RunLit s H i)

private theorem canonical_list : List.ofFn (canonical E T H s) = E.runAsg s T H := by
  apply List.ext_getElem (by simp [E.runAsg_length])
  intro i hi hj
  simp [canonical, Enc.runAsg]

private def bitAt {n : ℕ} (a : Fin n → Bool) (j : ℕ) := (List.ofFn a).getD j false

private theorem ofFn_tr {n i : ℕ} (a : Fin n → Bool) : Tr (List.ofFn a) i → bitAt a i = true := by
  intro h
  rw [bitAt, List.getD_eq_getElem?_getD, h]
  rfl

private theorem canonical_at {i : ℕ} (hi : i < E.layout.numVars T H) :
    bitAt (canonical E T H s) i = true ↔ E.RunLit s H i := by
  rw [bitAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  simp [canonical]

private theorem full_real (m T H : ℕ) (hl : s.length = m) (hm : m ≤ H) :
    (fullInput E m H).Satisfies (bitAt (canonical E T H s)) := by
  rw [fullInput_spec]
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro h
  have hc := (E.lit_c s (E.kc_lt M.k₀) (hj.trans_le hm) E.g_pos).mp
    ((canonical_at E s (E.cIdx_lt (Nat.zero_le T) (E.kc_lt _) (hj.trans_le hm) E.g_pos)).mp h)
  have hjs : j < s.length := hl ▸ hj
  obtain ⟨i, hi⟩ := E.input_mem s[j]
  change 0 = E.cell (initList M s) (E.kc M.k₀) j at hc
  rw [E.cell0_k₀, List.getElem?_eq_getElem hjs, Option.elim_some, ← hi, E.enc_dec] at hc
  omega

private def hasTrace (x Ys : List (M.Γ M.k₀)) (acc : M.Γ M.k₁) (m T : ℕ)
    (a : Fin (E.layout.numVars T (capH m T (depth M))) → Bool) : Prop :=
  let H := capH m T (depth M)
  DenseSAT.cnfSat (Assembly.Phi E x Ys acc m T) (List.ofFn a) ∧
    (rigid (E.layout.numVars T H) (groups E T H)).Satisfies (bitAt a) ∧
    (fullInput E m H).Satisfies (bitAt a)

private theorem hasTrace_real {x y Ys : List (M.Γ M.k₀)} {acc : M.Γ M.k₁} {m T : ℕ}
    (hy : ∀ z ∈ y, z ∈ Ys) (hl : (x ++ y).length = m)
    (ha : Accepts M (runI M (initList M (x ++ y)) T) acc) :
    hasTrace E x Ys acc m T (canonical E T (capH m T (depth M)) (x ++ y)) := by
  obtain ⟨_, hu, hs, hh, hi, hf⟩ := E.accept_complete hy hl.le ha
  refine ⟨?_, rigid_real E (x ++ y) _ (fun _ => canonical_at E (x ++ y)),
    full_real E (x ++ y) _ _ _ hl (by unfold capH; omega)⟩
  simpa only [Assembly.Phi, cnfSat_append, canonical_list] using And.intro hf ⟨hh, hs, hu, hi⟩

private theorem trace_sound {x Ys : List (M.Γ M.k₀)} {acc : M.Γ M.k₁} {m T : ℕ}
    (hx : x.length ≤ m) (hacc : ∃ i, E.dec M.k₁ i = acc)
    {a : Fin (E.layout.numVars T (capH m T (depth M))) → Bool} (h : hasTrace E x Ys acc m T a) :
    ∃ y, (∀ z ∈ y, z ∈ Ys) ∧ (x ++ y).length = m ∧
      Accepts M (runI M (initList M (x ++ y)) T) acc ∧
      a = canonical E T (capH m T (depth M)) (x ++ y) := by
  let H := capH m T (depth M)
  have hm : m < H := by simp [H, capH]
  obtain ⟨hf, hrig, hfull⟩ := h
  simp only [Assembly.Phi, cnfSat_append] at hf
  obtain ⟨hA, hh, hs, hu, hi⟩ := hf
  obtain ⟨y, hy, hl, rows⟩ := E.rows_of_initFamily hx hu hs hh hi
  let s := x ++ y
  have heql : s.length = m := by
    apply le_antisymm hl
    apply le_of_not_gt
    intro hlt
    have hz := (fullInput_spec E _ _ _).mp hfull s.length hlt
    have h0 := (rows 0 (Nat.zero_le T)).2 (E.kc M.k₀) (E.kc_lt M.k₀) s.length (hlt.trans hm)
    change Tr _ (E.layout.cIdx H 0 (E.kc M.k₀) s.length
      (E.cell (initList M s) (E.kc M.k₀) s.length)) at h0
    rw [E.cell0_k₀, List.getElem?_eq_none le_rfl, Option.elim_none] at h0
    exact Bool.noConfusion (hz.symm.trans (ofFn_tr a h0))
  have force (i : ℕ) (hib : i < E.layout.numVars T H) (hr : E.RunLit s H i) :
      bitAt a i = true := by
    apply ofFn_tr
    obtain ⟨t, ht | ⟨k, hk, j, hj, ht⟩ | ht⟩ := hr
    · subst i
      exact (rows t (row_le_of_index (Nat.le_add_right _ _) hib)).1
    · subst i
      rw [cIdx_split] at hib
      exact (rows t (row_le_of_index (Nat.le_add_right _ _) hib)).2 k hk j hj
    · subst i
      have ht := row_le_of_index (Nat.le_add_right _ _) hib
      obtain ⟨hc, hrow⟩ := rows t (by omega)
      exact E.sd_step_run s hs ht (depth_le_capH M m T) hc hrow
  have eq : a = canonical E T H s := by
    funext i
    rw [Bool.eq_iff_iff]
    have hbit : bitAt a i.val = a i := by
      rw [bitAt, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [← hbit, rigid_exact E s _ hrig force i i.isLt]
    simp [canonical, H]
  refine ⟨y, hy, heql, ?_, eq⟩
  -- Apply soundness with this entire word fixed as the input prefix.
  have hI := E.init_complete (y := ([] : List (M.Γ M.k₀))) (Ys := [])
    (x := s) (T := T) (by simp) (by simpa using heql.le) hm
  simp only [List.append_nil] at hI
  rw [← canonical_list, ← eq] at hI
  obtain ⟨z, hz, _, ha⟩ := E.accept_sound heql.le hacc hu hs hh hI hA
  cases z with
  | nil => simpa [s] using ha
  | cons b z => simpa using hz b (by simp)

private theorem canonical_inj {s₁ s₂ : List (M.Γ M.k₀)} (hl : s₁.length = s₂.length)
    (hh : s₁.length ≤ H) (he : canonical E T H s₁ = canonical E T H s₂) : s₁ = s₂ := by
  apply List.ext_getElem hl
  intro j hj₁ hj₂
  let p := E.layout.cIdx H 0 (E.kc M.k₀) j (E.cell (initList M s₁) (E.kc M.k₀) j)
  have hu := E.cell_lt (initList M s₁) (E.good_init s₁) (E.kc M.k₀) j
  have hp : p < E.layout.numVars T H := E.cIdx_lt (Nat.zero_le T) (E.kc_lt _) (hj₁.trans_le hh) hu
  have hb := (canonical_at E s₁ hp).mpr (E.lit_cell0 s₁ (E.kc_lt _) (hj₁.trans_le hh))
  rw [he] at hb
  have eq := (E.lit_c s₂ (E.kc_lt _) (hj₁.trans_le hh) hu).mp ((canonical_at E s₂ hp).mp hb)
  change E.cell (initList M s₁) (E.kc M.k₀) j = E.cell (initList M s₂) (E.kc M.k₀) j at eq
  rw [E.cell0_k₀, E.cell0_k₀, List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] at eq
  obtain ⟨i, hi⟩ := E.input_mem s₁[j]
  obtain ⟨k, hk⟩ := E.input_mem s₂[j]
  simp only [Option.elim_some, ← hi, ← hk, E.enc_dec, Nat.add_right_cancel_iff] at eq
  exact hi.symm.trans ((congrArg _ (Fin.ext eq)).trans hk)

end

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rf {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun x => (f x).1) :=
  h.comp PolyRaw.fst
private theorem rs {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun x => (f x).2) :=
  h.comp PolyRaw.snd
private theorem plen {f : α → List β} (h : PolyRaw f) : PolyRaw (fun x => (f x).length) :=
  h.comp PolyRaw.length
private theorem plt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x < g x)) := (hf.pair hg).comp PolyRaw.natLt
private theorem peq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x == g x) := (hf.pair hg).comp PolyRaw.natEq
private theorem pget {f : α → List Bool} {g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => (f x).getD (g x) false) := (hf.pair hg).comp rawLookup
private theorem pnot {f : α → Bool} (h : PolyRaw f) : PolyRaw (fun x => !f x) :=
  PolyRaw.boolOp (fun a _ => !a) h h
private theorem pcond {f g : α → ℕ} {a b : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => if f x < g x then a x else b x) :=
  ((plt hf hg).ite ha hb).congr fun _ => by simp
private theorem pfilter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun q : α × β => f q.1 q.2)) : PolyRaw (fun x => (l x).filter (f x)) := by
  refine (PolyRaw.listFlatMap (f := fun x i => if f x i then [i] else []) hl
    (hf.ite (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun x => ?_
  generalize l x = u
  induction u with
  | nil => rfl
  | cons b u ih => cases h : f x b <;> simp [h, ih]
end

-- The small rules below only compose already proved polynomial-time maps.
local syntax "raw_ops" : tactic
local macro_rules | `(tactic| raw_ops) => `(tactic| first
  | assumption | exact PolyRaw.id | apply PolyRaw.const
  | apply rf <;> raw_ops | apply rs <;> raw_ops
  | apply PolyRaw.natAdd <;> raw_ops | apply PolyRaw.natMul <;> raw_ops | apply plen <;> raw_ops
  | apply pnot <;> raw_ops | apply pget <;> raw_ops | apply peq <;> raw_ops
  | apply PolyRaw.singleton <;> raw_ops | apply PolyRaw.cons <;> raw_ops
  | apply PolyRaw.pair <;> raw_ops | apply PolyRaw.ite <;> raw_ops | apply pcond <;> raw_ops)

private theorem raw_compactClause : PolyRaw (fun q : (List ℕ × ℕ × List Bool) × ℕ =>
    q.1.1.flatMap (fun j => if q.1.2.2.getD (q.2*(2*q.1.2.1+2)+j*2) false then
      [(j, !(q.1.2.2.getD (q.2*(2*q.1.2.1+2)+j*2+1) false))] else [])) := by
  apply PolyRaw.listFlatMap (h := fun q : (List ℕ × ℕ × List Bool) × ℕ => q.1.1)
    (f := fun q j => if q.1.2.2.getD (q.2*(2*q.1.2.1+2)+j*2) false then
      [(j, !(q.1.2.2.getD (q.2*(2*q.1.2.1+2)+j*2+1) false))] else [])
  · raw_ops
  · raw_ops

private theorem raw_amo : PolyRaw amo := by
  apply PolyRaw.listFlatMap (f := fun (g : List ℕ) i => g.flatMap fun j =>
    if i < j then [[(i,false),(j,false)]] else []) PolyRaw.id
  apply PolyRaw.listFlatMap (f := fun q j => if q.2 < j then [[(q.2,false),(j,false)]] else [])
    PolyRaw.fst
  raw_ops

private theorem raw_ranges {α : Type} [BitstringEncoding α] {u : α → List Bool} (hu : PolyRaw u) :
    PolyRaw (fun a => List.range (u a).length) := hu.comp PolyRaw.rangeLength

private theorem raw_compact {α : Type} [BitstringEncoding α] {u w : α → List Bool}
    (hu : PolyRaw u) (hw : PolyRaw w) : PolyRaw (fun q => compact (u q).length (w q)) := by
  let g (q : List Bool × List Bool) := q.2.length / (2*q.1.length+2)
  have hg : PolyRaw g := PolyRaw.natDiv (plen PolyRaw.snd)
    (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) (plen PolyRaw.fst)) (PolyRaw.const 2))
  have hr := PolyRaw.range hg Polynomial.X (fun q => by
    refine (Nat.div_le_self ..).trans ?_
    have h := PolyRaw.length_le_encode_list q.2
    rw [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append]
    omega)
  have hp := hu.pair hw
  let args (q : α) := (List.range (u q).length, (u q).length, w q)
  have hargs : PolyRaw args := (raw_ranges hu).pair ((plen hu).pair hw)
  exact PolyRaw.listMap (h := fun q => g (u q,w q) |> List.range)
    (f := fun q i => compactClause (u q).length (w q) i) (hp.comp hr)
    (((PolyRaw.fst.comp hargs).pair PolyRaw.snd).comp raw_compactClause)

private theorem raw_rigid : PolyRaw (fun q : List ℕ × List (List ℕ) =>
    q.2.flatMap amo ++ (q.1.filter (fun i => !(covered q.2 i))).map (fun i => [(i, false)])) := by
  apply PolyRaw.append
  · exact PolyRaw.listFlatMap (f := fun _ => amo) PolyRaw.snd (PolyRaw.snd.comp raw_amo)
  · apply PolyRaw.listMap (f := fun _ i => [(i,false)])
    · apply pfilter (f := fun q i => !(covered q.2 i)) PolyRaw.fst
      apply pnot
      apply rawListAny (f := fun (q : (List ℕ × List (List ℕ)) × ℕ) (g : List ℕ) => g.contains q.2)
        (PolyRaw.fst.comp PolyRaw.snd)
      have h := rawListAny (f := fun (q : ((List ℕ × List (List ℕ)) × ℕ) × List ℕ) i =>
        i == q.1.2) PolyRaw.snd (by raw_ops)
      exact h.congr fun _ => by rw [Bool.eq_iff_iff]; simp
    · raw_ops

-- Inputs provide the time and height ranges in unary, and the height and row width in binary.
private abbrev Dims := List ℕ × List ℕ × List ℕ × ℕ × ℕ

private def makeGroups (a n k g : ℕ) (q : Dims) : List (List ℕ) :=
  q.1.map (fun t => (List.range a).map (fun i => t*q.2.2.2.2 + i)) ++
  q.2.1.map (fun t => (List.range n).map (fun i => (t+1)*q.2.2.2.2 + (a+i))) ++
  q.1.flatMap (fun t => (List.range k).flatMap fun z => q.2.2.1.map fun j =>
    (List.range g).map fun i => t*q.2.2.2.2 + (a+n) + (z*q.2.2.2.1+j)*g+i)

set_option maxHeartbeats 800000 in
-- Composing the maps over times, stacks, depths and symbols elaborates four nested contexts.
private theorem raw_makeGroups (a n k g : ℕ) : PolyRaw (makeGroups a n k g) := by
  unfold makeGroups
  apply PolyRaw.append
  · apply PolyRaw.append
    · apply PolyRaw.listMap (f := fun (q : Dims) t => (List.range a).map fun i => t*q.2.2.2.2+i)
        PolyRaw.fst
      apply PolyRaw.listMap (f := fun (q : Dims × ℕ) i => q.2*q.1.2.2.2.2+i)
        (PolyRaw.const (List.range a))
      raw_ops
    · apply PolyRaw.listMap (f := fun (q : Dims) t => (List.range n).map fun i =>
        (t+1)*q.2.2.2.2+(a+i)) (PolyRaw.snd.comp PolyRaw.fst)
      apply PolyRaw.listMap (f := fun (q : Dims × ℕ) i => (q.2+1)*q.1.2.2.2.2+(a+i))
        (PolyRaw.const (List.range n))
      raw_ops
  · apply PolyRaw.listFlatMap (f := fun (q : Dims) (t : ℕ) => (List.range k).flatMap fun z =>
      q.2.2.1.map fun j => (List.range g).map fun i => t*q.2.2.2.2+(a+n)+(z*q.2.2.2.1+j)*g+i)
      PolyRaw.fst
    apply PolyRaw.listFlatMap (f := fun (q : Dims × ℕ) (z : ℕ) => q.1.2.2.1.map fun j =>
      (List.range g).map fun i => q.2*q.1.2.2.2.2+(a+n)+(z*q.1.2.2.2.1+j)*g+i)
      (PolyRaw.const (List.range k))
    apply PolyRaw.listMap (f := fun (q : (Dims × ℕ) × ℕ) j => (List.range g).map fun i =>
      q.1.2*q.1.1.2.2.2.2+(a+n)+(q.2*q.1.1.2.2.2.1+j)*g+i)
    · raw_ops
    · apply PolyRaw.listMap (f := fun (q : ((Dims × ℕ) × ℕ) × ℕ) i =>
        q.1.1.2*q.1.1.1.2.2.2.2+(a+n)+(q.1.2*q.1.1.1.2.2.2.1+q.2)*g+i)
        (PolyRaw.const (List.range g))
      raw_ops

private theorem raw_full (A k g : ℕ) : PolyRaw (fun q : List ℕ × ℕ =>
    q.1.map (fun j => ([(0 + A + (k*q.2+j)*g+0,false)] : CNFClause))) := by
  apply PolyRaw.listMap (f := fun (q : List ℕ × ℕ) j => [(0 + A + (k*q.2+j)*g+0,false)]) PolyRaw.fst
  raw_ops

open Hardness Precompute Polynomial

section
variable {R : List Bool × List Bool → Bool}
  (V : TM2ComputableInPolyTime DenseSAT.Verifier.pairEncode (fun b : Bool => [b]) R)
  (p : Polynomial ℕ)

private noncomputable def inputPrefix (x : List Bool) :=
  (x.map veqv.invFun).map (vι V) ++ [vsep V]

private noncomputable def mP (p : Polynomial ℕ) := X + 1 + p
private noncomputable def tP := (mP p + C (vc V)) ^ ve V
private noncomputable def hP := mP p + (tP V p + 1) * C (depth V.tm) + 1
private noncomputable def wP := C (vE V).layout.A + C (vE V).KK * (hP V p * C (vE V).g)
private noncomputable def vP := (tP V p + 1) * wP V p

private theorem m_eval (n : ℕ) : (mP p).eval n = mOf p n := by simp [mP, mOf]
private theorem t_eval (n : ℕ) : (tP V p).eval n = TOf p (vc V) (ve V) n := by
  simp [tP, m_eval, TOf]
private theorem h_eval (n : ℕ) :
    (hP V p).eval n = capH (mOf p n) (TOf p (vc V) (ve V) n) (depth V.tm) := by
  simp [hP, m_eval, t_eval, capH]
private theorem w_eval (n : ℕ) : (wP V p).eval n = (vE V).layout.rowW ((hP V p).eval n) := by
  simp [wP, Family.Layout.rowW, Enc.layout]
private theorem v_eval (n : ℕ) :
    (vP V p).eval n = (vE V).layout.numVars ((tP V p).eval n) ((hP V p).eval n) := by
  simp [vP, w_eval, Family.Layout.numVars]

private noncomputable def inst (x : List Bool) : Input :=
  let n := x.length
  let v := (vP V p).eval n
  let H := (hP V p).eval n
  (List.replicate v true, compact v (red V p x) ++
    (rigid v (groups (vE V) ((tP V p).eval n) H) ++ fullInput (vE V) ((mP p).eval n) H))

private theorem polyInst : IsPolyTime (inst V p) := by
  let unary (P : Polynomial ℕ) := fun x : List Bool => List.replicate (P.eval x.length) true
  have pu (P) : PolyRaw (unary P) := PolyRaw.of_bits (polyReplicate P)
  have pn (P) : PolyRaw (fun x : List Bool => (P : Polynomial ℕ).eval x.length) :=
    (plen (pu P)).congr (fun x => List.length_replicate)
  have pr (P) : PolyRaw (fun x : List Bool => List.range ((P : Polynomial ℕ).eval x.length)) :=
    (raw_ranges (pu P)).congr (fun _ => congrArg List.range List.length_replicate)
  let t := tP V p
  let h := hP V p
  let e := vE V
  have ps : PolyRaw (fun x : List Bool => List.range (t.eval x.length + 1)) :=
    (pr (t+1)).congr fun _ => by simp
  have hd := ps.pair ((pr t).pair ((pr h).pair ((pn h).pair (pn (wP V p)))))
  have pg := hd.comp (raw_makeGroups e.A0 e.N e.KK e.g)
  have pgs : PolyRaw (fun x : List Bool => groups e (t.eval x.length) (h.eval x.length)) :=
    pg.congr fun x => by simp only [w_eval]; rfl
  have pc := raw_compact (pu (vP V p)) (PolyRaw.of_bits (isPolyTime_red V p))
  have pco : PolyRaw (fun x : List Bool => compact ((vP V p).eval x.length) (red V p x)) :=
    pc.congr (fun _ => by simp [unary])
  have pri := ((pr (vP V p)).pair pgs).comp raw_rigid
  have pfi := ((pr (mP p)).pair (pn h)).comp (raw_full e.layout.A (e.kc V.tm.k₀) e.g)
  have pf : PolyRaw (fun x : List Bool => fullInput e ((mP p).eval x.length) (h.eval x.length)) :=
    pfi.congr (fun x => by simp [fullInput, Family.Layout.cIdx, Enc.layout])
  exact ((pu (vP V p)).pair (pco.append (pri.append pf))).isPolyTime

private theorem red_eq (x : List Bool) : red V p x = DenseSAT.encodeCNF
    (Assembly.Phi (vE V) (inputPrefix V x) (vYs V) (vacc V)
      ((mP p).eval x.length) ((tP V p).eval x.length)) := by
  simp only [red, Package.fR, Package.phiOf, List.length_map, inputPrefix, m_eval, t_eval]

private theorem bitAt_extend {v : ℕ} (a : Fin v → Bool) : bitAt a = extendAssignment a := by
  funext i
  by_cases h : i < v
  · simp [bitAt, extendAssignment, h]
  · simp [bitAt, extendAssignment, h]

private theorem inst_spec (x : List Bool) :
    let e := vE V
    let m := mOf p x.length
    let t := TOf p (vc V) (ve V) x.length
    let h := capH m t (depth V.tm)
    let v := e.layout.numVars t h
    models v (inst V p x).2 = {a | hasTrace e (inputPrefix V x) (vYs V) (vacc V) m t a} := by
  ext a
  simp only [inst, models, Set.mem_ofPred_eq, red_eq, v_eval, h_eval, t_eval, m_eval,
    CNF.satisfies_append, hasTrace, ← bitAt_extend]
  exact and_congr_left fun _ => compact_correct _ (Phi_length _ _ _ _ _ _) a

private theorem inst_bounded (x : List Bool) : within (inst V p x).1.length (inst V p x).2 := by
  let e := vE V
  let m := mOf p x.length
  let t := TOf p (vc V) (ve V) x.length
  let h := capH m t (depth V.tm)
  let v := e.layout.numVars t h
  simp only [inst, within, List.length_replicate, v_eval, t_eval, m_eval, h_eval, List.mem_append]
  intro c hc l hl
  rcases hc with hc | hc | hc
  · exact compact_bounded _ c hc l hl
  · change c ∈ rigid v (groups e t h) at hc
    rw [rigid, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
      split at hc
      · obtain rfl := List.mem_singleton.mp hc
        rcases List.mem_cons.mp hl with rfl | hl
        · exact groups_bounded e hg hi
        · obtain rfl := List.mem_singleton.mp hl
          exact groups_bounded e hg hj
      · simp at hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      obtain rfl := List.mem_singleton.mp hl
      exact List.mem_range.mp (List.mem_filter.mp hi).1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    obtain rfl := List.mem_singleton.mp hl
    have hm : m < h := by simp [h, capH]
    exact e.cIdx_lt (Nat.zero_le t) (e.kc_lt _) ((List.mem_range.mp hj).trans hm) e.g_pos

end

section
variable {R : List Bool × List Bool → Bool}
  (V : TM2ComputableInPolyTime DenseSAT.Verifier.pairEncode (fun b : Bool => [b]) R)
  (p : Polynomial ℕ)

private theorem inst_size (x : List Bool) : p.eval x.length ≤ (inst V p x).1.length + 1 := by
  let e := vE V
  let m := mOf p x.length
  let t := TOf p (vc V) (ve V) x.length
  let h := capH m t (depth V.tm)
  have hk : 0 < e.KK := Nat.zero_lt_of_lt (e.kc_lt V.tm.k₀)
  have hw : h ≤ e.layout.rowW h := calc
    h ≤ h * e.g := Nat.le_mul_of_pos_right _ e.g_pos
    _ ≤ e.KK * (h * e.g) := Nat.le_mul_of_pos_left _ hk
    _ ≤ e.layout.rowW h := Nat.le_add_left _ _
  have hv : e.layout.rowW h ≤ e.layout.numVars t h := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [inst, List.length_replicate, v_eval, h_eval, t_eval]
  have hm : p.eval x.length ≤ h := by simp [h, capH, m, mOf]; omega
  exact (hm.trans (hw.trans hv)).trans (Nat.le_succ _)

-- The canonical run gives a bijection, not just an equivalence of nonemptiness.
private theorem inst_count (x : List Bool) :
    (models (inst V p x).1.length (inst V p x).2).ncard =
      {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true}.ncard := by
  classical
  let n := x.length
  let k := p.eval n
  let m := mOf p n
  let t := TOf p (vc V) (ve V) n
  let h := capH m t (depth V.tm)
  let e := vE V
  let u := inputPrefix V x
  have hu : u.length = x.length + 1 := by
    simp only [u, inputPrefix, List.length_append, List.length_map, List.length_singleton]
  have hum : u.length ≤ m := by simp [hu, m, mOf, n]
  have hh : m ≤ h := by unfold h capH; omega
  let tape (w : List Bool) := u ++ w.map (vY V)
  have hlen (w : List Bool) (hw : w.length = k) : (tape w).length = m := by
    simp [tape, hu, hw, m, mOf, k, n]
  have accepts (w : List Bool) (hw : w.length = k) :
      Accepts V.tm (runI V.tm (initList V.tm (tape w)) t) (vacc V) ↔ R (x,w) = true := by
    have ht : V.time.eval (x.length+1+w.length) ≤ t := by
      rw [hw]
      exact v_time V m
    rw [show runI V.tm (initList V.tm (tape w)) t = _ from v_run V x w ht, accepts_haltList]
    simp [vacc]
  let F (r : Fin k → Bool) := canonical e t h (tape (List.ofFn r))
  have hinj : Function.Injective (vY V) := fun _ _ he => by simpa [vY] using he
  have inj : Function.Injective F := by
    intro r s eq
    have hr := hlen (List.ofFn r) (by simp)
    have hs := hlen (List.ofFn s) (by simp)
    have he := canonical_inj e (hr.trans hs.symm) (hr.le.trans hh) eq
    exact List.ofFn_injective (List.map_injective_iff.mpr hinj (List.append_cancel_left he))
  let good : Set (Fin k → Bool) := {r | R (x, List.ofFn r) = true}
  have he : {a | hasTrace e u (vYs V) (vacc V) m t a} = F '' good := by
    ext a
    constructor
    · intro ha
      obtain ⟨y, hy, hl, hA, rfl⟩ := trace_sound e hum (encX_acc _ _) ha
      obtain ⟨w, rfl⟩ := pull (vY V) _ y hy
      have hw : w.length = k := by
        simpa only [List.length_append, List.length_map, hu, m, mOf, n, Nat.add_right_inj] using hl
      let r : Fin k → Bool := fun i => w[i.val]'(by rw [hw]; exact i.isLt)
      have her : List.ofFn r = w := by
        apply List.ext_getElem (by simp [hw])
        intro i hi hj
        simp [r]
      refine ⟨r, ?_, ?_⟩
      · change R (x, List.ofFn r) = true
        rw [her]
        exact (accepts w hw).mp hA
      · change canonical e t h (u ++ (List.ofFn r).map (vY V)) = _
        rw [her]
    · rintro ⟨r, hr, rfl⟩
      refine hasTrace_real e (x := u) (y := (List.ofFn r).map (vY V)) ?_
        (hlen _ (by simp)) ((accepts _ (by simp)).mpr hr)
      rintro z hz
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
      exact List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have hv : (inst V p x).1.length = e.layout.numVars t h := by
    simp only [inst, List.length_replicate, v_eval, h_eval, t_eval]
    rfl
  rw [hv, inst_spec V p x, he, Set.ncard_image_of_injective _ inj]

end

private theorem hard (L : DecisionProblem) (h : L ∈ PP) :
    Cslib.CookLevin.PolyManyOneRed L majSatDec := by
  obtain ⟨p, R, ⟨V₀⟩, hR⟩ := h
  let V : TM2ComputableInPolyTime DenseSAT.Verifier.pairEncode (fun b : Bool => [b]) (R ∘ id) :=
    TM2Composition.compComputable DenseSAT.ToCanonical.computable V₀
  apply reduction_of_count L p
    (fun x => {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true}.ncard)
    _ (inst V p) (polyInst V p) (inst_size V p) (inst_bounded V p) (inst_count V p)
  intro x
  exact ⟨(hR x).1, fun hmaj => by
    cases h : L x
    · exact False.elim (Nat.not_lt_of_ge ((hR x).2 h) hmaj)
    · rfl⟩

/-- **MAJSAT is PP-complete.** The MAJSAT language is in PP, and every decision problem in PP has
a polynomial-time many-one reduction to MAJSAT.

Source: J. Gill, "Computational complexity of probabilistic
Turing machines", SIAM Journal on Computing 6 (1977), 675-695. -/
public theorem majsat_pp_complete :
    majSatDec ∈ PP ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PP → Cslib.CookLevin.PolyManyOneRed L majSatDec :=
  ⟨mem_pp, hard⟩

end MetaMathlibExt.Complexity.KeyTheorems.MAJSATPPComplete
