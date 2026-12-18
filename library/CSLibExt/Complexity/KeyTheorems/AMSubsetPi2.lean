/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import all CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.List.OfFn

/-!
# AM is contained in Pi₂ (Babai)

We amplify Arthur's acceptance gap by independent repetition and majority vote.
On yes-instances, every short family of XOR translates of the amplified accepting set
has a common point. On no-instances, some family of the same size has empty intersection.
A common point and the replies for the successful trials form the existential certificate
for a universally quantified family of translates.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.AMSubsetPi2

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

private abbrev Bits := List Bool

section Counting

open Finset

private def votes {α : Type} {n : ℕ} (test : α → Bool) (r : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i => test (r i) = true).card

-- Weighting each successful trial by 2 gives a factored exponential moment.
private theorem tailBound {α : Type} [Fintype α] (test : α → Bool) (s : ℕ)
    (h : 3 * {a | test a = true}.ncard ≤ Fintype.card α) :
    2 ^ s * {r : Fin (12 * s) → α | 6 * s ≤ votes test r}.ncard ≤
      Fintype.card α ^ (12 * s) := by
  classical
  let N := Fintype.card α
  let A : Set α := {a | test a = true}
  let B : Set (Fin (12 * s) → α) := {r | 6 * s ≤ votes test r}
  let weight : α → ℕ := fun a => if test a = true then 2 else 1
  have hsum : ∑ a, weight a = N + A.ncard := by
    have hw (a : α) : weight a = 1 + if test a = true then 1 else 0 := by
      unfold weight
      split <;> rfl
    simp only [hw, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Finset.sum_boole, N]
    rw [Set.ncard_eq_toFinset_card A]
    exact congrArg (N + ·) (congrArg Finset.card (by ext a; simp [A]))
  have hprod (r : Fin (12 * s) → α) : ∏ i, weight (r i) = 2 ^ votes test r := by
    simp [weight, votes, ← Finset.prod_filter]
  have hmoment : (N + A.ncard) ^ (12 * s) = ∑ r : Fin (12 * s) → α, 2 ^ votes test r := by
    rw [← hsum, Finset.sum_pow']
    simp [hprod]
  have hmarkov : B.ncard * 2 ^ (6 * s) ≤ (N + A.ncard) ^ (12 * s) := by
    rw [hmoment]
    calc
      _ = ∑ _r ∈ B.toFinset, 2 ^ (6 * s) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
      _ ≤ ∑ r ∈ B.toFinset, 2 ^ votes test r := by
        gcongr with r hr
        exact (Set.mem_toFinset.mp hr : r ∈ B)
      _ ≤ ∑ r, 2 ^ votes test r := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hmul : 3 * (N + A.ncard) ≤ 4 * N := by
    change 3 * A.ncard ≤ N at h
    omega
  have h₁ : B.ncard * (2 ^ (6 * s) * 3 ^ (12 * s)) ≤ (4 * N) ^ (12 * s) := by
    calc
      _ = B.ncard * 2 ^ (6 * s) * 3 ^ (12 * s) := by ring
      _ ≤ (N + A.ncard) ^ (12 * s) * 3 ^ (12 * s) := Nat.mul_le_mul_right _ hmarkov
      _ ≤ _ := by rw [← mul_pow, mul_comm (N + A.ncard)]; exact Nat.pow_le_pow_left hmul _
  have h₂ : 2 ^ s * (4 * N) ^ (12 * s) ≤
      (2 ^ (6 * s) * 3 ^ (12 * s)) * N ^ (12 * s) := by
    rw [mul_pow, ← mul_assoc, pow_mul 4, pow_mul 2 6, pow_mul 3, ← mul_pow, ← mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 * 4 ^ 12 ≤ 2 ^ 6 * 3 ^ 12) _)
  have h₃ := (Nat.mul_le_mul_left (2 ^ s) h₁).trans h₂
  exact Nat.le_of_mul_le_mul_right (by simpa only [mul_left_comm, mul_comm, mul_assoc] using h₃ :
    (2 ^ s * B.ncard) * (2 ^ (6 * s) * 3 ^ (12 * s)) ≤
      N ^ (12 * s) * (2 ^ (6 * s) * 3 ^ (12 * s))) (by positivity)

private theorem votes_complement {α : Type} {n : ℕ} (test : α → Bool) (r : Fin n → α) :
    votes test r + votes (fun a => !test a) r = n := by
  simpa only [votes, Bool.not_eq_true', Bool.not_eq_true, Fintype.card_fin, Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => test (r i) = true))

private abbrev Tape (m t : ℕ) := Fin t → Fin m → Bool

private def translate {m t : ℕ} (a : Tape m t) : Tape m t ≃ Tape m t where
  toFun b i j := Bool.xor (a i j) (b i j)
  invFun b i j := Bool.xor (a i j) (b i j)
  left_inv b := by
    funext i j
    change Bool.xor (a i j) (Bool.xor (a i j) (b i j)) = b i j
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  right_inv b := by
    funext i j
    change Bool.xor (a i j) (Bool.xor (a i j) (b i j)) = b i j
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem translate_comm {m t : ℕ} (a b : Tape m t) :
    translate a b = translate b a := by
  funext i j
  exact Bool.xor_comm _ _

private theorem card_tape (m t : ℕ) : Fintype.card (Tape m t) = 2 ^ (t * m) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm]

private theorem card_preimage_equiv {α : Type} [Finite α] (e : α ≃ α) (A : Set α) :
    (e ⁻¹' A).ncard = A.ncard :=
  Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])

private theorem exists_common_point {m t k : ℕ} (A : Set (Tape m t))
    (h : k * Aᶜ.ncard < Fintype.card (Tape m t)) (shifts : Fin k → Tape m t) :
    ∃ b, ∀ i, translate (shifts i) b ∈ A := by
  classical
  by_contra! hmiss
  let bad (i : Fin k) : Set (Tape m t) := translate (shifts i) ⁻¹' Aᶜ
  have hc : (⋃ i, bad i) = Set.univ := by
    ext b
    simpa only [Set.mem_iUnion, Set.mem_univ, iff_true, bad, Set.mem_preimage,
      Set.mem_compl_iff] using hmiss b
  have hb := (Finset.univ : Finset (Fin k)).set_ncard_biUnion_le bad
  have hc' : (⋃ i ∈ (Finset.univ : Finset (Fin k)), bad i) = Set.univ := by
    simpa using hc
  rw [hc'] at hb
  have hbad (i : Fin k) : (bad i).ncard = Aᶜ.ncard :=
    card_preimage_equiv _ _
  exact (not_le_of_gt h) (by
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, hbad, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using hb)

private theorem exists_empty_intersection {m t k : ℕ} (A : Set (Tape m t))
    (h : Fintype.card (Tape m t) * A.ncard ^ k < Fintype.card (Tape m t) ^ k) :
    ∃ shifts : Fin k → Tape m t, ∀ b, ¬ ∀ i, translate (shifts i) b ∈ A := by
  classical
  by_contra! hall
  let good (b : Tape m t) : Set (Fin k → Tape m t) :=
    {shifts | ∀ i, translate (shifts i) b ∈ A}
  have hg (b : Tape m t) : (good b).ncard = A.ncard ^ k := by
    let e : (Fin k → Tape m t) ≃ (Fin k → Tape m t) :=
      Equiv.piCongrRight fun _ => translate b
    have he : good b = e ⁻¹' Set.pi Set.univ (fun _ => A) := by
      ext shifts
      simp [good, e, translate_comm (shifts _) b]
    let f : ↥(Set.pi Set.univ (fun _ : Fin k => A)) ≃ (Fin k → A) :=
      { toFun := fun z i => ⟨z.val i, z.property i (Set.mem_univ _)⟩
        invFun := fun z => ⟨fun i => (z i).val, fun i _ => (z i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [he, card_preimage_equiv, ← Nat.card_coe_set_eq, Nat.card_congr f, Nat.card_fun,
      Nat.card_fin, Nat.card_coe_set_eq]
  have hc : (⋃ b, good b) = Set.univ := by
    ext shifts
    simpa only [Set.mem_iUnion, Set.mem_univ, iff_true, good, Set.mem_ofPred_eq] using hall shifts
  have hb := (Finset.univ : Finset (Tape m t)).set_ncard_biUnion_le good
  have hc' : (⋃ b ∈ (Finset.univ : Finset (Tape m t)), good b) = Set.univ := by
    simpa using hc
  rw [hc'] at hb
  exact (not_le_of_gt h) (by simpa [hg] using hb)

private def repetitions (m : ℕ) := 12 * (16 * (m + 1))

private def shiftCount (m : ℕ) := repetitions m * m + 1

private theorem square_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s * s ≤ 2 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : 4 ≤ s
    · rw [pow_succ]
      have hi := ih h
      have hm := Nat.mul_le_mul_left s h
      have hs : 1 ≤ s := by omega
      nlinarith
    · have : s = 3 := by omega
      subst s
      decide

private theorem shiftCount_lt (m : ℕ) : shiftCount m < 2 ^ (16 * (m + 1)) := by
  let s := 16 * (m + 1)
  have hs : 12 * m + 2 ≤ s := by dsimp [s]; omega
  have hs' : 4 ≤ s := by dsimp [s]; omega
  have hm := Nat.mul_le_mul_left s hs
  have h : shiftCount m < s * s := by
    change 12 * s * m + 1 < s * s
    nlinarith
  exact h.trans_le (square_le_two_pow s hs')

private theorem amplified_intersections {m : ℕ} (test : (Fin m → Bool) → Bool) :
    let A : Set (Tape m (repetitions m)) := {r | 6 * (16 * (m + 1)) < votes test r}
    (2 * 2 ^ m ≤ 3 * {a | test a = true}.ncard →
      ∀ shifts : Fin (shiftCount m) → Tape m (repetitions m),
        ∃ b, ∀ i, translate (shifts i) b ∈ A) ∧
    (3 * {a | test a = true}.ncard ≤ 2 ^ m →
      ∃ shifts : Fin (shiftCount m) → Tape m (repetitions m),
        ∀ b, ¬ ∀ i, translate (shifts i) b ∈ A) := by
  let s := 16 * (m + 1)
  let t := repetitions m
  let k := shiftCount m
  intro A
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have htotal : Fintype.card (Tape m t) = Fintype.card (Fin m → Bool) ^ t := by
    simp
  constructor
  · intro h
    apply exists_common_point A
    have hcomp : 3 * {a | (!test a) = true}.ncard ≤ Fintype.card (Fin m → Bool) := by
      let E : Set (Fin m → Bool) := {a | test a = true}
      have he : {a | (!test a) = true} = Eᶜ := by ext a; simp [E]
      rw [he, hcard]
      have hsum : E.ncard + Eᶜ.ncard = 2 ^ m := by simpa using E.ncard_add_ncard_compl
      change 2 * 2 ^ m ≤ 3 * E.ncard at h
      omega
    have he : Aᶜ = {r : Tape m t | 6 * s ≤ votes (fun a => !test a) r} := by
      ext r
      have hv := votes_complement test r
      change (¬ 6 * s < votes test r) ↔ _
      change (¬ 6 * s < votes test r) ↔ 6 * s ≤ votes (fun a => !test a) r
      have ht : t = 12 * s := rfl
      omega
    have hb := tailBound (fun a => !test a) s hcomp
    change 2 ^ s * {r : Tape m t | 6 * s ≤ votes (fun a => !test a) r}.ncard ≤
      Fintype.card (Fin m → Bool) ^ t at hb
    rw [← he, ← htotal] at hb
    by_cases hz : Aᶜ.ncard = 0
    · rw [hz, Nat.mul_zero, card_tape]
      positivity
    · exact (Nat.mul_lt_mul_of_pos_right (shiftCount_lt m) (Nat.pos_of_ne_zero hz)).trans_le hb
  · intro h
    apply exists_empty_intersection A
    rw [← hcard] at h
    have hb : 2 ^ s * A.ncard ≤ Fintype.card (Tape m t) := by
      rw [htotal]
      exact (Nat.mul_le_mul_left _ (Set.ncard_le_ncard
        (show A ⊆ {r : Tape m t | 6 * s ≤ votes test r} from fun _ hr => Nat.le_of_lt hr))).trans
        (tailBound test s h)
    have hN : 0 < Fintype.card (Tape m t) := by rw [card_tape]; positivity
    have hk : k = t * m + 1 := rfl
    have hs : 1 ≤ s := by dsimp [s]; omega
    have hsmall : 2 * A.ncard ≤ Fintype.card (Tape m t) :=
      (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs)).trans hb
    have hpower : 2 ^ k * A.ncard ^ k ≤ Fintype.card (Tape m t) ^ k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hsmall k
    have hlt : Fintype.card (Tape m t) < 2 ^ k := by
      rw [card_tape, hk]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    by_cases hz : A.ncard ^ k = 0
    · rw [hz, Nat.mul_zero]
      positivity
    · exact (Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hz)).trans_le hpower

end Counting

section Verifier

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.ZipXor
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

private abbrev firstField := field true false
private abbrev restFields := field false true

private def put (x s : Bits) : Bits := delimit x ++ s

@[simp]
private theorem first_put (x s : Bits) : firstField (put x s) = x := by
  simp [put, field_delimit]

@[simp]
private theorem rest_put (x s : Bits) : restFields (put x s) = s := by
  simp [put, field_delimit]

private theorem rest_length (s : Bits) : (restFields s).length ≤ s.length := by
  match s with
  | [] => exact Nat.zero_le _
  | false :: s =>
    change (restFields (put [] s)).length ≤ s.length + 1
    rw [rest_put]
    exact Nat.le_succ _
  | [true] => exact Nat.zero_le _
  | true :: _ :: s =>
    change (restFields s).length ≤ s.length + 1 + 1
    exact (rest_length s).trans (by omega)

private theorem polyPair {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    {f : Bits → β} {g : Bits → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (f s, g s)) :=
  polyDecode (polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode))

private theorem polyPut {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => put (f s) (g s)) :=
  polyAppend (hf.comp polyDelimit) hg

private theorem polyId : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode

private theorem polyLe {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => decide ((f s).length ≤ (g s).length)) :=
  (polyPair hg hf).comp polyLengthLe

private theorem polyEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => decide ((f s).length = (g s).length)) := by
  simpa [Bool.and_eq_true, le_antisymm_iff] using
    (IsPolyTime.combine Bool.and (polyLe hf hg) (polyLe hg hf))

private theorem polyHead : IsPolyTime (fun s : Bits => s.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

private theorem polyNotOf {f : Bits → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => !f s) :=
  IsPolyTime.combine (fun b _ => !b) hf hf

private theorem polyAll : IsPolyTime (fun s : Bits => s.all id) := by
  let update (a b : Bool) : Bool × Bits := (a && b, [])
  have eq (s : Bits) (a : Bool) : scan update (fun b => [b]) a s = [a && s.all id] := by
    induction s generalizing a with
    | nil => simp [scan]
    | cons b s ih => simp [scan, update, ih, Bool.and_assoc]
  have h := (polyScan update (fun b => [b]) true).comp polyHead
  simpa only [Function.comp_def, eq, Bool.true_and, List.headD_cons] using h

private def selectStep (q : Option Bool) (b : Bool) : Option Bool × Bits :=
  match q with
  | none => (some b, [])
  | some a => (some a, if a then [b] else [])

private def selectBits : Bits → Bits := scan selectStep (fun _ => []) none

private theorem selectBits_cons (a : Bool) (s : Bits) :
    selectBits (a :: s) = if a then s else [] := by
  change scan selectStep (fun _ => []) (some a) s = _
  induction s with
  | nil => cases a <;> rfl
  | cons b s ih => cases a <;> simp_all [scan, selectStep]

-- The machine reads one frame from each of the three streams on every iteration.
-- Its first stream controls termination. Its other streams may be empty.
private abbrev FoldState := Bits × Bits × Bits × Bits × Bits

private def foldStep (test : Bits → Bool) : FoldState → FoldState
  | (a, s, u, v, out) =>
    let b := test (put a (put (firstField s) (put (firstField u) (firstField v))))
    (a, restFields s, restFields u, restFields v, out ++ if s.isEmpty then [] else [b])

private theorem encode_bits_length (s : Bits) : (bitEncode s).length = 3 * s.length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (delimit [b] ++ bitEncode s).length = 3 * (b :: s).length
    rw [List.length_append, length_delimit, ih]
    simp [Nat.mul_succ, Nat.add_comm]

private theorem foldStep_growth (test : Bits → Bool) (z : FoldState) :
    (bitEncode (foldStep test z)).length ≤ (bitEncode z).length + 3 := by
  rcases z with ⟨a, s, u, v, out⟩
  simp only [foldStep]
  change (put (bitEncode a) (put (bitEncode (restFields s))
    (put (bitEncode (restFields u)) (put (bitEncode (restFields v))
      (bitEncode (out ++ _)))))).length ≤
    (put (bitEncode a) (put (bitEncode s) (put (bitEncode u)
      (put (bitEncode v) (bitEncode out))))).length + 3
  have hs := rest_length s
  have hu := rest_length u
  have hv := rest_length v
  simp only [put, List.length_append, length_delimit, encode_bits_length]
  split <;> simp <;> omega

private theorem polyFoldStep {test : Bits → Bool} (ht : IsPolyTime test) :
    IsPolyTime (foldStep test) := by
  let a s := unframeBits (firstField s)
  let b s := unframeBits (firstField (restFields s))
  let c s := unframeBits (firstField (restFields (restFields s)))
  let d s := unframeBits (firstField (restFields (restFields (restFields s))))
  let out s := unframeBits (restFields (restFields (restFields (restFields s))))
  have hf := polyField true false
  have hr := polyField false true
  have hw : IsPolyTime unframeBits := polyBlocks _ _ _
  have ha : IsPolyTime a := hf.comp hw
  have hb : IsPolyTime b := hr.comp ha
  have hc : IsPolyTime c := hr.comp hb
  have hd : IsPolyTime d := hr.comp hc
  have ho : IsPolyTime out := hr.comp (hr.comp (hr.comp (hr.comp hw)))
  have hbit := (polyPut ha (polyPut (hb.comp hf) (polyPut (hc.comp hf) (hd.comp hf)))).comp ht
  let nilFlag : Bits → Bits := scan (fun (_ : Bool) _ => (true, [])) (fun b => [b]) false
  have nil_eq (s : Bits) : nilFlag s = [!s.isEmpty] := by
    have accum (s : Bits) (q : Bool) :
        scan (fun (_ : Bool) _ => (true, [])) (fun b => [b]) q s =
          [q || !s.isEmpty] := by
      induction s generalizing q with
      | nil => simp [scan]
      | cons b s ih => simp [scan, ih]
    exact accum s false
  have hflag : IsPolyTime nilFlag := polyScan _ _ _
  have hselected := (polyAppend (hb.comp hflag) (hbit.comp isPolyTime_singleton)).comp
    (show IsPolyTime selectBits from polyScan _ _ _)
  apply polyFromRaw (polyPair ha
    (polyPair (hb.comp hr) (polyPair (hc.comp hr)
      (polyPair (hd.comp hr) (polyAppend ho hselected)))))
  rintro ⟨x, s, u, v, ys⟩
  have he : bitEncode (x, s, u, v, ys) =
      put (bitEncode x) (put (bitEncode s) (put (bitEncode u)
        (put (bitEncode v) (bitEncode ys)))) := rfl
  simp only [he, a, b, c, d, out, Function.comp_def, first_put, rest_put,
    unframeBits_encode, nil_eq, List.singleton_append, selectBits_cons, foldStep]
  cases s <;> rfl

private def runFrames (test : Bits → Bool) (s : Bits) : Bits :=
  let z : FoldState := (firstField s, firstField (restFields s),
    firstField (restFields (restFields s)), restFields (restFields (restFields s)), [])
  ((foldStep test)^[ (bitEncode z).length + 1 ] z).2.2.2.2

private theorem polyRunFrames {test : Bits → Bool} (ht : IsPolyTime test) :
    IsPolyTime (runFrames test) := by
  have hf := polyField true false
  have hr := polyField false true
  have hz : IsPolyTime (fun s : Bits => (firstField s, firstField (restFields s),
      firstField (restFields (restFields s)), restFields (restFields (restFields s)),
      ([] : Bits))) :=
    polyPair hf (polyPair (hr.comp hf)
      (polyPair (hr.comp (hr.comp hf)) (polyPair (hr.comp (hr.comp hr)) (polyConst []))))
  have hproj : IsPolyTime (fun z : FoldState => z.2.2.2.2) := by
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    apply polyFromRaw (hr.comp (hr.comp (hr.comp (hr.comp hu))))
    rintro ⟨a, b, c, d, e⟩
    change unframeBits (restFields (restFields (restFields (restFields
      (put (bitEncode a) (put (bitEncode b) (put (bitEncode c)
        (put (bitEncode d) (bitEncode e))))))))) = e
    simp [unframeBits_encode]
  exact (hz.comp ((polyFoldStep ht).iterate 3 (foldStep_growth test))).comp hproj

private def frames (xs : List Bits) : Bits := xs.flatMap delimit

@[simp]
private theorem frames_cons (x : Bits) (xs : List Bits) :
    frames (x :: xs) = put x (frames xs) := rfl

private theorem frames_length (xs : List Bits) :
    (frames xs).length = 2 * (xs.map List.length).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [frames_cons, put, List.length_append, length_delimit, ih, List.map_cons,
      List.sum_cons, List.length_cons]
    omega

private theorem frames_parse {s : Bits} {xs : List Bits} :
    undelimitBlocks s = some xs ↔ s = frames xs := by
  constructor
  · unfold undelimitBlocks
    generalize s.length = n
    induction n generalizing s xs with
    | zero =>
      cases s with
      | nil =>
        intro h
        have : xs = [] := (Option.some.inj h).symm
        subst xs
        rfl
      | cons b s => simp [undelimitBlocksAux]
    | succ n ih =>
      cases s with
      | nil =>
        intro h
        have : xs = [] := (Option.some.inj h).symm
        subst xs
        rfl
      | cons b s =>
        simp only [undelimitBlocksAux]
        cases h : undelimit (b :: s) with
        | none => simp
        | some pair =>
          obtain ⟨x, r⟩ := pair
          change (undelimitBlocksAux n r).map (x :: ·) = some xs → _
          cases hls : undelimitBlocksAux n r with
          | none => simp
          | some ls =>
            intro hxs
            have he : x :: ls = xs := Option.some.inj hxs
            subst xs
            rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h, ih hls, frames_cons, put]
  · rintro rfl
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [frames_cons, put, Cslib.Complexity.PolynomialEncoding.blocks_delimit, ih]
      rfl

private def results (test : Bits → Bool) (a : Bits) : List Bits → Bits → Bits → Bits
  | [], _, _ => []
  | s :: ss, u, v =>
    test (put a (put s (put (firstField u) (firstField v)))) ::
      results test a ss (restFields u) (restFields v)

private theorem foldStep_results (test : Bits → Bool) (a : Bits)
    (ss : List Bits) (u v out : Bits) (n : ℕ) (hn : ss.length ≤ n) :
    ((foldStep test)^[n] (a, frames ss, u, v, out)).2.2.2.2 =
      out ++ results test a ss u v := by
  induction n generalizing ss u v out with
  | zero =>
    have hs : ss = [] := List.length_eq_zero_iff.mp (by omega)
    subst ss
    simp [results]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases ss with
    | nil =>
      have hn : restFields ([] : Bits) = [] := rfl
      simpa [foldStep, frames, results, hn] using
        ih [] (restFields u) (restFields v) out (by simp)
    | cons s ss =>
      have hnil : (put s (frames ss)).isEmpty = false := by cases s <;> rfl
      simp only [frames_cons, foldStep, first_put, rest_put, hnil, Bool.false_eq_true, ↓reduceIte]
      rw [ih ss _ _ _ (by simpa using hn)]
      simp [results]

private theorem runFrames_eq (test : Bits → Bool) (a : Bits) (ss : List Bits) (u v : Bits) :
    runFrames test (put a (put (frames ss) (put u v))) = results test a ss u v := by
  simp only [runFrames, first_put, rest_put]
  rw [foldStep_results]
  · rfl
  · have hlen : (bitEncode (a, frames ss, u, v, ([] : Bits))).length ≥ (frames ss).length := by
      change (frames ss).length ≤ (put (bitEncode a) (put (bitEncode (frames ss))
        (put (bitEncode u) (put (bitEncode v) (bitEncode ([] : Bits)))))).length
      simp only [put, List.length_append, length_delimit, encode_bits_length]
      omega
    rw [frames_length] at hlen
    omega

private theorem results_const (test : Bits → Bool) (a u v : Bits)
    (f : Bits → Bool) (h : ∀ s u v, test (put a (put s (put u v))) = f s) (ss : List Bits) :
    results test a ss u v = ss.map f := by
  induction ss generalizing u v with
  | nil => rfl
  | cons s ss ih => simp [results, h, ih]

end Verifier

section Protocol

open Polynomial
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.ZipXor
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

private abbrev Trial := Bits × Bits × Bits → Bool

private def trialTest (q : Polynomial ℕ) (R : Trial) (s : Bits) : Bool :=
  let x := firstField s
  let u := firstField (restFields s)
  let v := firstField (restFields (restFields s))
  let w := restFields (restFields (restFields s))
  decide (w.length ≤ q.eval x.length) && R (x, List.zipWith Bool.xor u v, w)

private theorem polyTrialTest (q : Polynomial ℕ) {R : Trial} (hR : IsPolyTime R) :
    IsPolyTime (trialTest q R) := by
  have hx := polyField true false
  have hr := polyField false true
  have hu := hr.comp hx
  have hv := hr.comp hu
  have hw := hr.comp (hr.comp hr)
  have hxor := (polyPair hu hv).comp isPolyTime_zipWith_xor
  have htest := (polyPair hx (polyPair hxor hw)).comp hR
  have hle := polyLe hw (hx.comp (polySize q))
  unfold trialTest
  exact IsPolyTime.combine Bool.and
    (by simpa only [Function.comp_def, List.length_replicate] using hle) htest

private def majority (xs : Bits) : Bool := decide (xs.count false < xs.count true)

private theorem polyMajority : IsPolyTime majority := by
  let step (b : Bool) (_ : Unit) (a : Bool) : Unit × Bits :=
    ((), if a = b then [false] else [])
  have len (b : Bool) (s : Bits) :
      (scan (step b) (fun _ => []) () s).length = s.count b := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      by_cases h : a = b <;> simp [scan, step, h, ih]
  have h := polyLe (polyAppend (polyScan (step false) (fun _ => []) ()) (polyConst [false]))
    (polyScan (step true) (fun _ => []) ())
  change IsPolyTime (fun s : Bits => decide (s.count false < s.count true))
  simpa only [List.length_append, List.length_singleton, len, Nat.succ_le_iff] using h

private def shapeResults (test : Bits → Bool) (s : Bits) : Bits :=
  runFrames (fun h => test (put (firstField h) (firstField (restFields h))))
    (put (firstField s) (put (restFields s) (put [] [])))

private def shape (n : Polynomial ℕ) (test : Bits → Bool) (s : Bits) : Bool :=
  (undelimitBlocks (restFields s)).isSome &&
    (decide ((shapeResults test s).length = n.eval (firstField s).length) &&
      (shapeResults test s).all id)

private theorem polyShape (n : Polynomial ℕ) {test : Bits → Bool} (ht : IsPolyTime test) :
    IsPolyTime (shape n test) := by
  have hf := polyField true false
  have hr := polyField false true
  have hrun : IsPolyTime (shapeResults test) :=
    (polyPut hf (polyPut hr (polyConst (put [] [])))).comp
      (polyRunFrames ((polyPut hf (hr.comp hf)).comp ht))
  have hsz := polyEq hrun (hf.comp (polySize n))
  have hgood := hrun.comp polyAll
  unfold shape
  exact IsPolyTime.combine Bool.and (hr.comp polyUndelimitBlocksIsSome)
    (IsPolyTime.combine Bool.and
      (by simpa only [Function.comp_def, List.length_replicate] using hsz) hgood)

private theorem shape_iff (n : Polynomial ℕ) (test : Bits → Bool) (x s : Bits) :
    shape n test (put x s) = true ↔
      ∃ xs : Fin (n.eval x.length) → Bits,
        s = frames (List.ofFn xs) ∧ ∀ i, test (put x (xs i)) = true := by
  have he (xs : List Bits) :
      shapeResults test (put x (frames xs)) = xs.map (fun u => test (put x u)) := by
    simp only [shapeResults, first_put, rest_put, runFrames_eq]
    exact results_const _ _ _ _ _ (by simp) _
  constructor
  · intro h
    simp only [shape, rest_put, first_put, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨xs, hs⟩ := Option.isSome_iff_exists.mp h.1
    have hs' := frames_parse.mp hs
    have hl : xs.length = n.eval x.length := by simpa [hs', he] using h.2.1
    let f (i : Fin (n.eval x.length)) := xs[i.val]'(by rw [hl]; exact i.isLt)
    have hxs : List.ofFn f = xs := by
      apply List.ext_getElem
      · simp [hl]
      · intro i hi hj
        simp [f]
    refine ⟨f, hs'.trans (congrArg frames hxs.symm), fun i => ?_⟩
    have ha : ∀ y ∈ xs, test (put x y) = true := by
      simpa [hs', he, List.all_eq_true] using h.2.2
    exact ha _ (List.getElem_mem _)
  · rintro ⟨xs, rfl, hx⟩
    simp only [shape, rest_put, first_put, he, List.length_map, List.length_ofFn, decide_true,
      Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [frames_parse.mpr rfl]
      rfl
    · simpa [List.all_eq_true] using hx

private noncomputable def repetitionPoly (p : Polynomial ℕ) : Polynomial ℕ := C 192 * (p + 1)

private noncomputable def shiftPoly (p : Polynomial ℕ) : Polynomial ℕ := repetitionPoly p * p + 1

@[simp]
private theorem eval_repetitionPoly (p : Polynomial ℕ) (n : ℕ) :
    (repetitionPoly p).eval n = repetitions (p.eval n) := by
  simp [repetitionPoly, repetitions, ← Nat.mul_assoc]

@[simp]
private theorem eval_shiftPoly (p : Polynomial ℕ) (n : ℕ) :
    (shiftPoly p).eval n = shiftCount (p.eval n) := by
  simp [shiftPoly, shiftCount]

private noncomputable def tapeShape (p : Polynomial ℕ) : Bits → Bool :=
  shape (repetitionPoly p)
    (fun s => decide ((restFields s).length = p.eval (firstField s).length))

private theorem polyTapeShape (p : Polynomial ℕ) : IsPolyTime (tapeShape p) :=
  polyShape _ (by
    simpa only [Function.comp_def, List.length_replicate] using
      (polyEq (polyField false true) ((polyField true false).comp (polySize p))))

private def tapeWord {m t : ℕ} (r : Tape m t) : Bits :=
  frames (List.ofFn fun i => List.ofFn (r i))

private theorem tapeShape_iff (p : Polynomial ℕ) (x s : Bits) :
    tapeShape p (put x s) = true ↔
      ∃ r : Tape (p.eval x.length) (repetitions (p.eval x.length)), s = tapeWord r := by
  rw [tapeShape, shape_iff]
  rw [eval_repetitionPoly]
  simp only [first_put, rest_put, decide_eq_true_eq]
  constructor
  · rintro ⟨xs, rfl, hx⟩
    let r (i : Fin (repetitions (p.eval x.length))) (j : Fin (p.eval x.length)) :=
      (xs i)[j.val]'(by rw [hx i]; exact j.isLt)
    refine ⟨r, congrArg frames ?_⟩
    apply congrArg List.ofFn
    funext i
    apply List.ext_getElem
    · simp [hx]
    · intro j hj hj'
      simp [r]
  · rintro ⟨r, rfl⟩
    exact ⟨fun i => List.ofFn (r i), rfl, fun _ => List.length_ofFn⟩

private noncomputable def challengeShape (p : Polynomial ℕ) : Bits → Bool :=
  shape (shiftPoly p) (tapeShape p)

private theorem challengeShape_iff (p : Polynomial ℕ) (x s : Bits) :
    challengeShape p (put x s) = true ↔
      ∃ shifts : Fin (shiftCount (p.eval x.length)) →
          Tape (p.eval x.length) (repetitions (p.eval x.length)),
        s = frames (List.ofFn fun i => tapeWord (shifts i)) := by
  classical
  rw [challengeShape, shape_iff]
  rw [eval_shiftPoly]
  simp only [tapeShape_iff]
  constructor
  · rintro ⟨xs, rfl, hx⟩
    choose shifts hs using hx
    exact ⟨shifts, congrArg frames (congrArg List.ofFn (funext hs))⟩
  · rintro ⟨shifts, rfl⟩
    exact ⟨fun i => tapeWord (shifts i), rfl, fun i => ⟨shifts i, rfl⟩⟩

private def rowTest (q : Polynomial ℕ) (R : Trial) (s : Bits) : Bool :=
  let a := firstField s
  let shift := firstField (restFields s)
  let replies := firstField (restFields (restFields s))
  majority (runFrames (trialTest q R) (put (firstField a)
    (put shift (put (restFields a) replies))))

private theorem polyRowTest (q : Polynomial ℕ) {R : Trial} (hR : IsPolyTime R) :
    IsPolyTime (rowTest q R) := by
  have hf := polyField true false
  have hr := polyField false true
  exact ((polyPut (hf.comp hf) (polyPut (hr.comp hf)
    (polyPut (hf.comp hr) (hr.comp (hr.comp hf))))).comp
    (polyRunFrames (polyTrialTest q hR))).comp polyMajority

private noncomputable def checkGame (p q : Polynomial ℕ) (R : Trial) (s : Bits) : Bool :=
  let x := firstField s
  let shifts := firstField (restFields s)
  let reply := restFields (restFields s)
  let seed := firstField reply
  let rows := restFields reply
  !challengeShape p (put x shifts) ||
    (tapeShape p (put x seed) &&
      (runFrames (rowTest q R) (put (put x seed) (put shifts (put rows [])))).all id)

private theorem polyCheckGame (p q : Polynomial ℕ) {R : Trial} (hR : IsPolyTime R) :
    IsPolyTime (checkGame p q R) := by
  have hx := polyField true false
  have hr := polyField false true
  have hs := hr.comp hx
  have hv := hr.comp hr
  have hd := hv.comp hx
  have hj := hv.comp hr
  have hvalid := polyNotOf ((polyPut hx hs).comp (polyShape (shiftPoly p) (polyTapeShape p)))
  have hseed := (polyPut hx hd).comp (polyTapeShape p)
  have hrows := ((polyPut (polyPut hx hd) (polyPut hs (polyPut hj (polyConst [])))).comp
    (polyRunFrames (polyRowTest q hR))).comp polyAll
  exact IsPolyTime.combine Bool.or hvalid (IsPolyTime.combine Bool.and hseed hrows)

private noncomputable def game (p q : Polynomial ℕ) (R : Trial) (a : Bits × List Bits) : Bool :=
  checkGame p q R (put a.1 (put (a.2.headD []) (a.2.tail.headD [])))

private theorem polyGame (p q : Polynomial ℕ) {R : Trial} (hR : IsPolyTime R) :
    IsPolyTime (game p q R) := by
  have hf := polyField true false
  have hr := polyField false true
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  apply polyFromRaw ((polyPut (hf.comp hu) (polyPut (hr.comp (hf.comp hu))
    (hr.comp (hr.comp (hf.comp hu))))).comp (polyCheckGame p q hR))
  have head (xs : List Bits) : unframeBits (firstField (bitEncode xs)) = xs.headD [] := by
    cases xs with
    | nil => rfl
    | cons a as =>
      change unframeBits (firstField (put (bitEncode a) (bitEncode as))) = a
      rw [first_put, unframeBits_encode]
  have tail (xs : List Bits) : restFields (bitEncode xs) = bitEncode xs.tail := by
    cases xs with
    | nil => rfl
    | cons a as => exact rest_put (bitEncode a) (bitEncode as)
  rintro ⟨x, xs⟩
  let s := put (bitEncode x) (bitEncode xs)
  change checkGame p q R (put (unframeBits (firstField s))
    (put (unframeBits (firstField (restFields s)))
      (unframeBits (firstField (restFields (restFields s)))))) =
        checkGame p q R (put x (put (xs.headD []) (xs.tail.headD [])))
  simp [s, head, tail, unframeBits_encode]

end Protocol

section Correctness

open Polynomial MetaMathlibExt.BitstringEncoding

private def fieldAt : ℕ → Bits → Bits
  | 0, s => firstField s
  | i + 1, s => fieldAt i (restFields s)

private theorem fieldAt_ofFn {n : ℕ} (xs : Fin n → Bits) (i : Fin n) :
    fieldAt i.val (frames (List.ofFn xs)) = xs i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, frames_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fieldAt]
    · simpa [fieldAt] using ih (fun j => xs j.succ) j

private theorem results_ofFn {n : ℕ} (test : Bits → Bool) (a : Bits) (ss : Fin n → Bits)
    (u v : Bits) :
    results test a (List.ofFn ss) u v =
      List.ofFn fun i => test (put a (put (ss i) (put (fieldAt i.val u) (fieldAt i.val v)))) := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, results, ih]
    rfl

private theorem xor_ofFn {n : ℕ} (u v : Fin n → Bool) :
    List.zipWith Bool.xor (List.ofFn u) (List.ofFn v) =
      List.ofFn (fun i => Bool.xor (u i) (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, ih]

private def accepts (q : Polynomial ℕ) (R : Trial) (x : Bits) {m : ℕ}
    (r : Fin m → Bool) : Prop :=
  ∃ w : Bits, w.length ≤ q.eval x.length ∧ R (x, List.ofFn r, w) = true

open Classical in
private noncomputable def acceptanceBit (q : Polynomial ℕ) (R : Trial) (x : Bits) {m : ℕ}
    (r : Fin m → Bool) : Bool := decide (accepts q R x r)

@[simp]
private theorem acceptanceBit_iff {q : Polynomial ℕ} {R : Trial} {x : Bits}
    {m : ℕ} {r : Fin m → Bool} :
    acceptanceBit q R x r = true ↔ accepts q R x r := by
  simp [acceptanceBit]

private def replyWord (q : Polynomial ℕ) (R : Trial) (x : Bits) {m : ℕ}
    (r : Fin m → Bool) (w : Bits) : Bool :=
  decide (w.length ≤ q.eval x.length) && R (x, List.ofFn r, w)

private theorem rowTest_eq (q : Polynomial ℕ) (R : Trial) (x : Bits)
    {m t : ℕ} (shift seed : Tape m t) (row z : Bits) :
    rowTest q R (put (put x (tapeWord seed)) (put (tapeWord shift) (put row z))) =
      majority (List.ofFn fun i =>
        replyWord q R x (translate shift seed i) (fieldAt i.val row)) := by
  simp only [rowTest, first_put, rest_put, tapeWord, runFrames_eq, results_ofFn, fieldAt_ofFn,
    trialTest, xor_ofFn, replyWord]
  rfl

private theorem majority_iff {n : ℕ} (f : Fin n → Bool) :
    majority (List.ofFn f) = true ↔ n < 2 * votes id f := by
  have ht : (List.ofFn f).count true = votes id f := by simp [votes]
  have hf : (List.ofFn f).count false = votes (!·) f := by
    simp [votes]
  have hv := votes_complement id f
  simp only [majority, decide_eq_true_eq, hf, ht, id_eq] at *
  omega

private theorem majorityThreshold (m v : ℕ) :
    repetitions m < 2 * v ↔ 6 * (16 * (m + 1)) < v := by
  unfold repetitions
  omega

private theorem votes_mono {α β : Type} {n : ℕ} (f : α → Bool) (g : β → Bool)
    (r : Fin n → α) (s : Fin n → β) (h : ∀ i, f (r i) = true → g (s i) = true) :
    votes f r ≤ votes g s := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩

private theorem rows_iff (q : Polynomial ℕ) (R : Trial) (x : Bits)
    {m t k : ℕ} (seed : Tape m t) (shifts : Fin k → Tape m t) (rows : Bits) :
    (runFrames (rowTest q R) (put (put x (tapeWord seed))
      (put (frames (List.ofFn fun i => tapeWord (shifts i))) (put rows [])))).all id = true ↔
      ∀ i, majority (List.ofFn fun j => replyWord q R x (translate (shifts i) seed j)
        (fieldAt j.val (fieldAt i.val rows))) = true := by
  simp [runFrames_eq, results_ofFn, rowTest_eq, List.all_eq_true]

private noncomputable def tapeLength (p : Polynomial ℕ) : Polynomial ℕ :=
  (C 2 * p + 1) * repetitionPoly p

private noncomputable def replyLength (p q : Polynomial ℕ) : Polynomial ℕ :=
  C 2 * tapeLength p + 1 + (C 2 * ((C 2 * q + 1) * repetitionPoly p) + 1) * shiftPoly p

private noncomputable def gameBound (p q : Polynomial ℕ) : Polynomial ℕ :=
  (C 2 * tapeLength p + 1) * shiftPoly p + replyLength p q

private theorem length_frames_ofFn_le {n B : ℕ} (xs : Fin n → Bits)
    (h : ∀ i, (xs i).length ≤ B) : (frames (List.ofFn xs)).length ≤ (2 * B + 1) * n := by
  induction n with
  | zero => simp [frames]
  | succ n ih =>
    rw [List.ofFn_succ, frames_cons]
    simp only [put, List.length_append, length_delimit, Nat.mul_succ]
    have ht := ih (fun i => xs i.succ) (fun i => h i.succ)
    have hh := h 0
    omega

private theorem length_tapeWord {m t : ℕ} (r : Tape m t) :
    (tapeWord r).length = (2 * m + 1) * t := by
  rw [tapeWord, frames_length, List.length_ofFn, List.map_ofFn]
  simp only [Function.comp_def, List.length_ofFn, List.ofFn_const, List.sum_replicate_nat]
  ring

private theorem length_challenge_le (p q : Polynomial ℕ) (x : Bits)
    (shifts : Fin (shiftCount (p.eval x.length)) →
      Tape (p.eval x.length) (repetitions (p.eval x.length))) :
    (frames (List.ofFn fun i => tapeWord (shifts i))).length ≤ (gameBound p q).eval x.length := by
  have h := length_frames_ofFn_le (fun i => tapeWord (shifts i))
    (B := (tapeLength p).eval x.length) (fun i => by simp [length_tapeWord, tapeLength])
  apply h.trans
  simp [gameBound]

private theorem length_reply_le (p q : Polynomial ℕ) (x : Bits)
    (seed : Tape (p.eval x.length) (repetitions (p.eval x.length)))
    (ws : Fin (shiftCount (p.eval x.length)) → Fin (repetitions (p.eval x.length)) → Bits)
    (hw : ∀ i j, (ws i j).length ≤ q.eval x.length) :
    (put (tapeWord seed) (frames (List.ofFn fun i => frames (List.ofFn (ws i))))).length ≤
      (gameBound p q).eval x.length := by
  have hy := length_frames_ofFn_le (fun i => frames (List.ofFn (ws i)))
    (fun i => length_frames_ofFn_le (ws i) (hw i))
  calc
    _ ≤ (replyLength p q).eval x.length := by
      simp only [put, List.length_append, length_delimit, length_tapeWord, replyLength,
        tapeLength, eval_add, eval_mul, eval_C, eval_one, eval_repetitionPoly, eval_shiftPoly]
      exact Nat.add_le_add_left hy _
    _ ≤ _ := by simp [gameBound]

private theorem verify_yes (p q : Polynomial ℕ) (R : Trial) (x : Bits)
    (hx : 2 * 2 ^ (p.eval x.length) ≤
      3 * {r : Fin (p.eval x.length) → Bool | accepts q R x r}.ncard) (u : Bits) :
    ∃ v : Bits, v.length ≤ (gameBound p q).eval x.length ∧ game p q R (x, [u, v]) = true := by
  classical
  cases hc : challengeShape p (put x u) with
  | false =>
    refine ⟨[], Nat.zero_le _, ?_⟩
    simp [game, checkGame, hc]
  | true =>
    obtain ⟨shifts, rfl⟩ := (challengeShape_iff p x u).mp hc
    let m := p.eval x.length
    let test : (Fin m → Bool) → Bool := acceptanceBit q R x
    have hh : 2 * 2 ^ m ≤ 3 * {r | test r = true}.ncard := by simpa [test] using hx
    obtain ⟨seed, hseed⟩ := (amplified_intersections test).1 hh shifts
    let rs i j := translate (shifts i) seed j
    let ws (i : Fin (shiftCount m)) (j : Fin (repetitions m)) : Bits :=
      if h : accepts q R x (rs i j) then h.choose else []
    have hw (i j) : (ws i j).length ≤ q.eval x.length := by
      by_cases h : accepts q R x (rs i j)
      · simpa only [ws, dite_eq_left h] using h.choose_spec.1
      · simp [ws, h]
    have hrow (i : Fin (shiftCount m)) :
        majority (List.ofFn fun j => replyWord q R x (rs i j) (ws i j)) = true := by
      let f (j : Fin (repetitions m)) := replyWord q R x (rs i j) (ws i j)
      apply (majority_iff f).mpr
      have hv : votes test (translate (shifts i) seed) ≤ votes id f :=
        votes_mono test id (translate (shifts i) seed) f (fun j hj => by
          have ha : accepts q R x (rs i j) := acceptanceBit_iff.mp hj
          simp [f, replyWord, ws, dite_eq_left ha, ha.choose_spec.1, ha.choose_spec.2])
      have hseed' : 6 * (16 * (m + 1)) < votes test (translate (shifts i) seed) := hseed i
      exact (majorityThreshold m _).mpr (hseed'.trans_le hv)
    let rows := frames (List.ofFn fun i => frames (List.ofFn (ws i)))
    refine ⟨put (tapeWord seed) rows, length_reply_le p q x seed ws hw, ?_⟩
    have hs := (tapeShape_iff p x (tapeWord seed)).mpr ⟨seed, rfl⟩
    simp only [game, List.headD_cons, List.tail_cons, checkGame, first_put, rest_put, hc,
      Bool.not_true, Bool.false_or, hs, Bool.true_and, rows_iff]
    simpa only [rows, fieldAt_ofFn, rs] using hrow

private theorem verify_no (p q : Polynomial ℕ) (R : Trial) (x : Bits)
    (hx : 3 * {r : Fin (p.eval x.length) → Bool | accepts q R x r}.ncard ≤
      2 ^ (p.eval x.length)) :
    ∃ u : Bits, u.length ≤ (gameBound p q).eval x.length ∧
      ∀ v : Bits, game p q R (x, [u, v]) ≠ true := by
  let m := p.eval x.length
  let test : (Fin m → Bool) → Bool := acceptanceBit q R x
  have hh : 3 * {r | test r = true}.ncard ≤ 2 ^ m := by simpa [test] using hx
  obtain ⟨shifts, hshifts⟩ := (amplified_intersections test).2 hh
  let u := frames (List.ofFn fun i => tapeWord (shifts i))
  refine ⟨u, length_challenge_le p q x shifts, fun v hv => ?_⟩
  have hc := (challengeShape_iff p x u).mpr ⟨shifts, rfl⟩
  simp only [game, List.headD_cons, List.tail_cons, checkGame, first_put, rest_put, hc,
    Bool.not_true, Bool.false_or, Bool.and_eq_true] at hv
  obtain ⟨seed, hs⟩ := (tapeShape_iff p x (firstField v)).mp hv.1
  have hrows := hv.2
  rw [hs, rows_iff] at hrows
  apply hshifts seed
  intro i
  let f (j : Fin (repetitions m)) := replyWord q R x (translate (shifts i) seed j)
    (fieldAt j.val (fieldAt i.val (restFields v)))
  have hrow := (majority_iff f).mp (hrows i)
  have hle : votes id f ≤ votes test (translate (shifts i) seed) :=
    votes_mono id test f (translate (shifts i) seed) (fun j hj => by
      apply acceptanceBit_iff.mpr
      refine ⟨fieldAt j.val (fieldAt i.val (restFields v)), ?_⟩
      simpa only [id_eq, f, replyWord, Bool.and_eq_true, decide_eq_true_eq] using hj)
  change 6 * (16 * (m + 1)) < votes test (translate (shifts i) seed)
  exact ((majorityThreshold m _).mp hrow).trans_le hle

end Correctness

/-- **AM is contained in $\Pi_2^p$ (Babai).** Every decision problem in the Arthur–Merlin class
$\mathsf{AM}$ lies in $\Pi_2^p$, the second universal level of the polynomial hierarchy.

Source: L. Babai, "Trading group theory for
randomness", Proceedings of the Seventeenth Annual ACM Symposium on Theory of Computing
(STOC 1985), 421-429; see also O. Goldreich and D. Zuckerman and the set lower-bound
protocol of Goldwasser-Sipser. -/
public theorem am_subset_pi2 :
    AM ⊆ PiK 2 := by
  intro L hL
  obtain ⟨p, q, R, hR, h⟩ := hL
  refine ⟨gameBound p q, game p q R, polyGame p q hR, ?_⟩
  intro x
  change L x = true ↔ ∀ u : Bits, u.length ≤ (gameBound p q).eval x.length →
    ∃ v : Bits, v.length ≤ (gameBound p q).eval x.length ∧ game p q R (x, [u, v]) = true
  constructor
  · intro hx u _
    exact verify_yes p q R x ((h x).1 hx) u
  · intro hx
    cases hl : L x with
    | false =>
      obtain ⟨u, hu, hn⟩ := verify_no p q R x ((h x).2 hl)
      obtain ⟨v, _, hv⟩ := hx u hu
      exact (hn v hv).elim
    | true => rfl

end MetaMathlibExt.Complexity.KeyTheorems.AMSubsetPi2
