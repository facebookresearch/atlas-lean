/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerProofLength.Internal.Checker
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.IntervalCases

/-!
# The checker runs in polynomial time

If the axioms are recognized in polynomial time, then `accepts` is computed in polynomial time.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerProofLength.Internal

open MetaMathlibExt MetaMathlibExt.BitstringEncoding Computability
open Cslib.Logic.FischerRabinWanted
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.PolyRaw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-! ### Binary codes of numbers -/

theorem digits_eq (n : ℕ) : (Nat.toDigits 2 n).map (· == '1') =
    if n = 0 then [false] else (encodeNat n).reverse := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by norm_num)]
    by_cases h : n < 2
    · interval_cases n
      · simp
      · rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons one_ne_zero]
        simp [show encodeNat 0 = [] from rfl]
    · rw [ite_eq_right h, List.map_append, ih (n / 2) (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (n := n) (by omega),
        List.reverse_cons]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2]

@[fun_prop]
private theorem encNat_comp {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => encNat (f a) := by
  have h1 : PolyRaw fun n : ℕ => encodeNat n :=
    of_nat MetaMathlibExt.ComplexityTheory.PolyTime.natBits
  have h2 : PolyRaw fun n : ℕ => if n = 0 then [false] else (encodeNat n).reverse := by
    have h3 : PolyRaw fun n : ℕ => (encodeNat n).reverse := comp h1 reverse
    fun_prop
  have h4 : PolyRaw fun u : List Bool => u.map fun _ => true := by fun_prop
  refine comp (g := fun n => encNat n) hf (((append (append (comp h2 h4) (const [false])) h2)).congr
    fun n => ?_)
  simp only [encNat, digits_eq, List.map_const']

/-! ### Symbols and lists of symbols -/

@[fun_prop]
private theorem bits_comp {f : α → Tok} (hf : PolyRaw f) : PolyRaw fun a => bits (f a) := by
  unfold bits
  fun_prop

private theorem polyRaw_step :
    PolyRaw fun p : List Tok × List (ℕ × ℕ) × Tok => step p.2.2 p.2.1 := by
  unfold step side arity child own
  fun_prop

private theorem length_step (t : Tok) (S : List (ℕ × ℕ)) :
    (bitEncode (step t S)).length ≤ (bitEncode S).length + (2 * (bitEncode t).length + 1) := by
  have h1 : (bitEncode (S.drop (arity t))).length ≤ (bitEncode S).length := by
    conv_rhs => rw [← List.take_append_drop (arity t) S, encode_append, List.length_append]
    omega
  have h2 : (bitEncode (1 : ℕ)).length = 1 := by
    rw [encode_nat, MetaMathlibExt.TM2Recursive.encodeNat_eq_cons one_ne_zero]
    rfl
  have h3 : (bitEncode (own t)).length ≤ (bitEncode t).length := by
    obtain ⟨g, a, c, b⟩ := t
    simp only [own, length_encode_prod]
    split_ifs with h
    · omega
    · have := length_encode_nat_mono (show 2 ≤ g by omega)
      omega
  unfold step
  split_ifs
  · rw [encode_cons, List.length_append, length_delimit]
    omega
  · have h4 : (bitEncode ((0, 0) : ℕ × ℕ)).length = 1 := rfl
    have h5 : 1 ≤ (bitEncode t).length := by rw [length_encode_prod]; omega
    rw [encode_cons, List.length_append, length_delimit]
    omega

private theorem polyRaw_parse : PolyRaw parse :=
  (foldl_delimit (c := fun _ : List Tok => ([] : List (ℕ × ℕ))) (l := fun u => u.reverse)
    (f := fun p => step p.2.2 p.2.1) nil reverse polyRaw_step
      fun _ S t => length_step t S).congr fun _ => List.foldl_reverse

@[fun_prop]
private theorem wfT_comp (b : ℕ) {f : α → List Tok} (hf : PolyRaw f) :
    PolyRaw fun a => wfT b (f a) :=
  decide_eq (comp hf polyRaw_parse) (const _)

@[fun_prop]
private theorem wfF_comp (b : ℕ) {f : α → List Tok} (hf : PolyRaw f) :
    PolyRaw fun a => wfF b (f a) :=
  decide_eq (comp hf polyRaw_parse) (const _)

@[fun_prop]
private theorem inst_comp {f : α → List Tok} {g : α → Tok} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => inst (f a) (g a) := by
  unfold inst setDepth
  fun_prop

@[fun_prop]
private theorem fresh_comp {f : α → ℕ} {g : α → List Tok} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => fresh (f a) (g a) := by
  unfold fresh
  fun_prop

@[fun_prop]
private theorem frTok_comp (z o a : ℕ) {f : α → Tok} (hf : PolyRaw f) :
    PolyRaw fun x => frTok z o a (f x) := by
  unfold frTok
  fun_prop

@[fun_prop]
private theorem frBits_comp (z : ℕ) {f : α → Tok} (hf : PolyRaw f) :
    PolyRaw fun x => frBits z (f x) := by
  unfold frBits
  fun_prop

@[fun_prop]
private theorem isAt_comp [DecidableEq β] {l : α → List β} {i : α → ℕ} {b : α → β}
    (hl : PolyRaw l) (hi : PolyRaw i) (hb : PolyRaw b) :
    PolyRaw fun a => isAt (l a) (i a) (b a) := by
  unfold isAt
  fun_prop

/-! ### The checker -/

private theorem polyRaw_ok {f : List Bool → Bool} (hf : PolyRaw f) :
    PolyRaw fun p : List RawSeq × RawLine => ok f p.1 p.2 := by
  unfold ok okRule
  fun_prop

private theorem valid_eq (f : List Bool → Bool) (c' : List RawLine) : ∀ (c : List RawLine) (k : ℕ),
    c'.drop k = c → (c.zipIdx k).all (fun x => ok f ((c'.drop (x.2 + 1)).map Prod.fst) x.1) =
      valid f c
  | [], _, _ => rfl
  | l :: c, k, h => by
    have h1 : c'.drop (k + 1) = c := by rw [← List.drop_drop, h]; rfl
    rw [List.zipIdx_cons, List.all_cons, valid_eq f c' c (k + 1) h1, h1, valid]

theorem polyRaw_accepts {f : List Bool → Bool} (hf : PolyRaw f) (z o a : ℕ) :
    PolyRaw fun p : List RawLine × List Bool => accepts f z o a p.1 p.2 := by
  have h1 : PolyRaw fun p : (List RawLine × List Bool) × (RawLine × ℕ) =>
      ok f ((p.1.1.drop (p.2.2 + 1)).map Prod.fst) p.2.1 :=
    comp (f := fun p : (List RawLine × List Bool) × (RawLine × ℕ) =>
      ((p.1.1.drop (p.2.2 + 1)).map Prod.fst, p.2.1)) (by fun_prop) (polyRaw_ok hf)
  have h2 : PolyRaw fun p : List RawLine × List Bool => valid f p.1 :=
    (all_comp (l := fun p : List RawLine × List Bool => p.1.zipIdx)
      (p := fun p x => ok f ((p.1.drop (x.2 + 1)).map Prod.fst) x.1) (by fun_prop) h1).congr
        fun p => valid_eq f p.1 p.1 0 rfl
  unfold accepts
  fun_prop

end Cslib.Logic.PresburgerProofLength.Internal
