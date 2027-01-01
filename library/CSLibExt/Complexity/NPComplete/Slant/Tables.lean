/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith

/-!
# Raw polynomial-time maps on tables

Closure of raw polynomial-time maps (`Cslib.Complexity.PolynomialEncoding.PolyRaw`) under looking up
an entry of a list, conjunctions over a list, comparisons of numbers, and remainders by a constant.

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Slant.Tables

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding

variable {α β δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding δ]

/-- **Entries of a list.** If a map `l` to lists and a map `n` to natural numbers are raw
polynomial-time, then so is the map sending `a` to the entry of `l a` at position `n a`, with a
fixed value when there is none.

Source: derived here. -/
theorem polyRaw_getD {l : α → List β} {n : α → ℕ} (hl : PolyRaw l) (hn : PolyRaw n) (d : β) :
    PolyRaw fun a => (l a).getD (n a) d := by
  have hfold := PolyRaw.foldl (γ := β) (α := β) (f := fun p => p.2) PolyRaw.snd Polynomial.X
    (fun c l => by
      rw [Polynomial.eval_X]
      induction l generalizing c with
      | nil =>
        simp only [List.foldl_nil, PolyRaw.encode_pair, List.length_append, length_delimit]
        omega
      | cons a l ih =>
        have := ih a
        simp only [List.foldl_cons, PolyRaw.encode_pair, PolyRaw.encode_cons, List.length_append,
          length_delimit] at this ⊢
        omega)
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.const d)
    (PolyRaw.comp (PolyRaw.pair hl hn) PolyRaw.dropTakeOne)) hfold).congr fun a => ?_
  dsimp only
  rcases Nat.lt_or_ge (n a) (l a).length with h | h
  · rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]
    rfl
  · rw [List.drop_eq_nil_of_le h, List.getD_eq_default _ _ h]
    rfl

/-- **Conjunctions over a list.** If a map `l` to lists and a test `p` of pairs are raw
polynomial-time, then so is the test whether `p` holds of `a` and every element of `l a`.

Source: derived here. -/
theorem polyRaw_all {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have hfold := PolyRaw.foldl (PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun (_ : Bool) (_ : List Bool) => by simp [PolyRaw.encode_bool])
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.const true) (PolyRaw.listMap hl hp)) hfold).congr
    fun a => ?_
  have key (l : List δ) (c : Bool) :
      (l.map (p a)).foldl (fun c b => c && b) c = (c && l.all (p a)) := by
    induction l generalizing c with
    | nil => simp
    | cons d l ih => simp [ih, Bool.and_assoc]
  simpa using key (l a) true

variable {f g : α → ℕ}

/-- **Strict comparison.** For raw polynomial-time maps `f` and `g` to natural numbers, the test
`f a < g a` is raw polynomial-time.

Source: derived here. -/
theorem polyRaw_lt (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => decide (f a < g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt

/-- **Equality of numbers.** For raw polynomial-time maps `f` and `g` to natural numbers, the test
`f a = g a` is raw polynomial-time.

Source: derived here. -/
theorem polyRaw_eq (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => decide (f a = g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq

/-- **Remainders by a constant.** The map `a ↦ f a % m`, which is `f a` when `m = 0`, is raw
polynomial-time when `f` is.

Source: derived here. -/
theorem polyRaw_mod (hf : PolyRaw f) (m : ℕ) : PolyRaw fun a => f a % m :=
  PolyRaw.comp (PolyRaw.pair hf (PolyRaw.const m)) BinaryNatArith.natMod_raw

end MetaMathlibExt.Complexity.NPComplete.Slant.Tables
