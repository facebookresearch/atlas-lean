/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Prefix_Free_Code_Combinators/Prefix_Free_Code_Combinators.thy` (Archive of Formal
Proofs, entry `Prefix_Free_Code_Combinators`,
https://www.isa-afp.org/entries/Prefix_Free_Code_Combinators.html):
Copyright (c) Emin Karayel. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Emin Karayel
-/

module

public import CSLibExt.Encoding.PrefixFree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Prefix-free codes for lists, functions and finite sets

Concatenating codewords element by element only works once the number of elements is known,
since a shorter list's concatenation can otherwise be a prefix of a longer one's. The
constructions here therefore start with a fixed-length list code and then pay for the length
explicitly: `listCode` writes the length in unary before the elements, through the
dependent product of `CSLibExt.Encoding.PrefixFree.Basic`. Its exact count shows the price
plainly, one bit per element plus one, on top of the elements themselves.

Functions and finite sets reduce to lists. A function that agrees with a given default
value outside a known list of inputs is determined by its values on that list, so it needs
no length prefix. A finite set of linearly ordered elements is determined by its sorted
list, and it inherits the list code's length prefix. In each case a missing element
codeword makes the whole codeword missing and the bit count `⊤`, which the exact `ℕ∞`
equations state without a side condition.

## Main definitions

* `encodeEach` and `fixedListCode`: element-by-element concatenation, restricted to one
  length.
* `listCode`: lists of any length, with a unary length prefix.
* `functionOnListCode`: functions determined by their values on a known list of inputs.
* `finsetCode`: finite sets, through their sorted list.

## Main results

* `IsEncoding.fixedListCode`, `IsEncoding.listCode`, `IsEncoding.functionOnListCode` and
  `IsEncoding.finsetCode`: each construction preserves prefix-freeness.
* `bitCount_listCode`, `bitCount_functionOnListCode` and `bitCount_finsetCode`: the exact
  cost of each, including the length prefix where there is one.
-/

@[expose] public section

namespace Cslib.Encoding.PrefixFree

variable {α β : Type*}

/-- The concatenation of the codewords of a list's elements, in order. The result is
missing as soon as one element has no codeword. On its own this doesn't in general give a
prefix-free code for lists, because it doesn't record where the list ends. -/
def encodeEach (e : PartialCode α) : List α → Option (List Bool)
  | [] => some []
  | x :: xs => Option.map₂ (· ++ ·) (e x) (encodeEach e xs)

/-- Lists of one known length, encoded element by element. Lists of other lengths get no
codeword. -/
def fixedListCode (e : PartialCode α) (n : ℕ) : PartialCode (List α) :=
  fun xs => if xs.length = n then encodeEach e xs else none

/-- The fixed-length code concatenates codewords at its length and has no codeword
elsewhere. -/
theorem fixedListCode_apply (e : PartialCode α) (n : ℕ) (xs : List α) :
    fixedListCode e n xs = if xs.length = n then encodeEach e xs else none := rfl

/-- Comparable element-by-element concatenations of lists of the same length come from the
same list. -/
theorem IsEncoding.eq_of_encodeEach_isPrefix {e : PartialCode α} (h : IsEncoding e) :
    ∀ {xs ys : List α} {w v : List Bool}, xs.length = ys.length →
      encodeEach e xs = some w → encodeEach e ys = some v → w <+: v → xs = ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys _ _ hlen _ _ _
      cases ys with
      | nil => rfl
      | cons y ys => simp at hlen
  | cons x xs ih =>
      intro ys w v hlen hx hy hp
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          obtain ⟨w₁, w₂, hw₁, hw₂, rfl⟩ := Option.map₂_eq_some_iff.mp hx
          obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := Option.map₂_eq_some_iff.mp hy
          rw [Option.mem_def] at hw₁ hw₂ hv₁ hv₂
          obtain ⟨rfl, hp₂⟩ := h.eq_of_append_isPrefix hw₁ hv₁ hp
          rw [ih hlen hw₂ hv₂ hp₂]

/-- The fixed-length list code over an encoding is an encoding. -/
theorem IsEncoding.fixedListCode {e : PartialCode α} (h : IsEncoding e) (n : ℕ) :
    IsEncoding (PrefixFree.fixedListCode e n) := by
  intro xs ys w v hx hy hp
  by_cases hxs : xs.length = n <;> by_cases hys : ys.length = n <;>
    simp only [fixedListCode_apply, hxs, hys, ↓reduceIte, reduceCtorEq] at hx hy
  exact h.eq_of_encodeEach_isPrefix (hxs.trans hys.symm) hx hy hp

/-- Element-by-element concatenation costs the sum of the element counts. -/
theorem bitCount_encodeEach (e : PartialCode α) (xs : List α) :
    bitCount (encodeEach e xs) = (xs.map fun x => bitCount (e x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeEach, ih]

/-- The fixed-length code costs the sum of the element counts at its length and `⊤`
elsewhere. -/
theorem bitCount_fixedListCode (e : PartialCode α) (n : ℕ) (xs : List α) :
    bitCount (fixedListCode e n xs) =
      if xs.length = n then (xs.map fun x => bitCount (e x)).sum else ⊤ := by
  by_cases h : xs.length = n <;> simp [fixedListCode_apply, h, bitCount_encodeEach]

/-- Lists of any length: the length in unary, then the elements. The dependent product
does the work, since the length that the unary prefix records is what selects the
fixed-length code for the rest. -/
def listCode (e : PartialCode α) : PartialCode (List α) :=
  comp (dependentProd unaryNatCode fun n => fixedListCode e n) fun xs => (xs.length, xs)

/-- The list code over an encoding is an encoding. -/
theorem IsEncoding.listCode {e : PartialCode α} (h : IsEncoding e) :
    IsEncoding (PrefixFree.listCode e) :=
  (isEncoding_unaryNatCode.dependentProd fun n _ => h.fixedListCode n).comp_of_injective
    fun _ _ hxy => congrArg Prod.snd hxy

/-- A list costs its length plus one for the unary prefix, plus the element counts. The
count is `⊤` exactly when some element has no codeword. -/
theorem bitCount_listCode (e : PartialCode α) (xs : List α) :
    bitCount (listCode e xs) = xs.length + 1 + (xs.map fun x => bitCount (e x)).sum := by
  simp [listCode, bitCount_fixedListCode]

/-- Functions determined by their values on a known list of inputs: the type itself says
that a function agrees with the default value `d` outside `xs`, and the code records the
values on `xs`. No length prefix is needed, because the list of inputs is fixed. Repeated
inputs are allowed and simply record their value more than once. -/
def functionOnListCode (xs : List α) (d : β) (e : PartialCode β) :
    PartialCode {f : α → β // ∀ a ∉ xs, f a = d} :=
  comp (fixedListCode e xs.length) fun f => xs.map f.1

/-- The code for functions on a known list of inputs is an encoding. -/
theorem IsEncoding.functionOnListCode {e : PartialCode β} (h : IsEncoding e)
    (xs : List α) (d : β) : IsEncoding (PrefixFree.functionOnListCode xs d e) := by
  refine (h.fixedListCode xs.length).comp_of_injective ?_
  rintro ⟨f, hf⟩ ⟨g, hg⟩ hxy
  apply Subtype.ext
  funext a
  by_cases ha : a ∈ xs
  · exact List.map_inj_left.mp hxy a ha
  · change f a = g a
    rw [hf a ha, hg a ha]

/-- A function on a known list of inputs costs the sum of the counts of its values there,
with no length prefix. -/
theorem bitCount_functionOnListCode (xs : List α) (d : β) (e : PartialCode β)
    (f : {f : α → β // ∀ a ∉ xs, f a = d}) :
    bitCount (functionOnListCode xs d e f) = (xs.map fun x => bitCount (e (f.1 x))).sum := by
  simp [functionOnListCode, bitCount_fixedListCode, List.map_map, Function.comp_def]

/-- Finite sets of linearly ordered elements, encoded through their sorted list. -/
def finsetCode [LinearOrder α] (e : PartialCode α) : PartialCode (Finset α) :=
  comp (listCode e) fun s => s.sort (· ≤ ·)

/-- The finite-set code over an encoding is an encoding, since a sorted list determines
its finite set. -/
theorem IsEncoding.finsetCode [LinearOrder α] {e : PartialCode α} (h : IsEncoding e) :
    IsEncoding (PrefixFree.finsetCode e) := by
  refine h.listCode.comp_of_injective ?_
  intro s t hst
  have hfin := congrArg List.toFinset hst
  simpa using hfin

/-- A finite set costs its cardinality plus one for the length prefix, plus the element
counts. -/
theorem bitCount_finsetCode [LinearOrder α] (e : PartialCode α) (s : Finset α) :
    bitCount (finsetCode e s) = s.card + 1 + ∑ x ∈ s, bitCount (e x) := by
  have hsum : ((s.sort (· ≤ ·)).map fun x => bitCount (e x)).sum =
      ∑ x ∈ s, bitCount (e x) := by
    rw [← List.sum_toFinset _ (Finset.sort_nodup s (· ≤ ·)), Finset.sort_toFinset]
  simp [finsetCode, bitCount_listCode, hsum]

end Cslib.Encoding.PrefixFree
