/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolyTimeLib

/-!
# More polynomial-time combinators

Generic additions to `Cslib.Complexity.PolyTimeLib`, built by composition of its combinators:

* `isPolyTime_ite_mem`: a function that is arbitrary on a fixed finite list of inputs and constant
  elsewhere is polynomial-time;
* `isPolyTime_flatMap`, `isPolyTime_cons_of`: flat-mapping a polynomial-time function over a list,
  and prepending a polynomial-time value to a polynomial-time list, are polynomial-time;
* `isPolyTime_delimit`: the self-delimiting form of a bitstring is polynomial-time;
* `isPolyTime_bitEncode_bool`, `isPolyTime_bitEncode_nat`, `isPolyTime_bitEncode_prod`,
  `isPolyTime_bitEncode_list`: the canonical bitstring encoding of a Boolean, a natural number,
  a pair or a list, viewed as a value of type `List Bool`, is polynomial-time computable when the
  encodings of the components are.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeLib

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
  Cslib.Complexity.PolyTimeCore

/-- **Finite lookup tables are polynomial-time.** For a fixed list `S`, a function `F` and a
default value `d`, the map `a ↦ if a ∈ S then F a else d` is polynomial-time: it compares its
input with the finitely many elements of `S`. -/
theorem isPolyTime_ite_mem {α β : Type} [DecidableEq α] [BitstringEncoding α]
    [BitstringEncoding β] (S : List α) (F : α → β) (d : β) :
    IsPolyTime (fun a => if a ∈ S then F a else d) := by
  induction S with
  | nil => exact isPolyTime_of_eq (isPolyTime_const d) fun a => by simp
  | cons s S ih =>
    refine isPolyTime_of_eq (isPolyTime_ite
      ((isPolyTime_pair isPolyTime_id (isPolyTime_const s)).comp isPolyTime_beq)
      (isPolyTime_const (F s)) ih) fun a => ?_
    by_cases h : a = s
    · subst h
      simp
    · simp [h]

/-- **Flat-mapping is polynomial-time.** If `f : α → List β` is polynomial-time, so is
`l ↦ l.flatMap f`. -/
theorem isPolyTime_flatMap {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [Inhabited α] {f : α → List β} (hf : IsPolyTime f) :
    IsPolyTime (fun l : List α => l.flatMap f) :=
  (isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp
    (isPolyTime_flatMapWithEnv (γ := Bool) (f := fun p : Bool × α => f p.2)
      (isPolyTime_snd.comp hf))

/-- **Prepending is polynomial-time.** If `f` and `g` are polynomial-time, so is
`x ↦ f x :: g x`. -/
theorem isPolyTime_cons_of {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} {g : α → List β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x :: g x) :=
  (isPolyTime_pair hf hg).comp isPolyTime_cons

/-- **The self-delimiting form is polynomial-time.** The map
`(b₁, …, bₙ) ↦ (true, b₁, …, true, bₙ, false)` is polynomial-time. -/
theorem isPolyTime_delimit : IsPolyTime delimit := by
  have h1 : IsPolyTime (fun l : List Bool => l.flatMap fun b => [true, b]) :=
    isPolyTime_flatMap (isPolyTime_cons_of (isPolyTime_const true)
      (isPolyTime_cons_of isPolyTime_id (isPolyTime_const [])))
  refine isPolyTime_of_eq ((isPolyTime_pair h1 (isPolyTime_const [false])).comp
    isPolyTime_append) fun l => ?_
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [Function.comp_apply, List.flatMap_cons] at ih ⊢
    rw [delimit, ← ih]
    rfl

/-- **Encoding a Boolean is polynomial-time.** The map `b ↦ bitEncode b = [b]` is
polynomial-time. -/
theorem isPolyTime_bitEncode_bool : IsPolyTime (fun b : Bool => bitEncode b) :=
  isPolyTime_of_eq (isPolyTime_cons_of isPolyTime_id (isPolyTime_const [])) fun _ => rfl

/-- **Encoding a natural number is polynomial-time.** The map `n ↦ bitEncode n`, the binary
encoding of `n`, is polynomial-time. -/
theorem isPolyTime_bitEncode_nat : IsPolyTime (fun n : ℕ => bitEncode n) :=
  isPolyTime_of_eq isPolyTime_encodeNatBits fun _ => rfl

/-- **Encoding a pair is polynomial-time.** If `a ↦ bitEncode a` and `b ↦ bitEncode b` are
polynomial-time, so is `(a, b) ↦ bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b`. -/
theorem isPolyTime_bitEncode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (ha : IsPolyTime (fun a : α => bitEncode a)) (hb : IsPolyTime (fun b : β => bitEncode b)) :
    IsPolyTime (fun p : α × β => bitEncode p) :=
  isPolyTime_of_eq ((isPolyTime_pair ((isPolyTime_fst.comp ha).comp isPolyTime_delimit)
    (isPolyTime_snd.comp hb)).comp isPolyTime_append) fun _ => rfl

/-- **Encoding a list is polynomial-time.** If `a ↦ bitEncode a` is polynomial-time, so is
`l ↦ bitEncode l`, the concatenation of the self-delimiting forms of the encodings of the
entries of `l`. -/
theorem isPolyTime_bitEncode_list {α : Type} [BitstringEncoding α] [Inhabited α]
    (ha : IsPolyTime (fun a : α => bitEncode a)) :
    IsPolyTime (fun l : List α => bitEncode l) :=
  isPolyTime_of_eq ((isPolyTime_map (ha.comp isPolyTime_delimit)).comp isPolyTime_flatten)
    fun l => by
      change ((l.map _).flatten) = ((l.map bitEncode).map delimit).flatten
      rw [List.map_map]

end Cslib.Complexity.PolyTimeLib
