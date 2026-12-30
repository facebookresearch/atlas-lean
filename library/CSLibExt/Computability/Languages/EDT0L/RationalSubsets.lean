/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.EDT0L
import CSLibExt.Computability.Languages.RegularHomImage
import Cslib.Computability.Languages.RegularLanguage

/-!
# Rational subsets of a finitely generated monoid are EDT0L

## Main results

* `Cslib.Language.EDT0L.IsRationalSubset.isEDT0LSubset`: for a finite generating subset `A` of a
  monoid, every rational subset is the image under evaluation of an EDT0L language over `A` whose
  tables fix each terminal.
-/

public section

namespace Cslib.Language.EDT0L

open FreeMonoid

variable {T : Type}

/-- The table of `none` erases the start letter `none`, and that of `some a` puts the terminal
`some a` just after it. Every table fixes every terminal `some b`. -/
private def letterTable (i : Option T) : Monoid.End (FreeMonoid (Option T)) :=
  lift fun x => x.elim (i.elim 1 fun a => of none * of (some a)) fun b => of (some b)

private theorem letterTable_map_some (i : Option T) (v : FreeMonoid T) :
    letterTable i (map some v) = map some v :=
  DFunLike.congr_fun (hom_eq fun _ => rfl : (letterTable i).comp (map some) = map some) v

/-- Every regular language over a finite alphabet is the language of an EDT0L system whose tables
fix each terminal. -/
private theorem exists_system_of_isRegular [Finite T] {W : Language T} (hW : W.IsRegular) :
    ∃ (Q : Type) (S : System T (Option T) (Option T) Q), S.FixesTerminals ∧ S.language = W := by
  -- The control reads the erasing label `none` and then the letters of a word of `W`.
  obtain ⟨Q, _, D, hD⟩ :=
    IsRegular.mul (IsRegular.char none) (IsRegular.homImage hW fun a => [some a])
  have hacc (w : List (Option T)) : w ∈ D.toNFA.accepts ↔ ∃ v ∈ W, none :: v.map some = w := by
    rw [DFA.toNFA_correct, hD]
    constructor
    · rintro ⟨_, rfl, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, congrArg (none :: ·) List.map_eq_flatMap⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨[none], rfl, _, ⟨v, hv, rfl⟩, congrArg (none :: ·) List.map_eq_flatMap.symm⟩
  let C : RationalControl (Monoid.End (FreeMonoid (Option T))) (Option T) Q :=
    ⟨inferInstance, inferInstance, D.toNFA, letterTable⟩
  have hcursor (v : List T) : C.value (v.map some) (of none) = of none * map some (ofList v) := by
    induction v with
    | nil => exact (mul_one _).symm
    | cons a v ih =>
      rw [List.map_cons, RationalControl.value_cons]
      change letterTable (some a) (C.value (v.map some) (of none)) = _
      rw [ih, map_mul, letterTable_map_some, ofList_cons, map_mul]
      exact mul_assoc _ _ _
  have hvalue (v : List T) : C.value (none :: v.map some) (of none) = ofList (v.map some) := by
    change letterTable none (C.value (v.map some) (of none)) = _
    rw [hcursor, map_mul, letterTable_map_some]
    exact one_mul _
  let S : System T (Option T) (Option T) Q :=
    ⟨inferInstance, .some, none, C, fun w hw => by
      obtain ⟨v, -, rfl⟩ := (hacc w).mp hw
      exact ⟨v, (hvalue v).symm⟩⟩
  refine ⟨Q, S, fun _ _ => rfl, ?_⟩
  ext v
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨u, hu, rfl⟩ := (hacc w).mp hw
    have hvu : v.map some = u.map some := congrArg toList (h.trans (hvalue u))
    rwa [List.map_injective_iff.mpr (Option.some_injective T) hvu]
  · exact fun hv => ⟨_, (hacc _).mpr ⟨v, hv, rfl⟩, (hvalue v).symm⟩

/-- **Target: rational subsets are EDT0L.** Let $A$ be a finite generating subset of a monoid $M$,
so that evaluation of words over $A$ maps onto $M$. Suppose $L$ consists of the products of
labels along the accepting paths of a finite automaton over $M$. Then $L$ is the image under
evaluation of an EDT0L language over $A$ whose tables fix each terminal. The control must
send the start letter to a terminal word on every accepting path.

Source: [V. Diekert, A. Jeż, M. Kufleitner and A. Thumm, *Solutions of Word Equations over
Partially Commutative Structures* (§§2.4.3–2.4.4, Proposition 2 and the inclusion following
Definition 3, pp. 9–10)][diekert2026partiallycommutative]. -/
theorem IsRationalSubset.isEDT0LSubset {M : Type} [Monoid M] {L : Set M}
    (hL : IsRationalSubset L) (A : Set M) [Finite A]
    (hA : Function.Surjective (FreeMonoid.lift (fun a : A => (a : M)))) :
    IsEDT0LSubset (FreeMonoid.lift (fun a : A => (a : M))) L := by
  obtain ⟨I, Q, C, rfl⟩ := hL
  have := C.finiteLabels
  have := C.finiteStates
  have hC : C.automaton.accepts.IsRegular :=
    ⟨Set Q, Fintype.ofFinite _, C.automaton.toDFA, C.automaton.toDFA_correct⟩
  -- Spell the contribution of each label as a word over `A`.
  choose w hw using fun i => hA (C.label i)
  obtain ⟨Q', S, hfix, hS⟩ :=
    exists_system_of_isRegular (IsRegular.homImage hC fun i => (w i).toList)
  refine ⟨hA, Option A, Option A, Q', S, hfix, ?_⟩
  have hvalue (u : List I) : FreeMonoid.lift (fun a : A => (a : M))
      (ofList (u.map fun i => (w i).toList).flatten) = C.value u := by
    simp [RationalControl.value, ofList_flatten, map_list_prod, Function.comp_def, hw]
  rw [System.interpreted, hS]
  exact (Set.image_image _ _ _).trans (Set.image_congr' hvalue)

end Cslib.Language.EDT0L
