/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.AlternatingEars
public import MathlibExt.GroupTheory.WiegoldNormalRank.Itinerary

/-!
# Alternating spellings of a cut surface

The color expected after a path matters as much as its first color. Each conjugator is spelled
from the right color back to the right color (including both ends). Its reverse therefore needs
no change of coloring. One identity letter on each relator rim turns the corner between those
oppositely traversed copies of the stem.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod

variable {A : Type*}

/-- `Phase b l c` reads `l` starting in color `b`, alternating at each letter. Its next
expected color after the last letter is `c`. -/
public inductive Phase : Bool → List (Syllable A) → Bool → Prop
  | nil (b : Bool) : Phase b [] b
  | cons {b c : Bool} (a : A) {l : List (Syllable A)} (h : Phase (!b) l c) :
      Phase b (⟨b, a⟩ :: l) c

/-- Two alternating paths concatenate when their interface colors agree. -/
public theorem Phase.append {a b c : Bool} {l r : List (Syllable A)}
    (h : Phase a l b) (hr : Phase b r c) : Phase a (l ++ r) c := by
  induction h with
  | nil => exact hr
  | cons v _ ih => exact .cons v (ih hr)

private theorem Phase.framed {a c : Bool} {l : List (Syllable A)} (h : Phase a l c) :
    ((!a) :: (l.map Sigma.fst ++ [c])).IsChain (· ≠ ·) := by
  induction h with
  | nil b => cases b <;> simp
  | @cons b c _ l h ih =>
    exact List.isChain_cons_cons.mpr ⟨by cases b <;> simp, by simpa using ih⟩

/-- Ending in the same phase as the start closes the alternation cyclically. -/
public theorem Phase.cyclic {b : Bool} {l : List (Syllable A)} (h : Phase b l b) :
    Cycle.Chain (α := Bool) (· ≠ ·) (l.map Sigma.fst) := by
  cases h with
  | nil => trivial
  | cons a h => simpa using h.framed

variable [Group A]

/-- Reversing an alternating path inverts all letters but preserves the color at each
corresponding occurrence. The first and next expected colors are interchanged and negated. -/
public theorem Phase.reverse {a b : Bool} {l : List (Syllable A)} (h : Phase a l b) :
    Phase (!b) (reverseSpelling l) (!a) := by
  induction h with
  | nil => exact .nil _
  | @cons b c a l h ih =>
    have hr : Phase (!c) (reverseSpelling l) b := by simpa using ih
    simpa only [reverseSpelling, List.map_cons, List.reverse_cons] using
      hr.append (.cons a⁻¹ (.nil _))

omit [Group A] in
private theorem single (b : Bool) (a : A) : Phase b [⟨b, a⟩] (!b) := .cons _ (.nil _)

private def paddedPair (t : Syllable A) : List (Syllable A) :=
  if t.1 then [⟨false, 1⟩, t] else [t, ⟨true, 1⟩]

/-- A stem starts and ends with a right-colored letter even for an empty spelling. -/
@[expose] public def paddedStem (l : List (Syllable A)) : List (Syllable A) :=
  ⟨true, 1⟩ :: l.flatMap (fun t ↦ if t.1 then [⟨false, 1⟩, t] else [t, ⟨true, 1⟩])

private theorem pad_phase (l : List (Syllable A)) : Phase false (l.flatMap paddedPair) false := by
  induction l with
  | nil => exact .nil _
  | cons t l ih =>
    obtain ⟨b, a⟩ := t
    cases b <;> exact Phase.cons _ (.cons _ ih)

/-- The padded conjugating path always starts and ends with a right syllable. -/
public theorem stem_phase (l : List (Syllable A)) : Phase true (paddedStem l) false :=
  .cons _ (pad_phase l)

private theorem value_append (u v : List (Syllable A)) :
    spellingValue (u ++ v) = spellingValue u * spellingValue v := by simp [spellingValue]

private theorem stem_value (l : List (Syllable A)) :
    spellingValue (paddedStem l) = spellingValue l := by
  have hp : spellingValue (l.flatMap paddedPair) = spellingValue l := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨b, a⟩ := t
      cases b <;> simpa [paddedPair, spellingValue, syllableValue] using ih
  change syllableValue ⟨true, 1⟩ * spellingValue (l.flatMap paddedPair) = _
  simp [syllableValue, hp]

omit [Group A] in
private theorem Phase.repeat {b : Bool} {l : List (Syllable A)} (h : Phase b l b) (n : ℕ) :
    Phase b (List.replicate n l).flatten b := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact h.append ih

/-- Add one left-color identity to a rim. The real rim letters are contiguous and unchanged,
including for a negatively oriented winding. -/
@[expose] public def paddedRim (w : List (Syllable A)) (k : ℤ) : List (Syllable A) :=
  if k < 0 then ⟨false, 1⟩ :: powerSpelling w k else powerSpelling w k ++ [⟨false, 1⟩]

/-- The additional rim mark joins the two ends without changing the cyclic relator segments. -/
public theorem rim_phase {w : List (Syllable A)} (hw : Phase false w false) (k : ℤ) :
    Phase false (paddedRim w k) true := by
  by_cases h : k < 0
  · simpa [paddedRim, powerSpelling, h] using
      (Phase.cons (b := false) (1 : A) (hw.reverse.repeat k.natAbs))
  · simpa [paddedRim, powerSpelling, h] using (hw.repeat k.natAbs).append (single false 1)

/-- The product of the padded rim is the prescribed signed power. -/
public theorem rim_value (w : List (Syllable A)) (k : ℤ) :
    spellingValue (paddedRim w k) = spellingValue w ^ k := by
  by_cases h : k < 0
  · rw [paddedRim, ite_eq_left h]
    change syllableValue ⟨false, 1⟩ * spellingValue (powerSpelling w k) = _
    simp [syllableValue, value_power]
  · rw [paddedRim, ite_eq_right h, value_append, value_power]
    simp [spellingValue, syllableValue]

/-- One section of the perimeter. The left letter is the outer value on the first section and
the identity on subsequent sections. No padding is placed between the syllables of `w`. -/
@[expose] public def earSection (w path : List (Syllable A)) (k : ℤ) (outer : A) :
    List (Syllable A) := ⟨false, outer⟩ ::
      (paddedStem path ++ paddedRim w k ++ reverseSpelling (paddedStem path))

private theorem section_phase {w : List (Syllable A)} (hw : Phase false w false)
    (path : List (Syllable A)) (k : ℤ) (outer : A) :
    Phase false (earSection w path k outer) false :=
  .cons _ (((stem_phase path).append (rim_phase hw k)).append (stem_phase path).reverse)

private theorem section_value (w path : List (Syllable A)) (k : ℤ) (outer : A) :
    spellingValue (earSection w path k outer) = inl outer *
      (spellingValue path * spellingValue w ^ k * (spellingValue path)⁻¹) := by
  change inl outer * spellingValue (paddedStem path ++ paddedRim w k ++
    reverseSpelling (paddedStem path)) = _
  rw [value_append, value_append, value_reverse, stem_value, rim_value]

/-- Cut-open spelling with alternating colors even at stem tips and at the common base. -/
@[expose] public def earPerimeter (w : List (Syllable A)) (path : A ∗ A → List (Syllable A))
    (outer : A) : List (ConjugateFactor (A ∗ A)) → List (Syllable A)
  | [] => []
  | c :: cs => earSection w (path c.1) c.2.val outer ++ earPerimeter w path 1 cs

private theorem perimeter_phase {w : List (Syllable A)} (hw : Phase false w false)
    (path : A ∗ A → List (Syllable A)) (outer : A) (cs : List (ConjugateFactor (A ∗ A))) :
    Phase false (earPerimeter w path outer cs) false := by
  induction cs generalizing outer with
  | nil => exact .nil _
  | cons c cs ih => exact (section_phase hw _ _ _).append (ih 1)

private theorem perimeter_value (w : List (Syllable A)) (path : A ∗ A → List (Syllable A))
    (hp : ∀ g, spellingValue (path g) = g) (cs : List (ConjugateFactor (A ∗ A))) :
    spellingValue (earPerimeter w path 1 cs) = (cs.map (factorValue (spellingValue w))).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [earPerimeter, value_append, section_value, hp, ih, factorValue]

/-- A *minimal* normal-closure expression has a cut-open disk admitting neutral ears. The
conjugator spellings on opposite sides of each cut are exactly reverse inverse paths. -/
public theorem minimal_cut_ear_disk (w : List (Syllable A)) (hw : Phase false w false) (a : A)
    (hne : a ≠ 1) (ha : inl a ∈ Subgroup.normalClosure {spellingValue w}) :
    ∃ (cs : List (ConjugateFactor (A ∗ A))) (path : A ∗ A → List (Syllable A)),
      (∀ g, spellingValue (path g) = g) ∧ (cs.map (factorValue (spellingValue w))).prod = inl a ∧
      cs.length ≤ (cs.map fun c ↦ c.2.val.natAbs).sum ∧
      (∀ ds : List (ConjugateFactor (A ∗ A)),
        (ds.map (factorValue (spellingValue w))).prod = inl a → cs.length ≤ ds.length) ∧
      EarDisk (earPerimeter w path a⁻¹ cs) := by
  obtain ⟨cs, path, hp, he, hd, hm, _⟩ := minimal_cut_open_disk w a ha
  refine ⟨cs, path, hp, he, hd, hm, ?_⟩
  cases cs with
  | nil => exact (hne (inl_injective (he.symm.trans (map_one _).symm))).elim
  | cons c cs =>
    apply earDisk_of_flat (earPerimeter w path a⁻¹ (c :: cs)) (List.cons_ne_nil _ _)
      (perimeter_phase hw path a⁻¹ (c :: cs)).cyclic
    rw [earPerimeter, value_append, section_value, hp, perimeter_value w path hp, map_inv]
    change (inl a)⁻¹ * factorValue (spellingValue w) c * _ = _
    rw [mul_assoc, ← List.prod_cons, ← List.map_cons, he, inv_mul_cancel]

end MathlibExt.GroupTheory.WiegoldNormalRank
