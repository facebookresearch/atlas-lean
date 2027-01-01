/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.DiskReduction
public import MathlibExt.GroupTheory.WiegoldNormalRank.MinimalFactors

/-!
# Cutting open a minimal product of conjugates

Spell each conjugator and use exactly its reversed, inverted spelling on the returning side of
the cut. The resulting single boundary represents the identity. It therefore admits a disk
reduction before any of the conjugator paths are glued back together.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod

/-- Letters with an indicated left or right copy of the group. -/
public abbrev Syllable (A : Type*) := Σ _ : Bool, A

variable {A : Type*} [Group A]

/-- Evaluate a tagged letter in the binary free product. -/
@[expose] public def syllableValue (t : Syllable A) : A ∗ A := if t.1 then inr t.2 else inl t.2

/-- Read a boundary in multiplication order. -/
@[expose] public def spellingValue (u : List (Syllable A)) : A ∗ A := (u.map syllableValue).prod

/-- Every element of the binary free product is the value of a finite syllable spelling. -/
public theorem spelling_surjective (x : A ∗ A) : ∃ u, spellingValue u = x := by
  induction x using Monoid.Coprod.induction_on with
  | inl a => exact ⟨[⟨false, a⟩], mul_one _⟩
  | inr a => exact ⟨[⟨true, a⟩], mul_one _⟩
  | mul x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, by simp [spellingValue]⟩

/-- Traverse a spelling backwards. -/
@[expose] public def reverseSpelling (u : List (Syllable A)) : List (Syllable A) :=
  (u.map fun t ↦ (⟨t.1, t.2⁻¹⟩ : Syllable A)).reverse

/-- The return traversal of a spelling evaluates to the inverse of its outward traversal. -/
public theorem value_reverse (u : List (Syllable A)) :
    spellingValue (reverseSpelling u) = (spellingValue u)⁻¹ := by
  have inv (x : Syllable A) : syllableValue ⟨x.1, x.2⁻¹⟩ = (syllableValue x)⁻¹ := by
    obtain ⟨b, a⟩ := x
    cases b <;> exact map_inv _ _
  simp only [spellingValue, reverseSpelling, List.map_reverse, List.map_map, Function.comp_def, inv,
    List.prod_inv_reverse]

/-- A signed power as a word; zero contributes the empty word. -/
@[expose] public def powerSpelling (w : List (Syllable A)) (k : ℤ) : List (Syllable A) :=
  ((List.replicate k.natAbs (if k < 0 then reverseSpelling w else w))).flatten

/-- Repeating an oriented list of syllables raises its value to the repetition count. -/
public theorem value_replicate (w : List (Syllable A)) (k : ℕ) :
    spellingValue (List.replicate k w).flatten = (spellingValue w) ^ k := by
  induction k with
  | zero => simp [spellingValue]
  | succ k _ => simp [spellingValue, List.replicate_succ, pow_succ']

/-- Forward or backward repetitions evaluate to the signed power of the relator. -/
public theorem value_power (w : List (Syllable A)) (k : ℤ) :
    spellingValue (powerSpelling w k) = (spellingValue w) ^ k := by
  cases k with
  | ofNat k => simp [powerSpelling, value_replicate, show ¬(k : ℤ) < 0 by omega]
  | negSucc k => simp [powerSpelling, value_replicate, value_reverse, zpow_negSucc]

/-- A single cut runs out along the conjugator, around the relator boundary, and back along
the inverse of the same path. -/
@[expose] public def cutSpelling (w : List (Syllable A)) (path : A ∗ A → List (Syllable A))
    (c : ConjugateFactor (A ∗ A)) : List (Syllable A) :=
  path c.1 ++ powerSpelling w c.2.val ++ reverseSpelling (path c.1)

private theorem value_cuts (w : List (Syllable A)) (path : A ∗ A → List (Syllable A))
    (hp : ∀ t, spellingValue (path t) = t) (cs : List (ConjugateFactor (A ∗ A))) :
    spellingValue (cs.flatMap (cutSpelling w path)) =
      (cs.map (factorValue (spellingValue w))).prod := by
  have app (u v : List (Syllable A)) : spellingValue (u ++ v) = spellingValue u * spellingValue v :=
    by simp [spellingValue]
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons, app, cutSpelling, hp, value_reverse, value_power,
      List.map_cons, List.prod_cons, ih, factorValue]

/-- Membership in the singleton normal closure yields a disk reduction for the boundary cut
open along a minimum number of conjugating paths. The original exponent and both copies of
each path remain in the boundary spelling. -/
public theorem minimal_cut_open_disk (w : List (Syllable A)) (a : A)
    (ha : inl a ∈ Subgroup.normalClosure {spellingValue w}) :
    ∃ (cs : List (ConjugateFactor (A ∗ A))) (path : A ∗ A → List (Syllable A)),
      (∀ t, spellingValue (path t) = t) ∧ (cs.map (factorValue (spellingValue w))).prod = inl a ∧
      cs.length ≤ (cs.map fun c ↦ c.2.val.natAbs).sum ∧
      (∀ ds : List (ConjugateFactor (A ∗ A)),
        (ds.map (factorValue (spellingValue w))).prod = inl a → cs.length ≤ ds.length) ∧
      DiskReduction (⟨false, a⁻¹⟩ :: cs.flatMap (cutSpelling w path)) := by
  obtain ⟨cs, he, hd, hm⟩ := minimal_factorization ha
  choose path hp using spelling_surjective (A := A)
  refine ⟨cs, path, hp, he, hd, hm, diskReduction_of_coprod_eq_one _ ?_⟩
  change inl a⁻¹ * spellingValue (cs.flatMap (cutSpelling w path)) = 1
  rw [value_cuts w path hp, he, map_inv, inv_mul_cancel]

end MathlibExt.GroupTheory.WiegoldNormalRank
