/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.NormalForm
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.HalfLine
import Mathlib.Tactic.Linarith

/-!
# Positive words as permutations and right fractions

For a nonempty normal word, its smallest index is the leftmost split.
The action fixes all points up to that index and moves the next integer.
This recovers the leading generator, so the action distinguishes normal forms.
-/

@[expose] public section

namespace ThompsonPL

open ThompsonPositive

/-- Interpret a positive Thompson word as a permutation in the half-line model. -/
def ofPositive : PositiveMonoid →* splitGroup :=
  PresentedMonoid.lift splitGen (by
    rintro _ _ ⟨h⟩
    simp only [map_mul]
    exact splitGen_slide h)

/-- The split action takes the generator at `i` to the permutation splitting that interval. -/
@[simp] theorem ofPositive_gen (i : ℕ) : ofPositive (gen i) = splitGen i := rfl

private theorem word_le (l : List ℕ) (t : ℚ) : (ofPositive (word l)).val t ≤ t := by
  induction l with
  | nil => exact le_refl _
  | cons i l ih =>
    rw [word_cons, map_mul, ofPositive_gen]
    change splitPerm i ((ofPositive (word l)).val t) ≤ t
    dsimp [splitPerm]
    split_ifs <;> linarith

private theorem word_fix {l : List ℕ} {t : ℚ} (h : ∀ j ∈ l, t ≤ j) :
    (ofPositive (word l)).val t = t := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp h
    rw [word_cons, map_mul, ofPositive_gen]
    change splitPerm i ((ofPositive (word l)).val t) = t
    rw [ih ht]
    simp [splitPerm, hi]

private theorem word_moves (i : ℕ) (l : List ℕ) :
    (ofPositive (word (i :: l))).val (i + 1) < i + 1 := by
  rw [word_cons, map_mul, ofPositive_gen]
  have hm := (strictMono_of_mem (splitGen i).property).monotone (word_le l (i + 1))
  apply lt_of_le_of_lt hm
  change splitPerm i (i + 1) < i + 1
  dsimp [splitPerm]
  split_ifs <;> linarith

private theorem leading_le {i j : ℕ} {l k : List ℕ}
    (hk : (j :: k).Pairwise (· ≤ ·)) (e : ofPositive (word (i :: l)) = ofPositive (word (j :: k))) :
    j ≤ i := by
  by_contra! hij
  have hji : (i : ℚ) + 1 ≤ j := by exact_mod_cast hij
  have hfix := word_fix (l := j :: k) (t := i + 1) (List.forall_mem_cons.mpr
    ⟨hji, fun a ha ↦ hji.trans (by exact_mod_cast (List.pairwise_cons.mp hk).1 a ha)⟩)
  have hlt := word_moves i l
  rw [e, hfix] at hlt
  exact (lt_irrefl _) hlt

private theorem word_inj {l k : List ℕ} (hl : l.Pairwise (· ≤ ·)) (hk : k.Pairwise (· ≤ ·))
    (e : ofPositive (word l) = ofPositive (word k)) : l = k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons j k =>
      have h := word_moves j k
      rw [← e] at h
      exact False.elim ((lt_irrefl _) h)
  | cons i l ih =>
    cases k with
    | nil =>
      have h := word_moves i l
      rw [e] at h
      exact False.elim ((lt_irrefl _) h)
    | cons j k =>
      obtain rfl := le_antisymm (leading_le hl e.symm) (leading_le hk e)
      simp only [word_cons, map_mul, mul_left_cancel_iff] at e
      exact congrArg (_ :: ·) (ih (List.pairwise_cons.mp hl).2 (List.pairwise_cons.mp hk).2 e)

/-- The elementary split action embeds the presented positive monoid. -/
theorem ofPositive_injective : Function.Injective ofPositive := by
  intro u v e
  have h := word_inj (pairwise_normalForm u) (pairwise_normalForm v) (by simpa using e)
  simpa only [word_normalForm] using congrArg word h

private def fractions {G : Type*} [Group G] (f : PositiveMonoid →* G) : Subgroup G where
  carrier := {g | ∃ u v, g = f u * (f v)⁻¹}
  one_mem' := ⟨1, 1, by simp⟩
  inv_mem' := by
    rintro _ ⟨u, v, rfl⟩
    exact ⟨v, u, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨r, s, rfl⟩
    obtain ⟨a, b, h⟩ := exists_common_right v r
    have h' : f v * f a = f r * f b := by simpa only [map_mul] using congrArg f h
    have e : (f v)⁻¹ * f r = f a * (f b)⁻¹ := by
      apply (inv_mul_eq_iff_eq_mul).2
      rw [← mul_assoc, h', mul_inv_cancel_right]
    refine ⟨u * a, s * b, ?_⟩
    simp only [map_mul, mul_inv_rev, mul_assoc]
    rw [← mul_assoc (f v)⁻¹ (f r), e, mul_assoc]

/-- Every element of the split group is a fraction with its positive denominator on the right. -/
theorem exists_rightFraction (g : splitGroup) : ∃ u v, g = ofPositive u * (ofPositive v)⁻¹ := by
  let f := splitGroup.subtype.comp ofPositive
  have h : splitGroup ≤ fractions f := by
    apply (Subgroup.closure_le (fractions f)).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨gen i, 1, by simp [f, splitGen]⟩
  obtain ⟨u, v, e⟩ := h g.property
  exact ⟨u, v, Subtype.ext e⟩

/-- Two group elements can be extended on the right by positive words to reach the same vertex. -/
theorem commonTarget (g h : splitGroup) : ∃ a b, g * ofPositive a = h * ofPositive b := by
  obtain ⟨a, b, e⟩ := exists_rightFraction (g⁻¹ * h)
  refine ⟨a, b, ?_⟩
  simpa [mul_assoc] using (congrArg (fun x ↦ g * x * ofPositive b) e).symm

/-- A finite family of vertices has a common target for positive right extensions.
This gives an upper bound rather than a common left denominator. -/
theorem finite_commonTarget (s : Finset splitGroup) :
    ∃ t, ∀ g ∈ s, ∃ a, g * ofPositive a = t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i s _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, v, e⟩ := commonTarget i t
    refine ⟨t * ofPositive v, ?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hs
    · exact ⟨u, e⟩
    · obtain ⟨a, ha⟩ := ht g hs
      exact ⟨a * v, by rw [map_mul, ← mul_assoc, ha]⟩

/-- The right fraction of the first two splits cannot be written as a left fraction. -/
theorem split_zero_one_not_leftFraction :
    ¬ ∃ u v, splitGen 0 * (splitGen 1)⁻¹ = (ofPositive u)⁻¹ * ofPositive v :=
  not_leftFraction ofPositive ofPositive_injective

end ThompsonPL
