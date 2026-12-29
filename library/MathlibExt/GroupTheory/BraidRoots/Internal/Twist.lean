/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Crossing
public import Mathlib.Algebra.Group.End

/-!
# The automorphisms of a free group given by the braid generators

The automorphism `tw` of a free group that belongs to a braid generator, its inverse, and the first
letters of its images.
-/

public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

open FreeGroup hiding map_one map_mul map_inv

/-- The endomorphism `x_i ↦ x_i x_j x_i⁻¹`, `x_j ↦ x_i`. -/
private def twHom {n : ℕ} (i j : Fin n) : Fr n →* Fr n :=
  FreeGroup.lift fun k => if k = i then of i * of j * (of i)⁻¹ else if k = j then of i else of k

/-- The endomorphism `x_i ↦ x_j`, `x_j ↦ x_j⁻¹ x_i x_j`. -/
private def twInv {n : ℕ} (i j : Fin n) : Fr n →* Fr n :=
  FreeGroup.lift fun k => if k = i then of j else if k = j then (of j)⁻¹ * of i * of j else of k

/-- For `i ≠ j`, the automorphism `x_i ↦ x_i x_j x_i⁻¹`, `x_j ↦ x_i` fixing the other generators.
-/
def tw {n : ℕ} {i j : Fin n} (h : i ≠ j) : Fr n ≃* Fr n :=
  MonoidHom.toMulEquiv (twHom i j) (twInv i j)
    (by
      ext k
      by_cases h₁ : k = i
      · subst h₁; simp [twHom, twInv, h.symm, mul_assoc]
      · by_cases h₂ : k = j
        · subst h₂; simp [twHom, twInv, h₁]
        · simp [twHom, twInv, h₁, h₂])
    (by
      ext k
      by_cases h₁ : k = i
      · subst h₁; simp [twHom, twInv, h.symm]
      · by_cases h₂ : k = j
        · subst h₂; simp [twHom, twInv, h₁, mul_assoc]
        · simp [twHom, twInv, h₁, h₂])

/-- For `i ≠ j`, the twist maps `x_i` to `x_i x_j x_i⁻¹` and `x_j` to `x_i` and fixes the other
generators. -/
theorem tw_of {n : ℕ} {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    tw h (of k) = if k = i then of i * of j * (of i)⁻¹ else if k = j then of i else of k := by
  change twHom i j (of k) = _
  simp [twHom]

/-- The positive letter is the generator. -/
theorem el_true {n : ℕ} (k : Fin n) : el (k, true) = (of k : Fr n) :=
  FreeGroup.mk_eq_of k

/-- The negative letter is the inverse generator. -/
theorem el_false {n : ℕ} (k : Fin n) : el (k, false) = (of k : Fr n)⁻¹ :=
  FreeGroup.mk_eq_inv_of k

private theorem hc_el_mul' {n : ℕ} {c : Ltr n} {b : Fr n} (h : hc b ≠ cd (bar c)) :
    hc (el c * b) = cd c := hc_el_mul h

/-- How the first letter of `a` limits the first letters of `b`; it holds for `b = tw h a`. -/
@[expose] def TwTable {n : ℕ} (i j : Fin n) (a b : Fr n) : Prop :=
  (hc a = cd (i, true) → hc b = cd (i, true) ∧ hc (el (i, false) * b) = cd (j, true)) ∧
  (hc a = cd (i, false) → hc b = cd (i, true) ∧ hc (el (i, false) * b) = cd (j, false)) ∧
  (hc a = cd (j, true) → hc b = cd (i, true) ∧ hc (el (i, false) * b) ≠ cd (j, true) ∧
    hc (el (i, false) * b) ≠ cd (j, false)) ∧
  (hc a = cd (j, false) → hc b = cd (i, false) ∨ hc b = cd (j, true) ∨ hc b = cd (j, false)) ∧
  (hc a ≠ cd (i, true) → hc a ≠ cd (i, false) → hc a ≠ cd (j, true) → hc a ≠ cd (j, false) →
    hc b = hc a)

/-- The first letter of an image under the generator automorphism. -/
theorem tw_table {n : ℕ} {i j : Fin n} (h : i ≠ j) (a : Fr n) : TwTable i j a (tw h a) := by
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  -- induction on the length of the word
  suffices H : ∀ (l : ℕ) (a : Fr n), a.toWord.length = l → TwTable i j a (tw h a) from H _ a rfl
  intro l
  induction l with
  | zero =>
    intro a ha
    have : a = 1 := toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero ha)
    subst this
    rw [map_one]
    unfold TwTable
    simp only [hc_one, cd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp at *
  | succ l ih =>
    intro a ha
    rcases word_cases a with rfl | ⟨c, b, rfl, hw, hb⟩
    · simp at ha
    have IH := ih b (by rw [hw] at ha; simpa using ha)
    set b' := tw h b with hb'
    have hac : hc (el c * b) = cd c := hc_el_mul hb
    have hX : ∀ d : Fr n, hc d ≠ cd (i, true) → hc (el (i, false) * d) = cd (i, false) :=
      fun d hd => hc_el_mul hd
    have codes : cd (i, true) = 2 * i.val + 1 ∧ cd (i, false) = 2 * i.val + 2 ∧
        cd (j, true) = 2 * j.val + 1 ∧ cd (j, false) = 2 * j.val + 2 := by simp [cd]
    obtain ⟨c₁, c₂, c₃, c₄⟩ := codes
    obtain ⟨k, e⟩ := c
    -- the image of the first letter
    unfold TwTable at IH ⊢
    rw [hac]
    obtain ⟨I₁, I₂, I₃, I₄, I₅⟩ := IH
    have hd := hX b'
    simp only [c₁, c₂, c₃, c₄] at I₁ I₂ I₃ I₄ I₅
    simp only [c₁, c₂] at hd
    by_cases hki : k = i
    · subst hki
      cases e with
      | true =>
        have hb₂ : hc b ≠ 2 * k.val + 2 := by simpa [bar, cd] using hb
        have e₁ : tw h (el (k, true) * b) = el (k, true) *
          (el (j, true) * (el (k, false) * b')) := by
          rw [map_mul, el_true, tw_of, ite_eq_left rfl, el_false, el_true, hb']
          simp only [mul_assoc]
        have hY : hc (el (k, false) * b') ≠ cd (bar (j, true)) := by
          simp only [bar, Bool.not_true, c₄]
          by_cases p₁ : hc b = 2 * k.val + 1
          · have := (I₁ p₁).2; omega
          by_cases p₃ : hc b = 2 * j.val + 1
          · exact (I₃ p₃).2.2
          by_cases p₄ : hc b = 2 * j.val + 2
          · have := I₄ p₄; rw [hd (by omega)]; omega
          have := I₅ p₁ hb₂ p₃ p₄
          rw [hd (by omega)]; omega
        have hY' := hc_el_mul hY
        have hX' : hc (el (k, true) * (el (j, true) * (el (k, false) * b'))) = cd (k, true) := by
          apply hc_el_mul
          rw [hY']
          simp only [bar, Bool.not_true, c₂, c₃]; omega
        rw [e₁]
        have e₂ : el (k, false) * (el (k, true) * (el (j, true) * (el (k, false) * b'))) =
            el (j, true) * (el (k, false) * b') := el_bar_mul (k, false) _
        rw [e₂, hX', hY', c₁, c₂, c₃, c₄]
        refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
      | false =>
        have hb₂ : hc b ≠ 2 * k.val + 1 := by simpa [bar, cd] using hb
        have e₁ : tw h (el (k, false) * b) =
            el (k, true) * (el (j, false) * (el (k, false) * b')) := by
          rw [map_mul, el_false, map_inv, tw_of, ite_eq_left rfl, el_false, el_true, hb']
          simp only [mul_assoc, mul_inv_rev, inv_inv]
        have hY : hc (el (k, false) * b') ≠ cd (bar (j, false)) := by
          simp only [bar, Bool.not_false, c₃]
          by_cases p₁ : hc b = 2 * k.val + 2
          · have := (I₂ p₁).2; omega
          by_cases p₃ : hc b = 2 * j.val + 1
          · exact (I₃ p₃).2.1
          by_cases p₄ : hc b = 2 * j.val + 2
          · have := I₄ p₄; rw [hd (by omega)]; omega
          have := I₅ hb₂ p₁ p₃ p₄
          rw [hd (by omega)]; omega
        have hY' := hc_el_mul hY
        have hX' : hc (el (k, true) * (el (j, false) * (el (k, false) * b'))) = cd (k, true) := by
          apply hc_el_mul
          rw [hY']
          simp only [bar, Bool.not_true, c₂, c₄]; omega
        rw [e₁]
        have e₂ : el (k, false) * (el (k, true) * (el (j, false) * (el (k, false) * b'))) =
            el (j, false) * (el (k, false) * b') := el_bar_mul (k, false) _
        rw [e₂, hX', hY', c₁, c₂, c₃, c₄]
        refine ⟨?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩ <;> intros <;> omega
    by_cases hkj : k = j
    · subst hkj
      cases e with
      | true =>
        have hb₂ : hc b ≠ 2 * k.val + 2 := by simpa [bar, cd] using hb
        have e₁ : tw h (el (k, true) * b) = el (i, true) * b' := by
          rw [map_mul, el_true, tw_of, ite_eq_right hki, ite_eq_left rfl, el_true]
        have hh : hc b' ≠ 2 * i.val + 2 ∧ hc b' ≠ 2 * k.val + 1 ∧ hc b' ≠ 2 * k.val + 2 := by
          by_cases p₁ : hc b = 2 * i.val + 1
          · have := (I₁ p₁).1; omega
          by_cases p₂ : hc b = 2 * i.val + 2
          · have := (I₂ p₂).1; omega
          by_cases p₃ : hc b = 2 * k.val + 1
          · have := (I₃ p₃).1; omega
          have := I₅ p₁ p₂ p₃ hb₂
          omega
        have hX' : hc (el (i, true) * b') = cd (i, true) := by
          apply hc_el_mul
          simp only [bar, Bool.not_true, c₂]; exact hh.1
        have e₂ : el (i, false) * (el (i, true) * b') = b' := el_bar_mul (i, false) _
        rw [e₁, e₂, hX', c₁, c₂, c₃, c₄]
        refine ⟨?_, ?_, fun _ => ⟨rfl, hh.2⟩, ?_, ?_⟩ <;> intros <;> omega
      | false =>
        have hb₂ : hc b ≠ 2 * k.val + 1 := by simpa [bar, cd] using hb
        have e₁ : tw h (el (k, false) * b) = el (i, false) * b' := by
          rw [map_mul, el_false, map_inv, tw_of, ite_eq_right hki, ite_eq_left rfl, el_false]
        have hh : hc (el (i, false) * b') = 2 * i.val + 2 ∨
          hc (el (i, false) * b') = 2 * k.val + 1 ∨
            hc (el (i, false) * b') = 2 * k.val + 2 := by
          by_cases p₁ : hc b = 2 * i.val + 1
          · have := (I₁ p₁).2; omega
          by_cases p₂ : hc b = 2 * i.val + 2
          · have := (I₂ p₂).2; omega
          by_cases p₄ : hc b = 2 * k.val + 2
          · have := I₄ p₄; rw [hd (by omega)]; omega
          have := I₅ p₁ p₂ hb₂ p₄
          rw [hd (by omega)]; omega
        rw [e₁, c₁, c₂, c₃, c₄]
        refine ⟨?_, ?_, ?_, fun _ => hh, ?_⟩ <;> intros <;> omega
    · have hv₁ : k.val ≠ i.val := fun e => hki (Fin.ext e)
      have hv₂ : k.val ≠ j.val := fun e => hkj (Fin.ext e)
      have e₁ : tw h (el (k, e) * b) = el (k, e) * b' := by
        rw [map_mul]
        congr 1
        cases e with
        | true => rw [el_true, tw_of, ite_eq_right hki, ite_eq_right hkj]
        | false => rw [el_false, map_inv, tw_of, ite_eq_right hki, ite_eq_right hkj]
      have hck : cd (k, e) = 2 * k.val + 1 ∨ cd (k, e) = 2 * k.val + 2 := by cases e <;> simp [cd]
      have hck' : cd (bar (k, e)) = 2 * k.val + 1 ∨ cd (bar (k, e)) = 2 * k.val + 2 := by
        cases e <;> simp [cd, bar]
      have hh : hc b' ≠ cd (bar (k, e)) := by
        by_cases p₁ : hc b = 2 * i.val + 1
        · have := (I₁ p₁).1; omega
        by_cases p₂ : hc b = 2 * i.val + 2
        · have := (I₂ p₂).1; omega
        by_cases p₃ : hc b = 2 * j.val + 1
        · have := (I₃ p₃).1; omega
        by_cases p₄ : hc b = 2 * j.val + 2
        · have := I₄ p₄; omega
        rw [I₅ p₁ p₂ p₃ p₄]; exact hb
      rw [e₁, hc_el_mul hh, c₁, c₂, c₃, c₄]
      refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩ <;> intros <;> omega

end MathlibExt.GroupTheory.BraidRoots.Internal
