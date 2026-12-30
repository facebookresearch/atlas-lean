/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Translate
public import MathlibExt.LinearAlgebra.Matrix.TransvectionGeneration
import Mathlib.Algebra.Polynomial.Roots

/-!
# Detecting nonvanishing over a field extension

Track matrix entries and inverse entries simultaneously. Translation is linear
in these coordinates and both sets of entries vary affinely along a
transvection. For a symmetric generating set containing one and degree below
the finite ground field size, the univariate root bound and transvection
generation therefore transfer a nonvanishing witness in the special linear
group over an extension to a short word over the ground field.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups Pointwise

variable {k E I S Y : Type*} [Field k] [Field E] {z : Y → S → E} {d e : ℕ}

/-- Each entry of a matrix-valued function has degree at most `d` in `z`. -/
def MatLow (z : Y → S → E) (d : ℕ) (A : Y → Matrix I I E) :=
  ∀ i j, Low z d (fun t => A t i j)

/-- Constant matrices have degree at most any natural number. -/
theorem MatLow.const (A : Matrix I I E) : MatLow z d (fun _ => A) :=
  fun _ _ => .const _

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Matrix multiplication adds entrywise degree bounds, by `Matrix.mul_apply`. -/
theorem MatLow.mul {A B : Y → Matrix I I E} (ha : MatLow z d A) (hb : MatLow z e B) :
    MatLow z (d + e) (fun t => A t * B t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Low.sum _ fun l _ => (ha i l).mul (hb l j)

omit [DecidableEq I] in
/-- Left multiplication by a fixed matrix preserves a degree bound. -/
theorem MatLow.left {A : Y → Matrix I I E} (ha : MatLow z d A) (B : Matrix I I E) :
    MatLow z d (fun t => B * A t) := by
  simpa only [zero_add] using (MatLow.const (d := 0) B).mul ha

omit [DecidableEq I] in
/-- Right multiplication by a fixed matrix preserves a degree bound. -/
theorem MatLow.right {A : Y → Matrix I I E} (ha : MatLow z d A) (B : Matrix I I E) :
    MatLow z d (fun t => A t * B) :=
  ha.mul (MatLow.const (d := 0) B)

/-- Paired coordinates on the general linear group. The second set of
entries belongs to the inverse matrix. -/
def paired (g : GL I E) (i : Bool × I × I) : E :=
  if i.1 then (g⁻¹).val i.2.1 i.2.2 else g.val i.2.1 i.2.2

/-- The paired entries of a matrix over a parameter space have degree at
most `d` if and only if this holds for its entries and inverse entries. -/
theorem paired_iff {g : Y → GL I E} :
    (∀ i, Low z d (fun t => paired (g t) i)) ↔
      MatLow z d (fun t => (g t).val) ∧ MatLow z d (fun t => ((g t)⁻¹).val) := by
  constructor
  · exact fun h => ⟨fun i j => h (false, i, j), fun i j => h (true, i, j)⟩
  · rintro ⟨h, k⟩ ⟨_ | _, i, j⟩
    · exact h i j
    · exact k i j

private theorem translate {g : Y → GL I E}
    (h : ∀ i, Low z d (fun t => paired (g t) i)) (a : GL I E) :
    ∀ i, Low z d (fun t => paired (a * g t) i) := by
  obtain ⟨f, b⟩ := paired_iff.mp h
  apply paired_iff.mpr
  simp only [_root_.mul_inv_rev, Units.val_mul]
  exact ⟨f.left _, b.right _⟩

private theorem polynomial {f : E → E} (h : Low (fun t : E => fun _ : Unit => t) d f) :
    ∃ p : Polynomial E, p.natDegree ≤ d ∧ ∀ t, p.eval t = f t := by
  open Polynomial in
    induction h with
    | const c => exact ⟨C c, by simp, by simp⟩
    | coord => exact ⟨X, by simp, by simp⟩
    | add _ _ a b =>
      obtain ⟨p, hp, ep⟩ := a
      obtain ⟨q, hq, eq⟩ := b
      exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, by simp [ep, eq]⟩
    | mul _ _ a b =>
      obtain ⟨p, hp, ep⟩ := a
      obtain ⟨q, hq, eq⟩ := b
      exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), by simp [ep, eq]⟩
    | mono _ le a =>
      obtain ⟨p, hp, ep⟩ := a
      exact ⟨p, hp.trans le, ep⟩

private theorem parameter {i j : I} (hij : i ≠ j) (g : GL I E) :
    ∀ a, Low (fun t : E => fun _ : Unit => t) 1
      (fun t => paired (GeneralLinearGroup.transvection i j hij t * g) a) := by
  let x (t : E) (_ : Unit) := t
  have pos : Low x 1 id := Low.coord ()
  have neg : Low x 1 (fun t => -t) := by simpa using pos.scale (-1)
  have tr {f : E → E} (h : Low x 1 f) :
      MatLow x 1 (fun t => Matrix.transvection i j (f t)) := by
    intro a b
    by_cases e : i = a ∧ j = b
    · simpa only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, ite_eq_left e] using
        (Low.const ((1 : Matrix I I E) a b)).add h
    · simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, ite_eq_right e]
      exact Low.const _
  apply paired_iff.mpr
  simp only [_root_.mul_inv_rev, Units.val_mul]
  exact ⟨(tr pos).right _, (tr neg).left _⟩

/-- Regard special linear matrices as invertible matrices over an extension
using the given embedding and `Matrix.SpecialLinearGroup.map`. -/
def liftGL (ι : k →+* E) : SpecialLinearGroup I k →* GL I E :=
  SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map ι)

private theorem lift_transvection (ι : k →+* E) {i j : I} (hij : i ≠ j) (t : k) :
    liftGL ι (SpecialLinearGroup.transvection hij t) =
      GeneralLinearGroup.transvection i j hij (ι t) := by
  apply Units.ext
  change ((↑(SpecialLinearGroup.transvection hij t) : Matrix I I k).map ι) =
    Matrix.transvection i j (ι t)
  rw [SpecialLinearGroup.transvection_coe, Matrix.map_add, Matrix.map_single, Matrix.map_one]
  · rfl
  all_goals simp

variable [Fintype k]

private theorem extend_zero (ι : k →+* E) (small : d < Fintype.card k)
    (g : GL I E) (det : g.val.det = 1) :
    ∀ f, Low paired d f → (∀ a : SpecialLinearGroup I k, f (liftGL ι a) = 0) → f g = 0 := by
  have mem : g ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup I E →* GL I E).range :=
    ⟨⟨g.val, det⟩, Units.ext rfl⟩
  rw [GeneralLinearGroup.range_toGL_eq_closure_transvections] at mem
  let P (y : GL I E) :=
    ∀ f, Low paired d f → (∀ a : SpecialLinearGroup I k, f (liftGL ι a) = 0) → f y = 0
  have step {i j} (hij : i ≠ j) (c : E) (y : GL I E) (prev : P y) :
      P (GeneralLinearGroup.transvection i j hij c * y) := by
    intro f hf zero
    obtain ⟨p, deg, ev⟩ := polynomial (hf.comp
      (fun t => GeneralLinearGroup.transvection i j hij t * y) (parameter hij y))
    have ez (t : k) : p.eval (ι t) = 0 := by
      rw [ev, ← lift_transvection ι hij]
      apply prev (fun w => f (liftGL ι (SpecialLinearGroup.transvection hij t) * w))
      · exact hf.comp _ (translate (g := id) (fun a => .coord a) _)
      intro a
      rw [← map_mul, zero]
    have eq := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero ι.injective ez (deg.trans_lt small)
    rw [← ev c, eq, Polynomial.eval_zero]
  change P g
  clear det
  induction mem using Subgroup.closure_induction_left with
  | one =>
    intro f _ h
    simpa only [map_one] using h 1
  | mul_left a ha y _ ih =>
    obtain ⟨i, j, c, hij, _, h⟩ := ha
    rw [show a = GeneralLinearGroup.transvection i j hij c from Units.ext h]
    exact step hij c y ih
  | inv_mul_cancel a ha y _ ih =>
    obtain ⟨i, j, c, hij, _, h⟩ := ha
    rw [show a = GeneralLinearGroup.transvection i j hij c from Units.ext h]
    rw [show (GeneralLinearGroup.transvection i j hij c)⁻¹ =
      GeneralLinearGroup.transvection i j hij (-c) from Units.ext rfl]
    exact step hij (-c) y ih

/-- Number of ordered padded words of length `d` in paired entries of matrices
of size `n`. -/
def lengthBound (n d : ℕ) := (2 * (n * n) + 1) ^ d

/-- For a finite field embedded in a field extension and a symmetric
generating set containing one in its special linear group, there is a
bounded list of bounded-length words detecting nonvanishing on the
special linear group over the extension. The degree in paired entries
must be below the field size. Use
`Matrix.GeneralLinearGroup.range_toGL_eq_closure_transvections` and
`Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`. -/
theorem escape [DecidableEq k] (ι : k →+* E) (small : d < Fintype.card k)
    {A : Finset (SpecialLinearGroup I k)} (symm : A⁻¹ = A) (one : 1 ∈ A)
    (gen : Subgroup.closure (A : Set (SpecialLinearGroup I k)) = ⊤) :
    ∃ U : Finset (SpecialLinearGroup I k), U.card ≤ lengthBound (Fintype.card I) d ∧
      U ⊆ A ^ lengthBound (Fintype.card I) d ∧
      Detects paired d (fun g : GL I E => g.val.det = 1) (fun a : U => liftGL ι a.val) := by
  let z := paired ∘ (liftGL ι : SpecialLinearGroup I k →* GL I E)
  have left (a : SpecialLinearGroup I k) (_ : a ∈ A) (i) :
      Low z 1 (fun g => z (a * g) i) := by
    simp only [z, Function.comp_apply, map_mul]
    exact translate (g := liftGL ι) (z := z) (fun j => .coord j) _ i
  obtain ⟨U, card, len, hit⟩ := short_words z d symm one gen left
  simp only [Fintype.card_prod, Fintype.card_bool] at card len
  refine ⟨U, card, len, ?_⟩
  intro f hf g det ne
  by_contra! h
  apply ne
  apply extend_zero ι small g det f hf
  intro a
  by_contra bad
  obtain ⟨b, hb, hn⟩ := hit _ (hf.comp (liftGL ι) (fun j => .coord j)) a bad
  exact hn (h ⟨b, hb⟩)

end MetaMathlibExt.SpecialLinearGrowth
