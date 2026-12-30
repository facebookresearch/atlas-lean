/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import MathlibExt.GroupTheory.WiegoldNormalRank.GlueCells
public import MathlibExt.GroupTheory.WiegoldNormalRank.SeparateLetters
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic.Linarith

/-!
# Prescribing steps along a chain of overlapping intervals

Intervals of the same color have disjoint interiors. Each letter can therefore be assigned an
exact step inside its own interval without disturbing any other step of that color.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Set

variable {ι S : Type*} [Monoid S]

/-- The open interval of length two centered at `c`. -/
public abbrev cell (c : ℝ) := Ioo (c - 1) (c + 1)

private noncomputable def chart (c : ℝ) : ℝ ≃o cell c :=
  (orderIsoIooNegOneOne ℝ).trans {
    toFun := fun x ↦ ⟨c + x, by constructor <;> linarith [x.property.1, x.property.2]⟩
    invFun := fun y ↦ ⟨y - c, by constructor <;> linarith [y.property.1, y.property.2]⟩
    left_inv := fun x ↦ Subtype.ext (by dsimp; linarith)
    right_inv := fun x ↦ Subtype.ext (by dsimp; linarith)
    map_rel_iff' := fun {x y} ↦ show c + x.val ≤ c + y.val ↔ x.val ≤ y.val from
      add_le_add_iff_left c }

/-- Realize an exact step on one cell. -/
public theorem step_on_cell (ρ : S →* ℝ ≃o ℝ) (g : S) (hg : ρ g ≠ 1) (c : ℝ)
    (x y : cell c) : ∃ τ : S →* cell c ≃o cell c, τ g x = y := by
  let e := (chart c).symm
  obtain ⟨σ, hs⟩ := exists_action_step ρ hg (e x) (e y)
  exact ⟨pullOrderAction σ e, e.symm_apply_eq.mpr hs⟩

/-- Realize a reversed ordering of the two letter images inside a prescribed cell. -/
public theorem separate_on_cell (ρ : S →* ℝ ≃o ℝ) {f g : S} (hg : ρ f ≠ ρ g) (c : ℝ)
    {x y : cell c} (hxy : x < y) : ∃ τ : S →* cell c ≃o cell c, τ g y < τ f x := by
  let e := (chart c).symm
  obtain ⟨σ, hs⟩ := exists_action_separating_letters ρ hg (e.strictMono hxy)
  exact ⟨pullOrderAction σ e, e.symm.strictMono hs⟩

/-- Prescribe one motion per disjoint cell with a single global action. The complement of all
cells is fixed pointwise, including when the family of cells is infinite. -/
public theorem prescribe_cells (ρ : S →* ℝ ≃o ℝ) (g : ι → S) (hg : ∀ i, ρ (g i) ≠ 1)
    (c x y : ι → ℝ) (hd : Pairwise fun i j ↦ Disjoint (cell (c i)) (cell (c j)))
    (hx : ∀ i, x i ∈ cell (c i)) (hy : ∀ i, y i ∈ cell (c i)) :
    ∃ σ : S →* ℝ ≃o ℝ, (∀ i, σ (g i) (x i) = y i) ∧
      ∀ h : S, ∀ z, (∀ i, z ∉ cell (c i)) → σ h z = z := by
  have hlocal (i : ι) : ∃ τ : S →* cell (c i) ≃o cell (c i),
      τ (g i) ⟨x i, hx i⟩ = ⟨y i, hy i⟩ := step_on_cell ρ _ (hg i) _ _ _
  choose τ hτ using hlocal
  have hc (i : ι) : (cell (c i)).OrdConnected := inferInstance
  refine ⟨glueActions hd hc τ, ?_, ?_⟩
  · intro i
    exact (glueActions_inside hd hc τ _ (hx i)).trans (congrArg Subtype.val (hτ i))
  · intro h z hz
    exact glueActions_outside hd hc τ h (not_exists.mpr hz)

private theorem spaced_cells (n : ℕ) (c : ℝ) : Pairwise fun i j : Fin n ↦
    Disjoint (cell (2 * (i.val : ℝ) + c)) (cell (2 * (j.val : ℝ) + c)) := by
  intro i j h
  apply disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne h with h | h
  · have hgap : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hi.2, hj.1]
  · have hgap : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hj.2, hi.1]

open Monoid.Coprod

/-- The prefix consisting of the first `n` alternating pairs, in multiplication order. -/
@[expose] public def pairedWord {A B : Type*} [Monoid A] [Monoid B] (a : ℕ → A) (b : ℕ → B) :
    ℕ → A ∗ B
  | 0 => 1
  | n + 1 => pairedWord a b n * inl (a n) * inr (b n)

private def mark (δ : ℝ) (j : ℕ) : ℝ := if j = 0 then 1 else 2 * j + 1 - δ

private theorem mark_succ (δ : ℝ) (j : ℕ) : mark δ (j + 1) = 2 * j + 3 - δ := by
  simp [mark]
  linarith

private theorem first_steps {A : Type*} [Group A] (ρ : A →* ℝ ≃o ℝ) (a : ℕ → A) (n : ℕ)
    (ha : ∀ i < n, ρ (a i) ≠ 1) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ σ : A →* ℝ ≃o ℝ, ∀ i < n, σ (a i)⁻¹ (mark δ i) = 2 * i + 2 - δ := by
  let c (i : Fin n) : ℝ := 2 * (i.val : ℝ) + 1
  have hx (i : Fin n) : mark δ i.val ∈ cell (c i) := by
    by_cases h : i.val = 0
    · simp [mark, h, c, cell]
    · change _ < _ ∧ _ < _
      simp only [mark, ite_eq_right h]
      dsimp [c]
      constructor <;> linarith
  have hy (i : Fin n) : 2 * (i.val : ℝ) + 2 - δ ∈ cell (c i) := by
    change _ < _ ∧ _ < _
    dsimp [c]
    constructor <;> linarith
  obtain ⟨σ, hs, _⟩ := prescribe_cells ρ (fun i : Fin n ↦ (a i.val)⁻¹)
    (fun i ↦ by simpa using ha i.val i.isLt) c _ _ (spaced_cells n 1) hx hy
  exact ⟨σ, fun i hi ↦ hs ⟨i, hi⟩⟩

private theorem second_steps {B : Type*} [Group B] (ρ : B →* ℝ ≃o ℝ) (b : ℕ → B) (n : ℕ)
    (hb : ∀ i < n, ρ (b i) ≠ 1) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ τ : B →* ℝ ≃o ℝ, ∀ i < n, τ (b i)⁻¹ (2 * i + 2 - δ) = mark δ (i + 1) := by
  let c (i : Fin n) : ℝ := 2 * (i.val : ℝ) + 2
  have hx (i : Fin n) : 2 * (i.val : ℝ) + 2 - δ ∈ cell (c i) := by
    change _ < _ ∧ _ < _
    dsimp [c]
    constructor <;> linarith
  have hy (i : Fin n) : mark δ (i.val + 1) ∈ cell (c i) := by
    rw [mark_succ]
    change _ < _ ∧ _ < _
    dsimp [c]
    constructor <;> linarith
  obtain ⟨τ, ht, _⟩ := prescribe_cells ρ (fun i : Fin n ↦ (b i.val)⁻¹)
    (fun i ↦ by simpa using hb i.val i.isLt) c _ _ (spaced_cells n 2) hx hy
  exact ⟨τ, fun i hi ↦ ht ⟨i, hi⟩⟩

/-- For `0 < n`, suppose each syllable in the first `n` alternating pairs acts nontrivially
in its given factor action. For every `0 < δ < 1`, there is a right action in which the word
carries `1` to `2n + 1 - δ`. -/
public theorem catenation_forward {A B : Type*} [Group A] [Group B] (ρ : A →* ℝ ≃o ℝ)
    (η : B →* ℝ ≃o ℝ) (a : ℕ → A) (b : ℕ → B) {n : ℕ} (hn : 0 < n)
    (ha : ∀ i < n, ρ (a i) ≠ 1) (hb : ∀ i < n, η (b i) ≠ 1) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ σ : A ∗ B →* ℝ ≃o ℝ, σ (pairedWord a b n)⁻¹ 1 = 2 * n + 1 - δ := by
  obtain ⟨σ, hs⟩ := first_steps ρ a n ha hd hd'
  obtain ⟨τ, ht⟩ := second_steps η b n hb hd hd'
  have go (j : ℕ) (hj : j ≤ n) : lift σ τ (pairedWord a b j)⁻¹ 1 = mark δ j := by
    induction j with
    | zero => simp [pairedWord, mark, RelIso.one_apply]
    | succ j ih =>
      have h : j < n := hj
      simp only [pairedWord, mul_inv_rev, map_mul, ← map_inv, lift_apply_inr, lift_apply_inl,
        RelIso.mul_apply, ih h.le, hs j h, ht j h]
  exact ⟨lift σ τ, by simpa [mark, hn.ne'] using go n le_rfl⟩

/-- For `0 < n`, suppose each syllable in the first `n` alternating pairs acts nontrivially
in its given factor action. For every `0 < δ < 1`, the reflected right action carries `-1`
to `-(2n + 1 - δ)`. -/
public theorem catenation_backward {A B : Type*} [Group A] [Group B] (ρ : A →* ℝ ≃o ℝ)
    (η : B →* ℝ ≃o ℝ) (a : ℕ → A) (b : ℕ → B) {n : ℕ} (hn : 0 < n)
    (ha : ∀ i < n, ρ (a i) ≠ 1) (hb : ∀ i < n, η (b i) ≠ 1) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ σ : A ∗ B →* ℝ ≃o ℝ, σ (pairedWord a b n)⁻¹ (-1) = -(2 * n + 1 - δ) := by
  obtain ⟨σ, hs⟩ := catenation_forward ρ η a b hn ha hb hd hd'
  exact ⟨reflectAction σ, show -(σ (pairedWord a b n)⁻¹ (- -1)) = _ by rw [neg_neg, hs]⟩

end MathlibExt.GroupTheory.WiegoldNormalRank
