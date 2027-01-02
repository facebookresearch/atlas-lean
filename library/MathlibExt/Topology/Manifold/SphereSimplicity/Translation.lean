/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Manifold.SphereSimplicity.Periodization
public import MathlibExt.Topology.Manifold.SphereSimplicity.Support
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# A commutator from disjoint translates

On nonnegative strips use conjugates of the given map, and on negative strips
use the identity. Translation by one strip cancels every copy but the first.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set
open scoped commutatorElement

variable {E : Type*} {r : ℝ}

private def slide (r : ℝ) (k : ℤ) (x : E × ℝ) := shift (4 * k * r) x

private lemma slide_add (r : ℝ) (i j : ℤ) (x : E × ℝ) :
    slide r i (slide r j x) = slide r (j + i) x := by
  unfold slide
  rw [shift_add, Int.cast_add, mul_add, add_mul]

@[simp] private lemma slide_zero (r : ℝ) (x : E × ℝ) : slide r 0 x = x := by simp [slide]

private lemma slide_height (hr : 0 < r) (k : ℤ) (x : E × ℝ) :
    (slide r k x).2 / r = x.2 / r + 4 * k := by
  unfold slide
  rw [shift_snd, add_div, mul_div_cancel_right₀ _ hr.ne']

private lemma slide_cover (hr : 0 < r) (x : E × ℝ) :
    ∃ (k : ℤ) (y : E × ℝ), |y.2 / r| ≤ 2 ∧ slide r k y = x := by
  obtain ⟨k, hk⟩ := strip_index (x.2 / r + 2)
  exact ⟨k, slide r (-k) x, by rw [slide_height hr, Int.cast_neg]; grind,
    by rw [slide_add, neg_add_cancel, slide_zero]⟩

variable [NormedAddCommGroup E]

private def copyAt (f : (E × ℝ) ≃ₜ (E × ℝ)) (k : ℤ) : (E × ℝ) ≃ₜ (E × ℝ) :=
  if 0 ≤ k then f else 1

private lemma copy_fixed (hr : 0 < r) (f : (E × ℝ) ≃ₜ (E × ℝ))
    (hf : ∀ x, r ≤ ‖x‖ → f x = x) (k : ℤ) (x : E × ℝ) (hx : 1 ≤ |x.2 / r|) :
    copyAt f k x = x := by
  rw [abs_div, abs_of_pos hr, le_div_iff₀ hr, one_mul] at hx
  have h : r ≤ ‖x‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_of_le_right hx
  simp [copyAt, hf x h, apply_ite (fun g : (E × ℝ) ≃ₜ (E × ℝ) => g x)]

private lemma copy_maps (hr : 0 < r) (f : (E × ℝ) ≃ₜ (E × ℝ))
    (hf : ∀ x, r ≤ ‖x‖ → f x = x) (k : ℤ) (x : E × ℝ) (hx : |x.2 / r| ≤ 2) :
    |(copyAt f k x).2 / r| ≤ 2 := by
  by_contra! h
  have he := (copyAt f k).injective (copy_fixed hr f hf k (copyAt f k x) (by grind))
  rw [he] at h
  exact hx.not_gt h

private lemma paste_copies (hr : 0 < r) (f : (E × ℝ) ≃ₜ (E × ℝ))
    (hf : ∀ x, r ≤ ‖x‖ → f x = x) :
    ∃ F : E × ℝ → E × ℝ, Continuous F ∧ ∀ (k : ℤ) (x : E × ℝ), |x.2 / r| ≤ 2 →
      F (slide r k x) = slide r k (copyAt f k x) := by
  let s (k : ℤ) : Set (E × ℝ) := {x | |x.2 / r - 4 * k| ≤ 2}
  let g (k : ℤ) (x : E × ℝ) := slide r k (copyAt f k (slide r (-k) x))
  have fixed (k : ℤ) (x : E × ℝ) (hx : 1 ≤ |x.2 / r - 4 * k|) : g k x = x := by
    unfold g
    rw [copy_fixed hr f hf _ _ (by rw [slide_height hr, Int.cast_neg]; grind),
      slide_add, neg_add_cancel, slide_zero]
  have cover (x : E × ℝ) : ∃ k, x ∈ s k := by
    obtain ⟨k, y, hy, rfl⟩ := slide_cover hr x
    exact ⟨k, by simp [s, slide_height hr, hy]⟩
  have hc (k : ℤ) : IsClosed (s k) :=
    isClosed_le (by fun_prop) continuous_const
  have cg (k : ℤ) : Continuous (g k) :=
    (continuous_shift _).comp ((copyAt f k).continuous.comp (continuous_shift _))
  have agree (k j : ℤ) (lt : k < j) (x : E × ℝ) (hx : x ∈ s k) (hy : x ∈ s j) : g k x = g j x := by
    have : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
    simp only [s, mem_ofPred_eq] at hx hy
    rw [fixed k x (by grind), fixed j x (by grind)]
  obtain ⟨F, cF, hF⟩ := paste_strips (continuous_snd.div_const r) s g cover hc
    (fun _ _ h => le_trans h (by grind : (2 : ℝ) ≤ 5)) (fun k => (cg k).continuousOn) agree
  refine ⟨F, cF, fun k x hx => ?_⟩
  rw [hF k (show slide r k x ∈ s k by simp [s, slide_height hr, hx])]
  unfold g
  rw [slide_add, add_neg_cancel, slide_zero]


private lemma copies_left (hr : 0 < r) {f : (E × ℝ) ≃ₜ (E × ℝ)}
    (hf : ∀ x, r ≤ ‖x‖ → f x = x) {F G : E × ℝ → E × ℝ}
    (hF : ∀ (k : ℤ) (x : E × ℝ), |x.2 / r| ≤ 2 → F (slide r k x) = slide r k (copyAt f k x))
    (hG : ∀ (k : ℤ) (x : E × ℝ), |x.2 / r| ≤ 2 →
      G (slide r k x) = slide r k (copyAt f.symm k x)) : Function.LeftInverse G F := by
  intro y
  obtain ⟨k, x, hx, rfl⟩ := slide_cover hr y
  rw [hF k x hx, hG k _ (copy_maps hr f hf k x hx)]
  unfold copyAt
  split <;> simp

private lemma shift_copy (hr : 0 < r) (f : (E × ℝ) ≃ₜ (E × ℝ))
    (hf : ∀ x, r ≤ ‖x‖ → f x = x) (k : ℤ) (x : E × ℝ) (hx : |x.2 / r| ≤ 2) :
    slide r (k + 1) (copyAt f (k + 1) x) = f (slide r (k + 1) (copyAt f k x)) := by
  by_cases e : k = -1
  · subst k
    simp [copyAt]
  have h := copy_maps hr f hf k x hx
  have h₁ : 1 ≤ |(slide r (k + 1) (copyAt f k x)).2 / r| := by
    rw [slide_height hr]
    rcases le_or_gt 0 (k + 1) with ha | ha
    · have : (1 : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
      grind
    have : ((k + 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k + 1 ≤ -1 by omega)
    grind
  have h₂ := copy_fixed hr f hf 0 _ h₁
  rw [copyAt, ite_eq_left le_rfl] at h₂
  rw [h₂]
  simp only [copyAt, show 0 ≤ k + 1 ↔ 0 ≤ k by omega]

/-- On the product of a normed additive commutative group with the line, a
homeomorphism fixing every point of norm at least `r > 0` is a commutator of
homeomorphisms of displacement at most `2r` and `4r`, respectively. -/
theorem translate_commutator (hr : 0 < r) (f : (E × ℝ) ≃ₜ (E × ℝ))
    (hf : ∀ x, r ≤ ‖x‖ → f x = x) :
    ∃ F T : (E × ℝ) ≃ₜ (E × ℝ), (∀ x, dist (F x) x ≤ 2 * r) ∧
      (∀ x, dist (T x) x ≤ 4 * r) ∧ ⁅F, T⁆ = f := by
  have hg (x) (h : r ≤ ‖x‖) : f.symm x = x := f.symm_apply_eq.mpr (hf x h).symm
  obtain ⟨F, cF, hF⟩ := paste_copies hr f hf
  obtain ⟨G, cG, hG⟩ := paste_copies hr f.symm hg
  let A : (E × ℝ) ≃ₜ (E × ℝ) :=
    ⟨⟨F, G, copies_left hr hf hF hG, copies_left hr hg hG hF⟩, cF, cG⟩
  let T : (E × ℝ) ≃ₜ (E × ℝ) :=
    ⟨⟨slide r 1, slide r (-1), fun x => by rw [slide_add, add_neg_cancel, slide_zero],
      fun x => by rw [slide_add, neg_add_cancel, slide_zero]⟩, continuous_shift _,
      continuous_shift _⟩
  refine ⟨A, T, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨k, x, hx, rfl⟩ := slide_cover hr y
    change dist (F _) _ ≤ _
    rw [hF _ _ hx]
    have he : dist (copyAt f k x) x ≤ 2 * r := by
      unfold copyAt
      split
      · exact dist_of_support f hr hf x
      simpa using (show 0 ≤ 2 * r by positivity)
    simpa [slide, shift, Prod.dist_eq] using he
  · intro x
    change dist (slide r 1 x) x ≤ _
    simp [slide, shift, Prod.dist_eq, abs_of_pos hr, hr.le]
  have eq : A * T = f * T * A := by
    apply Homeomorph.ext
    intro y
    obtain ⟨k, x, hx, rfl⟩ := slide_cover hr y
    change F (slide r 1 (slide r k x)) = f (slide r 1 (F (slide r k x)))
    rw [slide_add, hF _ _ hx, hF _ _ hx, slide_add]
    exact shift_copy hr f hf k x hx
  rw [commutatorElement_def, eq]
  group

end MathlibExt.Topology.Manifold.SphereSimplicity
