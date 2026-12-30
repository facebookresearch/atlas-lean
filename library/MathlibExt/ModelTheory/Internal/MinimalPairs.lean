/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.TupleProbe
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum
import MathlibExt.ModelTheory.Internal.JunctionForm
import MathlibExt.ModelTheory.Internal.RigidWords

/-! # Minimal pairs have bounded width

A pair of elements is minimal (`Rigid`) if no pair of smaller total width reaches it. For `r ≥ 2`,
both elements of a minimal pair have bounded width, with a bound for each number of products and
each finite alphabet of names (`rigid_two`).
-/

@[expose] public section

namespace Palette.Internal
open Merz
variable {r : ℕ} {ι : Type}

private lemma covers_sum {k : ℕ} {u : ι → C} (z : Fin k → C) {a : F r} (h : Covers u a) :
    Covers (Sum.elim u z) a := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨extend l, by simpa using hl, ev_extend _ _ _⟩

private lemma over_sym (u : ι → C) : Diagram.Over u (Diagram.sym r (0 : Fin 1)) := by
  intro a ha
  have hs : Merz.syl (Diagram.sym r (0 : Fin 1)) =
      [(⟨true, (FreeGroup.of (0 : Fin 1) : F 1)⟩ : Σ i, Diagram.Part r 1 i)] :=
    Merz.syl_eq ⟨by simp [FreeGroup.of_ne_one], List.isChain_singleton _⟩
      (by simp [Merz.pr, Diagram.sym, Diagram.vars])
  rw [hs] at ha
  simp at ha

/-- For `r ≥ 2`, the values of two words at one wide element do not form a minimal pair if both are
wide; the coefficients of the words are covered by a palette. -/
private lemma not_rigid_specialize (hr : 2 ≤ r) (M : ℕ) (ι : Type) [Finite ι] (d : ℕ) :
    ∃ b : ℕ, ∀ (u : ι → C) (z : Fin d → C) (w : Fin 2 → Diagram.Formal r 1) (X : F r),
      (∀ i, Diagram.Over (Sum.elim u z) (w i)) → b < size X →
      (∀ i, b < size (Diagram.specialize (fun _ => X) (w i))) →
        ¬ Rigid M u (fun i => Diagram.specialize (fun _ => X) (w i)) := by
  obtain ⟨k, hk⟩ := oneVar_probe hr M (ι ⊕ Fin d)
  obtain ⟨c, hc⟩ := size_specialize_le (r := r) (ι ⊕ Fin d)
  refine ⟨2 * k + c + 1, fun u z w X hw hX hXw hrig => ?_⟩
  obtain ⟨w₀, hw₀, hg, H⟩ := hk (Sum.elim u z)
  have hw01 : w₀ ≠ 1 := by
    rintro rfl
    obtain ⟨L, h1, -, -, -, he⟩ := H [] (by simp) X (by omega)
    have e := he _ (over_sym _)
    rw [Diagram.specialize_sym, Diagram.specialize_sym, h1] at e
    have hX1 : size X = 0 := by rw [← e]; simp [size, width]
    omega
  have hreach : Reach M u (fun i => Diagram.specialize (fun _ => w₀) (w i))
      (fun i => Diagram.specialize (fun _ => X) (w i)) := by
    intro S hS
    obtain ⟨L, h1, hn, hp, hf, he⟩ := H S hS X (by omega)
    exact ⟨L, h1, hn, hp, fun a ha => hf a (covers_sum z ha), funext fun i => he _ (hw i)⟩
  have hcost := hrig _ hreach
  have hy : ∀ i, size (Diagram.specialize (fun _ => w₀) (w i)) ≤ 2 * k + c :=
    fun i => (hc _ (w i) w₀ hg hw01 (hw i)).trans (by omega)
  unfold cost at hcost
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hcost
  dsimp only at hcost
  have h0 := hy 0; have h1 := hy 1; have h0' := hXw 0; have h1' := hXw 1
  omega

/-- For `r ≥ 2`, one of the two coordinates of a minimal pair has bounded width. -/
private lemma pair_bound (hr : 2 ≤ r) : PairBound r 2 := by
  intro M ι _
  obtain ⟨b, hb⟩ := Diagram.rigid_pair_piece hr M ι
  obtain ⟨c, hc⟩ := not_rigid_specialize hr M ι b
  obtain ⟨K, hK⟩ := hb c
  refine ⟨max K c, fun u x hx i j hij => ?_⟩
  by_contra! h
  have hx' : ∀ l, max K c < size (x l) := by
    intro l
    rcases (show l = i ∨ l = j by omega) with rfl | rfl
    · exact h.1
    · exact h.2
  obtain ⟨z, y, w, hw, hy, he⟩ := hK u x hx (by have := hx' 0; omega)
  obtain rfl : (fun i => Diagram.specialize (fun _ => y 0) (w i)) = x := by
    funext i
    rw [← he i, show (fun _ : Fin 1 => y 0) = y from funext fun l => by rw [Subsingleton.elim l 0]]
  exact hc u z w (y 0) hw hy (fun i => (le_max_right _ _).trans_lt (hx' i)) hx

/-- For `r ≥ 2`, both coordinates of a minimal pair have bounded width. -/
theorem rigid_two (hr : 2 ≤ r) : RigidBound r 2 := rigid_bound hr (pair_bound hr)

end Palette.Internal
