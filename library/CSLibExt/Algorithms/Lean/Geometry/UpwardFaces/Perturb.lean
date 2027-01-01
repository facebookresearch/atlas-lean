/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.UpwardFaces.Insertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

/-!
# Perturbing vertex positions

Move each vertex along a different vector on the parabola. Each determinant of three
positions is quadratic with a nonzero leading coefficient, and each height difference is
linear with a nonzero slope. A sufficiently small positive parameter avoids all ties.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Cslib.Algorithms.Lean.Geometry Filter Topology

private theorem nonzero_linear (a b : ℝ) (h : b ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t * b ≠ 0 := by
  by_cases ha : a = 0
  · have gt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact gt.mono fun t ht => by simpa [ha] using mul_ne_zero ht.ne' h
  · have cont : Continuous (fun t : ℝ => a + t * b) := by fun_prop
    exact cont.continuousWithinAt.tendsto.eventually_ne (by simpa using ha)

private theorem nonzero_quad (a b c : ℝ) (h : c ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t * (b + t * c) ≠ 0 := by
  by_cases ha : a = 0
  · have gt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact (gt.and (nonzero_linear b c h)).mono fun t ht => by
      simpa [ha] using mul_ne_zero ht.1.ne' ht.2
  · have cont : Continuous (fun t : ℝ => a + t * (b + t * c)) := by fun_prop
    exact cont.continuousWithinAt.tendsto.eventually_ne (by simpa using ha)

variable {V : Type*} [Finite V]

/-- Any condition holding throughout a neighborhood of a finite family of planar points
holds for some family with distinct heights and no three distinct indices collinear. -/
theorem perturb {f : V → ℝ × ℝ} {P : (V → ℝ × ℝ) → Prop} (h : ∀ᶠ g in 𝓝 f, P g) :
    ∃ g, P g ∧ Function.Injective (fun i => (g i).2) ∧
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → planarTurn (g i) (g j) (g k) ≠ 0 := by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat V
  let u (i : V) : ℝ := n i
  have inj : Function.Injective u := Nat.cast_injective.comp hn
  let g (t : ℝ) (i : V) := ((f i).1 + t * (u i)^2, (f i).2 + t * u i)
  have cont : Continuous g := by
    apply continuous_pi
    intro i
    unfold g
    fun_prop
  have zero : g 0 = f := by ext i <;> simp [g]
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, P (g t) :=
    cont.continuousWithinAt.eventually (by rw [zero]; exact h)
  have heights : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → (g t i).2 ≠ (g t j).2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    refine (nonzero_linear ((f i).2 - (f j).2) _ (sub_ne_zero.mpr (inj.ne e))).mono ?_
    intro t ht _ he
    apply ht
    change (f i).2 + t * u i = (f j).2 + t * u j at he
    linarith
  have triples : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      planarTurn (g t i) (g t j) (g t k) ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases e : i ≠ j ∧ j ≠ k ∧ k ≠ i
    · let b := ((f j).1 - (f i).1) * (u k - u i) +
          (u j ^ 2 - u i ^ 2) * ((f k).2 - (f i).2) -
          ((f j).2 - (f i).2) * (u k ^ 2 - u i ^ 2) - (u j - u i) * ((f k).1 - (f i).1)
      have hc := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (inj.ne e.1.symm))
        (sub_ne_zero.mpr (inj.ne e.2.2))) (sub_ne_zero.mpr (inj.ne e.2.1))
      refine (nonzero_quad (planarTurn (f i) (f j) (f k)) b _ hc).mono ?_
      intro t ht _ _ _
      convert ht using 2
      simp only [turn_eq, g, b]
      ring
    · exact Eventually.of_forall fun _ a b c => (e ⟨a, b, c⟩).elim
  obtain ⟨t, ht, he, hp⟩ := (good.and (heights.and triples)).exists
  exact ⟨g t, ht, fun i j h => Classical.byContradiction fun e => he i j e h, hp⟩

end SimpleGraph.UpwardFaces
