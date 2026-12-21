/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ShortCycleMinorCutoff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace ShortCycleMinorCutoffTest
open Matrix Matrix.CycleCutoff Finset Function
open scoped Matrix BigOperators

private def square (x : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, x; 1, 0, 1, 0; 0, 1, 0, 1; x, 0, 1, 0]

private abbrev pm (A : Matrix (Fin 4) (Fin 4) ℤ) (s : Finset (Fin 4)) :=
  (A.submatrix (Subtype.val : s → Fin 4) Subtype.val).det

private def realSq (x : ℤ) := (square x).map (Int.castRingHom ℝ)

private lemma sym (x : ℤ) : (realSq x).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

-- The two signs on the closing edge are indistinguishable in every principal block through
-- order three. Their order-four determinants are nevertheless different.

private lemma square_data : (∀ s : Finset (Fin 4),
  s.card ≤ 3 → pm (square 1) s = pm (square (-1)) s) ∧
    (square 1).det = 0 ∧ (square (-1)).det = 4 := by
  refine ⟨?_, by decide, by decide⟩
  intro s; fin_cases s <;> decide

example : ¬ ShortCyclesSpan (SimpleGraph.fromRel (fun i j ↦ realSq 1 i j ≠ 0)) 3 := by
  intro span
  have equal (s : Finset (Fin 4)) (hs : s.card ≤ 3) := congrArg (Int.castRingHom ℝ)
    (square_data.1 s hs)
  unfold pm at equal; simp only [RingHom.map_det] at equal
  obtain ⟨d, _, eq⟩ := (recovery_iff_shortCyclesSpan (realSq 1) (sym 1) (by decide :
    3 ≤ 3)).mpr span
    (realSq (-1)) (sym _) equal
  have zd (x : ℤ) : (realSq x).det = ((square x).det : ℝ) := ((Int.castRingHom ℝ).map_det _).symm
  have t := congrArg Matrix.det eq
  rw [det_mul, det_mul, zd, zd, square_data.2.1, square_data.2.2] at t; norm_num at t

-- All edges except {1,3}: adding the chord {0,2} splits the square into two triangles.

private def chorded : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬(i = 1 ∧ j = 3 ∨ i = 3 ∧ j = 1)
  symm := ⟨fun i j h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
private instance decidableRel_chorded : DecidableRel chorded.Adj := fun i j ↦ inferInstanceAs
  (Decidable (i ≠ j ∧ ¬(i = 1 ∧ j = 3 ∨ i = 3 ∧ j = 1)))

private abbrev edgeVec {r} (f : Fin r → Fin 4) : Sym2 (Fin 4) → ZMod 2 :=
  ∑ i, Pi.single s(f i, f (finRotate r i)) 1

private def tri₁ : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2],
  by intro i j; fin_cases i <;> fin_cases j <;> decide⟩

private def tri₂ : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3],
  by intro i j; fin_cases i <;> fin_cases j <;> decide⟩

example : ShortCyclesSpan chorded 3 := by
  unfold ShortCyclesSpan; dsimp only
  apply le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨r, v, pos, steps, _, rfl⟩; exact ⟨r, v, pos, steps, by simp, rfl⟩
  · rintro _ ⟨r, v, pos, steps, _, rfl⟩
    have three (f : Fin 3 ↪ Fin 4) (h : ∀ i, chorded.Adj (f i) (f (finRotate 3 i))) :
        edgeVec f ∈ Submodule.span (ZMod 2) {c | ∃ (r : ℕ) (v : Fin r ↪ Fin 4),
          3 ≤ r ∧ (∀ i, chorded.Adj (v i) (v (finRotate r i))) ∧
          (true = true → r ≤ 3 ∧ ∀ i j, chorded.Adj (v i) (v j) → j = finRotate r i ∨ i =
            finRotate r j) ∧ c = edgeVec v} := by
      apply Submodule.subset_span; refine ⟨3, f, le_rfl, h, fun _ ↦ ⟨le_rfl, ?_⟩, rfl⟩
      intro i j adj; have ne : i ≠ j := fun e ↦ adj.ne (congrArg f e)
      exact (show ∀ i j : Fin 3, i ≠ j → j = finRotate 3 i ∨ i = finRotate 3 j by decide) i j ne
    have card : r ≤ 4 := by simpa using Fintype.card_le_of_injective _ v.injective
    interval_cases r
    · exact three v steps
    · have four : edgeVec v = edgeVec tri₁ + edgeVec tri₂ := by
        have enum : ∀ a b c d : Fin 4, let f := ![a, b, c, d]; Injective f →
            (∀ i, chorded.Adj (f i) (f (finRotate 4 i))) → ∀ x y : Fin 4,
            (∑ i, (if s(f i, f (finRotate 4 i)) = s(x, y) then (1:ZMod 2) else 0)) =
            (∑ i, (if s(tri₁ i, tri₁ (finRotate 3 i)) = s(x, y) then 1 else 0)) +
            (∑ i, (if s(tri₂ i, tri₂ (finRotate 3 i)) = s(x, y) then 1 else 0)) := by
              intro a; fin_cases a <;> decide
        have tab : (fun i ↦ v i) = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
        have e := enum (v 0) (v 1) (v 2) (v 3); dsimp only at e; rw [← tab] at e
        funext edge; induction edge using Sym2.ind with
        | _ x y => simpa [edgeVec, Finset.sum_apply, Pi.single_apply,
          eq_comm] using e v.injective steps x y
      change edgeVec v ∈ _; rw [four]
      exact Submodule.add_mem _ (three tri₁ (by decide)) (three tri₂ (by decide))

end ShortCycleMinorCutoffTest
