/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzContinuedFractionFourSquaresHurwitzFourSquares

open Complex MetaMathlibExt

-- At equality the denominator alone represents w. Otherwise both terms contribute.
example (w x y : ℕ) (hw : Odd w) (hsq : ¬ IsSquare w)
    (hx : 2 * x < w) (hy : 2 * y < w) (hm : w ∣ x ^ 2 + y ^ 2 + 1) :
    let z : ℂ := (x + y * I) / w
    ∃! n, HurwitzLegal z (n + 1) ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt w ∧
      Real.sqrt w < ‖hurwitzQ z (n + 1)‖ ∧
      (‖hurwitzQ z n‖ = Real.sqrt w ∨
        (w : ℝ) = normSq ((x + y * I) * hurwitzQ z n - w * hurwitzP z n) +
          normSq (hurwitzQ z n)) := by
  obtain ⟨n, ⟨hn, hq, hr, he⟩, hu⟩ := hurwitz_four_squares w x y hw hsq hx hy hm
  refine ⟨n, ⟨hn, hq, hr, or_iff_not_imp_left.mpr he⟩, ?_⟩
  rintro m ⟨hl, h₁, h₂, h⟩
  exact hu m ⟨hl, h₁, h₂, fun hne => h.resolve_left hne⟩

-- For (1 + i) / 3 the first reciprocal has two half-integral coordinates.
example :
    let z : ℂ := (1 + I) / 3
    HurwitzLegal z 1 ∧ Real.sqrt 3 < ‖hurwitzQ z 1‖ ∧
      (3 : ℝ) = normSq ((1 + I) * hurwitzQ z 0 - 3 * hurwitzP z 0) +
        normSq (hurwitzQ z 0) := by
  let z : ℂ := (1 + I) / 3
  have h := hurwitz_four_squares 3 1 1 ⟨1, rfl⟩ (by
    rintro ⟨n, hn⟩
    rcases le_or_gt n 1 with h | h
    · nlinarith
    · nlinarith) (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h
  obtain ⟨n, ⟨hl, hq, hr, he⟩, _⟩ := h
  have hfirst : Real.sqrt 3 < ‖hurwitzQ z 1‖ := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num), ← normSq_eq_norm_sq]
    rw [(hurwitzPQ_recursion z 0).2.2.2.1]
    norm_num [hurwitzDigit, hurwitzIter, hurwitzRound, z, normSq_apply, div_re, div_im,
      inv_re, inv_im, mul_re, mul_im]
  have hn : n = 0 := by
    by_contra hn
    have hmono (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : ‖hurwitzQ z 1‖ ≤ ‖hurwitzQ z k‖ := by
      induction hk with
      | refl => exact le_rfl
      | step h ih =>
        exact (ih (by omega)).trans (norm_hurwitzQ_lt_succ z _ (fun j hj => hl j (by omega))).le
    exact hfirst.not_ge ((hmono n (by omega) le_rfl).trans hq)
  subst n
  refine ⟨hl, hr, he ?_⟩
  rw [(hurwitzPQ_recursion _ 0).2.1, norm_one]
  intro h
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
