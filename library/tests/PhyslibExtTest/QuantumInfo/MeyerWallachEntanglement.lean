/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.MeyerWallachEntanglement
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open MeyerWallach Matrix Complex Finset
open scoped Matrix

namespace MeyerWallachExamples

-- The sign and conjugation matter: det [[1,i],[i,1]] = 2. With a zero first row the mass
-- vanishes even when the second row is nonzero; no division by a chosen slice is valid there.
example : wedgeMass !![1, I; I, 1] = 4 ∧ wedgeMass !![0, 0; 1, I] = 0 := by
  constructor <;> rw [(minors_and_gram _).2] <;>
    norm_num [Fin.sum_univ_two, Finset.sum_filter, Complex.normSq_apply]

-- The three-qubit W state has reduced probabilities 2/3 and 1/3, and no local coherence.
-- Its Q differs from that of a three-qubit GHZ state, whose one-qubit probabilities are equal.
example : globalQ (wKet 2) = 8/9 ∧ globalQ (ghzKet 2) = 1 ∧
    (oneSiteState (wKet 2) 1).m 1 1 = 1/3 ∧ (oneSiteState (wKet 2) 1).m 0 1 = 0 := by
  obtain ⟨_, hg, hr, hw⟩ := ghz_and_w 1
  refine ⟨by norm_num at hw ⊢; exact hw, hg, ?_, ?_⟩ <;> rw [hr] <;> norm_num

/-- The state $|1\rangle\otimes(|00\rangle+|11\rangle)/\sqrt2$ as a three-site ket. -/
private def spectator : Ket (Fin 3 → Fin 2) :=
  ((Ket.basis (1 : Fin 2)).prod (Ket.MES (Fin 2))).relabel
    ((Fin.consEquiv (fun _ : Fin 3 ↦ Fin 2)).symm.trans
      ((Equiv.refl (Fin 2)).prodCongr (finTwoArrowEquiv (Fin 2))))

private lemma spectator_coeff (w : Fin 3 → Fin 2) : spectator w =
    (if 1 = w 0 then 1 else 0) * (if w 1 = w 2 then ((Real.sqrt 2 : ℂ)⁻¹) else 0) := by
  simp [spectator, Ket.relabel, Ket.apply, Ket.prod, Ket.basis, Ket.MES, finTwoArrowEquiv,
    Fin.consEquiv, Fin.tail, one_div]

private lemma insert3 (k : Fin 3) (a : Fin 2) (w : Fin 2 → Fin 2) :
    k.insertNth a w = (if k = 0 then ![a,w 0,w 1] else
      if k = 1 then ![w 0,a,w 1] else ![w 0,w 1,a]) := by
  fin_cases k <;> ext i <;> fin_cases i <;> rfl

private lemma wordsum (f : (Fin 2 → Fin 2) → ℂ) : (∑ x, f x) =
    f ![0,0] + f ![0,1] + (f ![1,0] + f ![1,1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finTwoArrowEquiv]

-- A pure spectator beside an entangled pair contributes zero, not one, to the average.
example : globalQ spectator = 2/3 := by
  rw [(purity_formula spectator).2]
  have he (k : Fin 3) : ((oneSiteState spectator k).purity : ℝ) =
      if k = 0 then 1 else 1/2 := by
    change (((oneSiteState spectator k).m * (oneSiteState spectator k).m).trace).re = _
    have e (a b : Fin 2) : (oneSiteState spectator k).m a b =
        ∑ w : Fin 2 → Fin 2, spectator (k.insertNth a w) *
          star (spectator (k.insertNth b w)) := rfl
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, e, wordsum]
    fin_cases k <;>
      norm_num [spectator_coeff, insert3, Complex.star_def, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt]
  simp_rw [he]; norm_num [Fin.sum_univ_succ]

end MeyerWallachExamples
