/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import Mathlib.Data.EReal.Operations
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open MeasureTheory Real Set
open scoped ENNReal
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

/-- **Variational posterior formula for mutual information.** For finite observations $Y$
and targets $X$, let $K_y$ be the actual posterior. Among all posterior predictions $R_y$,
the prior entropy of $X$ minus the expected logarithmic loss of $R_Y$ has greatest value
$I(Y;X)$ in bits, attained by $K$. A prediction ruling out an observed target can have score
$-\infty$, and the choice on zero-probability observation rows has no effect.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §4.1, Theorem 4.4 and (4.7)–(4.8), p. 70, specialized to finite alphabets,
in bits. The maximization here allows all row predictions, including mass outside the prior
support.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_variational_posterior_information {Y X : Type*} [Fintype Y] [Fintype X]
    (p : PMF (Y × X)) (K : Y → PMF X)
    (hK : ∀ y x, p (y, x) = (p.map Prod.fst) y * K y x) :
    let score := fun R : Y → PMF X => (shannonEntropy (p.map Prod.snd) : EReal) -
      ((∑ y, (p.map Prod.fst) y * crossEntropy (K y) (R y) : ℝ≥0∞) : EReal)
    score K = (finiteMutualInformation p : EReal) ∧
      IsGreatest (Set.range score) (finiteMutualInformation p : EReal) := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let u := p.map Prod.fst
  let H := ∑ y, (u y).toReal * shannonEntropy (K y)
  have hi : finiteMutualInformation p = shannonEntropy (p.map Prod.snd) - H := by
    have he : shannonEntropy p = shannonEntropy u + H := by
      dsimp only [H, shannonEntropy]; rw [Fintype.sum_prod_type]
      simp_rw [hK, ENNReal.toReal_mul, negMulLog_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, sum_toReal_eq_one, one_mul]
      simp only [add_div, Finset.sum_div, mul_div_assoc,u]
    rw [finiteMutualInformation_eq,he]; dsimp only [u]; ring
  let L := fun R : Y → PMF X => ∑ y, u y * crossEntropy (K y) (R y)
  have hl : L K = ENNReal.ofReal H := by
    dsimp only [L,H]
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg ENNReal.toReal_nonneg
      (shannonEntropy_nonneg (K y)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (u.apply_ne_top _),
      (crossEntropy_eq_shannonEntropy_iff (K y) (K y)).mpr rfl]
  have hn : 0 ≤ H := Finset.sum_nonneg fun y _ =>
    mul_nonneg ENNReal.toReal_nonneg (shannonEntropy_nonneg (K y))
  let score := fun R : Y → PMF X => (shannonEntropy (p.map Prod.snd) : EReal) - (L R : EReal)
  have hs : score K = (finiteMutualInformation p : EReal) := by
    dsimp only [score]; rw [hl,EReal.coe_ennreal_ofReal,max_eq_left hn,hi,EReal.coe_sub]
  refine ⟨hs, ⟨⟨K,hs⟩, ?_⟩⟩
  rintro _ ⟨R,rfl⟩
  change score R ≤ _
  rw [← hs]
  apply EReal.sub_le_sub le_rfl
  have hle : L K ≤ L R := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (by
      rw [(crossEntropy_eq_shannonEntropy_iff (K y) (K y)).mpr rfl]
      exact shannonEntropy_le_crossEntropy _ _)
    bot_le
  exact_mod_cast hle

end InformationTheory
