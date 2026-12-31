/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.VCClassCovering

/-!
# Tests for the covering numbers and Rademacher complexity of the 0-1 loss of a VC class

The class of all binary classifiers on a two-point set has finite VC dimension $d$. With
$e = \exp(1)$, on every labelled sample of size $5$:

* the loss vectors have empirical covering number at scale $1/2$ at most $2 (20e)^d$;
* their empirical Rademacher complexity is at most $(14 + 36\sqrt d)/\sqrt 5$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.VCClassCoveringTests

open Real Cslib.MachineLearning.PACLearning Cslib.MachineLearning.Rademacher

-- The class of all binary classifiers on a two-point set has finite VC dimension.
private theorem hasFiniteVCDim_univ : HasFiniteVCDim (Set.univ : ConceptClass (Fin 2) Bool) :=
  hasFiniteVCDim_iff.2 ⟨2, fun W _ ↦ by simpa using W.card_le_univ⟩

/-- The covering number of the loss vectors at scale one half. -/
example (S : Fin 5 → Fin 2 × Bool) :
    ((empiricalCoveringNumber (1 / 2) ((· + 0) '' sampleValues
        ((fun h ↦ zeroOneLoss h) '' (Set.univ : ConceptClass (Fin 2) Bool)) S)).toNat : ℝ) ≤
      2 * (5 * exp 1 / ((1 / 2 : NNReal) : ℝ) ^ 2) ^ vcDim (Set.univ : ConceptClass (Fin 2) Bool) :=
  empiricalCoveringNumber_zeroOneLoss_le_pow hasFiniteVCDim_univ S 0 (by norm_num) (by norm_num)

/-- The Rademacher complexity of the loss vectors on a sample of size five. -/
example (S : Fin 5 → Fin 2 × Bool) :
    rademacherComplexity (sampleValues
        ((fun h ↦ zeroOneLoss h) '' (Set.univ : ConceptClass (Fin 2) Bool)) S) ≤
      (14 + 36 * √(vcDim (Set.univ : ConceptClass (Fin 2) Bool))) / √5 := by
  simpa using rademacherComplexity_zeroOneLoss_le hasFiniteVCDim_univ (by norm_num) S

end CSLibExtTest.MachineLearning.VCClassCoveringTests
