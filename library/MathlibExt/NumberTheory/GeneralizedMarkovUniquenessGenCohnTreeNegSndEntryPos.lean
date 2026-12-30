/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroupTrace
public import MathlibExt.NumberTheory.GeneralizedMarkovCharacteristic
public import MathlibExt.NumberTheory.GeneralizedMarkovCongruence
public import MathlibExt.NumberTheory.GeneralizedMarkovDiscriminant
public import MathlibExt.NumberTheory.GeneralizedMarkovModuloFour
public import MathlibExt.NumberTheory.GeneralizedMarkovEquation
public import MathlibExt.NumberTheory.GeneralizedMarkovEvenParameter
public import MathlibExt.NumberTheory.GeneralizedMarkovTwoSquares
public import MathlibExt.NumberTheory.GeneralizedMarkovVietaEq
public import MathlibExt.NumberTheory.GeneralizedSecondMarkovVieta
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessStep
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessVieta
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessParent
public import MathlibExt.NumberTheory.GeneralizedMarkovPrimePowerDiscriminant
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOddPrimePow
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOfCongruenceCountLeTwo
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnLabelInjectiveIndexStrictMono
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEq
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTripleReachable
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOddPrimePow
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessCardMaxGenMarkovTriplesLe
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleIffExistsUniqueLabel
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTriplePrime

/-!
# Positive corner entry of the generalized Cohn tree

`MetaMathlibExt.genCohnTree_neg_snd_entry_pos` follows from positivity of the
characteristic number represented by the corner entry.
-/

namespace MetaMathlibExt

@[expose] public section

-- The source credit below is inherited from the statement (not read; unverified).
/-- **Positive corner entry of the generalized Cohn tree for $\ell = -k$.** Let $k$ be a natural
number and $w$ a path, and suppose that the middle fraction $n/d$ of the vertex of the Farey
tree at $w$ satisfies $0 < n < d$. Then the $(1,1)$-entry of the middle matrix of the vertex of
the $k$-generalized Cohn tree $\mathrm{GCT}(k, -k)$ at $w$ is positive.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemma 4.4. -/
public theorem genCohnTree_neg_snd_entry_pos (k : ℕ) (w : List Bool)
    (ht : 0 < (fareyTree w).2.1.1) (ht1 : (fareyTree w).2.1.1 < (fareyTree w).2.1.2) :
    0 < (genCohnTree k (-k) w).2.1 0 0
    := by
  obtain ⟨u, hu, hentry, _⟩ := genCohnTree_neg_snd_eq k w ht ht1
  rw [hentry]
  exact_mod_cast hu.1

end

end MetaMathlibExt
