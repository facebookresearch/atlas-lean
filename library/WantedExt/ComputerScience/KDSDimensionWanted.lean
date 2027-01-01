/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.KDSDimension

public section

namespace Cslib.MachineLearning.PACLearning

/-- **The `k`-pseudo-cube and `k`-DS dimension specification.** For positive `k`
and a nonempty hypothesis class, the dimension is the largest shattered tuple
length, or infinity when those lengths are unbounded. Empty tuples are shattered,
and singleton classes have dimension zero. In positive dimension the Boolean
1-pseudo-cubes are exactly the full cubes. A nonempty Boolean class 1-DS shatters a
tuple exactly when its entries are pairwise distinct and it VC-shatters their set. The
dimension therefore equals the supremum of
VC-shattered finite-set sizes, including infinity. Its equality with the
natural-number-valued `vcDim` requires `HasFiniteVCDim`.

The pseudo-cube definition is Definition 4 of M. Charikar and C. Pabbaraju,
*A Characterization of List Learnability*, STOC (2023), arXiv:2211.04956.
For `k = 1`, see N. Brukhim, D. Carmon, I. Dinur, S. Moran and A. Yehudayoff,
*A Characterization of Multiclass Learnability*, FOCS (2022), arXiv:2203.01550,
and A. Daniely and S. Shalev-Shwartz, *Optimal Learners for Multiclass Problems*,
COLT (2014), PMLR 35. No finiteness assumption is imposed on labels or hypotheses. -/
theorem_wanted kDSDimension_spec {X Y : Type*} (k : ℕ) (hk : 1 ≤ k)
    (H : ConceptClass X Y) (hH : H.Nonempty) :
    (∀ x : Fin 0 → X, KDSShatters k H x) ∧
    (kDSDimension k H = 0 ↔
      ∀ d : ℕ, 1 ≤ d → ∀ x : Fin d → X, ¬ KDSShatters k H x) ∧
    (∀ n : ℕ, kDSDimension k H = (n : ℕ∞) ↔
      (∃ x : Fin n → X, KDSShatters k H x) ∧
      ∀ (d : ℕ) (x : Fin d → X), KDSShatters k H x → d ≤ n) ∧
    (kDSDimension k H = ⊤ ↔
      ∀ n : ℕ, ∃ d : ℕ, n < d ∧ ∃ x : Fin d → X, KDSShatters k H x) ∧
    (∀ h : X → Y, kDSDimension k {h} = 0) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ B : Set (Fin d → Bool),
      IsKPseudoCube 1 d B ↔ B = Set.univ) ∧
    (∀ C : ConceptClass X Bool, C.Nonempty →
      (∀ (d : ℕ) (x : Fin d → X),
        KDSShatters 1 C x ↔ Function.Injective x ∧ SetShatters C (Set.range x)) ∧
      kDSDimension 1 C =
        ⨆ (W : Finset X) (_ : SetShatters C (W : Set X)), (W.card : ℕ∞) ∧
      (HasFiniteVCDim C → kDSDimension 1 C = (vcDim C : ℕ∞)))

end Cslib.MachineLearning.PACLearning
