/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyJointLikelihood

/-!
# Maximum-likelihood trees are the maximum-parsimony trees

For a finite family of unrooted phylogenetic trees, the trees that maximize the likelihood under
no common mechanism are exactly those that minimize the total parsimony score.

## References

* C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a simple
  model of site substitution", Bulletin of Mathematical Biology 59 (1997), 581–607,
  doi:10.1007/BF02459467.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

variable {X S : Type} [Fintype S]

/-- **Maximum-likelihood trees are the maximum-parsimony trees** (Tuffley and Steel 1997): for any
finite family `F` of candidate unrooted phylogenetic trees and characters `χ₁, …, χ_k`, a tree of
the family maximizes the likelihood under no common mechanism exactly when it minimizes the
parsimony score: maximum likelihood and maximum parsimony choose the same tree or trees.

Source: Tuffley and Steel (1997). -/
public theorem ncm_ml_iff_mp (hS : 2 ≤ Fintype.card S) {m k : ℕ}
    (F : Fin m → UnrootedPhyloTree X) (χ : Fin k → X → S) (j : Fin m) :
    (∀ j', sSup (ncmLikelihoods (F j') χ) ≤ sSup (ncmLikelihoods (F j) χ)) ↔
      ∀ j', totalLength (F j) χ ≤ totalLength (F j') χ
    := by
  have hr : (1 : ℝ) < Fintype.card S := by
    exact_mod_cast (show 1 < Fintype.card S by omega)
  have hpow (n : ℕ) : 0 < (Fintype.card S : ℝ) ^ n := pow_pos (zero_lt_one.trans hr) n
  refine forall_congr' fun j' => ?_
  rw [(isGreatest_ncmLikelihoods hS (F j') χ).csSup_eq,
    (isGreatest_ncmLikelihoods hS (F j) χ).csSup_eq, inv_le_inv₀ (hpow _) (hpow _),
    pow_le_pow_iff_right₀ hr, add_le_add_iff_right]

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
