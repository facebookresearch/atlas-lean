/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.RevealedPreference.GARP
public import Mathlib.Analysis.Convex.Function
public import Mathlib.SetTheory.Cardinal.Finite

namespace MathlibExt.Economics.RevealedPreference.DemandData

/-- **The SARSEU test for subjective expected utility rationality.** Consider finitely many
observations of nonnegative monetary payoffs at strictly positive prices on a finite nonempty
set of states. The characterization attributed to Echenique and Saito asserts the equivalence
of these conditions:

* One strictly positive probability vector and one utility function, concave and strictly
  increasing on the nonnegative reals, rationalize all observations. At each observation the
  chosen payoff maximizes expected utility among nonnegative payoffs costing no more at the
  observed prices. This budget inequality also applies at zero expenditure. Values of the
  utility function on negative inputs play no role.
* In any finite list of comparisons between observation-state pairs, suppose the left payoff
  always strictly exceeds the right. If each state occurs equally often on both sides and
  each observation occurs equally often on both sides, the product of left prices divided by
  their respective right prices is at most one (SARSEU). Repetitions are allowed, and the
  empty list gives product one.

Source: [F. Echenique and K. Saito, *Savage in the Market* (Econometrica 83(4), 2015,
§2, Definitions 1–2; §3, SARSEU and Theorem 1)][echenique2015savage] (not read; unverified). -/
theorem_wanted seuRational_iff_sarseu {K S : Type*} [Finite K] [Fintype S] [Nonempty S]
    (D : DemandData K S) (hx : ∀ k s, 0 ≤ D.bundle k s) (hp : ∀ k s, 0 < D.price k s) :
    (∃ (μ : S → ℝ) (u : ℝ → ℝ),
      (∀ s, 0 < μ s) ∧ (∑ s, μ s) = 1 ∧
      ConcaveOn ℝ (Set.Ici 0) u ∧ StrictMonoOn u (Set.Ici 0) ∧
      ∀ (k : K) (y : S → ℝ), (∀ s, 0 ≤ y s) → D.price k ⬝ᵥ y ≤ D.price k ⬝ᵥ D.bundle k →
        ∑ s, μ s * u (y s) ≤ ∑ s, μ s * u (D.bundle k s)) ↔
    ∀ (n : ℕ) (k k' : Fin n → K) (s s' : Fin n → S),
      (∀ i, D.bundle (k' i) (s' i) < D.bundle (k i) (s i)) →
      (∀ t, Nat.card {i // s i = t} = Nat.card {i // s' i = t}) →
      (∀ j, Nat.card {i // k i = j} = Nat.card {i // k' i = j}) →
      ∏ i, (D.price (k i) (s i) / D.price (k' i) (s' i)) ≤ 1

end MathlibExt.Economics.RevealedPreference.DemandData
