/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes

/-!
# Remaining path length of Mykkeltveit sets

Over the alphabet `{0, …, σ - 1}` with `σ ≥ 2`, a Mykkeltveit set `M` of words of length `w`
(`IsMykkeltveitSet M`) is defined from the modified Mykkeltveit embedding and rotation classes.
Zheng, Kingsford and Marçais give polynomial upper and lower bounds on the remaining path length of
the de Bruijn graph of order `w` after removing `M`: for large `w`, every walk of at least
`c₂ w ^ 3` vertices meets `M`, and some walk of at least `c₁ w ^ 2` vertices avoids it, for
constants `c₁ > 0` and `c₂ > 0` that depend only on `σ`.

The upper bound rests on a geometric relaxation of walks in the complex plane and the lower bound
on an explicit binary walk; both proofs are deferred here. Mykkeltveit sets, their rotation and
successor rules (Lemma 7), the half-plane lemma (Lemma 8), and the fact that every Mykkeltveit
set has exactly one word per rotation class for `w ≥ 3` are proved in
`Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes`.

## References

* H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting
  sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409,
  Section 2.2.3, Theorem 3, and Sections 3.4–3.5. https://doi.org/10.1089/cmb.2020.0432
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.MykkeltveitRemainingPathWanted

open MetaMathlibExt.UniversalHittingSet
open Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes

/-- **Polynomial remaining path length of Mykkeltveit sets.** For every alphabet size `σ ≥ 2`
there are constants `c₁ > 0` and `c₂ > 0` and a length `W₀` such that, for every `w ≥ W₀` and
every Mykkeltveit set `M` of words `Fin w → Fin σ` (`IsMykkeltveitSet M`), every walk of the de
Bruijn graph of order `w` with `l ≥ c₂ w ^ 3` vertices meets `M` (`HitsWalks M l`), and some walk
with `l ≥ c₁ w ^ 2` vertices avoids `M` (`¬ HitsWalks M l`).

Source: H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal
hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021)
395–409, Section 2.2.3, Theorem 3 (`c₁ w² ≤ g(w) ≤ c₂ w³`), Section 3.4, Lemmas 9–12, and Section
3.5. https://doi.org/10.1089/cmb.2020.0432 -/
public theorem_wanted mykkeltveitSet_remainingPath_bounds {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ W₀ : ℕ, ∀ w : ℕ, W₀ ≤ w →
      ∀ M : Set (Fin w → Fin σ), IsMykkeltveitSet M →
        (∀ l : ℕ, c₂ * (w : ℝ) ^ 3 ≤ l → HitsWalks M l) ∧
          ∃ l : ℕ, c₁ * (w : ℝ) ^ 2 ≤ l ∧ ¬ HitsWalks M l

end WantedExt.Biology.ComputationalBiology.MykkeltveitRemainingPathWanted
