/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

@[expose] public section

namespace WantedExt.Biology.HaplotypeAssemblyCoverageWanted

open MeasureTheory Filter Finset
open Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage

/-- The observation from exactly `N` independent mate-pair reads with allele-error
probability `p`, each with law `readLaw p S`, a probability law for `2 ≤ n` and `0 ≤ p ≤ 1`
(`readLaw_isProbabilityMeasure`): the pair index is uniform, the homologue is a fair coin, and
the two calls err independently.

Source: Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Sections II and III. -/
noncomputable def fixedObsLaw (p : ℝ) (n N : ℕ) (S : Fin n → Bool) :
    Measure (Observation n) :=
  (Measure.pi fun _ : Fin N => readLaw p S).map
    fun (x : Fin N → Read n) i ab => #{j | x j = (i, ab)}

/-- For allele-error probability `p` on `n` SNPs, some single assembler reconstructs every
haplotype up to swapping homologues with probability at least `1 - ε` from exactly `N` reads.

Source: Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Section III. -/
def FixedSuffices (p : ℝ) (n N : ℕ) (ε : ℝ) : Prop :=
  ∃ est : Observation n → Fin n → Bool, ∀ S : Fin n → Bool,
    1 - ε ≤ (fixedObsLaw p n N S).real {ω | parity (est ω) = parity S}

/-- The integer read count `⌊c m log m⌋₊`; rounding changes the count by less than one when
`c ≥ 0` and `2 ≤ m` (`Nat.floor_le` and `Nat.lt_floor_add_one`).

Source: Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Sections II and III. -/
noncomputable def fixedReadCount (c : ℝ) (m : ℕ) : ℕ :=
  Nat.floor (c * (m : ℝ) * Real.log m)

/-- Optimal coverage for allele-error probability `p` with exactly `⌊(c ± ε) n log n⌋₊` reads:
for every `0 < ε < 1`, eventually the lower count is insufficient and the upper count is
sufficient, with success probability at least `1 - ε`. This uses a
fixed count, whereas `IsOptimalCoverage` uses a Poisson count of mean `c (n - 1) log n`.

Source: Kamath, Şaşoğlu and Tse, arXiv:1502.01975 v1, Section III. -/
def IsOptimalFixedCoverage (p c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (∀ᶠ n in atTop, ¬ FixedSuffices p n (fixedReadCount (c - ε) n) ε) ∧
      ∀ᶠ n in atTop, FixedSuffices p n (fixedReadCount (c + ε) n) ε

/-- **Optimal coverage for adjacent-SNP mate-pairs with a fixed read count.** For allele-error
probability `0 < p < 1`, `p ≠ 1/2`, the threshold is
`1 / (1 - exp (-halfDivergence (theta p)))`, where `theta p = 2 p (1 - p)` and the divergence
is in nats. At `p = 0` and `p = 1` the threshold is `1`: here the wrong-parity probability
is zero, so the exponential of minus the extended divergence is zero; the real-valued
`halfDivergence` is not evaluated at this endpoint.

In the noiseless case, exactly `⌊c (n - 1) log (n - 1)⌋₊` reads suffice with probability
arbitrarily close to one for `c > 1`, and do not suffice for any fixed positive target
success probability for `0 ≤ c < 1`. This is the coupon-collector refinement on the `n - 1`
adjacent pairs. Read counts are rounded down to integers; `n ≥ 2` holds eventually.
The probability restrictions make `p` a valid error rate. The Poissonized result is already
`Domains.Biology.ComputationalBiology.HaplotypeAssemblyCoverage.optimal_coverage_adjacent_snp`.

Source: G. M. Kamath, E. Şaşoğlu and D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, 2015 IEEE International Symposium on Information Theory, pp. 914–918,
https://doi.org/10.1109/ISIT.2015.7282588; arXiv:1502.01975 v1,
https://doi.org/10.48550/arXiv.1502.01975, Sections II and III, pp. 3–4,
Eqs. (1)–(9), Theorem 3.1 and its proof. -/
theorem_wanted optimal_coverage_adjacent_snp_fixedReadCount :
    (∀ p : ℝ, 0 < p → p < 1 → p ≠ 1 / 2 →
      IsOptimalFixedCoverage p (1 / (1 - Real.exp (-halfDivergence (theta p))))) ∧
    IsOptimalFixedCoverage 0 1 ∧ IsOptimalFixedCoverage 1 1 ∧
    (∀ c : ℝ, 0 ≤ c →
      (1 < c → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, FixedSuffices 0 n (fixedReadCount c (n - 1)) ε) ∧
      (c < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᶠ n in atTop, ¬ FixedSuffices 0 n (fixedReadCount c (n - 1)) ε))

end WantedExt.Biology.HaplotypeAssemblyCoverageWanted
