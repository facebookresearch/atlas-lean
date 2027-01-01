/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PoissonDNdS

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Excess driver mutations from dN/dS

`excess_driver_mutations`: in the Poisson dN/dS model, at a maximum likelihood estimate `θ̂` of
compatible counts, for an impact `k` with `ω̂_k > 1` the excess of the observed number
`n_k = ∑ i, n (i, k)` of mutations of impact `k` over the number `E_k` expected under neutrality
is `n_k - E_k = f_k n_k` with `f_k = (ω̂_k - 1) / ω̂_k`, which is the excess fraction
`(n_k - E_k) / n_k` when `n_k ≠ 0`. For a cohort whose neutral expectation is the total
pre-selection burden `∑ j, b j` and whose observed count is `∑ j, b j * ω j`, the cohort-level
ratio is the burden-weighted mean `ω̂_k = (∑ j, b j * ω j) / ∑ j, b j`.
-/

public section

namespace Domains.Biology.CancerGenomics.ExcessDriverMutations

open Domains.Biology.CancerGenomics.PoissonDNdS

-- Both parts rest on `PoissonDNdS.sum_count_eq_mul_neutralExpected`: at the estimate the observed
-- number of mutations of impact `k` is `ω̂_k` times the neutrally expected one.

/-- **Excess driver mutations from dN/dS.** In the Poisson dN/dS model, let $\hat\theta$ maximize
the log-likelihood of compatible counts over all parameters, let $n_k = \sum_i n_{i,k}$ be the
observed number of mutations of impact $k$ and $E_k = \sum_i \hat t\,\hat r_i\,L_{i,k}$ the
number expected under neutrality at the estimate, with $\hat t$ the density of substitutions per
site, $\hat r_i$ the relative rate of class $i$ at the estimate, and $L_{i,k}$ the number of sites
at which a class-$i$ substitution has impact $k$, and suppose $\hat\omega_k > 1$. Reading $E_k$ as
the passengers (negative selection on the genes considered negligible, as the page assumes) and
the excess $d_k = n_k - E_k$ as the positively selected drivers, the number of drivers and, when
$n_k \ne 0$, their fraction are

$$d_k = f_k\, n_k, \quad \frac{d_k}{n_k} = f_k, \quad f_k = \frac{\hat\omega_k - 1}{\hat\omega_k}.$$

For a cohort of samples $j$ with pre-selection burdens $b_j \ge 0$ of impact $k$, with
$\sum_j b_j > 0$, and per-sample ratios $\omega_j > 0$: if the cohort's neutral expectation under
the common substitution model is the total burden, $E_k = \sum_j b_j$, and its observed count is
$n_k = \sum_j b_j \omega_j$ (each sample's burden scaled by its own ratio, the counts the
cohort-level estimate targets), then the cohort-level ratio is the burden-weighted mean

$$\hat\omega_k = \frac{\sum_j b_j\,\omega_j}{\sum_j b_j}.$$

The bound $\hat\omega_k > 1$ is the page's, and $b_j \ge 0$ and $\omega_j > 0$ are the ranges of
the page's burdens and ratios; the proof does not use them, since the identities hold for every
positive ratio and every burden vector with positive total. The page's further claim, that these
are lower bounds when negative selection is not negligible, is not stated here: the model has a
single ratio per impact, which nets positive and negative selection. Both parts follow from
`Domains.Biology.CancerGenomics.PoissonDNdS.sum_count_eq_mul_neutralExpected`, by which
$n_k = \hat\omega_k E_k$ at the estimate.

Source: as stated on the repository page
`graph/roadmap/Biology/cancer-genomics/saturation-power-for-cancer-gene-discovery/`
`dn-ds-of-somatic-mutations/excess-driver-mutations-from-dn-ds.md`, which credits
[I. Martincorena, K. M. Raine, M. Gerstung et al., *Universal Patterns of Selection in Cancer and
Somatic Tissues* (STAR Methods, subsections *Estimating the number of substitutions fixed by
positive selection from dN/dS* and *Pentanucleotide model and removal of polymorphic sites*, and
the cohort-level dN/dS simulations described with Figure S1)][martincorena2017universal]
(not read; unverified). -/
theorem excess_driver_mutations {ι : Type*} [Fintype ι] {i₀ : ι} {L n : ι × Impact → ℕ}
    (hn : Compatible L n) {θ : Params ι i₀} (hmax : IsMaxOn (logLik L n) Set.univ θ)
    (k : Impact) :
    (1 < θ.ω k →
      (∑ i, (n (i, k) : ℝ)) - neutralExpected L θ k =
          (θ.ω k - 1) / θ.ω k * (∑ i, (n (i, k) : ℝ)) ∧
        ((∑ i, (n (i, k) : ℝ)) ≠ 0 →
          ((∑ i, (n (i, k) : ℝ)) - neutralExpected L θ k) / (∑ i, (n (i, k) : ℝ)) =
            (θ.ω k - 1) / θ.ω k)) ∧
      ∀ (m : ℕ) (b ω' : Fin m → ℝ), (∀ j, 0 ≤ b j) → (∀ j, 0 < ω' j) → 0 < ∑ j, b j →
        neutralExpected L θ k = ∑ j, b j → ∑ i, (n (i, k) : ℝ) = ∑ j, b j * ω' j →
        θ.ω k = (∑ j, b j * ω' j) / ∑ j, b j := by
  have hcount := sum_count_eq_mul_neutralExpected hn hmax k
  have hω0 : θ.ω k ≠ 0 := (θ.ω_pos k).ne'
  refine ⟨fun _hω => ⟨?_, fun hne => ?_⟩, fun m b ω' _hb _hω' hB hexp hobs => ?_⟩
  · rw [hcount]
    field_simp
  · rw [hcount] at hne ⊢
    have hE : neutralExpected L θ k ≠ 0 := right_ne_zero_of_mul hne
    field_simp
  · rw [hobs, hexp] at hcount
    rw [hcount, mul_div_cancel_right₀ _ hB.ne']

end Domains.Biology.CancerGenomics.ExcessDriverMutations
