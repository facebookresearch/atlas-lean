/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.PhytoplanktonLightSpectrum

/-!
# Long-time dynamics of the nonlocal water-column problem

The principal Robin eigenvalue existence theorem and the nonlinear parabolic conclusions are
deferred. Species `false` is species 1. The time
coordinate comes first, and inequalities and uniform convergence concern the closed water column,
not extensions of profiles off it. Initial data need not satisfy a flux condition at time zero.

The regular model specifies positive mortality and the differentiability of the net rates
used in the comparison arguments. The strongly competitive criterion requires strict
cross-shading. When the spectra are separated on illuminated wavelengths the two equations
decouple, whether or not the spectra also overlap on a dark band. The winning species is not
allowed to start absent; persistence is asserted for mixed initial data.

Sources: Heggerud, Lam and Wang, J. Math. Biol. 86 (2023), 54, doi:10.1007/s00285-023-01890-z;
arXiv:2109.02634, §§2–4. Jiang, Lam, Lou and Wang, SIAM J. Appl. Math. 79 (2019), 716–742,
doi:10.1137/18M1221588, §§1–3.
-/

@[expose] public section

namespace PhytoplanktonLightSpectrum

open MeasureTheory Set Filter
open scoped Topology

/-- The real Robin eigenproblem on a finite water column has a least eigenvalue and a strictly
positive eigenmode, with flux zero at each endpoint. This is the spectral existence input, not
a consequence of the integral sign test.

Hypotheses: the column length `L` is strictly positive.
The diffusivity `D` is strictly positive; the drift `α` is real.
The potential `h` is continuous on `[0,L]`.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Definition 3.1 and proof of Lemma A.1;
Jiang et al. (2019), the principal eigenvalue discussion before Proposition 3.11. -/
public theorem_wanted exists_principal_robin {L D : ℝ} (α : ℝ) {h : ℝ → ℝ}
    (hL : 0 < L) (hD : 0 < D) (hh : ContinuousOn h (Icc 0 L)) : ∃ μ, IsPrincipal L D α h μ

/-- For a regular column with negative empty-column principal eigenvalues for both species,
each axis has exactly one nonzero, nonnegative stationary profile (uniqueness on `[0,L]`).
This profile is strictly positive and attracts every solution initially on that axis whose
resident population is nonzero. The all-zero equilibrium is not an exclusion equilibrium.

Hypotheses: the column is regular.
Both species satisfy the negative empty-column eigenvalue condition (P).
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.2; Jiang et al. (2019),
Proposition 3.11. -/
public theorem_wanted Column.monoculture_attractor {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (i : Bool) : m.HasMonocultureAttractor i

/-- Positive exponentially weighted empty-column growth for *both* species suffices for (P),
and each positive monoculture exists uniquely and attracts every nonzero trajectory on its axis.
The derivation uses principal eigenvalue existence and the monoculture dynamics explicitly;
the eigenvalue's sign follows from the proved weighted-integral inequality.

Hypotheses: the column is regular.
For each species `i`, `∫₀ᴸ exp((αᵢ/Dᵢ)x) fᵢ(x,0,0) dx` is strictly positive.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Corollary 3.3, equation (8). -/
public theorem_wanted Column.monocultures_of_weighted_growth {m : Column} (hm : m.Regular)
    (hw : ∀ i, 0 < ∫ x in 0..m.L, Real.exp (m.drift i / m.diffusion i * x) * m.netGrowth i x 0) :
    m.Viable ∧ ∀ i, m.HasMonocultureAttractor i := by
  have hp : m.Viable := by
    intro i
    have hc := hm.continuousOn_emptyGrowth i
    obtain ⟨μ, he⟩ := ❰exists_principal_robin❱ (m.drift i) hm.depth_pos (hm.diffusion_pos i) hc
    exact ⟨μ, he.neg_of_weighted_integral_pos hm.depth_pos hc (hw i), he⟩
  exact ⟨hp, fun i => ❰Column.monoculture_attractor❱ hm hp i⟩

/-- Suppose a regular column satisfies (P); for each species there is a positive monoculture
stationary profile, at which the other species has a strictly negative invasion eigenvalue.
Then both species persist with an initial-data-independent positive integrated biomass bound
from mixed data, and a locally asymptotically stable positive equilibrium exists.

Hypotheses: the column is regular.
The cross-biomass and depth derivatives of both net rates are strictly negative (condition (H)).
Condition (P) holds.
For each resident there is a strictly positive monoculture equilibrium.
At each such equilibrium the other species has a negative invasion eigenvalue.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Propositions 3.4 and 3.6. The local
asymptotic conclusion is as in the preprint; the journal article states stability. -/
public theorem_wanted Column.coexistence_of_mutual_invasion {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (hH : m.StrictInteraction)
    (hinv : ∀ i, ∃ v μ, (∀ x ∈ Icc 0 m.L, 0 < v x) ∧ m.Equilibrium (monoculture i v) ∧
      m.InvasionRate i v μ ∧ μ < 0) : m.PersistentCoexistence

/-- When each species' net growth depends only on its own cumulative biomass, (P) yields
persistence and a locally asymptotically stable positive equilibrium for the product of the
two independent scalar water-column problems. No strong competitive comparison is invoked.

Hypotheses: the column is regular.
Condition (P) holds.
At physical depths and nonnegative biomasses, changing only the other species' biomass does
not change the focal net growth.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, proof of Corollary 4.2 and the independent
scalar equations in the proof of Theorem 6.1; Jiang et al. (2019), Proposition 3.11. -/
public theorem_wanted Column.coexistence_of_decoupled_growth {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (hdec : ∀ i x, x ∈ Icc 0 m.L → ∀ p q : Bool → ℝ, 0 ≤ p → 0 ≤ q → p i = q i →
      m.netGrowth i x p = m.netGrowth i x q) : m.PersistentCoexistence

/-- Separation only on the illuminated part of the spectrum suffices for decoupled coexistence.
This includes absorption overlap on dark bands, where the unweighted index may be below one.
The reduction to the scalar-product persistence target uses the Beer–Lambert photon integral.

Hypotheses: the column is regular and satisfies (P).
Almost every wavelength is dark or is not absorbed by at least one species.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, equations (2)–(3), Corollary 4.2 and proof
of Theorem 6.1. The illuminated-band extension is derived here from decoupled dynamics. -/
public theorem_wanted Column.coexistence_of_opticallySeparated {m : Column}
    (hm : m.Regular) (hp : m.Viable) (hsep : m.OpticallySeparated) : m.PersistentCoexistence := by
  apply ❰Column.coexistence_of_decoupled_growth❱ hm hp
  intro i x _ p q _ _ hi
  unfold Column.netGrowth
  rw [m.photons_eq_of_opticallySeparated i x (p := p) (q := q) hsep hi]

/-- In a regular column satisfying (P), a niche differentiation index of one implies persistence
and a locally asymptotically stable positive equilibrium by separation on illuminated wavelengths.

Hypotheses: the column is regular.
Condition (P) holds.
The preprint's niche differentiation index equals one.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Corollary 4.2 and Proposition 3.6. -/
public theorem_wanted Column.coexistence_of_separated_spectra {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (hsep : nicheIndex (m.absorb false) (m.absorb true) = 1) : m.PersistentCoexistence := by
  exact ❰Column.coexistence_of_opticallySeparated❱ hm hp
    (m.opticallySeparated_of_index_one hm.absorb_int hm.absorb_nonneg hsep)

/-- In a regular column satisfying (P), suppose the preprint's index is zero, the net growth
functions agree for all physical depths and cumulative biomasses, and mortalities agree at
every depth. If diffusivities agree and the first species' downward drift is smaller, every
solution starting with both species present tends uniformly to the first species' monoculture.
If instead the second species diffuses faster, both drifts equal a common value at least
`L f₁(0,0,0)`, and the common death rate is nondecreasing in depth, the solution tends uniformly
to the second species' monoculture. At equal nonpositive drift with the second diffusion larger,
the first (slower) diffuser wins instead. The winner does not depend on the initial profiles.
The strong-sinking bound uses the net rate (mortality already subtracted).

Hypotheses: the column is regular and both species satisfy (P).
The preprint’s spectral index vanishes.
The net growth functions agree on their physical domain and the depth-dependent death rates agree.
Either species 1 has smaller drift at equal diffusion, or species 2 has greater diffusion
at equal drift with `α ≥ L f₁(0,0,0)` and nondecreasing mortality, or species 1 diffuses more
slowly at equal nonpositive drift.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Theorem 4.3 and proof of Theorem 4.4,
Lemma A.2(c); published Theorem 4.5; Jiang et al. (2019), Theorems 2.2–2.4. -/
public theorem_wanted Column.exclusion_of_identical_spectra {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (hs : nicheIndex (m.absorb false) (m.absorb true) = 0)
    (hf : ∀ x ∈ Icc 0 m.L, ∀ p ≥ 0, m.netGrowth false x p = m.netGrowth true x p)
    (hd : EqOn (m.death false) (m.death true) (Icc 0 m.L)) (i : Bool)
    (hwin : (i = false ∧ m.diffusion false = m.diffusion true ∧ m.drift false < m.drift true) ∨
      (i = true ∧ m.diffusion false < m.diffusion true ∧ m.drift false = m.drift true ∧
       m.netGrowth false 0 0 * m.L ≤ m.drift false ∧ MonotoneOn (m.death false) (Icc 0 m.L)) ∨
      (i = false ∧ m.diffusion false < m.diffusion true ∧ m.drift false = m.drift true ∧
       m.drift false ≤ 0)) :
    ∃ v, (∀ x ∈ Icc 0 m.L, 0 < v x) ∧ m.Equilibrium (monoculture i v) ∧
      ∀ u, m.Solution u → (∀ j, ∃ x ∈ Icc 0 m.L, 0 < u 0 j x) → Approaches m.L u (monoculture i v)

end PhytoplanktonLightSpectrum
