/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage

import Mathlib.Tactic.Ring

/-!
# Two-locus two-deme migration–selection dynamics

Demes are indexed by `Bool`, with `true` representing deme 1 and `false` deme 2.
The gamete field combines additive selection, recombination and migration.
Its allele-frequency and linkage-disequilibrium projections are computed by
expanding the four gametes and normalizing polynomial identities.

## Main declarations

* `WantedExt.Biology.TwoLocusTwoDemeWanted.Params`:
  selection coefficients, nonnegative migration and recombination rates,
  and the local-adaptation signs.
* `WantedExt.Biology.TwoLocusTwoDemeWanted.State`:
  allele frequencies and linkage disequilibria.
* `WantedExt.Biology.TwoLocusTwoDemeWanted.dosageFst`,
  `WantedExt.Biology.TwoLocusTwoDemeWanted.dosageSnd`,
  `WantedExt.Biology.TwoLocusTwoDemeWanted.fitness`:
  allele dosages and the additive Malthusian fitness scheme.
* `WantedExt.Biology.TwoLocusTwoDemeWanted.gameteLaw`,
  `WantedExt.Biology.TwoLocusTwoDemeWanted.IsState`:
  gamete frequencies and the state space.
* `WantedExt.Biology.TwoLocusTwoDemeWanted.GameteState`,
  `WantedExt.Biology.TwoLocusTwoDemeWanted.margFit`,
  `WantedExt.Biology.TwoLocusTwoDemeWanted.meanFit`,
  `WantedExt.Biology.TwoLocusTwoDemeWanted.gameteField`:
  gamete vectors, marginal and mean fitness, and their vector field.
* `WantedExt.Biology.TwoLocusTwoDemeWanted.pDot`,
  `WantedExt.Biology.TwoLocusTwoDemeWanted.qDot`,
  `WantedExt.Biology.TwoLocusTwoDemeWanted.dDot`:
  the induced derivatives.

## Main results

* `WantedExt.Biology.TwoLocusTwoDemeWanted.twoLocusTwoDeme_gamete_projection`:
  all three projections equal the migration–selection equations on `IsState`.

## References

A. Akerman and R. Bürger, "The consequences of gene flow for local
adaptation and differentiation: a two-locus two-deme model", Journal of
Mathematical Biology 68 (2014), Section 2, fitness scheme (2.1), assumption
(2.3a), gamete equations (2.5) and dynamics (2.7),
https://doi.org/10.1007/s00285-013-0660-z.
-/

@[expose] public section

namespace WantedExt.Biology.TwoLocusTwoDemeWanted

open MathlibExt.Biology.PopulationGenetics.Linkage

/-- **Parameters of the two-locus two-deme model.** Selection coefficients `α_k`
and `β_k` and migration rates `m_k`, one value per deme `k ∈ {1, 2}`, and the
recombination rate `ρ`, with `ρ ≥ 0`, `m_k ≥ 0` for both demes, `α₁ > 0 > α₂` and
`β₁ > 0 > β₂`. Deme `k` receives migrants from the other deme `k*` at rate `m_k`. The
sign conditions say `A₁` and `B₁` are locally adapted to deme 1 and `A₂`, `B₂` to
deme 2. -/
structure Params where
  /-- Selection coefficient of locus `A` in each deme. -/
  α : Bool → ℝ
  /-- Selection coefficient of locus `B` in each deme. -/
  β : Bool → ℝ
  /-- Migration rate into each deme from the other deme. -/
  m : Bool → ℝ
  /-- Recombination rate between the two loci. -/
  ρ : ℝ
  /-- The recombination rate is nonnegative. -/
  ρ_nonneg : 0 ≤ ρ
  /-- Migration rates are nonnegative. -/
  m_nonneg : ∀ k, 0 ≤ m k
  /-- `α₁ > 0 > α₂`: `A₁` is favoured in deme 1, `A₂` in deme 2. -/
  α_sign : 0 < α true ∧ α false < 0
  /-- `β₁ > 0 > β₂`: `B₁` is favoured in deme 1, `B₂` in deme 2. -/
  β_sign : 0 < β true ∧ β false < 0

/-- **State of the two-locus two-deme model.** The frequencies `p_k` of `A₁` and `q_k` of
`B₁` in each deme `k`, and the linkage disequilibria `D_k`. -/
structure State where
  /-- Frequency of `A₁` in each deme. -/
  p : Bool → ℝ
  /-- Frequency of `B₁` in each deme. -/
  q : Bool → ℝ
  /-- Linkage disequilibrium in each deme. -/
  D : Bool → ℝ

/-- **Number of `A₁` alleles in a genotype.** The number of `A₁` alleles carried by the
diploid genotype `(g₁, g₂)`: one per gamete whose first-locus allele is `A₁`. -/
def dosageFst (g₁ g₂ : Bool × Bool) : ℝ :=
  (if g₁.1 then 1 else 0) + (if g₂.1 then 1 else 0)

/-- **Number of `B₁` alleles in a genotype.** The number of `B₁` alleles carried by the
diploid genotype `(g₁, g₂)`: one per gamete whose second-locus allele is `B₁`. -/
def dosageSnd (g₁ g₂ : Bool × Bool) : ℝ :=
  (if g₁.2 then 1 else 0) + (if g₂.2 then 1 else 0)

/-- **Malthusian fitness scheme.** The Malthusian fitness `w_k(g₁, g₂)` in deme `k` of the
diploid genotype `(g₁, g₂)`, additive within and between loci:
`α_k (number of A₁ - 1) + β_k (number of B₁ - 1)`, i.e. with `α = α_k` and `β = β_k`,
`α + β` on `A₁A₁ B₁B₁`, `α` on `A₁A₁ B₁B₂`, `α - β` on `A₁A₁ B₂B₂`,
`β` on `A₁A₂ B₁B₁`, `0` on `A₁A₂ B₁B₂`, `-β` on `A₁A₂ B₂B₂`,
`-α + β` on `A₂A₂ B₁B₁`, `-α` on `A₂A₂ B₁B₂`, `-α - β` on `A₂A₂ B₂B₂`. -/
def fitness (P : Params) (k : Bool) (gg : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  P.α k * (dosageFst gg.1 gg.2 - 1) + P.β k * (dosageSnd gg.1 gg.2 - 1)

/-- **Gamete frequencies of a state.** The four gamete frequencies in deme `k` determined by
the allele frequencies and the disequilibrium: `x_{A₁B₁} = pq + D`, `x_{A₁B₂} = p(1-q) - D`,
`x_{A₂B₁} = (1-p)q - D`, `x_{A₂B₂} = (1-p)(1-q) + D`. In particular
`D = x_{A₁B₁} - pq`. -/
def gameteLaw (s : State) (k : Bool) : Bool × Bool → ℝ
  | (true, true) => s.p k * s.q k + s.D k
  | (true, false) => s.p k * (1 - s.q k) - s.D k
  | (false, true) => (1 - s.p k) * s.q k - s.D k
  | (false, false) => (1 - s.p k) * (1 - s.q k) + s.D k

/-- **State space.** The states whose four gamete frequencies are nonnegative in each deme
and whose coordinate `D_k` is the linkage disequilibrium `x_(A₁B₁,k) - p_k q_k` of those
gamete frequencies (which holds for every state). -/
def IsState (s : State) : Prop :=
  (∀ k g, 0 ≤ gameteLaw s k g) ∧ ∀ k, linkageDiseq (gameteLaw s k) = s.D k

/-- **Gamete-frequency vectors.** For each deme `k` a real vector `x_(g,k)` indexed by the
four gametes `g`: the frequencies of the gametes in deme `k` when it is a frequency
vector. -/
abbrev GameteState := Bool → (Bool × Bool → ℝ)

/-- **Marginal fitness of a gamete.** The marginal Malthusian fitness
`w_(g,k) = Σ_h x_(h,k) w_k(g, h)` of gamete `g` in deme `k`; on a frequency vector it is
the fitness of `g` averaged over the gamete it pairs with under random mating. -/
def margFit (P : Params) (X : GameteState) (k : Bool) (g : Bool × Bool) : ℝ :=
  ∑ h, X k h * fitness P k (g, h)

/-- **Mean fitness.** The mean Malthusian fitness `w̄_k = Σ_g x_(g,k) w_(g,k)` in deme
`k`. -/
def meanFit (P : Params) (X : GameteState) (k : Bool) : ℝ :=
  ∑ g, X k g * margFit P X k g

/-- **Gamete-frequency vector field.** The time derivative of `x_(g,k)` is the selection
term `x_(g,k) (w_(g,k) - w̄_k)`, plus the recombination term `-η_g ρ D_k`, where `η_g = 1`
on the coupling gametes `A₁B₁`, `A₂B₂` and `η_g = -1` on the repulsion gametes `A₁B₂`,
`A₂B₁`, plus the migration term `m_k (x_(g,k*) - x_(g,k))`: equations (2.5) of Akerman
and Bürger. -/
def gameteField (P : Params) (X : GameteState) (k : Bool) (g : Bool × Bool) : ℝ :=
  X k g * (margFit P X k g - meanFit P X k) -
    (if g.1 = g.2 then (1 : ℝ) else -1) * P.ρ * linkageDiseq (X k) +
    P.m k * (X (!k) g - X k g)

/-- **Induced derivative of `p_k`.** The time derivative of the `A₁` frequency `p_k`
induced by the gamete field: the sum of the field over the gametes carrying `A₁`. -/
def pDot (P : Params) (X : GameteState) (k : Bool) : ℝ :=
  alleleFreqFst (gameteField P X k) true

/-- **Induced derivative of `q_k`.** The time derivative of the `B₁` frequency `q_k`
induced by the gamete field: the sum of the field over the gametes carrying `B₁`. -/
def qDot (P : Params) (X : GameteState) (k : Bool) : ℝ :=
  alleleFreqSnd (gameteField P X k) true

/-- **Induced derivative of `D_k`.** The time derivative of the disequilibrium `D_k`
induced by the gamete field, through `D = x_(A₁B₁) - p q`: `V_(A₁B₁) - (V_p q + p V_q)`,
where `V` is the gamete field and `V_p`, `V_q` its allele-frequency projections. -/
def dDot (P : Params) (X : GameteState) (k : Bool) : ℝ :=
  gameteField P X k (true, true) -
    (pDot P X k * alleleFreqSnd (X k) true +
      alleleFreqFst (X k) true * qDot P X k)

/-- **Two-locus two-deme migration–selection dynamics.** In a diploid population
divided into two demes with recombination rate `ρ ≥ 0` and migration rates
`m_k ≥ 0`, let `p_k`, `q_k` be the frequencies of `A₁`, `B₁` in deme `k` and
`D_k = x_{A₁B₁,k} - p_k q_k` the linkage disequilibrium. With Malthusian
fitnesses additive within and between loci (`α_k + β_k` on `A₁A₁ B₁B₁` down to
`-α_k - β_k` on `A₂A₂ B₂B₂`, `α₁ > 0 > α₂`, `β₁ > 0 > β₂`), the `(p, q, D)`
projection of the gamete-frequency vector field defined from those fitnesses
equals, on states with nonnegative gamete frequencies,
`ṗ_k = α_k p_k (1 - p_k) + β_k D_k + m_k (p_{k*} - p_k)`,
`q̇_k = β_k q_k (1 - q_k) + α_k D_k + m_k (q_{k*} - q_k)` and
`Ḋ_k = [α_k (1 - 2p_k) + β_k (1 - 2q_k) - ρ] D_k
+ m_k [(D_{k*} - D_k) + (p_{k*} - p_k)(q_{k*} - q_k)]`
for `k = 1, 2`. Mating is random within each deme, which the marginal fitnesses
encode.

Source: A. Akerman and R. Bürger, "The consequences of gene flow for local
adaptation and differentiation: a two-locus two-deme model", Journal of
Mathematical Biology 68 (2014), Section 2, fitness scheme (2.1), assumption
(2.3a), gamete equations (2.5) and dynamics (2.7),
https://doi.org/10.1007/s00285-013-0660-z. -/
public theorem twoLocusTwoDeme_gamete_projection (P : Params) (s : State)
    (k : Bool) (hs : IsState s) :
    pDot P (fun j => gameteLaw s j) k =
      P.α k * s.p k * (1 - s.p k) + P.β k * s.D k +
        P.m k * (s.p (!k) - s.p k) ∧
    qDot P (fun j => gameteLaw s j) k =
      P.β k * s.q k * (1 - s.q k) + P.α k * s.D k +
        P.m k * (s.q (!k) - s.q k) ∧
    dDot P (fun j => gameteLaw s j) k =
      (P.α k * (1 - 2 * s.p k) + P.β k * (1 - 2 * s.q k) - P.ρ) * s.D k +
        P.m k * ((s.D (!k) - s.D k) + (s.p (!k) - s.p k) * (s.q (!k) - s.q k))
    := by
  have hm (g : Bool × Bool) :
      margFit P (fun j => gameteLaw s j) k g =
        P.α k * ((if g.1 then 1 else 0) + s.p k - 1) +
          P.β k * ((if g.2 then 1 else 0) + s.q k - 1) := by
    obtain ⟨a, b⟩ := g
    cases a <;> cases b <;>
      simp [margFit, sum_four, fitness, dosageFst, dosageSnd, gameteLaw] <;> ring
  have hw : meanFit P (fun j => gameteLaw s j) k =
      P.α k * (2 * s.p k - 1) + P.β k * (2 * s.q k - 1) := by
    simp [meanFit, sum_four, hm, gameteLaw]
    ring
  have hd := hs.2 k
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [pDot, qDot, dDot, alleleFreqFst, alleleFreqSnd,
      gameteField, hm, hw, hd, gameteLaw] <;> ring

end WantedExt.Biology.TwoLocusTwoDemeWanted
