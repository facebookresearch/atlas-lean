/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Order.Basic

/-!
# Large-dispersal expansion of the patch-network growth rate

A population lives on `n` patches, indexed by a finite type `ι`, and moves between them at the
rates `m i j ≥ 0` from patch `j` to patch `i ≠ j`. The Laplacian `L` of the movement matrix has
the diagonal entries `ℓ_jj = ∑_{i ≠ j} m i j` and the off-diagonal entries `ℓ_ij = -m i j`, so
every column of `L` sums to zero. The local patch growth rates are `q`, and the growth rate of
the network at dispersal rate `μ > 0` is the spectral bound `r = s (diag q - μ L)`. For an
irreducible movement matrix, `θ` is the positive right null vector of `L` with `∑ θ = 1` (the
dispersal equilibrium distribution) and `L#` is the group inverse of `L`.

Yazdanbakhsh, Anderson and Shuai expand `r` for large `μ` around the network average
`𝒜 = ∑ qᵢ θᵢ` with the heterogeneity index `ℋ = ∑ qᵢ ℓ#ᵢⱼ qⱼ θⱼ`:
`r = 𝒜 + ℋ / μ + o (1 / μ)`.

## Main definitions

* `laplacian m`: the Laplacian of the movement matrix `m`.
* `spectralBound A`: the supremum of the real parts of the complex spectrum of `A`.
* `IsDispersalData m θ Ls`: the setting of the source, that is, `m` is an irreducible movement
  matrix, `θ` is the dispersal equilibrium distribution of its Laplacian and `Ls` is the group
  inverse of that Laplacian.
* `networkAverage θ q`, `heterogeneityIndex Ls θ q`: the quantities `𝒜` and `ℋ`.
* `growthRate m q μ`: the network growth rate `s (diag q - μ L)`.

## Main statements

* `perron_root_expansion`: the expansion of the Perron root of `ε diag q - L` and of its Perron
  vector, and the exact value `q ε` when `q` is constant.
* `large_dispersal_expansion`: the expansion of `r` for `μ → ∞`, with the bounds
  `𝒜 ≤ r ≤ max qᵢ`, and `r = q` for constant `q`.
* `growthRate_lt_growthRate_of_heterogeneityIndex_lt`: two networks with the same network
  average are ranked by their heterogeneity indices for large `μ`.

## References

* P. Yazdanbakhsh, M. Anderson and Z. Shuai, "A New Perspective on Determining Disease Invasion
  and Population Persistence in Heterogeneous Environments", Journal of Mathematical Biology 91
  (2025), 75, <https://doi.org/10.1007/s00285-025-02302-0>; the numbering is that of
  arXiv:2410.09154: Theorem 3.2 and Corollary 3.2.1 (the expansion of the Perron root), Lemma 3.3
  (the monotonicity and convexity of `r` in `μ`, which gives the bounds), Theorem 3.4 (the
  expansion of `r`), Theorem 4.4 (`ℋ = 0` exactly for constant `q`) and Theorem 4.5 (the comparison
  of two networks).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PatchNetworkGrowthRateWanted

open Filter Topology Asymptotics Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Laplacian of the movement matrix `m`, where `m i j` is the rate of movement from patch
`j` to patch `i ≠ j`: the diagonal entry of the patch `j` is `∑_{i ≠ j} m i j` and the entry in
row `i ≠ j` and column `j` is `-m i j`. The diagonal entries of `m` are not used. -/
def laplacian (m : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then ∑ k ∈ Finset.univ.erase j, m k j else -m i j

/-- The spectral bound of a real square matrix is the supremum of the real parts of the points of
its complex spectrum. -/
noncomputable def spectralBound (A : Matrix ι ι ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))

/-- The matrix `Ls` is the group inverse of `L`: `L Ls = Ls L`, `L Ls L = L` and
`Ls L Ls = Ls`. -/
def IsGroupInverse (L Ls : Matrix ι ι ℝ) : Prop :=
  L * Ls = Ls * L ∧ L * Ls * L = L ∧ Ls * L * Ls = Ls

/-- The setting of the source. The off-diagonal movement rates `m i j` are nonnegative, the
movement matrix is irreducible (every patch can be reached from every patch by a chain of
movements at positive rate), `θ` is the positive right null vector of the Laplacian with
`∑ θ = 1`, and `Ls` is the group inverse of the Laplacian. -/
structure IsDispersalData (m : Matrix ι ι ℝ) (θ : ι → ℝ) (Ls : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, i ≠ j → 0 ≤ m i j
  irreducible : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < m a b) i j
  pos : ∀ i, 0 < θ i
  sum_eq_one : ∑ i, θ i = 1
  mulVec_eq_zero : laplacian m *ᵥ θ = 0
  isGroupInverse : IsGroupInverse (laplacian m) Ls

/-- The network average `𝒜 = ∑ qᵢ θᵢ` of the local growth rates `q`. -/
def networkAverage (θ q : ι → ℝ) : ℝ := ∑ i, q i * θ i

/-- The heterogeneity index `ℋ = ∑_{i,j} qᵢ ℓ#ᵢⱼ qⱼ θⱼ`, where `Ls` is the group inverse of the
Laplacian. -/
def heterogeneityIndex (Ls : Matrix ι ι ℝ) (θ q : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, q i * Ls i j * q j * θ j

/-- The network growth rate at dispersal rate `μ`: the spectral bound of `diag q - μ L`, where
`L` is the Laplacian of the movement matrix `m`. -/
noncomputable def growthRate (m : Matrix ι ι ℝ) (q : ι → ℝ) (μ : ℝ) : ℝ :=
  spectralBound (diagonal q - μ • laplacian m)

/-- **Perturbation of the Perron root** (Yazdanbakhsh, Anderson and Shuai, Theorem 3.2). Let the
setting `IsDispersalData m θ Ls` hold and let the local growth rates `q` not be constant. For
`ε > 0`, the Perron root `λ(ε)` of `ε diag q - L`, which is its spectral bound, satisfies
`λ(ε) = (∑ qᵢ θᵢ) ε + (∑ qᵢ ℓ#ᵢⱼ qⱼ θⱼ) ε² + o(ε²)` as `ε → 0+`. Its Perron vector can be
chosen as `v(ε) = θ + ε (α θ + L# (q θ)) + o(ε)` for some real `α`, with `q θ` the pointwise
product; here `v(ε)` is a positive eigenvector of `ε diag q - L` for `λ(ε)` for every
`ε > 0`. If `q` is constant, equal to `c`, then `λ(ε) = c ε` exactly for every `ε > 0`.

Source: P. Yazdanbakhsh, M. Anderson and Z. Shuai, "A New Perspective on Determining Disease
Invasion and Population Persistence in Heterogeneous Environments", J. Math. Biol. 91 (2025),
75, <https://doi.org/10.1007/s00285-025-02302-0>, Theorem 3.2 (arXiv:2410.09154). -/
public theorem_wanted perron_root_expansion {m : Matrix ι ι ℝ} {θ : ι → ℝ} {Ls : Matrix ι ι ℝ}
    (h : IsDispersalData m θ Ls) (q : ι → ℝ) :
    ((¬ ∃ c : ℝ, ∀ i, q i = c) →
      (fun ε : ℝ => spectralBound (ε • diagonal q - laplacian m) -
          (ε * networkAverage θ q + ε ^ 2 * heterogeneityIndex Ls θ q))
        =o[𝓝[>] 0] (fun ε : ℝ => ε ^ 2) ∧
      ∃ (α : ℝ) (v : ℝ → ι → ℝ),
        (∀ ε : ℝ, 0 < ε → (∀ i, 0 < v ε i) ∧
          (ε • diagonal q - laplacian m) *ᵥ v ε =
            spectralBound (ε • diagonal q - laplacian m) • v ε) ∧
        (fun ε : ℝ => v ε - (θ + ε • (α • θ + Ls *ᵥ (fun i => q i * θ i))))
          =o[𝓝[>] 0] (fun ε : ℝ => ε)) ∧
    ∀ c : ℝ, (∀ i, q i = c) →
      ∀ ε : ℝ, 0 < ε → spectralBound (ε • diagonal q - laplacian m) = c * ε

/-- **Large-dispersal expansion of the patch-network growth rate** (Yazdanbakhsh, Anderson and
Shuai, Theorem 3.4). Let the setting `IsDispersalData m θ Ls` hold and let the local growth rates
`q` not be constant. Then the network growth rate `r(μ) = s (diag q - μ L)` satisfies
`r(μ) = 𝒜 + ℋ / μ + o (1 / μ)` as `μ → ∞`, with the network average `𝒜 = ∑ qᵢ θᵢ` and the
heterogeneity index `ℋ = ∑ qᵢ ℓ#ᵢⱼ qⱼ θⱼ`, and `𝒜 ≤ r(μ) ≤ qᵢ₀` for every `μ > 0` and every
patch `i₀` of maximal local growth rate. If `q` is constant, equal to `c`, then `r(μ) = c` for
every `μ > 0`.

Source: P. Yazdanbakhsh, M. Anderson and Z. Shuai, "A New Perspective on Determining Disease
Invasion and Population Persistence in Heterogeneous Environments", J. Math. Biol. 91 (2025),
75, <https://doi.org/10.1007/s00285-025-02302-0>, Theorem 3.4, with Lemma 3.3 for the bounds
(arXiv:2410.09154). -/
public theorem_wanted large_dispersal_expansion {m : Matrix ι ι ℝ} {θ : ι → ℝ}
    {Ls : Matrix ι ι ℝ} (h : IsDispersalData m θ Ls) (q : ι → ℝ) :
    ((¬ ∃ c : ℝ, ∀ i, q i = c) →
      (fun μ : ℝ => growthRate m q μ - (networkAverage θ q + heterogeneityIndex Ls θ q / μ))
        =o[atTop] (fun μ : ℝ => 1 / μ) ∧
      ∀ μ : ℝ, 0 < μ → networkAverage θ q ≤ growthRate m q μ ∧
        ∀ i₀, (∀ j, q j ≤ q i₀) → growthRate m q μ ≤ q i₀) ∧
    ∀ c : ℝ, (∀ i, q i = c) → ∀ μ : ℝ, 0 < μ → growthRate m q μ = c

/-- **Ranking of networks by the heterogeneity index** (Yazdanbakhsh, Anderson and Shuai,
Theorem 4.5). Let two networks, with the patches `ι₁` and `ι₂`, the movement
matrices `m₁` and `m₂`, and the local growth rates `q₁` and `q₂`, each satisfy the setting
`IsDispersalData`. If they have the same network average and the heterogeneity index of the
second is less than that of the first, then the growth rate of the first is greater than that of
the second for all sufficiently large dispersal rates `μ`.

Source: P. Yazdanbakhsh, M. Anderson and Z. Shuai, "A New Perspective on Determining Disease
Invasion and Population Persistence in Heterogeneous Environments", J. Math. Biol. 91 (2025),
75, <https://doi.org/10.1007/s00285-025-02302-0>, Theorem 4.5, with Theorem 3.4 for the
expansion of each network and Theorem 4.4 for `ℋ = 0` when `q` is constant (arXiv:2410.09154). -/
public theorem_wanted growthRate_lt_growthRate_of_heterogeneityIndex_lt
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {m₁ : Matrix ι₁ ι₁ ℝ} {θ₁ : ι₁ → ℝ} {Ls₁ : Matrix ι₁ ι₁ ℝ} (h₁ : IsDispersalData m₁ θ₁ Ls₁)
    {m₂ : Matrix ι₂ ι₂ ℝ} {θ₂ : ι₂ → ℝ} {Ls₂ : Matrix ι₂ ι₂ ℝ} (h₂ : IsDispersalData m₂ θ₂ Ls₂)
    (q₁ : ι₁ → ℝ) (q₂ : ι₂ → ℝ)
    (hA : networkAverage θ₁ q₁ = networkAverage θ₂ q₂)
    (hH : heterogeneityIndex Ls₂ θ₂ q₂ < heterogeneityIndex Ls₁ θ₁ q₁) :
    ∀ᶠ μ : ℝ in atTop, growthRate m₂ q₂ μ < growthRate m₁ q₁ μ

end WantedExt.Biology.Epidemiology.PatchNetworkGrowthRateWanted
