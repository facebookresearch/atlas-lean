/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Loss- and gain-of-function mutations on stoichiometric compatibility classes

A chemical reaction network with species `ι` and reactions `ρ` evolves by `ẋ = S v(x)` on the
nonnegative orthant, with stoichiometric matrix `S` and flux function `v`. The stoichiometric
compatibility class of a state `x` is `SC(x) = (x + span S) ∩ ℝⁿ≥0`; when the rows of a matrix `N`
form a basis of `ker Sᵀ`, `SC(x) = {y ≥ 0 | N y = N x}`, and every solution keeps the conserved
totals `N x`. A network is weakly elemented when its species are the elemental species `κ`
followed by the compounds `μ` and the rows of `N = [I, N₂]`, for a matrix `N₂` of natural numbers,
form a basis of `ker Sᵀ`.

A null loss-of-function mutation of an elemental species `A_j` acts on states by the linear
projection `lossOfFunction`, which zeroes `A_j` and every compound containing it and sends
compatibility classes to compatibility classes. A gain-of-function mutation of a set of reactions
`H` acts on the network by `gainOfFunction`, which zeroes the columns of `S` indexed by `H`; when it
keeps the rank of `S`, it keeps the conservation laws and the compatibility classes. Under the
global stability condition, all states of one compatibility class lead to one mutated steady
state, for both kinds of mutation; a gain-of-function mutation is also the mass-action field with
the rate constants of `H` set to `0`.

## Main results

* `mem_compatibilityClass_iff`, `card_add_rank_of_isConservationBasis`:
  `SC(x) = {y ≥ 0 | N y = N x}` for a basis `N` of `ker Sᵀ`, which has `n - rank S` rows.
* `dotProduct_eq_of_isSolution`, `mem_compatibilityClass_of_isSolution`: solutions keep their
  conservation laws and their compatibility class.
* `comp_inl_eq_sub_mulVec`: `x₁ = c - N₂ x₂` for `N = [I, N₂]`.
* `isIdempotentElem_lossOfFunction`, `lossOfFunction_eq_zero`, `mulVec_lossOfFunction`,
  `lossOfFunction_nonneg`: the loss-of-function operator is a linear projection, zeroes `A_j` and
  the compounds containing it, changes the conserved totals `c = N x` to `c` with its `j`-th entry
  set to `0`, and maps states to states.
* `ker_transpose_gainOfFunction_eq`, `compatibilityClass_gainOfFunction`: a gain-of-function
  mutation that keeps the rank keeps `ker Sᵀ` and the compatibility classes.
* `massActionField_eq_gainOfFunction_mulVec`: zeroing the columns of `H` is setting the rate
  constants of `H` to `0`.
* `compatibilityClass_stoichiometricMatrix`: for a network with complexes, the class `SC(x)` of
  its stoichiometric matrix is `ReactionNetwork.stoichiometricCompatibilityClass`.
* `gain_of_function_mutation`: item 2 of the theorem, for any network.
* `loss_and_gain_of_function_mutations`: the theorem on the two kinds of mutations.

## References

* [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
  chemical reaction networks: a mathematical model with application to colorectal cancer cells*
  (§§2–3)][sommariva2021gain]
-/

public section

namespace Domains.Biology.SystemsBiology.MutationCompatibilityClasses

open Matrix Filter Topology Module

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-! ### Compatibility classes and conservation laws -/

/-- The **stoichiometric compatibility class** `SC(x) = (x + span S) ∩ ℝⁿ≥0` of a state `x` for the
stoichiometric matrix `S`: the nonnegative states `y` such that `y - x` lies in the span of the
columns of `S`, the reaction vectors.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Definition 4)][sommariva2021gain]. -/
def compatibilityClass (S : Matrix ι ρ ℝ) (x : ι → ℝ) : Set (ι → ℝ) :=
  {y | 0 ≤ y ∧ y - x ∈ LinearMap.range S.mulVecLin}

omit [Fintype ι] in
-- unfolds `compatibilityClass`
theorem mem_compatibilityClass {S : Matrix ι ρ ℝ} {x y : ι → ℝ} :
    y ∈ compatibilityClass S x ↔ 0 ≤ y ∧ y - x ∈ LinearMap.range S.mulVecLin :=
  Iff.rfl

omit [Fintype ι] in
/-- A nonnegative state lies in its own compatibility class.

Source: derived here. -/
theorem self_mem_compatibilityClass {S : Matrix ι ρ ℝ} {x : ι → ℝ} (hx : 0 ≤ x) :
    x ∈ compatibilityClass S x :=
  ⟨hx, by rw [sub_self]; exact zero_mem _⟩

omit [Fintype ι] in
/-- Two states in one compatibility class have the same class: if `y ∈ SC(x)`, then
`SC(y) = SC(x)`.

Source: derived here. -/
theorem compatibilityClass_eq_of_mem {S : Matrix ι ρ ℝ} {x y : ι → ℝ}
    (h : y ∈ compatibilityClass S x) : compatibilityClass S y = compatibilityClass S x := by
  ext z
  simp only [mem_compatibilityClass]
  constructor
  · rintro ⟨hz, hzy⟩
    refine ⟨hz, ?_⟩
    have := add_mem hzy h.2
    rwa [sub_add_sub_cancel] at this
  · rintro ⟨hz, hzx⟩
    refine ⟨hz, ?_⟩
    have := sub_mem hzx h.2
    rwa [sub_sub_sub_cancel_right] at this

/-- The rows of `N` form a **basis of `ker Sᵀ`**: they are linearly independent and span the
vectors `γ` with `Sᵀ γ = 0`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Proposition 1 and the matrix `N` after it)][sommariva2021gain], where the rows are `p = n - rank S`
semi-positive conservation vectors. -/
def IsConservationBasis {κ : Type*} (S : Matrix ι ρ ℝ) (N : Matrix κ ι ℝ) : Prop :=
  LinearIndependent ℝ N.row ∧ Submodule.span ℝ (Set.range N.row) = LinearMap.ker Sᵀ.mulVecLin

omit [Fintype ρ] in
-- unfolds `IsConservationBasis`
theorem isConservationBasis_iff {κ : Type*} {S : Matrix ι ρ ℝ} {N : Matrix κ ι ℝ} :
    IsConservationBasis S N ↔ LinearIndependent ℝ N.row ∧
      Submodule.span ℝ (Set.range N.row) = LinearMap.ker Sᵀ.mulVecLin :=
  Iff.rfl

/-- If the rows of `N` form a basis of `ker Sᵀ`, then the kernel of `N` is the span of the columns
of `S`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Proposition 2 and its proof)][sommariva2021gain], which are stated there for `N = [I_p, N₂]` built
from `p = n - rank S` semi-positive generators. The form for any basis of `ker Sᵀ` is derived
here. -/
theorem ker_mulVecLin_eq_range {κ : Type*} [Finite κ] {S : Matrix ι ρ ℝ} {N : Matrix κ ι ℝ}
    (hN : IsConservationBasis S N) :
    LinearMap.ker N.mulVecLin = LinearMap.range S.mulVecLin := by
  cases nonempty_fintype κ
  obtain ⟨hli, hspan⟩ := hN
  have hNS : N * S = 0 := by
    ext k r
    have hk : N.row k ∈ LinearMap.ker Sᵀ.mulVecLin := hspan ▸ Submodule.subset_span ⟨k, rfl⟩
    have h := congrFun (LinearMap.mem_ker.mp hk) r
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at h
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.row] using h
  have hle : LinearMap.range S.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, hNS]
  symm
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Sᵀ.mulVecLin
  have hrankN : N.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli]
  have hkerS : finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) = Fintype.card κ := by
    rw [← hspan, finrank_span_eq_card hli]
  have hrankS : Sᵀ.rank = S.rank := Matrix.rank_transpose S
  rw [Matrix.rank] at hrankN hrankS
  rw [Matrix.rank] at hrankS
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

/-- **The number of conservation laws.** If the rows of `N`, indexed by `κ`, form a basis of
`ker Sᵀ`, then there are `p = n - rank S` of them: `p + rank S = n`, where `n` is the number of
species.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(§2.1, the matrix `N` after Proposition 1)][sommariva2021gain]. -/
theorem card_add_rank_of_isConservationBasis {κ : Type*} [Fintype κ] {S : Matrix ι ρ ℝ}
    {N : Matrix κ ι ℝ} (hN : IsConservationBasis S N) :
    Fintype.card κ + S.rank = Fintype.card ι := by
  obtain ⟨hli, hspan⟩ := hN
  have h2 := LinearMap.finrank_range_add_finrank_ker Sᵀ.mulVecLin
  have hkerS : finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) = Fintype.card κ := by
    rw [← hspan, finrank_span_eq_card hli]
  have hrankS : Sᵀ.rank = S.rank := Matrix.rank_transpose S
  rw [Matrix.rank] at hrankS
  simp only [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- **The compatibility class through the conservation laws.** If the rows of `N` form a basis of
`ker Sᵀ`, then `SC(x) = {y ≥ 0 | N y = N x}`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Proposition 2)][sommariva2021gain], which is stated there for `x ≥ 0` and for `N = [I_p, N₂]`
built from `p = n - rank S` semi-positive generators. The form for any `x` and any basis of
`ker Sᵀ` is derived here. -/
theorem mem_compatibilityClass_iff {κ : Type*} [Finite κ] {S : Matrix ι ρ ℝ}
    {N : Matrix κ ι ℝ} (hN : IsConservationBasis S N) {x y : ι → ℝ} :
    y ∈ compatibilityClass S x ↔ 0 ≤ y ∧ N *ᵥ y = N *ᵥ x := by
  rw [mem_compatibilityClass, ← ker_mulVecLin_eq_range hN, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero]

/-- A **solution** of `ẋ = S v(x)` on the nonnegative orthant, for a flux function `v`: a curve `z`
that stays in the orthant at all times `t ≥ 0` and has derivative `S v(z t)` within `[0, ∞)` at each
of them.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(§2, equation (1))][sommariva2021gain], where the fluxes are those of mass action. The form for any
flux function `v` is introduced here. -/
def IsSolution (S : Matrix ι ρ ℝ) (v : (ι → ℝ) → ρ → ℝ) (z : ℝ → ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → 0 ≤ z t ∧ HasDerivWithinAt z (S *ᵥ v (z t)) (Set.Ici 0) t

omit [Fintype ι] in
-- unfolds `IsSolution`
theorem isSolution_iff {S : Matrix ι ρ ℝ} {v : (ι → ℝ) → ρ → ℝ} {z : ℝ → ι → ℝ} :
    IsSolution S v z ↔
      ∀ t, 0 ≤ t → 0 ≤ z t ∧ HasDerivWithinAt z (S *ᵥ v (z t)) (Set.Ici 0) t :=
  Iff.rfl

/-- **Conservation laws.** If `Sᵀ γ = 0`, then `γ ⬝ z(t) = γ ⬝ z(0)` along every solution `z` of
`ẋ = S v(x)`, for all `t ≥ 0`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Proposition 1)][sommariva2021gain], which is stated there for semi-positive `γ` (natural-number
entries, not all `0`) and mass-action fluxes. The form for any `γ` with `Sᵀ γ = 0` and any flux
function is derived here. -/
theorem dotProduct_eq_of_isSolution {S : Matrix ι ρ ℝ} {v : (ι → ℝ) → ρ → ℝ} {z : ℝ → ι → ℝ}
    (hz : IsSolution S v z) {γ : ι → ℝ} (hγ : Sᵀ *ᵥ γ = 0) {t : ℝ} (ht : 0 ≤ t) :
    γ ⬝ᵥ z t = γ ⬝ᵥ z 0 := by
  have hderiv : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s ↦ γ ⬝ᵥ z s) 0 (Set.Ici 0) s := by
    intro s hs
    have hi : ∀ i, HasDerivWithinAt (fun s ↦ z s i) ((S *ᵥ v (z s)) i) (Set.Ici 0) s :=
      hasDerivWithinAt_pi.mp (hz s hs).2
    have hsum : HasDerivWithinAt (fun s ↦ ∑ i, γ i * z s i)
        (∑ i, γ i * (S *ᵥ v (z s)) i) (Set.Ici 0) s :=
      HasDerivWithinAt.fun_sum fun i _ ↦ (hi i).const_mul (γ i)
    have h0 : ∑ i, γ i * (S *ᵥ v (z s)) i = 0 := by
      change γ ⬝ᵥ (S *ᵥ v (z s)) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hγ, zero_dotProduct]
    rw [h0] at hsum
    exact hsum
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs ↦ (hderiv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hderiv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  exact hconst

/-- **A solution stays in its compatibility class.** If the rows of `N` form a basis of `ker Sᵀ`,
then every solution `z` of `ẋ = S v(x)` has `N z(t) = N z(0)` and `z(t) ∈ SC(z(0))` for all
`t ≥ 0`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(§2.1, equation (4), and Proposition 2)][sommariva2021gain], which are stated there for mass-action
fluxes and for `N = [I_p, N₂]` built from semi-positive generators. The form for any flux function
and any basis of `ker Sᵀ` is derived here. -/
theorem mem_compatibilityClass_of_isSolution {κ : Type*} [Finite κ] {S : Matrix ι ρ ℝ}
    {N : Matrix κ ι ℝ} (hN : IsConservationBasis S N) {v : (ι → ℝ) → ρ → ℝ} {z : ℝ → ι → ℝ}
    (hz : IsSolution S v z) {t : ℝ} (ht : 0 ≤ t) :
    N *ᵥ z t = N *ᵥ z 0 ∧ z t ∈ compatibilityClass S (z 0) := by
  have hNz : N *ᵥ z t = N *ᵥ z 0 := by
    ext k
    have hk : N.row k ∈ LinearMap.ker Sᵀ.mulVecLin := hN.2 ▸ Submodule.subset_span ⟨k, rfl⟩
    exact dotProduct_eq_of_isSolution hz (LinearMap.mem_ker.mp hk) ht
  exact ⟨hNz, (mem_compatibilityClass_iff hN).mpr ⟨(hz t ht).1, hNz⟩⟩

omit [Fintype ι] in
/-- For a reaction network `R` with complexes, the compatibility class `SC(x)` of the stoichiometric
matrix whose column `r` is the reaction vector `prod r - src r` is the set of nonnegative states
`y` with `y - x` in the span of the reaction vectors of `R`, the stoichiometric compatibility class
`R.stoichiometricCompatibilityClass x`.

Source: derived here. -/
theorem compatibilityClass_stoichiometricMatrix
    (R : MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork ι ρ) (x : ι → ℝ) :
    compatibilityClass (Matrix.of fun i r ↦ (R.prod r i : ℝ) - R.src r i) x =
      R.stoichiometricCompatibilityClass x := by
  ext y
  rw [mem_compatibilityClass, Matrix.range_mulVecLin]
  rfl

/-! ### Global stability -/

/-- A state `xe` is **globally asymptotically stable** in a set of states `C` for `ẋ = S v(x)`: it
lies in `C` and is an equilibrium, `S v(xe) = 0`; it is stable, in that for every `ε > 0` some
`δ > 0` keeps every solution starting in `C` within distance `δ` of `xe` within distance `ε` of
`xe` at all times `t ≥ 0`; and every solution starting in `C` tends to `xe`.

Source: introduced here, for the globally asymptotically stable states of [S. Sommariva,
G. Caviglia and M. Piana, *Gain and loss of function mutations in biological chemical reaction
networks: a mathematical model with application to colorectal cancer cells* (Definition 5 and the
paragraph after it)][sommariva2021gain], which uses the notion without defining it and adds that
such a state is an equilibrium point. -/
def IsGloballyAsymptoticallyStable (S : Matrix ι ρ ℝ) (v : (ι → ℝ) → ρ → ℝ)
    (C : Set (ι → ℝ)) (xe : ι → ℝ) : Prop :=
  xe ∈ C ∧ S *ᵥ v xe = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ z, IsSolution S v z → z 0 ∈ C → dist (z 0) xe < δ →
      ∀ t, 0 ≤ t → dist (z t) xe < ε) ∧
    ∀ z, IsSolution S v z → z 0 ∈ C → Tendsto z atTop (𝓝 xe)

-- unfolds `IsGloballyAsymptoticallyStable`
theorem isGloballyAsymptoticallyStable_iff {S : Matrix ι ρ ℝ} {v : (ι → ℝ) → ρ → ℝ}
    {C : Set (ι → ℝ)} {xe : ι → ℝ} :
    IsGloballyAsymptoticallyStable S v C xe ↔ xe ∈ C ∧ S *ᵥ v xe = 0 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z, IsSolution S v z → z 0 ∈ C → dist (z 0) xe < δ →
        ∀ t, 0 ≤ t → dist (z t) xe < ε) ∧
      ∀ z, IsSolution S v z → z 0 ∈ C → Tendsto z atTop (𝓝 xe) :=
  Iff.rfl

/-- The **global stability condition** for `ẋ = S v(x)`: every stoichiometric compatibility class
`SC(x)`, `x ≥ 0`, contains a unique globally asymptotically stable state.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Definition 5)][sommariva2021gain], which is stated there for the mass-action system (1). The form
for any flux function is introduced here. -/
def SatisfiesGlobalStability (S : Matrix ι ρ ℝ) (v : (ι → ℝ) → ρ → ℝ) : Prop :=
  ∀ x, 0 ≤ x → ∃! xe, IsGloballyAsymptoticallyStable S v (compatibilityClass S x) xe

-- unfolds `SatisfiesGlobalStability`
theorem satisfiesGlobalStability_iff {S : Matrix ι ρ ℝ} {v : (ι → ℝ) → ρ → ℝ} :
    SatisfiesGlobalStability S v ↔
      ∀ x, 0 ≤ x → ∃! xe, IsGloballyAsymptoticallyStable S v (compatibilityClass S x) xe :=
  Iff.rfl

/-! ### Loss of function -/

variable {κ μ : Type*} [Fintype κ] [Fintype μ]

/-- The **conservation matrix of a weakly elemented network**, `N = [I, N₂]`: the species are the
elemental species `κ` followed by the compounds `μ`, and the conservation law of the elemental
species `A_k` counts `A_k` once, no other elemental species, and the compound `i` with multiplicity
`N₂ k i`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Definition 2 and Remark 3)][sommariva2021gain]. -/
def elementedMatrix [DecidableEq κ] (N₂ : Matrix κ μ ℕ) : Matrix κ (κ ⊕ μ) ℝ :=
  Matrix.fromCols 1 (N₂.map (↑))

omit [Fintype κ] [Fintype μ] in
-- unfolds `elementedMatrix`
theorem elementedMatrix_def [DecidableEq κ] (N₂ : Matrix κ μ ℕ) :
    elementedMatrix N₂ = Matrix.fromCols 1 (N₂.map (↑)) :=
  (rfl)

/-- **The elemental species from the conserved totals.** For `N = [I, N₂]`, a state `x = (x₁, x₂)`,
with `x₁` the elemental species and `x₂` the compounds, has `x₁ = c - N₂ x₂`, where `c = N x` is
its vector of conserved totals.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Remark 3, equation (7))][sommariva2021gain]. -/
theorem comp_inl_eq_sub_mulVec [DecidableEq κ] (N₂ : Matrix κ μ ℕ) (x : κ ⊕ μ → ℝ) :
    x ∘ Sum.inl = elementedMatrix N₂ *ᵥ x - N₂.map (↑) *ᵥ (x ∘ Sum.inr) := by
  rw [elementedMatrix_def, Matrix.fromCols_mulVec, Matrix.one_mulVec, add_sub_cancel_right]

/-- A network with stoichiometric matrix `S` on the species `κ ⊕ μ`, the elemental species first,
is **weakly elemented**, with the multiplicities `N₂` of the elemental species in the compounds,
when the rows of `N = [I, N₂]` form a basis of `ker Sᵀ`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Definition 2 and Remark 3)][sommariva2021gain]. -/
def IsWeaklyElemented [DecidableEq κ] (S : Matrix (κ ⊕ μ) ρ ℝ) (N₂ : Matrix κ μ ℕ) : Prop :=
  IsConservationBasis S (elementedMatrix N₂)

omit [Fintype ρ] in
-- unfolds `IsWeaklyElemented`
theorem isWeaklyElemented_iff [DecidableEq κ] {S : Matrix (κ ⊕ μ) ρ ℝ} {N₂ : Matrix κ μ ℕ} :
    IsWeaklyElemented S N₂ ↔ IsConservationBasis S (elementedMatrix N₂) :=
  Iff.rfl

variable [DecidableEq κ]

omit [Fintype κ] [Fintype μ] in
/-- The rows of `N = [I, N₂]` are linearly independent.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(§2.1, the sentence after equation (4), Definition 2 (i) and
Remark 3)][sommariva2021gain]. -/
theorem linearIndependent_row_elementedMatrix [Finite κ] (N₂ : Matrix κ μ ℕ) :
    LinearIndependent ℝ (elementedMatrix N₂).row := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ Sum.inl) ?_
  have h : LinearMap.funLeft ℝ ℝ Sum.inl ∘ (elementedMatrix N₂).row = Pi.basisFun ℝ κ := by
    funext k l
    rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply, Matrix.row_apply,
      elementedMatrix_def, Matrix.fromCols_apply_inl, Matrix.one_apply, Pi.single_apply]
    by_cases hkl : k = l
    · simp [hkl]
    · simp [hkl, Ne.symm hkl]
  rw [h]
  exact (Pi.basisFun ℝ κ).linearIndependent

/-- The **null loss-of-function mutation** of the elemental species `A_j` in a weakly elemented
network, as a linear map on states `x = (x₁, x₂)`: the new compound part `x̃₂` keeps `x₂ i` for the
compounds `i` that do not contain `A_j` (`N₂ j i = 0`) and is `0` on the others, and the new
elemental part is `x̃₁ = c̃ - N₂ x̃₂`, where `c̃` is the vector of conserved totals `c = N x` with
its `j`-th entry set to `0`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Definition 6)][sommariva2021gain]. -/
noncomputable def lossOfFunction (N₂ : Matrix κ μ ℕ) (j : κ) :
    (κ ⊕ μ → ℝ) →ₗ[ℝ] (κ ⊕ μ → ℝ) where
  toFun x := Sum.elim
    (Function.update (elementedMatrix N₂ *ᵥ x) j 0 -
      N₂.map (↑) *ᵥ fun i ↦ if N₂ j i = 0 then x (.inr i) else 0)
    (fun i ↦ if N₂ j i = 0 then x (.inr i) else 0)
  map_add' x y := by
    have hm : (fun i ↦ if N₂ j i = 0 then (x + y) (.inr i) else 0) =
        (fun i ↦ if N₂ j i = 0 then x (.inr i) else 0) +
          fun i ↦ if N₂ j i = 0 then y (.inr i) else 0 := by
      funext i
      simp only [Pi.add_apply]
      split_ifs <;> simp
    have hu : Function.update (elementedMatrix N₂ *ᵥ (x + y)) j 0 =
        Function.update (elementedMatrix N₂ *ᵥ x) j 0 +
          Function.update (elementedMatrix N₂ *ᵥ y) j 0 := by
      rw [Matrix.mulVec_add]
      funext k
      simp only [Pi.add_apply, Function.update_apply]
      split_ifs <;> simp
    simp only [hm, hu]
    rw [Matrix.mulVec_add]
    ext (k | i)
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply]
      ring
    · simp only [Sum.elim_inr, Pi.add_apply]
  map_smul' c x := by
    have hm : (fun i ↦ if N₂ j i = 0 then (c • x) (.inr i) else 0) =
        c • fun i ↦ if N₂ j i = 0 then x (.inr i) else 0 := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    have hu : Function.update (elementedMatrix N₂ *ᵥ (c • x)) j 0 =
        c • Function.update (elementedMatrix N₂ *ᵥ x) j 0 := by
      rw [Matrix.mulVec_smul]
      funext k
      simp only [Pi.smul_apply, Function.update_apply, smul_eq_mul]
      split_ifs <;> simp
    simp only [hm, hu, RingHom.id_apply]
    rw [Matrix.mulVec_smul]
    ext (k | i)
    · simp only [Sum.elim_inl, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

-- unfolds `lossOfFunction`
theorem lossOfFunction_apply (N₂ : Matrix κ μ ℕ) (j : κ) (x : κ ⊕ μ → ℝ) :
    lossOfFunction N₂ j x = Sum.elim
      (Function.update (elementedMatrix N₂ *ᵥ x) j 0 -
        N₂.map (↑) *ᵥ fun i ↦ if N₂ j i = 0 then x (.inr i) else 0)
      (fun i ↦ if N₂ j i = 0 then x (.inr i) else 0) :=
  (rfl)

/-- The loss-of-function mutation `P_{L_j} = lossOfFunction N₂ j` of `A_j` changes the conserved
totals `c = N x`, for `N = [I, N₂]`, to `c̃`, the vector `c` with its `j`-th entry set to `0`:
`N P_{L_j}(x) = c̃`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Remark 5)][sommariva2021gain]. -/
theorem mulVec_lossOfFunction (N₂ : Matrix κ μ ℕ) (j : κ) (x : κ ⊕ μ → ℝ) :
    elementedMatrix N₂ *ᵥ lossOfFunction N₂ j x =
      Function.update (elementedMatrix N₂ *ᵥ x) j 0 := by
  conv_lhs => rw [lossOfFunction_apply, elementedMatrix_def, Matrix.fromCols_mulVec_sumElim,
    Matrix.one_mulVec, sub_add_cancel]
  rw [elementedMatrix_def]

/-- The loss-of-function mutation `P_{L_j} = lossOfFunction N₂ j` zeroes the concentration of `A_j`
and of every compound containing it: `P_{L_j}(x)` vanishes at `A_j` and at every compound `i` with
`N₂ j i ≠ 0`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(§3.1, the paragraph before Definition 6)][sommariva2021gain]. -/
theorem lossOfFunction_eq_zero (N₂ : Matrix κ μ ℕ) (j : κ) (x : κ ⊕ μ → ℝ) :
    lossOfFunction N₂ j x (.inl j) = 0 ∧
      ∀ i, N₂ j i ≠ 0 → lossOfFunction N₂ j x (.inr i) = 0 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [lossOfFunction_apply, Sum.elim_inl, Pi.sub_apply, Function.update_self, zero_sub,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : N₂ j i = 0 <;> simp [hi, Matrix.map_apply]
  · rw [lossOfFunction_apply, Sum.elim_inr]
    simp [hi]

-- applying `lossOfFunction N₂ j` twice is applying it once
theorem lossOfFunction_lossOfFunction (N₂ : Matrix κ μ ℕ) (j : κ) (x : κ ⊕ μ → ℝ) :
    lossOfFunction N₂ j (lossOfFunction N₂ j x) = lossOfFunction N₂ j x := by
  have hm : (fun i ↦ if N₂ j i = 0 then lossOfFunction N₂ j x (.inr i) else 0) =
      fun i ↦ if N₂ j i = 0 then x (.inr i) else 0 := by
    funext i
    rw [lossOfFunction_apply, Sum.elim_inr]
    split_ifs <;> rfl
  conv_lhs => rw [lossOfFunction_apply, mulVec_lossOfFunction, Function.update_idem, hm]
  rw [lossOfFunction_apply]

/-- **The loss-of-function operator is a linear projection**: `P_{L_j} = lossOfFunction N₂ j` is an
idempotent linear map of the states.

Source: derived here. -/
theorem isIdempotentElem_lossOfFunction (N₂ : Matrix κ μ ℕ) (j : κ) :
    IsIdempotentElem (lossOfFunction N₂ j) :=
  LinearMap.ext fun x ↦ lossOfFunction_lossOfFunction N₂ j x

/-- **The loss-of-function operator maps states to states**: if `x ≥ 0`, then `P_{L_j}(x) ≥ 0`,
where `P_{L_j} = lossOfFunction N₂ j`.

Source: derived here. -/
theorem lossOfFunction_nonneg (N₂ : Matrix κ μ ℕ) (j : κ) {x : κ ⊕ μ → ℝ} (hx : 0 ≤ x) :
    0 ≤ lossOfFunction N₂ j x := by
  intro k
  rcases k with k | i
  · rw [lossOfFunction_apply, Sum.elim_inl, Pi.sub_apply, Pi.zero_apply]
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, zero_sub, neg_nonneg]
      refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
      by_cases hi : N₂ k i = 0 <;> simp [hi, Matrix.map_apply]
    · rw [Function.update_of_ne hk, elementedMatrix_def, Matrix.fromCols_mulVec, Pi.add_apply,
        Matrix.one_mulVec, add_sub_assoc]
      have hsum : (N₂.map (↑) *ᵥ (x ∘ Sum.inr)) k -
          (N₂.map (↑) *ᵥ fun i ↦ if N₂ j i = 0 then x (.inr i) else 0) k =
            ∑ i, (N₂ k i : ℝ) * (x (.inr i) - if N₂ j i = 0 then x (.inr i) else 0) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, mul_sub,
          Finset.sum_sub_distrib]
      rw [hsum]
      refine add_nonneg (hx _) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_)
      split_ifs
      · simp
      · simpa using hx (.inr i)
  · rw [lossOfFunction_apply, Sum.elim_inr, Pi.zero_apply]
    split_ifs
    · exact hx _
    · exact le_rfl

/-! ### Gain of function -/

variable [DecidableEq ρ]

/-- The **gain-of-function mutation** of the reactions `H`: the stoichiometric matrix with the
columns of the reactions in `H` set to `0`, which removes those reactions and keeps the species.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Definition 7 and Remark 7)][sommariva2021gain]. -/
def gainOfFunction (H : Finset ρ) (S : Matrix ι ρ ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i h ↦ if h ∈ H then 0 else S i h

omit [Fintype ι] [Fintype ρ] in
-- unfolds `gainOfFunction`
theorem gainOfFunction_apply (H : Finset ρ) (S : Matrix ι ρ ℝ) (i : ι) (h : ρ) :
    gainOfFunction H S i h = if h ∈ H then 0 else S i h :=
  (rfl)

omit [Fintype ι] in
/-- Zeroing the columns of `S` indexed by `H` is zeroing the fluxes of the reactions in `H`:
`G_H(S) w = S w̃` for `G_H(S) = gainOfFunction H S`, where `w̃` agrees with `w` outside `H` and is
`0` on `H`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(§3.2, the paragraph before Definition 7)][sommariva2021gain]. -/
theorem gainOfFunction_mulVec (H : Finset ρ) (S : Matrix ι ρ ℝ) (w : ρ → ℝ) :
    gainOfFunction H S *ᵥ w = S *ᵥ fun h ↦ if h ∈ H then 0 else w h := by
  ext i
  simp only [Matrix.mulVec, dotProduct, gainOfFunction_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  split_ifs <;> simp

omit [Fintype ρ] in
private theorem transpose_gainOfFunction_mulVec (H : Finset ρ) (S : Matrix ι ρ ℝ) (γ : ι → ℝ) :
    (gainOfFunction H S)ᵀ *ᵥ γ = fun h ↦ if h ∈ H then 0 else (Sᵀ *ᵥ γ) h := by
  ext h
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gainOfFunction_apply]
  split_ifs <;> simp

omit [Fintype ρ] in
/-- A gain-of-function mutation keeps every conservation law: `ker Sᵀ ⊆ ker G_H(S)ᵀ`, where
`G_H(S) = gainOfFunction H S`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(proof of Theorem 2)][sommariva2021gain]. -/
theorem ker_transpose_le_ker_transpose_gainOfFunction (H : Finset ρ) (S : Matrix ι ρ ℝ) :
    LinearMap.ker Sᵀ.mulVecLin ≤ LinearMap.ker (gainOfFunction H S)ᵀ.mulVecLin := by
  intro γ hγ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hγ ⊢
  rw [transpose_gainOfFunction_mulVec, hγ]
  ext h
  simp

omit [Fintype ι] in
/-- A gain-of-function mutation can only shrink the span of the reaction vectors:
`span G_H(S) ⊆ span S`, where `G_H(S) = gainOfFunction H S`.

Source: derived here. -/
theorem range_gainOfFunction_le (H : Finset ρ) (S : Matrix ι ρ ℝ) :
    LinearMap.range (gainOfFunction H S).mulVecLin ≤ LinearMap.range S.mulVecLin := by
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (gainOfFunction_mulVec H S w).symm⟩

omit [Fintype ι] in
/-- If `rank G_H(S) = rank S`, then `span G_H(S) = span S`, where `G_H(S) = gainOfFunction H S`.

Source: derived here. -/
theorem range_gainOfFunction_eq {H : Finset ρ} {S : Matrix ι ρ ℝ}
    (hrank : (gainOfFunction H S).rank = S.rank) :
    LinearMap.range (gainOfFunction H S).mulVecLin = LinearMap.range S.mulVecLin :=
  Submodule.eq_of_le_of_finrank_eq (range_gainOfFunction_le H S) hrank

/-- **Gain of function with equal rank keeps the conservation laws.** If
`rank G_H(S) = rank S` for `G_H(S) = gainOfFunction H S`, then `ker G_H(S)ᵀ = ker Sᵀ`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Theorem 2)][sommariva2021gain]. -/
theorem ker_transpose_gainOfFunction_eq {H : Finset ρ} {S : Matrix ι ρ ℝ}
    (hrank : (gainOfFunction H S).rank = S.rank) :
    LinearMap.ker (gainOfFunction H S)ᵀ.mulVecLin = LinearMap.ker Sᵀ.mulVecLin := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (ker_transpose_le_ker_transpose_gainOfFunction H S) ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker Sᵀ.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (gainOfFunction H S)ᵀ.mulVecLin
  have hS : Sᵀ.rank = S.rank := Matrix.rank_transpose S
  have hG : (gainOfFunction H S)ᵀ.rank = (gainOfFunction H S).rank := Matrix.rank_transpose _
  rw [Matrix.rank] at hS hG
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

omit [Fintype ι] in
/-- **Gain of function with equal rank keeps the compatibility classes.** If
`rank G_H(S) = rank S` for `G_H(S) = gainOfFunction H S`, then `S` and `G_H(S)` have the same
stoichiometric compatibility classes.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Theorem 2)][sommariva2021gain]. -/
theorem compatibilityClass_gainOfFunction {H : Finset ρ} {S : Matrix ι ρ ℝ}
    (hrank : (gainOfFunction H S).rank = S.rank) (x : ι → ℝ) :
    compatibilityClass (gainOfFunction H S) x = compatibilityClass S x := by
  ext y
  rw [mem_compatibilityClass, mem_compatibilityClass, range_gainOfFunction_eq hrank]

/-- **Gain of function by rate constants.** For a mass-action network `R` with complexes, rate
constants `k` and stoichiometric matrix `S` with columns `prod r - src r`, setting the rate
constants of the reactions in `H` to `0` gives the vector field `G_H(S) v(x, k)`, where
`G_H(S) = gainOfFunction H S` and `v_r(x, k) = k_r ∏ₛ x_s ^ src r s` are the mass-action fluxes.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(§3.2, the paragraph before Definition 7)][sommariva2021gain]. -/
theorem massActionField_eq_gainOfFunction_mulVec
    (R : MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork ι ρ) (H : Finset ρ)
    (k : ρ → ℝ) (x : ι → ℝ) :
    R.massActionField (fun r ↦ if r ∈ H then 0 else k r) x =
      gainOfFunction H (Matrix.of fun i r ↦ (R.prod r i : ℝ) - R.src r i) *ᵥ
        fun r ↦ k r * ∏ s, x s ^ R.src r s := by
  rw [gainOfFunction_mulVec]
  ext i
  simp only [MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork.massActionField,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> ring

/-! ### The theorem -/

/-- **Gain-of-function mutations on stoichiometric compatibility classes.** Let a chemical reaction
network evolve by `ẋ = S v(x)` on the nonnegative orthant, and let `G_H(S) = gainOfFunction H S`
be the gain-of-function mutation of the reactions `H`. If `rank G_H(S) = rank S`, then
`ker G_H(S)ᵀ = ker Sᵀ` and `G_H(S)` and `S` have the same stoichiometric compatibility classes. If
moreover the mutated network `ẋ = G_H(S) v(x)` satisfies the global stability condition, then for
every state `x ≥ 0`, some globally asymptotically stable state of `SC(x)` for the mutated network
is the limit of every solution of the mutated network starting in `SC(x)`.

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Theorem 2 and Corollary 1)][sommariva2021gain], which are stated there for mass-action fluxes,
Corollary 1 under the global stability condition for both the network and the mutated network. The
form for any flux function, and without the condition on the network before the mutation, is
derived here. -/
theorem gain_of_function_mutation (S : Matrix ι ρ ℝ) (v : (ι → ℝ) → ρ → ℝ) {H : Finset ρ}
    (hrank : (gainOfFunction H S).rank = S.rank) :
    LinearMap.ker (gainOfFunction H S)ᵀ.mulVecLin = LinearMap.ker Sᵀ.mulVecLin ∧
      (∀ x, compatibilityClass (gainOfFunction H S) x = compatibilityClass S x) ∧
      (SatisfiesGlobalStability (gainOfFunction H S) v → ∀ x, 0 ≤ x → ∃ xm,
        IsGloballyAsymptoticallyStable (gainOfFunction H S) v (compatibilityClass S x) xm ∧
          ∀ z, IsSolution (gainOfFunction H S) v z → z 0 ∈ compatibilityClass S x →
            Tendsto z atTop (𝓝 xm)) := by
  refine ⟨ker_transpose_gainOfFunction_eq hrank, compatibilityClass_gainOfFunction hrank,
    fun hglob x hx ↦ ?_⟩
  obtain ⟨xm, hxm, -⟩ := hglob x hx
  rw [compatibilityClass_gainOfFunction hrank] at hxm
  exact ⟨xm, hxm, hxm.2.2.2⟩

/-- **Loss- and gain-of-function mutations as operators on stoichiometric compatibility classes.**
Let a chemical reaction network evolve by `ẋ = S v(x)` on the nonnegative orthant, with species the
elemental species `κ` followed by the compounds `μ`, and reactions `ρ`. Write `SC` for the
stoichiometric compatibility classes, `P_{L_j} = lossOfFunction N₂ j` for the null loss-of-function
mutation of the elemental species `A_j`, and `G_H(S) = gainOfFunction H S` for the
gain-of-function mutation of the reactions `H`.

1. Let the network be weakly elemented, with the rows of `N = [I, N₂]` a basis of `ker Sᵀ`. If
   `x, y ≥ 0` and `SC(x) = SC(y)`, then `N P_{L_j}(x) = N P_{L_j}(y) = c̃`, the vector `c = N x`
   with its `j`-th entry set to `0`, and `SC(P_{L_j}(x)) = SC(P_{L_j}(y))`. Under the global
   stability condition, some globally asymptotically stable state of `SC(P_{L_j}(x))` is the limit
   of every solution starting at `P_{L_j}(x)` or at `P_{L_j}(y)`; in particular, for an initial
   state `x₀ ≥ 0` and a globally asymptotically stable state `x_e` of `SC(x₀)`, the solutions
   starting at `P_{L_j}(x₀)` and at `P_{L_j}(x_e)` tend to one globally asymptotically stable state
   of `SC(P_{L_j}(x₀))`.
2. If `rank G_H(S) = rank S`, then `ker G_H(S)ᵀ = ker Sᵀ` and `G_H(S)` and `S` have the same
   compatibility classes. If the mutated network `ẋ = G_H(S) v(x)` satisfies the global stability
   condition, then for every state `x ≥ 0`, some globally asymptotically stable state of `SC(x)` for
   the mutated network is the limit of every solution of the mutated network starting in `SC(x)`.
   This item holds for every network, weakly elemented or not (`gain_of_function_mutation`).

Source: [S. Sommariva, G. Caviglia and M. Piana, *Gain and loss of function mutations in biological
chemical reaction networks: a mathematical model with application to colorectal cancer cells*
(Remark 5, Theorem 1 and Remark 6 for item 1; Theorem 2 and Corollary 1 for
item 2)][sommariva2021gain], which are stated there for mass-action fluxes, item 1 for weakly
elemented networks, and Corollary 1 under the global stability condition for both the network and
the mutated network. The forms for any flux function, and item 2 without the condition on the
network before the mutation, are derived here. -/
theorem loss_and_gain_of_function_mutations (S : Matrix (κ ⊕ μ) ρ ℝ) (N₂ : Matrix κ μ ℕ)
    (v : (κ ⊕ μ → ℝ) → ρ → ℝ) :
    (IsWeaklyElemented S N₂ →
      (∀ (j : κ) (x y : κ ⊕ μ → ℝ), 0 ≤ x → 0 ≤ y →
        compatibilityClass S x = compatibilityClass S y →
        elementedMatrix N₂ *ᵥ lossOfFunction N₂ j x =
            Function.update (elementedMatrix N₂ *ᵥ x) j 0 ∧
          elementedMatrix N₂ *ᵥ lossOfFunction N₂ j y =
            Function.update (elementedMatrix N₂ *ᵥ x) j 0 ∧
          compatibilityClass S (lossOfFunction N₂ j x) =
            compatibilityClass S (lossOfFunction N₂ j y) ∧
          (SatisfiesGlobalStability S v → ∃ xe,
            IsGloballyAsymptoticallyStable S v (compatibilityClass S (lossOfFunction N₂ j x)) xe ∧
              ∀ z, IsSolution S v z →
                (z 0 = lossOfFunction N₂ j x ∨ z 0 = lossOfFunction N₂ j y) →
                  Tendsto z atTop (𝓝 xe))) ∧
      ∀ (j : κ) (x₀ xe : κ ⊕ μ → ℝ), 0 ≤ x₀ →
        IsGloballyAsymptoticallyStable S v (compatibilityClass S x₀) xe →
        SatisfiesGlobalStability S v → ∃ xm,
          IsGloballyAsymptoticallyStable S v (compatibilityClass S (lossOfFunction N₂ j x₀)) xm ∧
            ∀ z, IsSolution S v z →
              (z 0 = lossOfFunction N₂ j x₀ ∨ z 0 = lossOfFunction N₂ j xe) →
                Tendsto z atTop (𝓝 xm)) ∧
    ∀ H : Finset ρ, (gainOfFunction H S).rank = S.rank →
      LinearMap.ker (gainOfFunction H S)ᵀ.mulVecLin = LinearMap.ker Sᵀ.mulVecLin ∧
        (∀ x, compatibilityClass (gainOfFunction H S) x = compatibilityClass S x) ∧
        (SatisfiesGlobalStability (gainOfFunction H S) v → ∀ x, 0 ≤ x → ∃ xm,
          IsGloballyAsymptoticallyStable (gainOfFunction H S) v (compatibilityClass S x) xm ∧
            ∀ z, IsSolution (gainOfFunction H S) v z → z 0 ∈ compatibilityClass S x →
              Tendsto z atTop (𝓝 xm)) := by
  refine ⟨fun hS ↦ ?_, fun H hrank ↦ gain_of_function_mutation S v hrank⟩
  have item1 : ∀ (j : κ) (x y : κ ⊕ μ → ℝ), 0 ≤ x → 0 ≤ y →
      compatibilityClass S x = compatibilityClass S y →
      elementedMatrix N₂ *ᵥ lossOfFunction N₂ j x =
          Function.update (elementedMatrix N₂ *ᵥ x) j 0 ∧
        elementedMatrix N₂ *ᵥ lossOfFunction N₂ j y =
          Function.update (elementedMatrix N₂ *ᵥ x) j 0 ∧
        compatibilityClass S (lossOfFunction N₂ j x) =
          compatibilityClass S (lossOfFunction N₂ j y) ∧
        (SatisfiesGlobalStability S v → ∃ xe,
          IsGloballyAsymptoticallyStable S v (compatibilityClass S (lossOfFunction N₂ j x)) xe ∧
            ∀ z, IsSolution S v z →
              (z 0 = lossOfFunction N₂ j x ∨ z 0 = lossOfFunction N₂ j y) →
                Tendsto z atTop (𝓝 xe)) := by
    intro j x y hx hy hxy
    have hNy : elementedMatrix N₂ *ᵥ y = elementedMatrix N₂ *ᵥ x :=
      ((mem_compatibilityClass_iff hS).mp (hxy ▸ self_mem_compatibilityClass hy)).2
    have hPx := mulVec_lossOfFunction N₂ j x
    have hPy : elementedMatrix N₂ *ᵥ lossOfFunction N₂ j y =
        Function.update (elementedMatrix N₂ *ᵥ x) j 0 := by
      rw [mulVec_lossOfFunction, hNy]
    have hSC : compatibilityClass S (lossOfFunction N₂ j x) =
        compatibilityClass S (lossOfFunction N₂ j y) := by
      ext w
      rw [mem_compatibilityClass_iff hS, mem_compatibilityClass_iff hS, hPx, hPy]
    refine ⟨hPx, hPy, hSC, fun hglob ↦ ?_⟩
    obtain ⟨xe, hxe, -⟩ := hglob _ (lossOfFunction_nonneg N₂ j hx)
    refine ⟨xe, hxe, fun z hz h0 ↦ hxe.2.2.2 z hz ?_⟩
    rcases h0 with h0 | h0
    · rw [h0]
      exact self_mem_compatibilityClass (lossOfFunction_nonneg N₂ j hx)
    · rw [h0, hSC]
      exact self_mem_compatibilityClass (lossOfFunction_nonneg N₂ j hy)
  refine ⟨item1, fun j x₀ xe hx₀ hxe hglob ↦ ?_⟩
  have hmem := hxe.1
  obtain ⟨-, -, -, h⟩ := item1 j x₀ xe hx₀ hmem.1 (compatibilityClass_eq_of_mem hmem).symm
  exact h hglob

end Domains.Biology.SystemsBiology.MutationCompatibilityClasses
