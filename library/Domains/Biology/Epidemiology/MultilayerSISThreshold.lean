/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultilayerSISThreshold.Model
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Dichotomy
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Infection
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Population
import MathlibExt.Combinatorics.Digraph.TerminalComponent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Threshold dynamics of the multi-layer SIS model

This file proves `threshold_dynamics` for the SIS model with multi-layer population dispersal of
`Domains.Biology.Epidemiology.MultilayerSISThreshold.Model`. Assume finite nonempty sets of classes
and patches, `Admissible P` and feasible initial states, that is, positive counts and infected
fractions in `[0, 1]`. Forward solutions exist and stay feasible, and the population of every class
converges to a stationary vector that is positive exactly at the sink nodes. If every layer is
strongly connected, then, among the states with the class totals of a positive stationary
population, the disease-free state there is globally asymptotically stable exactly when the
spectral abscissa of the linearization is nonpositive, and otherwise an endemic equilibrium attracts
exactly the states with nonzero infection.

For arbitrary layers the same dichotomy holds at the limit `π` of a positive initial population, if
`reducedA P π` is irreducible and `SinkRecovery P` holds. There, stability and attraction are
relative to `reducedDomain P π` and concern the infected fractions at the sink nodes together with
all population counts, and the endemic state attracts exactly the states whose full initial
infection is nonzero.

## Outline of the proof

* The population of a class solves the forward equation of its movement generator, so it stays
  positive (`ProbabilityTheory.IsRateMatrix.pos_of_hasDerivWithinAt`) and converges, whether or not
  the layer is connected (`ProbabilityTheory.IsRateMatrix.exists_limit_projection`). The limit is
  positive exactly at the sink nodes (`ProbabilityTheory.IsRateMatrix.pos_iff_of_tendsto`).
* For given positive population counts the infected fractions solve a quadratic system with
  nonnegative off-diagonal coefficients, which keeps the closed box invariant and gives solutions
  for all forward times.
* At the pairs that the limiting population `π` occupies, the infected fractions `q` satisfy
  `q' = A(t) q - diag(q) C(t) q + r(t)`, where `r(t) ≥ 0` is at most the infection input of the
  emptying pairs. As the population tends to `π`, this input tends to `0`, and `A(t)` and `C(t)`
  tend to the restrictions `A` and `C` of `B F(π) - D - L(π)` and `B F(π)` to the occupied pairs.
* For irreducible `A`, let `w` be a positive eigenvector for its spectral abscissa `μ`. If `μ ≤ 0`,
  multiples of `w` are upper barriers for `q`, also for `μ = 0`, since the quadratic term outweighs
  small perturbations. If `μ > 0`, maximizing the sum of the coordinates over the subsolutions in
  the closed box above a small multiple of `w` gives an endemic equilibrium, whose multiples are
  upper and lower barriers. The barriers give stability and attraction.

Strongly connected layers are the case in which every pair is occupied, and the reduced system at
the sink nodes is the general case, so both come from the same `Occupied` lemmas.

## Implementation notes

The proof of the reduced dichotomy does not use the recovery hypothesis `SinkRecovery`, which
`threshold_dynamics` keeps from the source.

## References

The result is due to V. Abhishek and V. Srivastava, cited at `threshold_dynamics`, whose docstring
names the clauses that go beyond their paper. It is formalized here with the proof outlined above,
which was not compared with theirs and makes no claim of independence or priority.
-/

@[expose] public section

namespace WantedExt.Biology.MultilayerSISThresholdWanted

open Filter Topology Matrix
open scoped BigOperators
open MetaMathlibExt.Matrix (IsSupportIrreducible)
open Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal

variable {Class Patch : Type*} [Fintype Class] [Fintype Patch]

private theorem isSupportIrreducible_of_isIndecomposable {S : Type*} [Finite S]
    {A : Matrix S S ℝ} (h : A.IsIndecomposable) : IsSupportIrreducible A := by
  rw [Matrix.isIndecomposable_iff_reflTransGen] at h
  intro i j
  induction h i j with
  | refl => exact .refl
  | @tail k l _ hkl ih =>
    by_cases hne : k = l
    · exact hne ▸ ih
    · exact ih.tail ⟨hne, hkl⟩

omit [Fintype Class] in
private theorem reachable_of_isIndecomposable {P : Params Class Patch} (hP : Admissible P)
    (hirr : ∀ α, (P.move α).IsIndecomposable) (α : Class) (i j : Patch) : Reachable P α i j := by
  refine Relation.ReflTransGen.mono ?_ i j
    (isSupportIrreducible_of_isIndecomposable (hirr α) i j)
  exact fun k l hkl => ⟨hkl.1, lt_of_le_of_ne (hP.1 α k l hkl.1) (Ne.symm hkl.2)⟩

variable [DecidableEq Class] [DecidableEq Patch] {P : Params Class Patch}

/-! ### Strongly connected layers -/

section Connected

variable {π : Class × Patch → ℝ}

omit [Fintype Class] [DecidableEq Class] [DecidableEq Patch] in
private theorem occupied_id (hP : Admissible P) (hπ : ∀ a, 0 < π a)
    (hs : populationField P π = 0) : Occupied P π (id : Class × Patch → Class × Patch) :=
  ⟨hP, Function.injective_id, hs, hπ, fun a ha => (ha ⟨a, rfl⟩).elim, fun a => ⟨a, rfl, .refl⟩⟩

private theorem isSupportIrreducible_linearMatrix (hP : Admissible P)
    (hconn : ∀ α i j, Reachable P α i j) (hπ : ∀ a, 0 < π a) :
    IsSupportIrreducible (subA P id π) := by
  have hπ' : ∀ a, 0 ≤ π a := fun a => (hπ a).le
  have hedge : ∀ {a b : Class × Patch}, a ≠ b →
      (a.2 = b.2 ∨ a.1 = b.1 ∧ 0 < P.move a.1 b.2 a.2) → a ≠ b ∧ subA P id π a b ≠ 0 :=
    fun hab h => ⟨hab, (linearMatrix_pos hP hπ' hab (hπ _) (hπ _) h).ne'⟩
  rintro ⟨α, i⟩ ⟨σ, j⟩
  -- first along the reversed movement rates of the class `α`, then between classes
  have h1 : Relation.ReflTransGen (fun a b => a ≠ b ∧ subA P id π a b ≠ 0) (α, i) (α, j) := by
    induction hconn α j i using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head k l hkl _ ih =>
      refine ih.tail (hedge (fun h => hkl.1 (congrArg Prod.snd h).symm) (Or.inr ⟨rfl, hkl.2⟩))
  by_cases h : α = σ
  · exact h ▸ h1
  · exact h1.tail (hedge (fun h' => h (congrArg Prod.fst h')) (Or.inl rfl))

private theorem field_eq_zero_iff (hs : populationField P π = 0) {p : Class × Patch → ℝ} :
    field P (p, π) = 0 ↔
      ∀ a, (subA P id π *ᵥ p) a = p a * (subC P id π *ᵥ p) a := by
  constructor
  · intro h a
    have h1 : (field P (p, π)).1 a = 0 := by rw [h]; rfl
    rw [field_fst] at h1
    exact sub_eq_zero.1 h1
  · intro h
    refine Prod.ext (funext fun a => ?_) hs
    rw [field_fst]
    exact sub_eq_zero.2 (h a)

omit [DecidableEq Class] [DecidableEq Patch] in
private theorem basin_of_massDomain (hP : Admissible P) (hconn : ∀ α i j, Reachable P α i j)
    (hπ : ∀ a, 0 < π a) (hs : populationField P π = 0)
    {s : (Class × Patch → ℝ) × (Class × Patch → ℝ)} (hsD : s ∈ massDomain π) :
    s.2 ∈ basin (populationField P) {x | ∀ a, 0 < x a} π := by
  refine ⟨hsD.1.2, fun x hx hx0 => ?_⟩
  obtain ⟨T, hT0, -, hT⟩ := exists_population_limit hP
  have hlim := hT x hx
  have h1 : T (x 0) = π := stationary_unique hP hconn hπ hs (hT0 _) fun α => by
    rw [limit_sum hP hx hlim α, hx0]
    exact hsD.2 α
  rwa [h1] at hlim

private theorem thresholdDichotomy [Nonempty Class] [Nonempty Patch] (hP : Admissible P)
    (hconn : ∀ α i j, Reachable P α i j) (hπ : ∀ a, 0 < π a) (hs : populationField P π = 0) :
    ThresholdDichotomy (field P) (massDomain π) (fun p => (p, π)) Prod.fst
      (linearMatrix P π) := by
  have hocc := occupied_id hP hπ hs
  have hirr := isSupportIrreducible_linearMatrix hP hconn hπ
  have hD : massDomain π ⊆ feasible Class Patch := fun s h => h.1
  have hlim : ∀ s ∈ massDomain π, s.2 ∈ basin (populationField P) {x | ∀ a, 0 < x a} π :=
    fun s h => basin_of_massDomain hP hconn hπ hs h
  have hmem : ∀ p ∈ box (Class × Patch), (p, π) ∈ massDomain π := fun p hp =>
    ⟨⟨hp, hπ⟩, fun _ => rfl⟩
  have hzero : field P ((0 : Class × Patch → ℝ), π) = 0 :=
    (field_eq_zero_iff hs).2 fun a => by simp
  have hbox0 : (0 : Class × Patch → ℝ) ∈ box (Class × Patch) := fun a => ⟨le_rfl, zero_le_one⟩
  have hsmall : ∀ η > 0, ∃ s ∈ massDomain π, s.1 ≠ 0 ∧ dist (observe id s) (0, π) < η := by
    intro η hη
    have hc : 0 < min (η / 2) 1 := lt_min (half_pos hη) one_pos
    refine ⟨(fun _ => min (η / 2) 1, π), hmem _ fun a => ⟨hc.le, min_le_right _ _⟩,
      fun h => hc.ne' (congrFun h (Classical.arbitrary _)), ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ (by simpa [observe] using hη)
    refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hη).le).2 fun a => ?_) (half_lt_self hη)
    simp only [observe, Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_pos hc]
    exact min_le_left _ _
  have hunst : 0 < spectralAbscissa (linearMatrix P π) →
      ¬ Stable (field P) (massDomain π) (0, π) := fun hμ =>
    hocc.not_stable_zero hirr hD hlim hsmall hμ
  refine ⟨hzero, ⟨fun hG => ?_, fun hμ => ?_⟩, hunst, ⟨fun ⟨p, hp, _, hpz⟩ => ?_, fun hμ => ?_⟩,
    fun hμ => ?_⟩
  · by_contra hμ
    exact hunst (not_le.1 hμ) hG.2.2.1
  · exact ⟨hmem 0 hbox0, hzero, hocc.stable_zero hirr hD hμ, hocc.basin_zero hirr hD hlim hμ⟩
  · exact hocc.pos_of_endemic hirr hp ((field_eq_zero_iff hs).1 hpz)
  · obtain ⟨p, hp, hpb, hpeq, -, -⟩ := hocc.exists_endemic hirr hD hlim hμ
    exact ⟨p, hp, hmem p hpb, (field_eq_zero_iff hs).2 hpeq⟩
  · obtain ⟨p, hp, hpb, hpeq, hst, hba⟩ := hocc.exists_endemic hirr hD hlim hμ
    exact ⟨p, hp, hmem p hpb, (field_eq_zero_iff hs).2 hpeq, hst, hba⟩

end Connected

/-! ### Arbitrary layers -/

section Reduced

variable {π : Class × Patch → ℝ}

private theorem reducedB_mul_reducedF :
    reducedB P * reducedF P π = subC P (Subtype.val : SinkIndex P → Class × Patch) π := by
  ext a b
  have h1 : reducedB P = diagonal fun a : SinkIndex P => P.beta a.val := by
    rw [reducedB, infectionMatrix, Matrix.submatrix_diagonal _ _ Subtype.val_injective]
    rfl
  rw [h1, Matrix.diagonal_mul]
  simp only [subC, forceMatrix, infectionMatrix, Matrix.submatrix_apply, Matrix.diagonal_mul,
    reducedF]

private theorem reducedA_eq :
    reducedA P π = subA P (Subtype.val : SinkIndex P → Class × Patch) π := by
  rw [reducedA, reducedB_mul_reducedF]
  rfl

private theorem reducedField_apply (p : SinkIndex P → ℝ) (a : SinkIndex P) :
    reducedField P π p a =
      (subA P (Subtype.val : SinkIndex P → Class × Patch) π *ᵥ p) a -
        p a * (subC P (Subtype.val : SinkIndex P → Class × Patch) π *ᵥ p) a := by
  rw [reducedField, reducedA_eq, reducedB_mul_reducedF, Pi.sub_apply, Matrix.mulVec_diagonal]

private theorem reducedField_eq_zero_iff {p : SinkIndex P → ℝ} :
    reducedField P π p = 0 ↔
      ∀ a, (subA P (Subtype.val : SinkIndex P → Class × Patch) π *ᵥ p) a =
        p a * (subC P (Subtype.val : SinkIndex P → Class × Patch) π *ᵥ p) a := by
  constructor
  · intro h a
    have h1 := congrFun h a
    rw [reducedField_apply] at h1
    exact sub_eq_zero.1 h1
  · intro h
    funext a
    rw [reducedField_apply]
    exact sub_eq_zero.2 (h a)

omit [Fintype Class] [Fintype Patch] [DecidableEq Class] [DecidableEq Patch] in
-- Every patch reaches a terminal component of the movement graph of the class.
private theorem exists_reachable_sink [Finite Patch] (P : Params Class Patch) (α : Class)
    (i : Patch) : ∃ j, Reachable P α i j ∧ Sink P α j := by
  let G : Digraph Patch := ⟨fun u v => u ≠ v ∧ 0 < P.move α u v⟩
  obtain ⟨C, hC, j, hj, hij⟩ := G.exists_reachable_terminalComponent i
  have hreach := ((G.isTerminalComponent_iff C).1 hC).2
  refine ⟨j, hij, fun k hk => ?_⟩
  have hkC : k ∈ C := by rw [← hreach j hj]; exact hk
  have hjk : j ∈ {w | Relation.ReflTransGen G.Adj k w} := by rw [hreach k hkC]; exact hj
  exact hjk

omit [Fintype Class] [DecidableEq Class] [DecidableEq Patch] in
private theorem occupied_sink (hP : Admissible P) (hs : populationField P π = 0)
    (hπ : ∀ a, 0 ≤ π a ∧ (0 < π a ↔ Sink P a.1 a.2)) :
    Occupied P π (Subtype.val : SinkIndex P → Class × Patch) := by
  refine ⟨hP, Subtype.val_injective, hs, fun s => (hπ s.val).2.2 s.property, fun a ha => ?_,
    fun a => ?_⟩
  · by_contra h0
    exact ha ⟨⟨a, (hπ a).2.1 (lt_of_le_of_ne (hπ a).1 (Ne.symm h0))⟩, rfl⟩
  · obtain ⟨j, hj1, hj2⟩ := exists_reachable_sink P a.1 a.2
    exact ⟨⟨(a.1, j), hj2⟩, rfl, hj1⟩

private theorem reducedThresholdDichotomy [Nonempty (SinkIndex P)] (hP : Admissible P)
    (hs : populationField P π = 0) (hπ : ∀ a, 0 ≤ π a ∧ (0 < π a ↔ Sink P a.1 a.2))
    (hsmall : ∀ η > 0, ∃ s ∈ reducedDomain P π,
      s.1 ≠ 0 ∧ dist (reducedObservation P s) (0, π) < η)
    (hirr : (reducedA P π).IsIndecomposable) : ReducedThresholdDichotomy P π := by
  have hocc := occupied_sink hP hs hπ
  have hirr' : IsSupportIrreducible
      (subA P (Subtype.val : SinkIndex P → Class × Patch) π) := by
    rw [← reducedA_eq]
    exact isSupportIrreducible_of_isIndecomposable hirr
  have hD : reducedDomain P π ⊆ feasible Class Patch := fun s h => h.1
  have hlim : ∀ s ∈ reducedDomain P π,
      s.2 ∈ basin (populationField P) {x | ∀ a, 0 < x a} π := fun s h => h.2
  rw [ReducedThresholdDichotomy, reducedA_eq]
  have hunst : 0 < spectralAbscissa (subA P (Subtype.val : SinkIndex P → Class × Patch) π) →
      ¬ ProjectedStable (field P) (reducedDomain P π) (reducedObservation P) (0, π) := fun hμ =>
    hocc.not_stable_zero hirr' hD hlim hsmall hμ
  refine ⟨hs, reducedField_eq_zero_iff.2 fun a => by simp, ⟨fun hG => ?_, fun hμ => ?_⟩, hunst,
    ⟨fun ⟨p, hp, _, hpz⟩ => ?_, fun hμ => ?_⟩, fun hμ => ?_⟩
  · by_contra hμ
    exact hunst (not_le.1 hμ) hG.1
  · exact ⟨hocc.stable_zero hirr' hD hμ, hocc.basin_zero hirr' hD hlim hμ⟩
  · exact hocc.pos_of_endemic hirr' hp (reducedField_eq_zero_iff.1 hpz)
  · obtain ⟨p, hp, hpb, hpeq, -, -⟩ := hocc.exists_endemic hirr' hD hlim hμ
    exact ⟨p, hp, hpb, reducedField_eq_zero_iff.2 hpeq⟩
  · obtain ⟨p, hp, hpb, hpeq, hst, hba⟩ := hocc.exists_endemic hirr' hD hlim hμ
    exact ⟨p, hp, hpb, reducedField_eq_zero_iff.2 hpeq, hst, hba⟩

end Reduced

open Classical in
/-- **Threshold dynamics of SIS with multi-layer population dispersal.** For finitely many,
nonempty classes and patches, movement generators have nonnegative off-diagonal entries and
zero row sums, infection rates are positive and recovery rates are nonnegative. Positive
initial population counts keep all fractions and mixing denominators physically defined.

Forward solutions exist, remain feasible and conserve the population mass of each class.
If every movement layer is strongly connected,
nonzero infection becomes positive in every coordinate at every positive time. At any positive
stationary population `π`, the disease-free state is an equilibrium and is globally
asymptotically stable exactly when `μ(BF(π) - D - L(π)) ≤ 0`, including equality; it is unstable
above threshold. A positive endemic equilibrium exists exactly above threshold, and is then
Lyapunov stable and attracts precisely the feasible states with nonzero infection. Stability
and attraction are relative to the conserved population mass of each class. Endemic fractions
may equal one because recovery rates may vanish. `Matrix.IsIndecomposable` expresses graph
irreducibility without a nonnegative-diagonal requirement and allows singleton layers.

For arbitrary movement layers, the population converges to a stationary vector that is
positive precisely on sink nodes, with no population remaining on transient nodes. The
sink-restricted infection field has the limiting field `reducedField`, with a residual tending
to zero. Under irreducibility of the reduced linearization and positive recovery somewhere in
each sink component of each layer, the threshold dichotomy holds for the actual trajectories
`(restrict P (z t).1, (z t).2)` of the original coupled system. These retain population-dependent
mixing and dispersal and infection inputs from transient nodes, as in the reduced model of
Corollary 5. The limiting field is used only for equilibrium equations and the residual.

Reduced stability and attraction are relative to `reducedDomain P π`, which fixes the
population limit, including the limiting masses of separate sink components. Every positive
initial population belongs to the domain for its limit `π`. The disease-free reduced state
`(0, π)` is Lyapunov stable and attracts all such full solutions exactly at nonpositive
threshold, and is unstable above threshold. Above threshold a positive endemic reduced state
is Lyapunov stable and attracts exactly the states with nonzero full initial infection
`p(0) ≠ 0`; infection initially confined to transient nodes is included. No threshold conclusion
for a reducible reduced matrix is asserted.

Sources: Vishal Abhishek and Vaibhav Srivastava, *SIS Epidemic Spreading under Multi-layer
Population Dispersal in Patchy Environments*, Proposition 1, Theorem 2 and Corollaries 5–6,
arXiv:2211.00169, https://doi.org/10.48550/arXiv.2211.00169;
IEEE Transactions on Control of Network Systems 11 (2024), 126–138,
https://doi.org/10.1109/TCNS.2023.3272839. The source does not prove the strongly connected
statements without its Section III assumption that every layer has a patch with positive
recovery rate, does not state the existence of forward solutions, and does not prove that a
positive reduced equilibrium forces a positive reduced threshold. -/
theorem threshold_dynamics {Class Patch : Type*} [Fintype Class] [Fintype Patch]
    [Nonempty Class] [Nonempty Patch] [DecidableEq Class] [DecidableEq Patch]
    (P : Params Class Patch) (hP : Admissible P) :
    (∀ s ∈ feasible Class Patch, ∃ z, z 0 = s ∧ Solution (field P) z) ∧
    (∀ z, Solution (field P) z → z 0 ∈ feasible Class Patch →
      ∀ t, 0 ≤ t → z t ∈ feasible Class Patch ∧
        ∀ α, ∑ i, (z t).2 (α, i) = ∑ i, (z 0).2 (α, i)) ∧
    ((∀ α, (P.move α).IsIndecomposable) →
      (∀ z, Solution (field P) z → z 0 ∈ feasible Class Patch → (z 0).1 ≠ 0 →
        ∀ t, 0 < t → ∀ a, 0 < (z t).1 a) ∧
      ∀ π : Class × Patch → ℝ, (∀ a, 0 < π a) → populationField P π = 0 →
        ThresholdDichotomy (field P) (massDomain π) (fun p => (p, π)) Prod.fst
          (linearMatrix P π)) ∧
    (∀ x₀ : Class × Patch → ℝ, (∀ a, 0 < x₀ a) →
      ∃ π : Class × Patch → ℝ, populationField P π = 0 ∧
        (∀ a, 0 ≤ π a ∧ (0 < π a ↔ Sink P a.1 a.2)) ∧
        (∀ α, ∑ i, π (α, i) = ∑ i, x₀ (α, i)) ∧
        Nonempty (SinkIndex P) ∧
        (∀ z, Solution (field P) z → z 0 ∈ feasible Class Patch → (z 0).2 = x₀ →
          Tendsto (fun t => (z t).2) atTop (𝓝 π) ∧
          (∀ α, Tendsto (fun t => ∑ i ∈ Finset.univ.filter (fun i => ¬ Sink P α i),
            (z t).2 (α, i)) atTop (𝓝 0)) ∧
          Tendsto (fun t => restrict P (field P (z t)).1 -
            reducedField P π (restrict P (z t).1)) atTop (𝓝 0)) ∧
        (∀ s ∈ feasible Class Patch, s.2 = x₀ → s ∈ reducedDomain P π) ∧
        ((reducedA P π).IsIndecomposable → SinkRecovery P →
          ReducedThresholdDichotomy P π)) := by
  refine ⟨fun s hs => exists_solution hP hs, fun z hz h0 t ht =>
    ⟨solution_feasible hP hz h0 ht, fun α => population_sum hP (solution_snd hz) ht α⟩,
    fun hirr => ?_, fun x₀ hx₀ => ?_⟩
  · -- strongly connected layers
    have hconn := reachable_of_isIndecomposable hP hirr
    refine ⟨fun z hz h0 hne t ht a => ?_, fun π hπ hs => thresholdDichotomy hP hconn hπ hs⟩
    -- the limit of the population is a positive stationary population
    obtain ⟨T, hT0, -, hT⟩ := exists_population_limit hP
    have hx := solution_snd hz
    have hπ : ∀ a, 0 < T (z 0).2 a := fun a =>
      (limit_pos_iff_sink hP hx h0.2 (hT _ hx) a).2 fun j _ => hconn a.1 j a.2
    exact (occupied_id hP hπ (hT0 _)).occupied_pos
      (isSupportIrreducible_linearMatrix hP hconn hπ) hz h0 hne ht a
  · -- arbitrary layers
    obtain ⟨T, hT0, hTfix, hT⟩ := exists_population_limit hP
    obtain ⟨X, hX0, hX⟩ := exists_population P x₀
    have hXsol : Solution (populationField P) X := fun t _ => (hX t).hasDerivWithinAt
    have hXpos : ∀ a, 0 < X 0 a := fun a => by rw [hX0]; exact hx₀ a
    set π := T x₀ with hπdef
    have hs : populationField P π = 0 := hT0 x₀
    have hXlim : Tendsto X atTop (𝓝 π) := by
      have := hT X hXsol
      rwa [hX0] at this
    have hπ0 : ∀ a, 0 ≤ π a := fun a => ge_of_tendsto ((tendsto_pi_nhds.1 hXlim) a)
      ((eventually_ge_atTop 0).mono fun t ht => (population_pos hP hXsol hXpos ht a).le)
    have hπ : ∀ a, 0 ≤ π a ∧ (0 < π a ↔ Sink P a.1 a.2) := fun a =>
      ⟨hπ0 a, limit_pos_iff_sink hP hXsol hXpos hXlim a⟩
    have hlim : ∀ x : ℝ → Class × Patch → ℝ, Solution (populationField P) x → x 0 = x₀ →
        Tendsto x atTop (𝓝 π) := fun x hx hx0 => by
      have := hT x hx
      rwa [hx0] at this
    have hocc := occupied_sink hP hs hπ
    have hne : Nonempty (SinkIndex P) := by
      obtain ⟨s, -, -⟩ := hocc.reach (Classical.arbitrary _)
      exact ⟨s⟩
    refine ⟨π, hs, hπ, fun α => ?_, hne, fun z hz h0 hz0 => ?_, fun s hs' hsx => ?_,
      fun hirr _ => reducedThresholdDichotomy hP hs hπ ?_ hirr⟩
    · rw [limit_sum hP hXsol hXlim α, hX0]
    · have hxlim := hlim _ (solution_snd hz) hz0
      refine ⟨hxlim, fun α => ?_, tendsto_pi_nhds.2 fun a => ?_⟩
      · have h1 : Tendsto (fun t => ∑ i ∈ Finset.univ.filter (fun i => ¬ Sink P α i),
            (z t).2 (α, i)) atTop
            (𝓝 (∑ i ∈ Finset.univ.filter (fun i => ¬ Sink P α i), π (α, i))) :=
          tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 hxlim) (α, i)
        rwa [Finset.sum_eq_zero fun i hi => ?_] at h1
        have h2 := (Finset.mem_filter.1 hi).2
        exact le_antisymm (not_lt.1 fun h3 => h2 ((hπ (α, i)).2.1 h3)) (hπ0 _)
      · have h1 := hocc.tendsto_residual hz h0 hxlim a
        refine h1.congr fun t => ?_
        simp only [Pi.sub_apply, reducedField_apply]
        rfl
    · exact ⟨hs', hs'.2, fun x hx hx0 => hlim x hx (hx0.trans hsx)⟩
    · -- states of the domain close to the disease-free state
      intro η hη
      set c := min (η / 2) 1 with hc
      have hc0 : 0 < c := lt_min (half_pos hη) one_pos
      set τ := min 1 (η / 2 / (dist x₀ π + 1)) with hτ
      have hd : 0 ≤ dist x₀ π := dist_nonneg
      have hτ0 : 0 < τ := lt_min one_pos (by positivity)
      have hτ1 : τ ≤ 1 := min_le_left _ _
      have hτd : τ * dist x₀ π ≤ η / 2 := by
        have h1 : τ * (dist x₀ π + 1) ≤ η / 2 := by
          rw [← le_div_iff₀ (by positivity)]
          exact min_le_right _ _
        nlinarith
      have hpos : ∀ a, 0 < ((1 - τ) • π + τ • x₀) a := fun a => by
        have h1 := mul_nonneg (sub_nonneg.2 hτ1) (hπ0 a)
        have h2 := mul_pos hτ0 (hx₀ a)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      refine ⟨(fun _ => c, (1 - τ) • π + τ • x₀),
        ⟨⟨fun a => ⟨hc0.le, min_le_right _ _⟩, hpos⟩, hpos, fun x hx hx0 => ?_⟩,
        fun h => hc0.ne' (congrFun h (Classical.arbitrary _)), ?_⟩
      · have h1 := hT x hx
        have h2 : T (x 0) = π := by
          rw [hx0, map_add, map_smul, map_smul, hTfix π hs, ← hπdef, ← add_smul]
          simp
        rwa [h2] at h1
      · rw [Prod.dist_eq]
        refine max_lt (lt_of_le_of_lt ((dist_pi_le_iff (half_pos hη).le).2 fun a => ?_)
          (half_lt_self hη)) (lt_of_le_of_lt ?_ (half_lt_self hη))
        · simp only [reducedObservation, restrict, Pi.zero_apply, Real.dist_eq, sub_zero,
            abs_of_pos hc0]
          exact min_le_left _ _
        · refine le_trans ((dist_pi_le_iff (by positivity)).2 fun a => ?_) hτd
          have h1 : (reducedObservation P (fun _ => c, (1 - τ) • π + τ • x₀)).2 a - π a =
              τ * (x₀ a - π a) := by
            simp only [reducedObservation, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [Real.dist_eq, h1, abs_mul, abs_of_pos hτ0, ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x₀ π a) hτ0.le

end WantedExt.Biology.MultilayerSISThresholdWanted
