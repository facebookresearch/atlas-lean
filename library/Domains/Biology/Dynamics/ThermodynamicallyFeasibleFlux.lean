/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Thermodynamically feasible flux

`IsThermodynamicallyFeasibleFor` gives the direction criterion for supplied chemical potentials;
`IsThermodynamicallyFeasible` quantifies over those potentials. The specification proves the
reaction-energy formula, the sign characterization and existential criterion, and invariance
under positive flux scaling and positive potential scaling with a shift annihilating every
internal stoichiometric column.

Sources: D. De Martino et al., "Counting and correcting thermodynamically infeasible flux
cycles in genome-scale metabolic networks", Metabolites 3 (2013), 946–966, Section 1,
Equations (1) and (2) and the definition of Ω preceding (2), doi:10.3390/metabo3040946;
A. Kümmel, S. Panke and M. Heinemann, "Systematic assignment of thermodynamic constraints in
metabolic network models", BMC Bioinformatics 7 (2006), 512, Results, Equation (1),
doi:10.1186/1471-2105-7-512.
-/

@[expose] public section

namespace WantedExt.Biology.ThermodynamicallyFeasibleFluxWanted

/-- Feasibility for supplied chemical potentials: every active internal reaction has strictly
negative flux times Gibbs energy. The exchange reactions are the complement of `I`. -/
def IsThermodynamicallyFeasibleFor {M R : Type*} [Fintype M]
    (S : Matrix M R ℝ) (I : Set R) (μ : M → ℝ) (v : R → ℝ) : Prop :=
  ∀ r ∈ I, v r ≠ 0 → v r * (S.transpose.mulVec μ) r < 0

/-- Thermodynamic feasibility means feasibility for some chemical-potential vector. -/
def IsThermodynamicallyFeasible {M R : Type*} [Fintype M]
    (S : Matrix M R ℝ) (I : Set R) (v : R → ℝ) : Prop :=
  ∃ μ : M → ℝ, IsThermodynamicallyFeasibleFor S I μ v

/-- **Thermodynamically feasible flux for given chemical potentials.** For finite species `M`
and reactions `R`, the internal reactions are `I` and the exchange reactions are its complement.
The Gibbs energy is `S.transpose.mulVec μ`, whose coordinates are `∑ m, S m r * μ m`.
An internal reaction with nonzero flux must have strictly negative flux times Gibbs energy;
equivalently, negative energy forces nonnegative flux, positive energy forces nonpositive
flux, and zero energy forces zero flux. Inactive and exchange reactions impose no constraint.
Unqualified feasibility means that some supplied potential vector meets this condition.
Feasibility is invariant under positive scaling of flux and under `μ ↦ λ • μ + η`, with
`λ > 0` and `η` annihilating every internal stoichiometric column.

Potentials have units of energy per amount, stoichiometry has products positive, and flux is
signed relative to the written reaction direction; `μ` is supplied as data.

The cited equations give the direction criterion and reaction energy; they do not prove the two
invariance clauses requested here.

Sources: D. De Martino et al., "Counting and correcting thermodynamically infeasible flux
cycles in genome-scale metabolic networks", Metabolites 3 (2013), 946–966, Section 1,
Equations (1) and (2) and the definition of Ω preceding (2), doi:10.3390/metabo3040946;
A. Kümmel, S. Panke and M. Heinemann, "Systematic assignment of thermodynamic constraints in
metabolic network models", BMC Bioinformatics 7 (2006), 512, Results, Equation (1),
doi:10.1186/1471-2105-7-512. -/
public theorem thermodynamicallyFeasibleFlux_spec {M R : Type*} [Fintype M] [Fintype R]
    (S : Matrix M R ℝ) (I : Set R) (μ : M → ℝ) (v : R → ℝ) :
    (∀ r : R, (S.transpose.mulVec μ) r = ∑ m : M, S m r * μ m) ∧
    (IsThermodynamicallyFeasibleFor S I μ v ↔
      ∀ r ∈ I,
        ((S.transpose.mulVec μ) r < 0 → 0 ≤ v r) ∧
        (0 < (S.transpose.mulVec μ) r → v r ≤ 0) ∧
        ((S.transpose.mulVec μ) r = 0 → v r = 0)) ∧
    (IsThermodynamicallyFeasible S I v ↔
      ∃ ν : M → ℝ, ∀ r ∈ I, v r ≠ 0 → v r * (∑ m : M, S m r * ν m) < 0) ∧
    (∀ (c : ℝ) (η : M → ℝ), 0 < c →
      (∀ r ∈ I, ∑ m : M, S m r * η m = 0) →
      (IsThermodynamicallyFeasibleFor S I (c • μ + η) v ↔
        IsThermodynamicallyFeasibleFor S I μ v)) ∧
    (∀ c : ℝ, 0 < c →
      (IsThermodynamicallyFeasibleFor S I μ (c • v) ↔
        IsThermodynamicallyFeasibleFor S I μ v))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    simpa only [Matrix.transpose_apply] using Matrix.mulVec_apply_eq_sum S.transpose μ r
  · constructor
    · intro h r hr
      refine ⟨?_, ?_, ?_⟩
      · intro hg
        apply le_of_not_gt
        intro hv
        exact (not_lt_of_ge (mul_pos_of_neg_of_neg hv hg).le) (h r hr hv.ne)
      · intro hg
        apply le_of_not_gt
        intro hv
        exact (not_lt_of_ge (mul_pos hv hg).le) (h r hr hv.ne')
      · intro hg
        by_contra hv
        have hp := h r hr hv
        rw [hg, mul_zero] at hp
        exact lt_irrefl _ hp
    · intro h r hr hv
      obtain ⟨hneg, hpos, hzero⟩ := h r hr
      rcases lt_trichotomy ((S.transpose.mulVec μ) r) 0 with hg | hg | hg
      · exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (hneg hg) hv.symm) hg
      · exact (hv (hzero hg)).elim
      · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (hpos hg) hv) hg
  · simp only [IsThermodynamicallyFeasible, IsThermodynamicallyFeasibleFor,
      Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
  · intro c η hc hη
    have henergy (r : R) (hr : r ∈ I) :
        (S.transpose.mulVec (c • μ + η)) r = c * (S.transpose.mulVec μ) r := by
      have hη' : (S.transpose.mulVec η) r = 0 := by
        simpa only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply] using hη r hr
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hη', add_zero]
    constructor
    · intro h r hr hv
      have hp := h r hr hv
      rw [henergy r hr, ← mul_assoc, mul_comm (v r) c, mul_assoc] at hp
      apply (mul_lt_mul_iff_right₀ hc).mp
      simpa only [mul_zero] using hp
    · intro h r hr hv
      rw [henergy r hr, ← mul_assoc, mul_comm (v r) c, mul_assoc]
      simpa only [mul_zero] using mul_lt_mul_of_pos_left (h r hr hv) hc
  · intro c hc
    constructor
    · intro h r hr hv
      have hp := h r hr (by
        simpa only [Pi.smul_apply, smul_eq_mul] using mul_ne_zero hc.ne' hv)
      apply (mul_lt_mul_iff_right₀ hc).mp
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_zero] using hp
    · intro h r hr hv
      change c * v r ≠ 0 at hv
      change (c * v r) * (S.transpose.mulVec μ) r < 0
      simpa only [mul_assoc, mul_zero] using
        mul_lt_mul_of_pos_left (h r hr (mul_ne_zero_iff.mp hv).2) hc

end WantedExt.Biology.ThermodynamicallyFeasibleFluxWanted
