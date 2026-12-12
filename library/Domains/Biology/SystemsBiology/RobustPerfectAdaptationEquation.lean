/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SingleInputCofactor
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The input–output minor at an adapting steady state

We differentiate the equilibrium identity along a branch, not along a time trajectory.
The signed cofactor gives the output sensitivity; its sign drops out of the RPA equation.
The minor equation does not require division. Nonsingularity is a separate condition:
linear stability implies it, but differentiability of the branch alone does not.

The determinant expansion into a route, disjoint circuits and diagonal kinetic multipliers is
`Matrix.det_submatrix_succAbove_eq_sum_cycleProducts`, applied to the state Jacobian.
-/

@[expose] public section

noncomputable section

namespace RobustPerfectAdaptation

open Filter Matrix Topology

/-- A single-input equilibrium branch on an open stimulus range `U` consists of real rates
on the state and stimulus of `n + 1` nodes, and a state depending differentiably on the
stimulus. The rates vanish along the branch, are differentiable there, and their stimulus
partial derivative vanishes off the designated input row `i`.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1, (1)–(2). -/
structure EquilibriumBranch {n : ℕ} (i : Fin (n + 1)) (U : Set ℝ) where
  /-- The net rates of the `n + 1` nodes, as a function of their real state and scalar stimulus.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1, (1). -/
  rates : ((Fin (n + 1) → ℝ) × ℝ) → Fin (n + 1) → ℝ
  /-- The selected equilibrium state as a function of the stimulus; only values on `U` matter.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1. -/
  state : ℝ → Fin (n + 1) → ℝ
  /-- The stimulus range `U` is open, so equilibrium identities on it can be differentiated.

Sources: derived here from the local derivative setting of Araujo and Liotta,
doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1. -/
  isOpen : IsOpen U
  /-- For each stimulus in `U`, all rates vanish at the selected state and that stimulus.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1. -/
  steady : ∀ s ∈ U, rates (state s, s) = 0
  /-- The equilibrium state is differentiable at each stimulus in `U`.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1. -/
  stateDiff : ∀ s ∈ U, DifferentiableAt ℝ state s
  /-- The joint rate map is differentiable at each state–stimulus pair on the branch in `U`.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1, (2). -/
  ratesDiff : ∀ s ∈ U, DifferentiableAt ℝ rates (state s, s)
  /-- At each stimulus in `U`, the pure stimulus derivative of every rate other than `i` is zero.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1, (1)–(2). -/
  singleInput : ∀ s ∈ U, ∀ k ≠ i, fderiv ℝ rates (state s, s) (0, 1) k = 0

namespace EquilibriumBranch

/-- On a single-input equilibrium branch, the state Jacobian at stimulus `s` is the matrix
of the joint rate derivative at `(state s, s)` restricted to directions `(v, 0)`, with
rate rows and state columns. Outside the range this uses the totalized `fderiv`.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Methods, (1)–(2). -/
def jacobian {n : ℕ} {i : Fin (n + 1)} {U : Set ℝ}
    (b : EquilibriumBranch i U) (s : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  LinearMap.toMatrix' ((fderiv ℝ b.rates (b.state s, s)).toLinearMap.comp
    (LinearMap.inl ℝ (Fin (n + 1) → ℝ) ℝ))

/-- On a single-input equilibrium branch, the stimulus gain at `s` is the input-rate
component of the joint rate derivative at `(state s, s)` in direction `(0, 1)`.
Outside the range this uses the totalized `fderiv`.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1, (2). -/
def inputGain {n : ℕ} {i : Fin (n + 1)} {U : Set ℝ}
    (b : EquilibriumBranch i U) (s : ℝ) : ℝ :=
  fderiv ℝ b.rates (b.state s, s) (0, 1) i

private theorem det_mul_outputDeriv {n : ℕ} {i : Fin (n + 1)} {U : Set ℝ}
    (b : EquilibriumBranch i U) (o : Fin (n + 1))
    {s : ℝ} (hs : s ∈ U) :
    (b.jacobian s).det * deriv (fun t => b.state t o) s =
      ((-1) ^ (i.val + o.val) * ((b.jacobian s).submatrix i.succAbove o.succAbove).det) *
        (-b.inputGain s) := by
  let D := fderiv ℝ b.rates (b.state s, s)
  let v := deriv b.state s
  have hπ := (b.stateDiff s hs).hasDerivAt
  have hcurve := hπ.prodMk (hasDerivAt_id' s)
  have hcomp := (b.ratesDiff s hs).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => (b.state t, t)) s hcurve
  have hsteady : (fun t => b.rates (b.state t, t)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [b.isOpen.mem_nhds hs] with t ht using b.steady t ht
  have hz : D (v, 1) = 0 := hcomp.unique ((hasDerivAt_const s 0).congr_of_eventuallyEq hsteady)
  have hsplit : D (v, 0) + D (0, 1) = 0 := by simpa only [← map_add, Prod.mk_add_mk,
    add_zero, zero_add] using hz
  have hforce : (b.jacobian s) *ᵥ v = Pi.single i (-b.inputGain s) := by
    rw [jacobian, LinearMap.toMatrix'_mulVec]
    change D (v, 0) = _
    rw [eq_neg_of_add_eq_zero_left hsplit]
    ext k
    by_cases hk : k = i
    · subst k; simp [inputGain, D]
    · simp [Pi.single_eq_of_ne hk, D, b.singleInput s hs k hk]
  rw [(hasDerivAt_pi.mp hπ o).deriv]
  exact Matrix.det_mul_apply_of_mulVec_eq_single o hforce

/-- At a stimulus `s` in the open range of a differentiable single-input equilibrium branch,
if the state Jacobian has nonzero determinant, the derivative of output `o` is minus the
input gain times the `(i,o)` cofactor divided by the full determinant. The minor deletes
input row `i` and output column `o`, including when the two indices coincide.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Supplementary Note 2.1, (2)–(3);
the cofactor sign is explicit for the ordinary, unsigned minor determinant. -/
theorem outputSensitivity {n : ℕ} {i : Fin (n + 1)} {U : Set ℝ}
    (b : EquilibriumBranch i U) (o : Fin (n + 1)) {s : ℝ} (hs : s ∈ U)
    (hreg : (b.jacobian s).det ≠ 0) :
    deriv (fun t => b.state t o) s = -b.inputGain s *
      ((-1) ^ (i.val + o.val) * ((b.jacobian s).submatrix i.succAbove o.succAbove).det) /
        (b.jacobian s).det := by
  apply (eq_div_iff hreg).2
  simpa only [mul_comm] using b.det_mul_outputDeriv o hs

/-- If the selected output of a differentiable single-input equilibrium branch is constant
on its open stimulus range, then its input-row/output-column minor vanishes at every stimulus
in that range where the input gain is nonzero. The Jacobian need not be invertible.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Methods, (1); the version
without nonsingularity is derived here from the division-free cofactor identity. -/
theorem minor_zero_of_constant {n : ℕ} {i : Fin (n + 1)} {U : Set ℝ}
    (b : EquilibriumBranch i U) (o : Fin (n + 1))
    {s : ℝ} (hs : s ∈ U) (hg : b.inputGain s ≠ 0) {c : ℝ} (hc : ∀ t ∈ U, b.state t o = c) :
    ((b.jacobian s).submatrix i.succAbove o.succAbove).det = 0 := by
  have he : (fun t => b.state t o) =ᶠ[𝓝 s] fun _ => c := by
    filter_upwards [b.isOpen.mem_nhds hs] with t ht using hc t ht
  have hd := ((hasDerivAt_const s c).congr_of_eventuallyEq he).deriv
  have h := b.det_mul_outputDeriv o hs
  simpa [hd, hg] using h.symm

/-- On an open, preconnected stimulus range of a differentiable single-input equilibrium
branch, assume the gain is nonzero and the state Jacobian is nonsingular at every stimulus.
Then output `o` has one constant value throughout the range if and only if its input–output
minor vanishes throughout the range. The set point belongs to this particular branch.

Sources: Araujo and Liotta, doi:10.1038/s41467-018-04151-6, Methods, (1)–(2), and
Supplementary Note 2.1, (3)–(5); constancy on a connected range is derived here. -/
theorem output_constant_iff_minor_eq_zero {n : ℕ} {i : Fin (n + 1)} {U : Set ℝ}
    (b : EquilibriumBranch i U) (o : Fin (n + 1))
    (hU : IsPreconnected U) (hg : ∀ s ∈ U, b.inputGain s ≠ 0)
    (hreg : ∀ s ∈ U, (b.jacobian s).det ≠ 0) :
    (∃ c : ℝ, ∀ s ∈ U, b.state s o = c) ↔
      ∀ s ∈ U, ((b.jacobian s).submatrix i.succAbove o.succAbove).det = 0 := by
  constructor
  · rintro ⟨c, hc⟩ s hs
    exact b.minor_zero_of_constant o hs (hg s hs) hc
  · intro h
    apply b.isOpen.exists_is_const_of_deriv_eq_zero hU
    · intro s hs
      have hout := hasDerivAt_pi.mp (b.stateDiff s hs).hasDerivAt o
      exact hout.differentiableAt.differentiableWithinAt
    · intro s hs
      simp [b.outputSensitivity o hs (hreg s hs), h s hs]

/-- The RPA equation and constraint. Consider any family of differentiable single-input
equilibrium branches on an open stimulus range, indexed by the allowed parameter choices
(for example all points of an open parameter set). For every choice, assume a nonzero gain
and a linearly stable state Jacobian (all complex eigenvalues have negative real part)
at every stimulus, and an output set point independent of stimulus but allowed to vary with
parameters. At every parameter and stimulus the input-row/output-column minor vanishes and
the full Jacobian determinant is nonzero. The nodes need not be distinct.

Sources: Araujo and Liotta, *The topological requirements for robust perfect adaptation in
networks of any size*, doi:10.1038/s41467-018-04151-6, Methods, (1)–(2);
Supplementary Note 2.1, (4)–(5), and Note 8 (linear stability). -/
theorem rpa_equation {P : Type*} {n : ℕ} {i : Fin (n + 1)} {U : Set ℝ}
    (b : P → EquilibriumBranch i U) (o : Fin (n + 1))
    (hg : ∀ p s, s ∈ U → (b p).inputGain s ≠ 0)
    (hstable : ∀ p s, s ∈ U → ((b p).jacobian s).IsHurwitz)
    (hadapt : ∀ p, ∃ c : ℝ, ∀ s ∈ U, (b p).state s o = c) :
    ∀ p s, s ∈ U →
      (((b p).jacobian s).submatrix i.succAbove o.succAbove).det = 0 ∧
        ((b p).jacobian s).det ≠ 0 := by
  intro p s hs
  obtain ⟨c, hc⟩ := hadapt p
  refine ⟨(b p).minor_zero_of_constant o hs (hg p s hs) hc, ?_⟩
  let J := (b p).jacobian s
  have hzero : (0 : ℂ) ∉ spectrum ℂ (J.map (algebraMap ℝ ℂ)) := fun h =>
    (lt_irrefl (0 : ℝ)) (hstable p s hs 0 h)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp ((spectrum.zero_notMem_iff ℂ).mp hzero)
  intro hd
  change J.det = 0 at hd
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hd, map_zero] at hu
  exact not_isUnit_zero hu

end EquilibriumBranch
end RobustPerfectAdaptation
