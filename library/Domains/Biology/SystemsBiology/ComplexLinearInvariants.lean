/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ToricSteadyStates
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.IndependentLeftKernelRows
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type 1 complex-linear invariants

A steady state's vector of complex monomials lies in the kernel of the complex-to-species rate
map. A type 1 invariant annihilates the projection of that entire kernel onto the chosen complexes,
not just those vectors in it that arise from steady states.

The PFK-2 application distinguishes a linear invariant from a proposed concentration bound.
At the fixed rates `k₁₈ = 2` and `kᵢ = 1` for all other reactions, the invariant still holds,
but `pfk_exists_positive_steadyState_with_f6p` realizes every F6P concentration at least three.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.ComplexLinearInvariants

open Matrix WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

variable {C S I J : Type*} [Fintype C] {y : C → S → ℕ} {κ : C → C → ℝ}

/-- For finitely many complexes with exponent vectors `y` and real rate matrix `κ`, given an
injection `e` selecting complexes and a basis `b` of the kernel of the rate map `M = Y L`,
the restricted kernel matrix has entry `B' i j = (b j) (e i)`.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, J. Theor. Biol. 311 (2012), §2.3, doi:10.1016/j.jtbi.2012.07.004. -/
noncomputable def restrictedKernelMatrix (e : I ↪ C)
    (b : Module.Basis J ℝ (LinearMap.ker (sigmaMap y κ))) : Matrix I J ℝ :=
  Matrix.of fun i j => (b j : C → ℝ) (e i)

/-- For finitely many complexes with exponent vectors `y`, real rate matrix `κ`, a finite
selection of distinct complexes `e`, and a basis `b` of the kernel of `M = Y L`, the space of
coefficients of type 1 invariants is the left kernel `{a | a B' = 0}` of the restricted matrix.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, J. Theor. Biol. 311 (2012), §2.3, doi:10.1016/j.jtbi.2012.07.004. -/
noncomputable def typeOneSpace [Fintype I] (e : I ↪ C)
    (b : Module.Basis J ℝ (LinearMap.ker (sigmaMap y κ))) : Submodule ℝ (I → ℝ) :=
  (restrictedKernelMatrix e b).vecMulLinear.ker

/-- For finitely many complexes with exponent vectors `y`, real rate matrix `κ`, a finite
selection `e` of distinct labels, and a finite basis `b` of the kernel of the rate map,
the type 1 invariant coefficient space has dimension `card I - rank B'`. Distinct labels need
not have distinct exponent vectors.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, Proposition 1, doi:10.1016/j.jtbi.2012.07.004. -/
theorem finrank_typeOneSpace [Fintype I] [Fintype J] (e : I ↪ C)
    (b : Module.Basis J ℝ (LinearMap.ker (sigmaMap y κ))) :
    Module.finrank ℝ (typeOneSpace e b) = Fintype.card I - (restrictedKernelMatrix e b).rank := by
  let B := restrictedKernelMatrix e b
  have h := B.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, Matrix.mulVecLin_transpose,
    Module.finrank_fintype_fun_eq_card] at h
  change Module.finrank ℝ B.vecMulLinear.ker = Fintype.card I - B.rank
  omega

/-- For finite complexes and species with exponent vectors `y` and real rates `κ`, let `e`
select distinct complexes, `b` be a finite basis of the rate map's kernel and `a` belong to the
associated type 1 invariant space. At any real steady state `x`, the sum of the selected complex
monomials with coefficients `a` vanishes. Positivity is not needed for this implication.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, §2.2–2.3, doi:10.1016/j.jtbi.2012.07.004. -/
theorem typeOne_vanishes_at_steadyState [Fintype I] [Finite J] [Fintype S] (e : I ↪ C)
    (b : Module.Basis J ℝ (LinearMap.ker (sigmaMap y κ))) {a : I → ℝ}
    (ha : a ∈ typeOneSpace e b) {x : S → ℝ} (hx : massActionField y κ x = 0) :
    a ⬝ᵥ (fun i => ∏ s, x s ^ y (e i) s) = 0 := by
  classical
  let := Fintype.ofFinite J
  rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker] at hx
  let w : LinearMap.ker (sigmaMap y κ) := ⟨_, hx⟩
  let B := restrictedKernelMatrix e b
  have he : (fun i => ∏ s, x s ^ y (e i) s) = B *ᵥ (b.repr w) := by
    funext i
    have h := congrArg (fun v : LinearMap.ker (sigmaMap y κ) => (v : C → ℝ) (e i)) (b.sum_repr w)
    change (∏ s, x s ^ y (e i) s) = ∑ j, (b j : C → ℝ) (e i) * b.repr w j
    change ((↑(∑ j, b.repr w j • b j) : C → ℝ) (e i)) = (∏ s, x s ^ y (e i) s) at h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simpa only [mul_comm] using h.symm
  change a ᵥ* B = 0 at ha
  rw [he, Matrix.dotProduct_mulVec, ha, zero_dotProduct]

variable {U V T : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- For finite complexes and species with exponents `y` and real rates `κ`, partition a selection
`e` of distinct labels into pivot rows `U` and remaining rows `V`. Suppose that, for a finite
kernel basis indexed by `U ⊕ T`, the restricted matrix has block form `[[A,0],[D,0]]` and the
square pivot block `A` has independent rows. The rows of `[-D A⁻¹ | 1]` are then
independent coefficient vectors of type 1 invariants. If the selected exponent vectors are pairwise
distinct, these represent linearly independent polynomials in the species concentrations. At every
real steady state the `V` monomials equal `D A⁻¹` applied to the `U` monomials. Empty blocks are
allowed; positivity is not required.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, Theorem 1 and equation (6), doi:10.1016/j.jtbi.2012.07.004. -/
theorem block_invariants_at_steadyState [Fintype S] [Finite T] (e : (U ⊕ V) ↪ C)
    (b : Module.Basis (U ⊕ T) ℝ (LinearMap.ker (sigmaMap y κ)))
    (A : Matrix U U ℝ) (D : Matrix V U ℝ) (hA : LinearIndependent ℝ A.row)
    (hB : restrictedKernelMatrix e b = fromCols (fromRows A D) 0) :
    let R := fromCols (-(D * A⁻¹)) (1 : Matrix V V ℝ)
    LinearIndependent ℝ R.row ∧ (∀ i, R.row i ∈ typeOneSpace e b) ∧
      ∀ x, massActionField y κ x = 0 →
        (fun i => ∏ s, x s ^ y (e (Sum.inr i)) s) =
          (D * A⁻¹) *ᵥ (fun i => ∏ s, x s ^ y (e (Sum.inl i)) s) := by
  let R := fromCols (-(D * A⁻¹)) (1 : Matrix V V ℝ)
  obtain ⟨hi, hzero⟩ := independent_leftKernel_rows_of_minor A D hA
  have hprod : R * restrictedKernelMatrix e b = 0 := by
    rw [hB, mul_fromCols, show R * fromRows A D = 0 from hzero, Matrix.mul_zero]
    ext i (j | j) <;> rfl
  have hmem (i : V) : R.row i ∈ typeOneSpace e b := by
    change R.row i ᵥ* restrictedKernelMatrix e b = 0
    exact congrArg (fun Z : Matrix V (U ⊕ T) ℝ => Z.row i) hprod
  refine ⟨hi, hmem, fun x hx => ?_⟩
  let z (i : U ⊕ V) := ∏ s, x s ^ y (e i) s
  have hz : R *ᵥ z = 0 := funext fun i => typeOne_vanishes_at_steadyState e b (hmem i) hx
  rw [show R = fromCols (-(D * A⁻¹)) (1 : Matrix V V ℝ) from rfl, fromCols_mulVec,
    neg_mulVec, one_mulVec, neg_add_eq_zero] at hz
  exact hz.symm

/-- Mass-action vector field of the nine-species EnvZ/OmpR network. The species use the order
of Supplement §5.2, starting at coordinate zero in Lean. Rate entries `k 1` through `k 15` are
the source's numbered rates; other entries are ignored. The nine coordinates are the rows of
`M` evaluated on the thirteen complex monomials, for arbitrary real rates and concentrations.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, Supplement §5.2, doi:10.48550/arXiv.1207.3453. -/
noncomputable def envZField (k : ℕ → ℝ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![k 6 * (x 8 * x 4) - (k 7 + k 8) * x 0 + k 9 * (x 3 * x 5),
    k 10 * (x 6 * x 5) - (k 11 + k 12) * x 1,
    k 13 * (x 7 * x 5) - (k 14 + k 15) * x 2,
    k 1 * x 7 - (k 2 + k 3) * x 3 + k 4 * x 6 + k 8 * x 0 - k 9 * (x 3 * x 5),
    -(k 6 * (x 8 * x 4)) + k 7 * x 0 + k 12 * x 1 + k 15 * x 2,
    k 8 * x 0 - k 9 * (x 3 * x 5) - k 10 * (x 6 * x 5) + k 11 * x 1 -
      k 13 * (x 7 * x 5) + k 14 * x 2,
    k 3 * x 3 - (k 4 + k 5) * x 6 - k 10 * (x 6 * x 5) + (k 11 + k 12) * x 1,
    -(k 1 * x 7) + k 2 * x 3 - k 13 * (x 7 * x 5) + (k 14 + k 15) * x 2,
    k 5 * x 6 - k 6 * (x 8 * x 4) + k 7 * x 0]

/-- For the EnvZ/OmpR network at positive rates `k₁,…,k₁₅`, every steady state with nonzero
EnvZ–ATP (`x 6`) has the same OmpR-P concentration (`x 5`), given by the displayed ratio.
No total-amount parameter occurs in the ratio, and other concentrations need not be positive.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, Corollary 1 and equation (7), doi:10.1016/j.jtbi.2012.07.004. -/
theorem ompR_phosphate_at_steadyState (k : ℕ → ℝ) (hk : ∀ i ∈ Finset.Icc 1 15, 0 < k i)
    {x : Fin 9 → ℝ} (hx : envZField k x = 0) (hatp : x 6 ≠ 0) :
    x 5 = k 1 * k 3 * k 5 * (k 11 + k 12) * (k 14 + k 15) /
      (k 1 * k 3 * k 10 * k 12 * (k 14 + k 15) +
        k 2 * k 13 * k 15 * (k 4 + k 5) * (k 11 + k 12)) := by
  have r₂ := congrFun hx (1 : Fin 9)
  have r₃ := congrFun hx (2 : Fin 9)
  have r₅ := congrFun hx (4 : Fin 9)
  have r₇ := congrFun hx (6 : Fin 9)
  have r₈ := congrFun hx (7 : Fin 9)
  have r₉ := congrFun hx (8 : Fin 9)
  dsimp [envZField] at r₂ r₃ r₅ r₇ r₈ r₉
  have h₁ : k 1 * k 3 * x 7 - k 2 * (k 4 + k 5) * x 6 = 0 := by
    linear_combination -(k 3) * (r₈ + r₃) + k 2 * (r₇ + r₂)
  have h₂ : (k 11 + k 12) * (k 14 + k 15) * k 5 * x 6 -
      k 12 * k 10 * (x 6 * x 5) * (k 14 + k 15) -
      k 15 * k 13 * (x 7 * x 5) * (k 11 + k 12) = 0 := by
    linear_combination (k 11 + k 12) * (k 14 + k 15) * (r₉ - r₅) -
      k 12 * (k 14 + k 15) * r₂ - k 15 * (k 11 + k 12) * r₃
  have hp (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 15) : 0 < k i := hk i (Finset.mem_Icc.mpr ⟨lo, hi⟩)
  have hsum (i j : ℕ) (hi : i ∈ Finset.Icc 1 15) (hj : j ∈ Finset.Icc 1 15) :
      0 < k i + k j := add_pos (hk _ hi) (hk _ hj)
  apply (eq_div_iff ?_).2
  · apply mul_right_cancel₀ hatp
    linear_combination -(k 1 * k 3) * h₂ - k 15 * k 13 * x 5 * (k 11 + k 12) * h₁
  · apply ne_of_gt
    apply add_pos <;> repeat' apply mul_pos
    all_goals first | apply hp <;> decide | apply hsum <;> decide

/-- For the eight-species PFK-2/FBPase-2 network, `M = Y L` sends weights on the fourteen
complexes to species derivatives. Both indices start at zero in Lean, in the order of Supplement
§5.3. Entry `k i` is the rate of reaction `i` for `1 ≤ i ≤ 19`; other entries are ignored.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, Figure 4 and Supplement §5.3, doi:10.48550/arXiv.1207.3453. -/
noncomputable def pfkRateMatrix (k : ℕ → ℝ) : Matrix (Fin 8) (Fin 14) ℝ := Matrix.of ![
  ![0, 0, 0, k 5, -k 6, k 7, 0, k 13, -k 12, -k 14, k 15 + k 18, 0, 0, 0],
  ![0, 0, -k 3, k 4, 0, k 8, 0, k 11, 0, 0, k 17 + k 19, -k 16, 0, 0],
  ![0, 0, k 3, -(k 4 + k 5), 0, 0, 0, 0, 0, -k 14, k 15 + k 19, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, k 14, -(k 15 + k 17 + k 18 + k 19), k 16, 0, 0],
  ![-k 1, k 2, 0, k 5, -k 6, k 7 + k 8, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, k 6, -(k 7 + k 8 + k 10), 0, k 9, 0, 0, k 18, 0, 0, 0],
  ![k 1, -k 2, -k 3, k 4, 0, 0, 0, k 11 + k 13, -k 12, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, k 10, 0, -(k 9 + k 11 + k 13), k 12, 0, k 17, -k 16, 0, 0]]

/-- For real concentrations of the eight PFK-2 species, in the order of Supplement §5.3,
this vector lists the fourteen mass-action monomials in the complex order of Figure 4B:
a single species gives its concentration and a pair gives their product.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, Figure 4B and Supplement §5.3, doi:10.48550/arXiv.1207.3453. -/
noncomputable def pfkMonomials (x : Fin 8 → ℝ) : Fin 14 → ℝ :=
  ![x 4, x 6, x 6 * x 1, x 2, x 4 * x 0, x 5, x 4 * x 1, x 7,
    x 6 * x 0, x 2 * x 0, x 3, x 7 * x 1, x 5 * x 0, x 2 * x 1]

/-- For arbitrary real rates of the PFK-2/FBPase-2 network, every `w` in the kernel of its
rate matrix satisfies `k₅ w₄ - k₈ w₆ - k₁₁ w₈ + (k₁₈-k₁₉) w₁₁ = 0` (source numbering).
In particular this is a type 1 invariant on the complex monomials at every steady state.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, Corollary 2, doi:10.1016/j.jtbi.2012.07.004. -/
theorem pfk_four_term_invariant (k : ℕ → ℝ) {w : Fin 14 → ℝ} (hw : (pfkRateMatrix k) *ᵥ w = 0) :
    k 5 * w 3 - k 8 * w 5 - k 11 * w 7 + (k 18 - k 19) * w 10 = 0 := by
  have h₂ := congrFun hw (1 : Fin 8)
  have h₃ := congrFun hw (2 : Fin 8)
  have h₄ := congrFun hw (3 : Fin 8)
  norm_num [pfkRateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₂ h₃ h₄
  linear_combination -h₂ - h₃ - h₄

private noncomputable def pfkState (s p : ℝ) : Fin 8 → ℝ :=
  ![p, s, 2 * s * (p + 5), s * p * (p + 4), (4 * p + 10) * s + 6 * p + 20,
    p * ((2 * p + 6) * s + 3 * p + 10), 6 * p + 20, p * (3 * p + 10)]

private noncomputable def pfkResidual (s p : ℝ) : ℝ :=
  (10 - p ^ 2) * s - 2 * p * (3 * p + 10)

-- In the proposed family the eight species balances reduce to one scalar equation.
private theorem pfk_balances (s p : ℝ) :
    (pfkRateMatrix (fun i => if i = 18 then 2 else 1)).mulVec (pfkMonomials (pfkState s p)) =
      ![pfkResidual s p, -pfkResidual s p, 0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i <;>
    norm_num [pfkRateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pfkMonomials,
      pfkState, pfkResidual] <;> ring

/-- In the PFK-2/FBPase-2 network of Figure 4, fix the eighteenth rate to 2 and all other
reaction rates to 1. For every real `s ≥ 3`, there is a steady state of the full eight-species
mass-action system with all concentrations strictly positive and F6P concentration (`x 1`)
equal to `s`. In particular, no upper bound depending only on these rates can hold for F6P.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, arXiv:1207.3453v1, Figure 4 and Supplement §5.3 (p. 29) for the
model. The counterexample to the bound stated after Corollary 2 (p. 15) is derived here. -/
theorem pfk_exists_positive_steadyState_with_f6p {s : ℝ} (hs : 3 ≤ s) :
    ∃ x : Fin 8 → ℝ, (∀ i, 0 < x i) ∧ x 1 = s ∧
      (pfkRateMatrix (fun i => if i = 18 then 2 else 1)).mulVec (pfkMonomials x) = 0 := by
  have h₁ : 0 ≤ pfkResidual s 1 := by unfold pfkResidual; linarith
  have h₄ : pfkResidual s 4 ≤ 0 := by unfold pfkResidual; linarith
  have hc : Continuous (pfkResidual s) := by unfold pfkResidual; fun_prop
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 4) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (pfkResidual s 4) (pfkResidual s 1) from ⟨h₄, h₁⟩)
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp.1
  have hs' : 0 < s := by linarith
  refine ⟨pfkState s p, ?_, rfl, ?_⟩
  · intro i
    fin_cases i <;> dsimp [pfkState] <;> positivity
  · rw [pfk_balances, he, neg_zero]
    funext i
    fin_cases i <;> rfl

end Domains.Biology.SystemsBiology.ComplexLinearInvariants
