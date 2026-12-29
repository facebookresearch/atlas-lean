/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Pure.BlochSphere
public import QuantumInfo.Operators.Unitary
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Entangling power of two-qubit gates

The mean output linear entropy of a two-qubit gate on uniform pure product inputs, and its
value on gates with supplied local factors around the canonical Cartan gate.

## i. Overview

The entangling power of a two-qubit gate averages $1-\operatorname{tr}(\rho_A^2)$ for the
reduced output state on Alice over two independent pure qubit inputs, each uniform on its Bloch
sphere. For the canonical gate $U_c$ with Pauli-product angles $c_1,c_2,c_3$, and any
single-qubit unitaries $A,B,C,D$, the gate $(A\otimes B)U_c(C\otimes D)$ has entangling power
$\tfrac{2}{9}(1-\prod_j\cos^2 c_j-\prod_j\sin^2 c_j)$, and the canonical gates fill $[0,2/9]$.

## ii. Key results

- `PhyslibExt.QuantumInfo.EntanglingPower.entanglingPower` : the entangling power of a
  two-qubit gate.
- `PhyslibExt.QuantumInfo.EntanglingPower.cartan` : the canonical two-qubit gate.
- `PhyslibExt.QuantumInfo.EntanglingPower.cartan_value` : the entangling power in Cartan
  coordinates, with arbitrary supplied local factors.
- `PhyslibExt.QuantumInfo.EntanglingPower.cartan_range` : the canonical gates fill $[0,2/9]$.

## iii. Table of contents

- A. Average over pure product inputs
- B. Cartan gates

## iv. References

- S. Balakrishnan and R. Sankaranarayanan, *Entangling power and local invariants of two-qubit
  gates*, Phys. Rev. A 82 (2010), 034301, <https://doi.org/10.1103/PhysRevA.82.034301>, read in
  arXiv:1005.2467v3, (1)–(3), p. 2, and (7)–(9), p. 3.
-/

noncomputable section
open Matrix MeasureTheory Set Metric
open scoped Pointwise Matrix MatrixOrder ComplexOrder Kronecker InnerProductSpace
namespace PhyslibExt.QuantumInfo.EntanglingPower

/-! ## A. Average over pure product inputs

The input qubits are independent, with Bloch vectors distributed according to normalized
surface measure. Coordinate reflections and permutations give the first two moments.
-/

/-- Ambient real Bloch space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)
/-- Surface measure normalized by its nonzero finite mass. -/
private abbrev μ : Measure BlochSphere :=
  let m := (volume : Measure V).toSphere
  (m univ)⁻¹ • m
private instance prob : IsProbabilityMeasure μ := by
  let : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  exact MeasureTheory.isProbabilityMeasureSMul
/-- The restriction of an orthogonal map to the unit sphere. -/
private def onSphere (R : V ≃ₗᵢ[ℝ] V) : BlochSphere ≃ₜ BlochSphere where
  toFun x := ⟨R x, by simp⟩
  invFun x := ⟨R.symm x, by simp⟩
  left_inv x := Subtype.ext (R.symm_apply_apply _)
  right_inv x := Subtype.ext (R.apply_symm_apply _)
  continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _
private lemma sphere_preserving (R : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (onSphere R) μ μ := by
  let m := (volume : Measure V).toSphere
  let T := onSphere R
  have cone (s : Set BlochSphere) :
      Ioo (0 : ℝ) 1 • (Subtype.val '' (T ⁻¹' s)) = R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x; constructor
    · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨t, ht, _, ⟨T v, hv, rfl⟩, (R.map_smul t (v:V)).symm⟩
    · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, hx⟩
      refine ⟨t, ht, _, ⟨T.symm v, by simpa using hv, rfl⟩, R.injective ?_⟩
      change R (t • R.symm (v:V)) = R x; rw [R.map_smul, R.apply_symm_apply]; exact hx
  refine ⟨T.continuous.measurable, ?_⟩; ext s hs
  rw [Measure.map_apply T.continuous.measurable hs]; change (m univ)⁻¹ * m (T ⁻¹' s) = _
  change (m univ)⁻¹ * (volume : Measure V).toSphere (T ⁻¹' s) =
    (m univ)⁻¹ * (volume : Measure V).toSphere s
  rw [Measure.toSphere_apply' _ (T.continuous.measurable hs), Measure.toSphere_apply' _ hs, cone]
  rw [R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]
/-- A real coordinate function of the unit Bloch vector. -/
private abbrev x (i : Fin 3) (r : BlochSphere) : ℝ := (r.val) i
private lemma xcont (i : Fin 3) : Continuous (x i) :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
private lemma norm_sq (r : BlochSphere) : ∑ i, (x i r) ^ 2 = 1 := by
  have h : ‖r.val‖ = 1 := by simp
  change ∑ i, (r.val i) ^ 2 = 1; rw [← EuclideanSpace.real_norm_sq_eq, h]; norm_num
/-- Reflection in the coordinate hyperplane normal to axis `i`. -/
private def refl (i : Fin 3) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j ↦ if j = i then LinearIsometryEquiv.neg ℝ
    else LinearIsometryEquiv.refl ℝ ℝ)
private lemma refl_apply (i j : Fin 3) (r : BlochSphere) :
    x j (onSphere (refl i) r) = if j = i then - x j r else x j r := by
  change (if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (r.val j) = _
  split_ifs <;> rfl
private lemma mean_zero (i : Fin 3) : ∫ r, x i r ∂μ = 0 := by
  have h := (sphere_preserving (refl i)).integral_comp (onSphere (refl i)).measurableEmbedding (x i)
  simp only [refl_apply, ite_true, integral_neg] at h; linarith
private lemma mean_cross (i j : Fin 3) (ne : i ≠ j) : ∫ r, x i r * x j r ∂μ = 0 := by
  have h := (sphere_preserving (refl i)).integral_comp (onSphere (refl i)).measurableEmbedding
    (fun r ↦ x i r * x j r)
  simp only [refl_apply, Ne.symm ne, ↓reduceIte, neg_mul, integral_neg] at h; linarith
private lemma mean_square (i : Fin 3) : ∫ r, (x i r) ^ 2 ∂μ = 1 / 3 := by
  have eq (j : Fin 3) : ∫ r, (x j r) ^ 2 ∂μ=∫ r, (x i r) ^ 2 ∂μ := by
    let R := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have h := (sphere_preserving R).integral_comp (onSphere R).measurableEmbedding
      (fun r ↦ (x i r) ^ 2)
    have act (r) : x i (onSphere R r) = x j r := by
      change r.val ((Equiv.swap i j).symm i) = _; simp [x]
    simpa only [act] using h
  have h := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall norm_sq)
  have hi (j : Fin 3) : Integrable (fun r ↦ (x j r) ^ 2) μ :=
    ((xcont j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum (f := fun j r ↦ (x j r) ^ 2) _ (fun j _ ↦ hi j), integral_const] at h
  let t := ∫ r, (x i r) ^ 2 ∂μ
  change (∑ j : Fin 3, ∫ r, (x j r) ^ 2 ∂μ) = _ at h
  have each (j : Fin 3) : (∫ r, (x j r) ^ 2 ∂μ) = t := eq j
  simp only [each, Fin.sum_univ_three, probReal_univ, one_smul] at h
  change t = 1 / 3; linarith

/-- Coordinate matrix of a single qubit. -/
private abbrev O := Matrix Qubit Qubit ℂ
/-- Coordinate matrix of two qubits, Alice first. -/
private abbrev J := Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ
/-- Pauli observable in the direction of a real vector. -/
private def spin (v : V) : O := !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * v 1;
  (v 0 : ℂ) + Complex.I * v 1, -(v 2 : ℂ)]
private lemma spin_H (v : V) : (spin v).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin, conjTranspose_apply]; ring
private lemma spin_tr (v : V) : (spin v).trace = 0 := by simp [spin, Matrix.trace, Fin.sum_univ_two]
private lemma spin_sq (v : V) : spin v * spin v = (‖v‖ ^ 2 : ℝ) • (1 : O) := by
  rw [EuclideanSpace.real_norm_sq_eq]; ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, pow_two] <;> ring
/-- Pauli coefficients of a traceless Hermitian matrix. -/
private def xyz (A : O) : V := WithLp.toLp 2 ![(A 0 1).re, -(A 0 1).im, (A 0 0).re]
private lemma spin_xyz (A : O) (hA : A.IsHermitian) (ht : A.trace = 0) : spin (xyz A) = A := by
  have re i := hA.coe_re_apply_self i
  have off := congrFun₂ hA.eq 0 1; change (starRingEnd ℂ) (A 1 0) = A 0 1 at off
  have tr : A 0 0 + A 1 1 = 0 := by simpa only [Matrix.trace, Fin.sum_univ_two, diag_apply] using ht
  have diag (i : Qubit) : (A i i).im = 0 := by
    have e := congrArg Complex.im (re i); simpa using e.symm
  have re' := congrArg Complex.re off; have im' := congrArg Complex.im off
  have tr' := congrArg Complex.re tr
  simp only [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.zero_re] at re' im' tr'
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [xyz, spin, Complex.mul_re, Complex.mul_im, diag] <;> linarith
private lemma spin_inj : Function.Injective spin := by
  intro a b h
  have xy (v : V) : xyz (spin v) = v := by
    ext i; fin_cases i <;> simp [xyz, spin, Complex.mul_re, Complex.mul_im]
  exact (xy a).symm.trans ((congrArg xyz h).trans (xy b))
private lemma spin_add (a b : V) : spin (a + b) = spin a + spin b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin] <;> ring
private lemma spin_smul (c : ℝ) (a : V) : spin (c • a) = c • spin a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin, Complex.real_smul] <;> ring
private lemma utr {d : Type} [Fintype d] [DecidableEq d] (u : unitaryGroup d ℂ) (X : Matrix d d ℂ) :
    (u.val * X * u.valᴴ).trace = X.trace := by
  rw [trace_mul_cycle, show u.valᴴ * u.val = 1 from mem_unitaryGroup_iff'.mp u.2, Matrix.one_mul]
private lemma turn_spin (u : unitaryGroup Qubit ℂ) (v : V) :
    spin (xyz (u.val * spin v * u.valᴴ)) = u.val * spin v * u.valᴴ :=
  spin_xyz _ (isHermitian_mul_mul_conjTranspose _ (spin_H _)) ((utr _ _).trans (spin_tr _))
/-- The orthogonal action of a local unitary in real Bloch coordinates. -/
private def turn (u : unitaryGroup Qubit ℂ) : V ≃ₗᵢ[ℝ] V := by
  let L : V →ₗ[ℝ] V := {
    toFun := fun v ↦ xyz (u.val * spin v * u.valᴴ)
    map_add' := by
      intro a b; apply spin_inj
      rw [turn_spin, spin_add, spin_add, turn_spin, turn_spin,
        Matrix.mul_add, Matrix.add_mul]
    map_smul' := by
      intro c a; apply spin_inj
      change spin (xyz (u.val * spin (c • a) * u.valᴴ)) = spin (c • xyz (u.val * spin a * u.valᴴ))
      rw [turn_spin, spin_smul, spin_smul, turn_spin,
        Matrix.mul_smul, Matrix.smul_mul] }
  have act (v : V) : spin (L v) = u.val * spin v * u.valᴴ := turn_spin _ _
  have iso (v : V) : ‖L v‖ = ‖v‖ := by
    have eq : spin (L v) * spin (L v) = u.val * (spin v * spin v) * u.valᴴ := by
      rw [act]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc u.valᴴ u.val,
        show u.valᴴ * u.val = 1 from mem_unitaryGroup_iff'.mp u.2,
        Matrix.one_mul]
    rw [spin_sq, spin_sq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      show u.val * u.valᴴ = 1 from mem_unitaryGroup_iff.mp u.2] at eq
    have z := congrFun₂ eq 0 0
    change ‖L v‖ ^ 2 • (1 : O) 0 0 = ‖v‖ ^ 2 • (1 : O) 0 0 at z
    rw [Matrix.one_apply_eq, Complex.real_smul, Complex.real_smul, mul_one, mul_one] at z
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective z)
  let f : V →ₗᵢ[ℝ] V := ⟨L, iso⟩
  exact LinearIsometryEquiv.ofSurjective f
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl |>.mp f.injective)

/-- **Pure qubit density matrix at a Bloch point.** The input density matrix for a unit
Bloch vector $r$ is $(I+r_xX+r_yY+r_zZ)/2$ in the computational basis. -/
private def pureAt (r : BlochSphere) : {ρ : MState Qubit // ∃ ψ, ρ = MState.pure ψ} := by
  let P : O := (1 / 2 : ℝ) • (1 + spin r.val)
  have ph : P.IsHermitian := (Matrix.isHermitian_one.add (spin_H _)).smul
    (show IsSelfAdjoint (1 / 2 : ℝ) by rfl)
  have sq : P * P = P := by
    have norm : ‖r.val‖ = 1 := by simp
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, spin_sq, norm, one_pow, one_smul]
    ext i j
    simp [Matrix.add_apply, Complex.real_smul]; ring
  have ps : P.PosSemidef := by simpa only [ph.eq, sq] using posSemidef_conjTranspose_mul_self P
  let ρ : MState Qubit := ⟨⟨P, ph⟩, HermitianMat.zero_le_iff.mpr ps, by
    change P.trace.re = 1
    rw [show P.trace = (1 / 2 : ℝ) • ((1 : O).trace + (spin r.val).trace) by
      dsimp only [P]; rw [trace_smul, trace_add],
      spin_tr, trace_one]
    norm_num [Complex.real_smul]⟩
  refine ⟨ρ, (MState.pure_iff_purity_one ρ).mpr ?_⟩
  apply Subtype.ext; change (P * P).trace.re = 1; rw [sq]; exact ρ.tr
/-- Pure density operator associated with the Bloch point. -/
private abbrev blochInput (r : BlochSphere) := (pureAt r).val
private lemma input_mat (r : BlochSphere) : (blochInput r).m = (1 / 2 : ℝ) • (1 + spin r.val) := rfl
private lemma input_turn (u : unitaryGroup Qubit ℂ) (r : BlochSphere) :
    (blochInput (onSphere (turn u) r)).m = u.val * (blochInput r).m * u.valᴴ := by
  rw [input_mat, input_mat]; change (1 / 2 : ℝ) • (1 + spin (xyz (u.val * spin r.val * u.valᴴ))) = _
  rw [turn_spin, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, show u.val * u.valᴴ = 1 from mem_unitaryGroup_iff.mp u.2]

/-- Output joint matrix for two Bloch points. -/
private abbrev joint (U : unitaryGroup (Qubit × Qubit) ℂ) (r s : BlochSphere) :=
  (((blochInput r).prod (blochInput s)).uConj U)
/-- **Entangling power of a two-qubit gate.** Average $1-\operatorname{tr}(\rho_A^2)$ for
the reduced output state on Alice, starting from two independent pure qubit inputs uniform
on their Bloch spheres. The integral uses surface measure divided by its total mass on
each sphere.

Source: S. Balakrishnan and R. Sankaranarayanan, *Entangling power and local invariants
of two-qubit gates*, Phys. Rev. A 82 (2010), 034301,
[DOI](https://doi.org/10.1103/PhysRevA.82.034301), read in
[arXiv:1005.2467v3, (2)–(3), p. 2](https://arxiv.org/pdf/1005.2467v3#page=2).
They attribute the definition to P. Zanardi, C. Zalka and L. Faoro, *Entangling power of
quantum evolutions*, Phys. Rev. A 62 (2000), 030301(R) (not read; unverified), and to
P. Zanardi, *Entanglement of quantum evolutions*, Phys. Rev. A 63 (2001), 040304(R) (not read;
unverified). -/
public def entanglingPower (U : unitaryGroup (Qubit × Qubit) ℂ) : ℝ :=
  ∫ r, ∫ s, 1 - ((joint U r s).traceRight.m * (joint U r s).traceRight.m).trace.re ∂μ ∂μ

/-! ## B. Cartan gates

The three commuting Pauli-product factors act on the reduced Bloch coordinates. Squaring
and averaging these coordinates computes the output linear entropy.
-/

/-- The Pauli triple in Cartesian order. -/
private abbrev σ : Fin 3 → O := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
private lemma pauli_H (i : Fin 3) : (σ i).IsHermitian := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [σ, Qubit.X, Qubit.Y, Qubit.Z, conjTranspose_apply]
private lemma pauli_sq (i : Fin 3) : σ i * σ i = 1 := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [σ, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.I_sq]
private lemma cyclic (i : Fin 3) : σ i * σ (i + 1) = Complex.I • σ (i + 2) := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [σ, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_sq]
private lemma rev_cyclic (i : Fin 3) : σ (i + 1) * σ i = (-Complex.I) • σ (i + 2) := by
  have h := congrArg Matrix.conjTranspose (cyclic i)
  simpa only [conjTranspose_mul, (pauli_H _).eq, conjTranspose_smul,
    RCLike.star_def, Complex.conj_I] using h
/-- Tensor product of equal Pauli matrices. -/
private abbrev axis (i : Fin 3) := σ i ⊗ₖ σ i
private lemma axis_H (i : Fin 3) : (axis i).IsHermitian := by
  change (_ ⊗ₖ _)ᴴ = _; rw [conjTranspose_kronecker, (pauli_H _).eq]
private lemma axis_sq (i : Fin 3) : axis i * axis i = 1 := by
  rw [axis, ← mul_kronecker_mul, pauli_sq, one_kronecker_one]
/-- The half-angle Cartan factor about a Pauli-product axis. -/
private def gate (i : Fin 3) (t : ℝ) : J :=
  (Real.cos (t / 2) : ℂ) • 1 - (Complex.I * Real.sin (t / 2)) • axis i
private lemma gate_adj (i : Fin 3) (t : ℝ) :
    (gate i t)ᴴ = (Real.cos (t / 2) : ℂ) • (1 : J) + (Complex.I * Real.sin (t / 2)) • axis i := by
  simp only [gate, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, (axis_H i).eq,
    RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, neg_smul, sub_neg_eq_add]
private lemma gate_unit (i : Fin 3) (t : ℝ) : gate i t ∈ unitaryGroup (Qubit × Qubit) ℂ := by
  apply mem_unitaryGroup_iff'.mpr; change (gate i t)ᴴ * gate i t = 1
  rw [gate_adj]; simp only [gate, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, axis_sq]; ext a b
  have trig := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq (t / 2))
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at trig
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : J) a b * trig - (1 : J) a b * (Real.sin (t / 2) : ℂ) ^ 2 * Complex.I_sq
/-- **Canonical two-qubit gate.** Multiply the three commuting factors
$\cos(c_j/2)I-i\sin(c_j/2)\sigma_j\otimes\sigma_j$ in $X,Y,Z$ order.

Source: S. Balakrishnan and R. Sankaranarayanan, Phys. Rev. A 82 (2010), 034301,
[DOI](https://doi.org/10.1103/PhysRevA.82.034301), read in
[arXiv:1005.2467v3, (1), p. 2](https://arxiv.org/pdf/1005.2467v3#page=2).
They credit the canonical matrix (1) to A. T. Rezakhani [7] (as attributed, not read). -/
public def cartan (c : Fin 3 → ℝ) : unitaryGroup (Qubit × Qubit) ℂ :=
  ⟨gate 0 (c 0) * gate 1 (c 1) * gate 2 (c 2),
    mul_mem (mul_mem (gate_unit ..) (gate_unit ..)) (gate_unit ..)⟩
private lemma axis_comm (i j : Fin 3) : Commute (axis i) (axis j) := by
  by_cases z : i = j
  · subst j; exact Commute.refl _
  have pair (k : Fin 3) : Commute (axis k) (axis (k + 1)) := by
    change (_ ⊗ₖ _) * (_ ⊗ₖ _) = (_ ⊗ₖ _) * (_ ⊗ₖ _)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, cyclic, rev_cyclic, smul_kronecker,
      kronecker_smul, smul_kronecker, kronecker_smul, smul_smul, smul_smul]; simp
  fin_cases i <;> fin_cases j <;> first
    | exact (z rfl).elim
    | exact pair 0 | exact pair 1 | exact pair 2
    | exact (pair 0).symm | exact (pair 1).symm | exact (pair 2).symm
private lemma gate_comm (i j : Fin 3) (s t : ℝ) : Commute (gate i s) (gate j t) := by
  apply Commute.sub_left
  · exact (Commute.one_left _).smul_left _
  · apply Commute.smul_left; apply Commute.sub_right
    · exact (Commute.one_right _).smul_right _
    · exact (axis_comm i j).smul_right _
private lemma cycle_gate (c : Fin 3 → ℝ) (i : Fin 3) : (cartan c).val=
    gate i (c i) * gate (i + 1) (c (i + 1)) * gate (i + 2) (c (i + 2)) := by
  let A j := gate j (c j); have comm a b : Commute (A a) (A b) := gate_comm ..
  fin_cases i
  · rfl
  · change A 0 * A 1 * A 2 = A 1 * A 2 * A 0
    rw [Matrix.mul_assoc, (Commute.mul_right (comm 0 1) (comm 0 2)).eq]
  · change A 0 * A 1 * A 2 = A 2 * A 0 * A 1
    rw [(Commute.mul_left (comm 0 2) (comm 1 2)).eq, Matrix.mul_assoc]
/-- Pull an observable through one unitary factor. -/
private abbrev back (U A : J) := Uᴴ * A * U
private lemma back_prod (U V A : J) : back (U * V) A = back V (back U A) := by
  simp [back, conjTranspose_mul, Matrix.mul_assoc]
private lemma back_add (U A B : J) : back U (A + B) = back U A + back U B := by
  simp [back, Matrix.mul_add, Matrix.add_mul]
private lemma back_smul (U A : J) (z : ℂ) : back U (z • A) = z • back U A := by simp [back]
private lemma back_comm (i : Fin 3) (t : ℝ) (A : J) (h : Commute (axis i) A) :
    back (gate i t) A = A := by
  have c : Commute A (gate i t) :=
    ((Commute.one_right A).smul_right _).sub_right (h.symm.smul_right _)
  have unit : (gate i t)ᴴ * gate i t = 1 := mem_unitaryGroup_iff'.mp (gate_unit i t)
  rw [back, Matrix.mul_assoc, c.eq, ← Matrix.mul_assoc, unit, Matrix.one_mul]
private lemma back_anti (i : Fin 3) (t : ℝ) (A : J) (h : A * axis i = -(axis i * A)) :
    back (gate i t) A = (Real.cos t : ℂ) • A + (Real.sin t : ℂ) • (Complex.I • (axis i * A)) := by
  have hh : (axis i * A) * axis i = -A := by
    rw [Matrix.mul_assoc, h, Matrix.mul_neg, ← Matrix.mul_assoc, axis_sq, Matrix.one_mul]
  rw [back, gate_adj]
  simp only [gate, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hh, h, smul_smul]; ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  have ct : (Real.cos t : ℂ) = (Real.cos (t / 2) : ℂ) ^ 2 - (Real.sin (t / 2) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub]; congr 1
    convert Real.cos_two_mul' (t / 2) using 1; congr 1; ring
  have st : (Real.sin t : ℂ) = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) :=
      (congrArg Real.sin (show t = 2 * (t / 2) by ring)).trans (Real.sin_two_mul _)
    rw [h, Complex.ofReal_mul, Complex.ofReal_mul]; norm_num
  rw [ct, st]; linear_combination (Real.sin (t / 2) : ℂ) ^ 2 * A a b * Complex.I_sq

/-- Alice's local Pauli observable. -/
private abbrev left (i : Fin 3) : J := σ i ⊗ₖ (1 : O)
/-- Bob's local Pauli observable. -/
private abbrev right (i : Fin 3) : J := (1 : O) ⊗ₖ σ i
/-- Product observable. -/
private abbrev both (i j : Fin 3) : J := σ i ⊗ₖ σ j
private lemma back_step (i : Fin 3) (t : ℝ) (A B : J)
    (h : axis i * A = (-Complex.I) • B) (h' : A * axis i = Complex.I • B) :
    back (gate i t) A = (Real.cos t : ℂ) • A + (Real.sin t : ℂ) • B := by
  rw [back_anti _ _ _ (by rw [h, h', neg_smul, neg_neg]), h,
    show Complex.I • ((-Complex.I) • B) = B by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]]
private lemma cyclic_aux (i : Fin 3) :
    σ (i + 2) * σ i = Complex.I • σ (i + 1) ∧ σ i * σ (i + 2) = (-Complex.I) • σ (i + 1) ∧
    σ (i + 2) * σ (i + 1) = (-Complex.I) • σ i ∧ σ (i + 1) * σ (i + 2) = Complex.I • σ i := by
  have a : i + 2 + 1 = i := by omega
  have b : i + 2 + 2 = i + 1 := by omega
  have c : i + 1 + 1 = i + 2 := by omega
  have d : i + 1 + 2 = i := by omega
  exact ⟨by simpa only [a, b] using cyclic (i + 2),
    by simpa only [a, b] using rev_cyclic (i + 2),
    by simpa only [c, d] using rev_cyclic (i + 1), by simpa only [c, d] using cyclic (i + 1)⟩
private lemma back_coordinates (c : Fin 3 → ℝ) (i : Fin 3) :
    back (cartan c).val (left i)=
      (Real.cos (c (i + 1)) : ℂ) • ((Real.cos (c (i + 2)) : ℂ) • left i -
        (Real.sin (c (i + 2)) : ℂ) • both (i + 1) (i + 2)) +
      (Real.sin (c (i + 1)) : ℂ) • ((Real.cos (c (i + 2)) : ℂ) • both (i + 2) (i + 1) +
        (Real.sin (c (i + 2)) : ℂ) • right i) := by
  let j := i + 1; let k := i + 2; obtain ⟨ki, ik, kj, jk⟩ := cyclic_aux i
  have own : Commute (axis i) (left i) := by
    change (_ ⊗ₖ _) * (_ ⊗ₖ _) = (_ ⊗ₖ _) * (_ ⊗ₖ _)
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have first : back (gate j (c j)) (left i) =
      (Real.cos (c j) : ℂ) • left i + (Real.sin (c j) : ℂ) • both k j := by
    apply back_step <;> simp only [axis, left, both, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, j, k, cyclic, rev_cyclic, smul_kronecker]
  have second : back (gate k (c k)) (left i) =
      (Real.cos (c k) : ℂ) • left i - (Real.sin (c k) : ℂ) • both j k := by
    have h := back_step k (c k) (left i) (-(both j k))
      (by simp only [axis, left, both, k, j, ← mul_kronecker_mul, ki, Matrix.mul_one,
        smul_kronecker, smul_neg, neg_smul, neg_neg])
      (by simp only [axis, left, both, k, j, ← mul_kronecker_mul, ik, Matrix.one_mul,
        smul_neg, neg_smul]
          ext a b; simp [kroneckerMap_apply, mul_assoc])
    simpa [sub_eq_add_neg] using h
  have third : back (gate k (c k)) (both k j) =
      (Real.cos (c k) : ℂ) • both k j + (Real.sin (c k) : ℂ) • right i := by
    apply back_step <;> simp only [axis, both, right, k, j, ← mul_kronecker_mul,
      pauli_sq, kj, jk, kronecker_smul]
  rw [cycle_gate c i, back_prod, back_prod, back_comm _ _ _ own, first, back_add,
    back_smul, back_smul, second, third]

private lemma input_tr (r : BlochSphere) (i : Fin 3) :
    ((blochInput r).m * σ i).trace = (x i r : ℂ) := by
  rw [input_mat]; fin_cases i <;>
    simp [σ, Qubit.X, Qubit.Y, Qubit.Z, Matrix.trace, Matrix.mul_apply,
      spin, Matrix.one_apply, Fin.sum_univ_two, Complex.real_smul, x] <;> ring_nf
  norm_num [Complex.I_sq]
/-- Bloch coordinate of Alice's reduced output. -/
private abbrev outX (U : unitaryGroup (Qubit × Qubit) ℂ) (r s : BlochSphere) (i : Fin 3) :=
  (((joint U r s).traceRight.m * σ i).trace).re
private lemma output (c : Fin 3 → ℝ) (r s : BlochSphere) (i : Fin 3) :
    outX (cartan c) r s i = Real.cos (c (i + 1)) *
      (Real.cos (c (i + 2)) * x i r -
        Real.sin (c (i + 2)) * x (i + 1) r * x (i + 2) s) +
      Real.sin (c (i + 1)) *
        (Real.cos (c (i + 2)) * x (i + 2) r * x (i + 1) s + Real.sin (c (i + 2)) * x i s) := by
  let P := (blochInput r).m; let Q := (blochInput s).m; let U := (cartan c).val
  have prod (A B : O) : ((P ⊗ₖ Q) * (A ⊗ₖ B)).trace = (P * A).trace * (Q * B).trace := by
    rw [← mul_kronecker_mul, trace_kronecker]
  have a i : ((P ⊗ₖ Q) * left i).trace = (x i r : ℂ) := by
    rw [prod, Matrix.mul_one, (blochInput s).tr', mul_one, input_tr]
  have b i : ((P ⊗ₖ Q) * right i).trace = (x i s : ℂ) := by
    rw [prod, Matrix.mul_one, (blochInput r).tr', one_mul, input_tr]
  have ab i j : ((P ⊗ₖ Q) * both i j).trace = (x i r : ℂ) * (x j s : ℂ) := by
    rw [prod, input_tr, input_tr]
  have conv : ((U * (P ⊗ₖ Q) * Uᴴ) * left i).trace = ((P ⊗ₖ Q) * back U (left i)).trace := by
    simp only [back, Matrix.mul_assoc]; rw [trace_mul_comm U]; simp only [Matrix.mul_assoc]
  change (((U * (P ⊗ₖ Q) * Uᴴ).traceRight * σ i).trace).re = _
  rw [← trace_mul_kron_one_right, conv, back_coordinates]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add, trace_sub, trace_smul,
    smul_eq_mul, a, b, ab]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

private lemma purity_coords (ρ : MState Qubit) :
    (ρ.m * ρ.m).trace.re = (1 + ∑ i, ((ρ.m * σ i).trace.re) ^ 2) / 2 := by
  have d (i : Qubit) := ρ.Hermitian.coe_re_apply_self i
  have off := congrFun₂ ρ.Hermitian.eq 0 1
  change (starRingEnd ℂ) (ρ.m 1 0) = ρ.m 0 1 at off
  have tr : ρ.m 0 0 + ρ.m 1 1 = 1 := by
    simpa only [Matrix.trace, diag_apply, Fin.sum_univ_two] using ρ.tr'
  let A := ρ.m; have s (i) : (A i i).im = 0 := by have h := congrArg Complex.im (d i); exact h.symm
  have eq : (A 1 1).re = 1 - (A 0 0).re := by
    have h := congrArg Complex.re tr; change (A 0 0).re + (A 1 1).re = 1 at h; linarith
  have xy : A 0 1 = star (A 1 0) := off.symm
  change (A * A).trace.re = _; change _ = (1 + ∑ i, ((A * σ i).trace.re) ^ 2) / 2
  simp [σ, Qubit.X, Qubit.Y, Qubit.Z, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, Complex.mul_re, xy, RCLike.star_def, s, eq]; ring

private lemma integr {f : BlochSphere → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
/-- Affine coordinates on the sphere, with a separate constant component. -/
private def component (i : Fin 3) : Fin 4 → BlochSphere → ℝ :=
  ![fun _ ↦ 1, x i, x (i + 1), x (i + 2)]
private lemma component_cont (i : Fin 3) (j : Fin 4) : Continuous (component i j) := by
  fin_cases j <;> first | exact continuous_const | exact xcont _
private lemma orth (i : Fin 3) (a b : Fin 4) :
    (∫ r, component i a r * component i b r ∂μ) =
      if a = b then (if a = 0 then 1 else 1 / 3) else 0 := by
  have z (j : Fin 3) := mean_zero j
  have h (j : Fin 3) : (∫ r, x j r * x j r ∂μ) = 1 / 3 := by simpa only [← sq] using mean_square j
  fin_cases a <;> fin_cases b
  · change (∫ r : BlochSphere, 1 * 1 ∂μ) = 1
    simp only [mul_one, integral_const, probReal_univ, one_smul]
  · change (∫ r : BlochSphere, 1 * x i r ∂μ) = 0
    rw [show (fun r : BlochSphere ↦ 1 * x i r) = (fun r ↦ x i r) by funext r; ring]; exact z _
  · change (∫ r : BlochSphere, 1 * x (i + 1) r ∂μ) = 0
    rw [show (fun r : BlochSphere ↦ 1 * x (i + 1) r) = (fun r ↦ x (i + 1) r) by funext r; ring]
    exact z _
  · change (∫ r : BlochSphere, 1 * x (i + 2) r ∂μ) = 0
    rw [show (fun r : BlochSphere ↦ 1 * x (i + 2) r) = (fun r ↦ x (i + 2) r) by funext r; ring]
    exact z _
  · change (∫ r : BlochSphere, x i r * 1 ∂μ) = 0
    rw [show (fun r : BlochSphere ↦ x i r * 1) = (fun r ↦ x i r) by funext r; ring]; exact z _
  · change (∫ r : BlochSphere, x i r * x i r ∂μ) = 1 / 3
    exact h _
  · change (∫ r : BlochSphere, x i r * x (i + 1) r ∂μ) = 0
    exact mean_cross _ _ (by omega)
  · change (∫ r : BlochSphere, x i r * x (i + 2) r ∂μ) = 0
    exact mean_cross _ _ (by omega)
  · change (∫ r : BlochSphere, x (i + 1) r * 1 ∂μ) = 0
    rw [show (fun r : BlochSphere ↦ x (i + 1) r * 1) = (fun r ↦ x (i + 1) r) by funext r; ring]
    exact z _
  · change (∫ r : BlochSphere, x (i + 1) r * x i r ∂μ) = 0
    exact mean_cross _ _ (by omega)
  · change (∫ r : BlochSphere, x (i + 1) r * x (i + 1) r ∂μ) = 1 / 3
    exact h _
  · change (∫ r : BlochSphere, x (i + 1) r * x (i + 2) r ∂μ) = 0
    exact mean_cross _ _ (by omega)
  · change (∫ r : BlochSphere, x (i + 2) r * 1 ∂μ) = 0
    rw [show (fun r : BlochSphere ↦ x (i + 2) r * 1) = (fun r ↦ x (i + 2) r) by funext r; ring]
    exact z _
  · change (∫ r : BlochSphere, x (i + 2) r * x i r ∂μ) = 0
    exact mean_cross _ _ (by omega)
  · change (∫ r : BlochSphere, x (i + 2) r * x (i + 1) r ∂μ) = 0
    exact mean_cross _ _ (by omega)
  · change (∫ r : BlochSphere, x (i + 2) r * x (i + 2) r ∂μ) = 1 / 3
    exact h _
private lemma affine_square (i : Fin 3) (a b c d : ℝ) :
    (∫ r, (a + b * x i r + c * x (i + 1) r + d * x (i + 2) r) ^ 2 ∂μ) =
      a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2) / 3 := by
  let w : Fin 4 → ℝ := ![a, b, c, d]
  let term (j k : Fin 4) (r : BlochSphere) := (w j * w k) * (component i j r * component i k r)
  have cont (j k) : Continuous (term j k) :=
    continuous_const.mul ((component_cont ..).mul (component_cont ..))
  have expand (r : BlochSphere) : (a + b * x i r + c * x (i + 1) r + d * x (i + 2) r) ^ 2 =
      ∑ j, ∑ k, term j k r := by
    simp [Fin.sum_univ_four, term, w, component]; ring
  simp_rw [expand]
  rw [integral_finsetSum _ (fun j _ ↦ integr (continuous_finsetSum _ (fun k _ ↦ cont j k)))]
  simp_rw [integral_finsetSum _ (fun k _ ↦ integr (cont _ k))]
  have avg j k : (∫ r, term j k r ∂μ) =
      (w j * w k) * (if j = k then (if j = 0 then 1 else 1 / 3) else 0) := by
    dsimp only [term]; rw [integral_const_mul, orth]
  simp [avg, Fin.sum_univ_four, w]; ring

private lemma coord_second (c : Fin 3 → ℝ) (i : Fin 3) :
    (∫ r, ∫ s, (outX (cartan c) r s i) ^ 2 ∂μ ∂μ) =
      (2 + Real.cos (2 * c (i + 1)) * Real.cos (2 * c (i + 2))) / 9 := by
  let j := i + 1; let k := i + 2; let a := Real.cos (c j); let b := Real.sin (c j)
  let f := Real.cos (c k); let g := Real.sin (c k)
  have avg (r : BlochSphere) : (∫ s, (outX (cartan c) r s i) ^ 2 ∂μ)=
      (a * f) ^ 2 * (x i r) ^ 2 + (b * g) ^ 2 / 3 +
        ((b * f) ^ 2 / 3) * (x k r) ^ 2 + ((a * g) ^ 2 / 3) * (x j r) ^ 2 := by
    have e (s : BlochSphere) : outX (cartan c) r s i =
        (a * f * x i r) + (b * g) * x i s + (b * f * x k r) * x j s +
          (-a * g * x j r) * x k s := by
      rw [output]; dsimp only [a, b, f, g, j, k]; ring
    simp_rw [e]; rw [affine_square]; ring
  simp_rw [avg]
  have t (c : ℝ) (l : Fin 3) : Integrable (fun r ↦ c * (x l r) ^ 2) μ :=
    integr (continuous_const.mul ((xcont _).pow 2))
  let A (r : BlochSphere) := (a * f) ^ 2 * (x i r) ^ 2
  let B (_ : BlochSphere) := (b * g) ^ 2 / 3
  let C (r : BlochSphere) := ((b * f) ^ 2 / 3) * (x k r) ^ 2
  let D (r : BlochSphere) := ((a * g) ^ 2 / 3) * (x j r) ^ 2
  have ia : Integrable A μ := t _ _; have ib : Integrable B μ := integrable_const _
  have ic : Integrable C μ := t _ _; have id : Integrable D μ := t _ _
  have split : (∫ r, A r + B r + C r + D r ∂μ) =
      (∫ r, A r ∂μ) + (∫ r, B r ∂μ) + (∫ r, C r ∂μ) + (∫ r, D r ∂μ) := by
    rw [integral_add (f := fun r ↦ A r + B r + C r) (g := D) ((ia.add ib).add ic) id,
      integral_add (f := fun r ↦ A r + B r) (g := C) (ia.add ib) ic, integral_add ia ib]
  rw [split]; dsimp only [A, B, C, D]
  simp only [integral_const_mul, mean_square, integral_const, probReal_univ, one_smul]
  have hj : a ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hk : f ^ 2 + g ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have dc (y : ℝ) : Real.cos (2 * y) = Real.cos y ^ 2 - Real.sin y ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq y]
  rw [dc, dc]; change _ = (2 + (a ^ 2 - b ^ 2) * (f ^ 2 - g ^ 2)) / 9
  linear_combination (2 * (f ^ 2 + g ^ 2) / 9) * hj + (2 / 9) * hk

/-- The local matrices form a unitary tensor product. -/
private abbrev tensor (u v : unitaryGroup Qubit ℂ) := Matrix.unitary_kron u v
private lemma reduce_local (a b : unitaryGroup Qubit ℂ) (Y : J) :
    ((tensor a b).val * Y * (tensor a b).valᴴ).traceRight = a.val * Y.traceRight * a.valᴴ := by
  let F := (tensor a b).val
  have tr (U X A : J) : ((U * X * Uᴴ) * A).trace = (X * (Uᴴ * A * U)).trace := by
    simp only [Matrix.mul_assoc]; rw [trace_mul_comm U]; simp only [Matrix.mul_assoc]
  have tr2 (U X A : O) : ((U * X * Uᴴ) * A).trace = (X * (Uᴴ * A * U)).trace := by
    simp only [Matrix.mul_assoc]; rw [trace_mul_comm U]; simp only [Matrix.mul_assoc]
  have test (A : O) : (((F * Y * Fᴴ).traceRight) * A).trace =
      ((a.val * Y.traceRight * a.valᴴ) * A).trace := by
    rw [← trace_mul_kron_one_right, tr, tr2, ← trace_mul_kron_one_right]
    change (Y * ((a.val ⊗ₖ b.val)ᴴ * (A ⊗ₖ (1 : O)) * (a.val ⊗ₖ b.val))).trace = _
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      show b.valᴴ * b.val = 1 from mem_unitaryGroup_iff'.mp b.2]
  ext i j; have z := test (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single, ite_and, Finset.sum_ite_irrel] using z
private lemma pure_local (a : unitaryGroup Qubit ℂ) (Y : O) :
    ((a.val * Y * a.valᴴ) * (a.val * Y * a.valᴴ)).trace = (Y * Y).trace := by
  have eq : (a.val * Y * a.valᴴ) * (a.val * Y * a.valᴴ) = a.val * (Y * Y) * a.valᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc a.valᴴ a.val, show a.valᴴ * a.val = 1 from mem_unitaryGroup_iff'.mp a.2,
      Matrix.one_mul]
  rw [eq, utr]
private lemma local_invariance (U : unitaryGroup (Qubit × Qubit) ℂ)
    (a b c d : unitaryGroup Qubit ℂ) :
    entanglingPower (tensor a b * U * tensor c d) = entanglingPower U := by
  let f (r s : BlochSphere) :=
    1 - ((joint U r s).traceRight.m * (joint U r s).traceRight.m).trace.re
  let R := onSphere (turn c); let S := onSphere (turn d)
  have pre (r s : BlochSphere) :
      (tensor c d).val * ((blochInput r).m ⊗ₖ (blochInput s).m) * (tensor c d).valᴴ =
      (blochInput (R r)).m ⊗ₖ (blochInput (S s)).m := by
    rw [input_turn, input_turn]
    change (c.val ⊗ₖ d.val) * _ * ((c.val ⊗ₖ d.val)ᴴ) = _
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have post (r s : BlochSphere) : (joint (tensor a b * U * tensor c d) r s).m=
      (tensor a b).val * (joint U (R r) (S s)).m * (tensor a b).valᴴ := by
    change ((tensor a b).val * U.val * (tensor c d).val) * _ *
      ((tensor a b).val * U.val * (tensor c d).val)ᴴ =
      (tensor a b).val * (U.val * ((blochInput (R r)).m ⊗ₖ (blochInput (S s)).m) * U.valᴴ) *
        (tensor a b).valᴴ
    rw [← pre, conjTranspose_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]; rfl
  have samescore (r s : BlochSphere) :
      1 - ((joint (tensor a b * U * tensor c d) r s).traceRight.m *
        (joint (tensor a b * U * tensor c d) r s).traceRight.m).trace.re =
      f (R r) (S s) := by
    change 1 - (((joint _ r s).m.traceRight) * ((joint _ r s).m.traceRight)).trace.re = _
    rw [post, reduce_local, pure_local]; rfl
  rw [entanglingPower, entanglingPower]; simp_rw [samescore]
  have inner (r : BlochSphere) : (∫ s, f (R r) (S s) ∂μ) = ∫ s, f (R r) s ∂μ :=
    (sphere_preserving (turn d)).integral_comp S.measurableEmbedding (f (R r))
  simp_rw [inner]
  exact (sphere_preserving (turn c)).integral_comp R.measurableEmbedding (fun r ↦ ∫ s, f r s ∂μ)

private lemma canonical_value (c : Fin 3 → ℝ) :
    entanglingPower (cartan c) =
      (3 - ∑ i : Fin 3, Real.cos (2 * c (i + 1)) * Real.cos (2 * c (i + 2))) / 18 := by
  let F (i : Fin 3) (p : BlochSphere × BlochSphere) := (outX (cartan c) p.1 p.2 i) ^ 2
  let score (p : BlochSphere × BlochSphere) := (1 - ∑ i, F i p) / 2
  have fc (i) : Continuous (F i) := by
    unfold F; simp_rw [output]; fun_prop (disch := first | exact xcont _ | assumption)
  have sumc : Continuous (fun p ↦ ∑ i, F i p) := continuous_finsetSum _ (fun i _ ↦ fc i)
  have sc : Continuous score := (continuous_const.sub sumc).div_const _
  let ν := μ.prod μ
  have int {f : BlochSphere × BlochSphere → ℝ} (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ix (i) : (∫ p, F i p ∂ν) =
      (2 + Real.cos (2 * c (i + 1)) * Real.cos (2 * c (i + 2))) / 9 := by
    rw [integral_prod _ (int (fc i))]; exact coord_second c i
  have e (r s : BlochSphere) :
      1 - ((joint (cartan c) r s).traceRight.m * (joint (cartan c) r s).traceRight.m).trace.re =
      score (r, s) := by
    rw [purity_coords]; change 1 - (1 + ∑ i, F i (r, s)) / 2 = (1 - ∑ i, F i (r, s)) / 2; ring
  rw [entanglingPower]; simp_rw [e]; change (∫ r, ∫ s, score (r, s) ∂μ ∂μ) = _
  rw [← integral_prod score (int sc)]; change (∫ p, (1 - ∑ i, F i p) / 2 ∂ν) = _
  rw [integral_div, integral_sub (integrable_const _) (int sumc),
    integral_finsetSum (f := F) _ (fun i _ ↦ int (fc i))]
  simp only [ix, integral_const, probReal_univ, one_smul, Fin.sum_univ_three]; ring

/-- **Entangling power in Cartan coordinates.** Let $U_c$ be the two-qubit gate with
Pauli-product angles $c_1,c_2,c_3$ and half angles in each unitary factor. With any
single-qubit unitaries $A,B,C,D$, the gate $(A\otimes B)U_c(C\otimes D)$ has mean output
linear entropy $\tfrac{2}{9}(1-\prod_j\cos^2 c_j-\prod_j\sin^2 c_j)$ on independent uniform
pure qubit inputs. The factorization is supplied, not asserted to exist.

Source: S. Balakrishnan and R. Sankaranarayanan, *Entangling power and local invariants
of two-qubit gates*, Phys. Rev. A 82 (2010), 034301,
[DOI](https://doi.org/10.1103/PhysRevA.82.034301), read in
[arXiv:1005.2467v3, (1)–(3), p. 2](https://arxiv.org/pdf/1005.2467v3#page=2) and
[(7)–(9), p. 3](https://arxiv.org/pdf/1005.2467v3#page=3). The product formula is (7)–(8).
The authors credit the canonical matrix (1) and the double-angle formula (9) to A. T. Rezakhani
[7] (as attributed, not read). They use the Weyl chamber $c_1\ge c_2\ge c_3\ge 0$; the formula
for every real triple and arbitrary supplied local unitaries is proved here. -/
public theorem cartan_value (c : Fin 3 → ℝ) (A B C D : unitaryGroup Qubit ℂ) :
    entanglingPower (Matrix.unitary_kron A B * cartan c * Matrix.unitary_kron C D) =
      (2 / 9) * (1 - (∏ j, Real.cos (c j) ^ 2) - (∏ j, Real.sin (c j) ^ 2)) := by
  rw [local_invariance, canonical_value, Fin.sum_univ_three,
    Fin.prod_univ_three, Fin.prod_univ_three]
  norm_num only [Fin.reduceAdd]; simp_rw [Real.cos_two_mul]
  have sub (i) : Real.sin (c i) ^ 2 = 1 - Real.cos (c i) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (c i)]
  simp_rw [sub]; ring
private lemma bare (c : Fin 3 → ℝ) : entanglingPower (cartan c) =
    (2 / 9) * (1 - (∏ j, Real.cos (c j) ^ 2) - (∏ j, Real.sin (c j) ^ 2)) := by
  simpa only [Matrix.unitary_kron_one_one, one_mul, mul_one] using cartan_value c 1 1 1 1
private lemma axis_value (t : ℝ) :
    entanglingPower (cartan ![t, 0, 0]) = (2 / 9) * Real.sin t ^ 2 := by
  rw [bare]; simp [Fin.prod_univ_three]; linarith [Real.sin_sq_add_cos_sq t]

private lemma cartan_zero : cartan ![0, 0, 0] = 1 := by
  apply Subtype.ext; change gate 0 0 * gate 1 0 * gate 2 0 = 1; simp [gate]

/-- **Sharp range for canonical two-qubit gates.** The entangling powers obtained as the
three real Cartan angles vary fill the interval $[0,2/9]$. The zero triple attains the
lower endpoint, and $(\pi/2,0,0)$ attains the upper endpoint.

Source: Balakrishnan and Sankaranarayanan, Phys. Rev. A 82 (2010), 034301,
[DOI](https://doi.org/10.1103/PhysRevA.82.034301), read in
[arXiv:1005.2467v3, (7)–(9) and discussion, p. 3](https://arxiv.org/pdf/1005.2467v3#page=3).
Attainment of every intermediate value follows here along the first coordinate axis. -/
public theorem cartan_range : Set.range (fun c ↦ entanglingPower (cartan c)) = Set.Icc 0 (2 / 9) ∧
    entanglingPower 1 = 0 ∧ entanglingPower (cartan ![Real.pi / 2, 0, 0]) = 2 / 9 := by
  refine ⟨Set.ext fun t ↦ ⟨?_, ?_⟩, by rw [← cartan_zero, axis_value]; simp, by simp [axis_value]⟩
  · rintro ⟨c, rfl⟩; change entanglingPower (cartan c) ∈ Set.Icc 0 (2 / 9)
    rw [bare, Fin.prod_univ_three, Fin.prod_univ_three]
    have small (a b d : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hd : d ≤ 1) (hb' : 0 ≤ b) :
        a * b * d ≤ a := by
      calc a * b * d ≤ a * b := mul_le_of_le_one_right (mul_nonneg ha hb') hd
           _ ≤ a := mul_le_of_le_one_right ha hb
    have cosle (u) : Real.cos u ^ 2 ≤ 1 := by
      linarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.sin u)]
    have sinle (u) : Real.sin u ^ 2 ≤ 1 := by
      linarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
    have hc := small _ _ _ (sq_nonneg (Real.cos (c 0))) (cosle (c 1)) (cosle (c 2)) (sq_nonneg _)
    have hs := small _ _ _ (sq_nonneg (Real.sin (c 0))) (sinle (c 1)) (sinle (c 2)) (sq_nonneg _)
    constructor
    · linarith [Real.sin_sq_add_cos_sq (c 0)]
    · have a : 0 ≤ Real.cos (c 0) ^ 2 * Real.cos (c 1) ^ 2 * Real.cos (c 2) ^ 2 := by positivity
      have b : 0 ≤ Real.sin (c 0) ^ 2 * Real.sin (c 1) ^ 2 * Real.sin (c 2) ^ 2 := by positivity
      linarith
  · rintro ⟨hl, hr⟩; let y := Real.sqrt (9 * t / 2); have nn : 0 ≤ 9 * t / 2 := by linarith
    have lo : -1 ≤ y := by dsimp [y]; linarith [Real.sqrt_nonneg (9 * t / 2)]
    have hi : y ≤ 1 := (Real.sqrt_le_one.mpr (by linarith))
    refine ⟨![Real.arcsin y, 0, 0], ?_⟩
    change entanglingPower (cartan ![Real.arcsin y, 0, 0]) = t
    rw [axis_value, Real.sin_arcsin lo hi, Real.sq_sqrt nn]; ring

end PhyslibExt.QuantumInfo.EntanglingPower
