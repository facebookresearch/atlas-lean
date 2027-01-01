/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The definitions `MatrixSum`, `MatrixSum.ofMatrix`, `pmOneMat` and `PO`, their instances and basic
lemmas, and the statement of `mostow_rigidity` are taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.MostowRigidity` (submitter
Junyan Xu), distributed under the Apache License, Version 2.0 (the "License"); you may not use
that portion except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file. Changes made: the declarations are placed in the
`MathlibExt.Geometry.MostowRigidityWanted` namespace, and the theorem is proved.
-/
module

public import Mathlib
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Geometry.Hyperbolic.CausalEigenvector
import MathlibExt.Geometry.Hyperbolic.Isometry

/-!
# Mostow rigidity

Two discrete subgroups of `PO(n, 1)`, `n ≥ 3`, each admitting a measurable left fundamental domain
of finite Haar measure, that are isomorphic as groups are conjugate in `PO(n, 1)`, and every
isomorphism between them is a conjugation.

## Main results

* `MathlibExt.Geometry.MostowRigidityWanted.Geometry.MostowRigidity.PO`: the projective indefinite
  orthogonal group.
* `MathlibExt.Geometry.MostowRigidityWanted.Geometry.MostowRigidity.mostow_rigidity`: Mostow
  rigidity, algebraic form.

## Proof

The group acts on the hyperboloid and on the sphere of null directions. A fundamental domain of the
first lattice gives, for every `n - 1 < s ≤ n`, a family of probability measures on the sphere
equivariant for the isomorphism; its barycenter is an equivariant self-map of hyperbolic space whose
Jacobian is at most `(s / (n - 1)) ^ n`. The map is onto by Brouwer's theorem, because far out in
the quotient there are small unipotent elements whose centraliser forces their images to be
parabolic.
Hence the covolumes agree, the limit `s → n - 1` gives a map with Jacobian one, and equality in the
Jacobian inequality makes this map an isometry, which conjugates one lattice to the other.

## References

* https://en.wikipedia.org/wiki/Mostow_rigidity_theorem#Algebraic_form
* Riccardo Benedetti, Carlo Petronio. *Lectures on Hyperbolic Geometry*, Chapter C
  (proof of geometric form in compact case in 50 pages).
* Gopal Prasad, *Strong rigidity of ℚ-rank 1 lattices*, Invent. Math. 21 (1973), 255–286.
-/

@[expose] public section

namespace MathlibExt.Geometry.MostowRigidityWanted

namespace Geometry.MostowRigidity

universe u

variable (p q : Type u) (α : Type*)

set_option linter.dupNamespace false in
/-- Type synonym for `Matrix (p ⊕ q) (p ⊕ q) α` used to define the signature `(p, q)` `StarRing`
instance. -/
def MatrixSum : Type _ := Matrix (p ⊕ q) (p ⊕ q) α

variable [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Ring α]

set_option linter.dupNamespace false in
/-- Ring structure on `MatrixSum p q α` inherited from `Matrix (p ⊕ q) (p ⊕ q) α`. -/
instance : Ring (MatrixSum p q α) := inferInstanceAs (Ring (Matrix ..))

set_option linter.dupNamespace false in
variable {p q α} in
/-- Ring equivalence identifying `Matrix (p ⊕ q) (p ⊕ q) α` with `MatrixSum p q α`. -/
def MatrixSum.ofMatrix : Matrix (p ⊕ q) (p ⊕ q) α ≃+* MatrixSum p q α := .refl _

set_option linter.dupNamespace false in
variable {p q α} in
/-- Block-diagonal signature matrix `diag(1_p, -1_q)` on `p ⊕ q`. -/
def pmOneMat : Matrix (p ⊕ q) (p ⊕ q) α := .fromBlocks 1 0 0 (-1)

set_option linter.dupNamespace false in
/-- The signature matrix `pmOneMat` squares to the identity matrix. -/
theorem pmOneMat_mul_pmOneMat : pmOneMat * pmOneMat = (1 : Matrix (p ⊕ q) _ α) := by
  simp [pmOneMat, Matrix.fromBlocks_multiply]

open MatrixSum Matrix

section Star

variable [StarRing α]

set_option linter.dupNamespace false in
omit [Fintype p] [Fintype q] in
/-- The signature matrix `pmOneMat` is conjugate-transpose self-adjoint. -/
@[simp] theorem conjTranspose_pmOneMat : (pmOneMat : Matrix (p ⊕ q) _ α)ᴴ = pmOneMat := by
  simp_rw [pmOneMat, conjTranspose, fromBlocks_transpose, fromBlocks_map]
  simp [Matrix.map_neg]

set_option linter.dupNamespace false in
/-- `StarRing` structure on `MatrixSum p q α` given by `A ↦ J Aᴴ J`. -/
instance : StarRing (MatrixSum p q α) where
  star A := .ofMatrix (pmOneMat * (ofMatrix.symm A).conjTranspose * pmOneMat)
  star_involutive A := by
    simp [← mul_assoc pmOneMat, mul_assoc (ofMatrix.symm A), pmOneMat_mul_pmOneMat]
  star_mul A B := by
    conv_lhs => rw [map_mul _ A, conjTranspose_mul, ← mul_one _ᴴ, ← pmOneMat_mul_pmOneMat]
    simp [mul_assoc]
  star_add A B := by simp [add_mul, mul_add]

end Star

section Topology

variable [TopologicalSpace α]

set_option linter.dupNamespace false in
/-- Product topology on `MatrixSum p q α` inherited from `Matrix (p ⊕ q) (p ⊕ q) α`. -/
instance : TopologicalSpace (MatrixSum p q α) := inferInstanceAs (TopologicalSpace (Matrix ..))

set_option linter.dupNamespace false in
/-- `T1Space` instance on `MatrixSum p q α` from `T1Space α`. -/
instance [T1Space α] : T1Space (MatrixSum p q α) :=
  (inferInstance : T1Space (p ⊕ q → p ⊕ q → α))

set_option linter.dupNamespace false in
set_option linter.unusedFintypeInType false in
/-- `LocallyCompactSpace` instance on `MatrixSum p q α` from `LocallyCompactSpace α`. -/
instance [LocallyCompactSpace α] : LocallyCompactSpace (MatrixSum p q α) :=
  (inferInstance : LocallyCompactSpace (p ⊕ q → p ⊕ q → α))

set_option linter.dupNamespace false in
/-- Continuity of the canonical equivalence `MatrixSum.ofMatrix`. -/
@[fun_prop] theorem MatrixSum.continuous_ofMatrix : Continuous (@ofMatrix p q α _ _ _ _ _) :=
  continuous_id

set_option linter.dupNamespace false in
/-- Continuity of the inverse equivalence `MatrixSum.ofMatrix.symm`. -/
@[fun_prop] theorem MatrixSum.continuous_ofMatrix_symm : Continuous (@ofMatrix p q α ..).symm :=
  continuous_id

variable [IsTopologicalRing α]

set_option linter.dupNamespace false in
/-- `IsTopologicalRing` instance on `MatrixSum p q α`. -/
instance [Star α] [ContinuousStar α] : IsTopologicalRing (MatrixSum p q α) :=
  (inferInstance : IsTopologicalRing (Matrix (p ⊕ q) (p ⊕ q) α))

variable [StarRing α] [ContinuousStar α]

set_option linter.dupNamespace false in
/-- `ContinuousStar` instance on `MatrixSum p q α`. -/
instance : ContinuousStar (MatrixSum p q α) where
  continuous_star := by
    change Continuous fun A : MatrixSum p q α ↦ ofMatrix (pmOneMat * (ofMatrix.symm A)ᴴ * pmOneMat)
    fun_prop

private theorem MatrixSum.isClosed_unitary [T1Space α] :
    IsClosed (SetLike.coe <| unitary (MatrixSum p q α)) :=
  .inter (isClosed_singleton.preimage <| by fun_prop) (isClosed_singleton.preimage <| by fun_prop)

set_option linter.dupNamespace false in
/-- `LocallyCompactSpace` instance on the indefinite unitary group `unitary (MatrixSum p q α)`. -/
instance [T1Space α] [LocallyCompactSpace α] :
    LocallyCompactSpace (unitary (MatrixSum p q α)) :=
  (MatrixSum.isClosed_unitary ..).isClosedEmbedding_subtypeVal.locallyCompactSpace

end Topology

variable (p q : ℕ)

set_option linter.dupNamespace false in
/-- **Projective indefinite orthogonal group.** For natural numbers $p$ and $q$, let $J$ be the
diagonal $(p+q) \times (p+q)$ real matrix whose first $p$ diagonal entries are $1$ and whose last
$q$ are $-1$, and let $\mathrm{O}(p,q)$ be the group of real $(p+q) \times (p+q)$ matrices $A$
with $J A^{\mathsf{T}} J A = A J A^{\mathsf{T}} J = I$. The group $\mathrm{PO}(p,q)$ is the
quotient of $\mathrm{O}(p,q)$ by its center. -/
@[reducible]
def PO := unitary (MatrixSum (Fin p) (Fin q) ℝ) ⧸ Subgroup.center _

set_option linter.dupNamespace false in
/-- Borel measurable space on `PO p q`. -/
instance : MeasurableSpace (PO p q) := borel _
set_option linter.dupNamespace false in
/-- `BorelSpace` instance for `PO p q`. -/
instance : BorelSpace (PO p q) := ⟨rfl⟩

open MeasureTheory

set_option linter.dupNamespace false in
/-- Haar measure space on `PO p q`. -/
noncomputable instance : MeasureSpace (PO p q) := ⟨.haar⟩

end Geometry.MostowRigidity

end MathlibExt.Geometry.MostowRigidityWanted

end

noncomputable section Defs

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology

set_option maxSynthPendingDepth 3

namespace Mostow

variable {n : ℕ}

private abbrev Sph (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- null vector of a boundary point -/
private def nul (ξ : Sph n) : Minkowski n := (1, (ξ : EuclideanSpace ℝ (Fin n)))

private theorem nul_fst (ξ : Sph n) : (nul ξ).1 = 1 := rfl
private theorem nul_snd (ξ : Sph n) : (nul ξ).2 = ξ := rfl

private theorem nul_light (ξ : Sph n) : lorentzForm (nul ξ) (nul ξ) = 0 := by
  have h : ‖(ξ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [lorentzForm_self, nul_fst, nul_snd, h]; norm_num

private theorem isLightlike_nul (ξ : Sph n) : IsLightlike (nul ξ) := nul_light ξ

/-- `G` is a topological copy of the positive Lorentz group. -/
private structure LM (G : Type*) [Group G] [TopologicalSpace G] (n : ℕ) where
  ρ : G →* (Minkowski n →L[ℝ] Minkowski n)
  pos : ∀ g, IsPositiveLorentzMap (ρ g)
  inj : Function.Injective ρ
  surj : ∀ f : Minkowski n → Minkowski n, IsPositiveLorentzMap f → ∃ g, ⇑(ρ g) = f
  cont : Continuous ρ
  proper : ∀ R : ℝ, IsCompact {g | ‖ρ g‖ ≤ R}

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- action on the hyperboloid -/
private def LM.act (L : LM G n) (g : G) (x : Hyperboloid n) : Hyperboloid n :=
  Hyperboloid.restrict (L.pos g) x

private theorem LM.coe_act (L : LM G n) (g : G) (x : Hyperboloid n) :
    (L.act g x : Minkowski n) = L.ρ g x := rfl

private theorem LM.act_mul (L : LM G n) (g h : G) (x : Hyperboloid n) :
    L.act (g * h) x = L.act g (L.act h x) := by
  apply Hyperboloid.ext; simp [LM.coe_act]

private theorem LM.act_one (L : LM G n) (x : Hyperboloid n) : L.act 1 x = x := by
  apply Hyperboloid.ext; simp [LM.coe_act]

private theorem LM.dist_act (L : LM G n) (g : G) (x y : Hyperboloid n) :
    dist (L.act g x) (L.act g y) = dist x y :=
  (Hyperboloid.isometry_restrict (L.pos g)).dist_eq x y

private theorem LM.form (L : LM G n) (g : G) (x y : Minkowski n) :
    lorentzForm (L.ρ g x) (L.ρ g y) = lorentzForm x y := (L.pos g).1 x y

private theorem LM.rho_nul_pos (L : LM G n) (g : G) (ξ : Sph n) : 0 < (L.ρ g (nul ξ)).1 :=
  ((L.pos g).isLightlike_apply (isLightlike_nul ξ) (by rw [nul_fst]; norm_num)).2

private theorem LM.norm_rho_nul (L : LM G n) (g : G) (ξ : Sph n) :
    ‖(L.ρ g (nul ξ)).2‖ = (L.ρ g (nul ξ)).1 := by
  have h : IsLightlike (L.ρ g (nul ξ)) := by
    unfold IsLightlike; rw [L.form]; exact nul_light ξ
  rw [h.norm_snd, abs_of_pos (L.rho_nul_pos g ξ)]

/-- action on the boundary sphere -/
private def LM.bd (L : LM G n) (g : G) (ξ : Sph n) : Sph n :=
  ⟨(L.ρ g (nul ξ)).1⁻¹ • (L.ρ g (nul ξ)).2, by
    have h := L.rho_nul_pos g ξ
    simp only [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos h, L.norm_rho_nul]
    exact inv_mul_cancel₀ h.ne'⟩

private theorem LM.nul_bd (L : LM G n) (g : G) (ξ : Sph n) :
    nul (L.bd g ξ) = (L.ρ g (nul ξ)).1⁻¹ • L.ρ g (nul ξ) := by
  have h := L.rho_nul_pos g ξ
  refine Prod.ext ?_ rfl
  simp [nul_fst, h.ne']

/-- distance of `g⁻¹γg` from the identity -/
private def LM.size (L : LM G n) (γ g : G) : ℝ := ‖L.ρ (g⁻¹ * γ * g) - 1‖

/-- `b` fixes a null vector -/
private def LM.FixNull (L : LM G n) (b : G) : Prop := ∃ q : Sph n, L.ρ b (nul q) = nul q

private def LM.Unip (L : LM G n) (u : G) : Prop := IsNilpotent (L.ρ u - 1)

/-- `u` is a nontrivial horospherical translation at `q` -/
private def LM.Para (L : LM G n) (u : G) (q : Sph n) (c : ℝ) : Prop :=
  0 < c ∧ L.ρ u (nul q) = nul q ∧
    ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (L.ρ u z) =
      1 + c * (lorentzForm (z : Minkowski n) (nul q)) ^ 2

/-- lattice: discrete with a finite-measure fundamental domain -/
private structure Lat [MeasurableSpace G] (μ : Measure G) (Γ : Subgroup G) (D : Set G) : Prop where
  disc : IsDiscrete (Γ : Set G)
  fund : IsFundamentalDomain Γ D μ
  fin : μ D ≠ ⊤

/-- `m` is balanced at `y` -/
private def Bal (m : Measure (Sph n)) (y : Hyperboloid n) : Prop :=
  ∫ ξ, (-lorentzForm (y : Minkowski n) (nul ξ))⁻¹ • nul ξ ∂m = (y : Minkowski n)

/-- future cone -/
private def Cone (n : ℕ) : Set (Minkowski n) := {y | IsFutureTimelike y}

/-- radial projection of the cone to the hyperboloid -/
private def nrm (y : Minkowski n) (h : IsFutureTimelike y) : Hyperboloid n :=
  ⟨(timeNorm y)⁻¹ • y, by
    have hpos := h.1.timeNorm_pos
    have hsq := h.1.timeNorm_sq
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linarith, (h.smul (inv_pos.mpr h.1.timeNorm_pos)).2⟩

open Classical in
/-- positively homogeneous degree-one extension of a self-map of the hyperboloid (zero off the
future timelike cone) -/
private def hat (F : Hyperboloid n → Hyperboloid n) (y : Minkowski n) : Minkowski n :=
  if h : IsFutureTimelike y then timeNorm y • (F (nrm y h) : Minkowski n) else 0

/-- equivariant family of probability measures with Fisher constant `s` -/
private structure Adm (L : LM G n) {Γ Λ : Subgroup G} (f : Γ ≃* Λ) (s : ℝ)
    (σ : Hyperboloid n → Measure (Sph n)) : Prop where
  prob : ∀ x, IsProbabilityMeasure (σ x)
  equi : ∀ (γ : Γ) x, σ (L.act γ x) = (σ x).map (L.bd (f γ))
  harn : ∀ x x' E, σ x' E ≤ ENNReal.ofReal (Real.exp (s * dist x x')) * σ x E
  smooth : ∃ T : Minkowski n → (C(Sph n, ℝ) →L[ℝ] ℝ), ContDiffOn ℝ 1 T (Cone n) ∧
    (∀ (x : Hyperboloid n) ψ, T x ψ = ∫ ξ, ψ ξ ∂(σ x)) ∧
    (∀ y ∈ Cone n, ∀ t : ℝ, 0 < t → T (t • y) = T y) ∧
    ∀ (x : Hyperboloid n) (u : Minkowski n), lorentzForm (x : Minkowski n) u = 0 →
    ∀ ψ : C(Sph n, ℝ),
      (fderiv ℝ T x u ψ) ^ 2 ≤ s ^ 2 / n * lorentzForm u u * ∫ ξ, ψ ξ ^ 2 ∂(σ x)

/-- for `R > 0`, compact convex subset of the future timelike cone exhausting it as `R → ∞` -/
private def ConeK (n : ℕ) (R : ℝ) : Set (Minkowski n) := {y | ‖y‖ ≤ R ∧ ‖y.2‖ + R⁻¹ ≤ y.1}

/-- the family is given by a functional with locally Lipschitz derivative, with bounds `B` -/
private def Reg (σ : Hyperboloid n → Measure (Sph n)) (s : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ T : Minkowski n → (C(Sph n, ℝ) →L[ℝ] ℝ), ContDiffOn ℝ 1 T (Cone n) ∧
    (∀ (x : Hyperboloid n) ψ, T x ψ = ∫ ξ, ψ ξ ∂(σ x)) ∧
    (∀ y ∈ Cone n, ∀ t : ℝ, 0 < t → T (t • y) = T y) ∧
    (∀ (x : Hyperboloid n) (u : Minkowski n), lorentzForm (x : Minkowski n) u = 0 →
      ∀ ψ : C(Sph n, ℝ),
      (fderiv ℝ T x u ψ) ^ 2 ≤ s ^ 2 / n * lorentzForm u u * ∫ ξ, ψ ξ ^ 2 ∂(σ x)) ∧
    ∀ R : ℝ, 0 < R → (∀ y ∈ ConeK n R, ‖fderiv ℝ T y‖ ≤ B R) ∧
      ∀ y ∈ ConeK n R, ∀ y' ∈ ConeK n R, ‖fderiv ℝ T y - fderiv ℝ T y'‖ ≤ B R * ‖y - y'‖

end Mostow

end Defs

noncomputable section PartB

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

omit [T2Space G] in
private theorem B1_right_inv {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D) :
    μ.IsMulRightInvariant := by
  have : DiscreteTopology Γ := h.disc.to_subtype
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  refine ⟨fun a => ?_⟩
  have hD : IsFundamentalDomain Γ ((· * a) ⁻¹' D) μ :=
    h.fund.preimage_of_equiv (quasiMeasurePreserving_mul_right μ a) (e := id) Function.bijective_id
      (fun g x => by simp [Subgroup.smul_def, mul_assoc])
  have h1 : μ ((· * a) ⁻¹' D) = μ D := hD.measure_eq h.fund
  have h2 : (μ.map (· * a)) D = μ ((· * a) ⁻¹' D) :=
    (Homeomorph.mulRight a).toMeasurableEquiv.map_apply D
  have h3 := Measure.isMulLeftInvariant_eq_smul (μ.map (· * a)) μ
  have h0 : μ D ≠ 0 := h.fund.measure_ne_zero (NeZero.ne μ)
  have h4 : (Measure.haarScalarFactor (μ.map (· * a)) μ : ENNReal) * μ D = 1 * μ D := by
    have h7 := congrArg (fun m : Measure G => m D) h3
    rw [one_mul]
    exact h7.symm.trans (h2.trans h1)
  have h5 := (ENNReal.mul_left_inj h0 h.fin).1 h4
  have h6 : Measure.haarScalarFactor (μ.map (· * a)) μ = 1 := by exact_mod_cast h5
  rw [h3, h6, one_smul]

private def PB_p (y : Minkowski n) : Minkowski n := (timeNorm y)⁻¹ • y
private def PB_B (n : ℕ) : Set (Minkowski n) := {y | IsFutureTimelike y ∧ timeNorm y < 1}
private def PB_m (n : ℕ) : Measure (Minkowski n) := (volume.restrict (PB_B n)).map PB_p
private def PB_H (n : ℕ) : Set (Minkowski n) := {z | lorentzForm z z = -1 ∧ 0 < z.1}

private theorem PB_c0 : Continuous fun y : Minkowski n => lorentzForm y y := by
  simp only [lorentzForm_self]; fun_prop
private theorem PB_c1 : Continuous fun y : Minkowski n => timeNorm y := by
  unfold timeNorm; exact (PB_c0.neg).sqrt
private theorem PB_Bm : MeasurableSet (PB_B n) := by
  have t1 : IsOpen {y : Minkowski n | lorentzForm y y < 0} := isOpen_lt PB_c0 continuous_const
  have t2 : IsOpen {y : Minkowski n | 0 < y.1} := isOpen_lt continuous_const continuous_fst
  have t3 : IsOpen {y : Minkowski n | timeNorm y < 1} := isOpen_lt PB_c1 continuous_const
  exact ((t1.inter t2).inter t3).measurableSet
private theorem PB_pm : Measurable (PB_p (n := n)) :=
  PB_c1.measurable.inv.smul measurable_id
private theorem PB_Hm : MeasurableSet (PB_H n) := by
  have t1 : IsClosed {y : Minkowski n | lorentzForm y y = -1} := isClosed_eq PB_c0 continuous_const
  have t2 : IsOpen {y : Minkowski n | 0 < y.1} := isOpen_lt continuous_const continuous_fst
  exact t1.measurableSet.inter t2.measurableSet

private instance PB_haar : (volume : Measure (Minkowski n)).IsAddHaarMeasure :=
  inferInstanceAs
    ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).IsAddHaarMeasure

private instance PB_sf : SFinite (PB_m n) := by unfold PB_m; infer_instance

private theorem PB_p_mem {y : Minkowski n} (hy : IsFutureTimelike y) : PB_p y ∈ PB_H n :=
  (nrm y hy).2

private theorem PB_aeH : ∀ᵐ z ∂(PB_m n), z ∈ PB_H n := by
  unfold PB_m
  refine (ae_map_iff (p := fun z => z ∈ PB_H n) PB_pm.aemeasurable PB_Hm).2 ?_
  exact (ae_restrict_iff' PB_Bm).2 (Eventually.of_forall fun y hy => PB_p_mem hy.1)

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] in
private theorem PB_inv_apply [TopologicalSpace G] (L : LM G n) (g : G) (x : Minkowski n) :
    L.ρ g⁻¹ (L.ρ g x) = x := by
  have : (L.ρ g⁻¹ * L.ρ g) x = x := by rw [← map_mul]; simp
  exact this

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] in
private theorem PB_apply_inv [TopologicalSpace G] (L : LM G n) (g : G) (x : Minkowski n) :
    L.ρ g (L.ρ g⁻¹ x) = x := by
  have : (L.ρ g * L.ρ g⁻¹) x = x := by rw [← map_mul]; simp
  exact this

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PB_det (g : G) : |LinearMap.det (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n)| = 1 := by
  classical
  set f : Minkowski n →ₗ[ℝ] Minkowski n := (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n) with hf
  let b := Module.finBasis ℝ (Minkowski n)
  have h1 : (lorentzForm : LinearMap.BilinForm ℝ (Minkowski n)).comp f f = lorentzForm := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact L.form g x y
  have h2 :=
    LinearMap.BilinForm.toMatrix_comp b b (lorentzForm : LinearMap.BilinForm ℝ (Minkowski n)) f f
  rw [h1] at h2
  have h3 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1
    (nondegenerate_lorentzForm (n := n))
  have h4 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at h4
  have h5 : LinearMap.det f ^ 2 = 1 := by
    apply mul_right_cancel₀ h3
    linear_combination -h4
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h5, one_pow]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PB_vp (g : G) :
    MeasurePreserving (L.ρ g) (volume : Measure (Minkowski n)) volume := by
  have hd := PB_det L g
  refine ⟨(L.ρ g).continuous.measurable, ?_⟩
  have h0 : LinearMap.det (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n) ≠ 0 := by
    intro h; rw [h] at hd; simp at hd
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Minkowski n)) h0
  rw [abs_inv, hd, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PB_tn (g : G) (y : Minkowski n) : timeNorm (L.ρ g y) = timeNorm y := by
  unfold timeNorm; rw [L.form]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PB_pre (g : G) : (L.ρ g) ⁻¹' (PB_B n) = PB_B n := by
  ext y
  simp only [PB_B, mem_preimage, mem_ofPred_eq, PB_tn]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => (L.pos g).2 _ h⟩
  have := (L.pos g⁻¹).2 _ h
  rwa [PB_inv_apply] at this

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PB_minv (g : G) : (PB_m n).map (L.ρ g) = PB_m n := by
  have hm : Measurable (L.ρ g) := (L.ρ g).continuous.measurable
  have h1 := ((PB_vp L g).restrict_preimage (PB_Bm (n := n))).map_eq
  rw [PB_pre] at h1
  unfold PB_m
  rw [Measure.map_map hm PB_pm]
  conv_rhs => rw [← h1, Measure.map_map PB_pm hm]
  congr 1
  funext y
  simp [PB_p, PB_tn]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PB_trans {z : Minkowski n} (hz : z ∈ PB_H n) :
    ∃ h : G, L.ρ h (Hyperboloid.origin n) = z := by
  obtain ⟨g, hg, hz'⟩ := Hyperboloid.exists_mem_positiveLorentzGroup_apply_eq
    (Hyperboloid.origin n) ⟨z, hz⟩
  obtain ⟨h, hh⟩ := L.surj _ hg
  exact ⟨h, by rw [hh]; exact hz'⟩

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PB_joint : Continuous fun q : G × Minkowski n => L.ρ q.1 q.2 :=
  (L.cont.comp continuous_fst).clm_apply continuous_snd

omit [T2Space G] in
private theorem PB_swap [μ.IsMulRightInvariant] {A E : Set (Minkowski n)} (hA : MeasurableSet A)
    (hE : MeasurableSet E) :
    PB_m n A * μ {g | L.ρ g (Hyperboloid.origin n) ∈ E} =
      PB_m n E * μ {g | L.ρ g⁻¹ (Hyperboloid.origin n) ∈ A} := by
  have hj := (PB_joint L).measurable
  have hj' : Measurable fun q : G × Minkowski n => L.ρ q.1⁻¹ q.2 :=
    ((PB_joint L).comp (continuous_fst.inv.prodMk continuous_snd)).measurable
  have key1 : ∫⁻ g, ∫⁻ z, A.indicator 1 z * E.indicator 1 (L.ρ g z) ∂(PB_m n) ∂μ =
      PB_m n A * μ {g | L.ρ g (Hyperboloid.origin n) ∈ E} := by
    rw [lintegral_lintegral_swap (((measurable_one.indicator hA).comp measurable_snd).mul
      ((measurable_one.indicator hE).comp hj)).aemeasurable]
    have : ∀ᵐ z ∂(PB_m n), ∫⁻ g, A.indicator 1 z * E.indicator 1 (L.ρ g z) ∂μ =
        A.indicator 1 z * μ {g | L.ρ g (Hyperboloid.origin n) ∈ E} := by
      filter_upwards [PB_aeH] with z hz
      obtain ⟨h, rfl⟩ := PB_trans L hz
      have hmz : Measurable fun g : G => L.ρ g (L.ρ h (Hyperboloid.origin n)) :=
        hj.comp (measurable_id.prodMk measurable_const)
      have hmo : Measurable fun g : G => L.ρ g (Hyperboloid.origin n) :=
        hj.comp (measurable_id.prodMk measurable_const)
      have hq : Measurable fun g : G => E.indicator (1 : Minkowski n → ENNReal)
          (L.ρ g (L.ρ h (Hyperboloid.origin n))) := (measurable_one.indicator hE).comp hmz
      rw [lintegral_const_mul _ hq]
      congr 1
      have e := lintegral_mul_right_eq_self (μ := μ)
        (fun g => E.indicator (1 : Minkowski n → ENNReal) (L.ρ g (Hyperboloid.origin n))) h
      simp only [map_mul] at e
      refine Eq.trans e ?_
      exact lintegral_indicator_one (μ := μ) (hmo hE)
    rw [lintegral_congr_ae this, lintegral_mul_const _ (measurable_one.indicator hA),
      lintegral_indicator_one hA]
  have key2 : ∫⁻ g, ∫⁻ z, A.indicator 1 z * E.indicator 1 (L.ρ g z) ∂(PB_m n) ∂μ =
      PB_m n E * μ {g | L.ρ g⁻¹ (Hyperboloid.origin n) ∈ A} := by
    have e0 : ∀ g : G, ∫⁻ z, A.indicator 1 z * E.indicator 1 (L.ρ g z) ∂(PB_m n) =
        ∫⁻ z, A.indicator 1 (L.ρ g⁻¹ z) * E.indicator 1 z ∂(PB_m n) := by
      intro g
      conv_rhs => rw [← PB_minv L g]
      have hq : Measurable fun z => A.indicator (1 : Minkowski n → ENNReal) (L.ρ g⁻¹ z) *
          E.indicator 1 z := ((measurable_one.indicator hA).comp
        (L.ρ g⁻¹).continuous.measurable).mul (measurable_one.indicator hE)
      rw [lintegral_map hq (L.ρ g).continuous.measurable]
      simp only [PB_inv_apply]
    simp_rw [e0]
    rw [lintegral_lintegral_swap (((measurable_one.indicator hA).comp hj').mul
      ((measurable_one.indicator hE).comp measurable_snd)).aemeasurable]
    have : ∀ᵐ z ∂(PB_m n), ∫⁻ g, A.indicator 1 (L.ρ g⁻¹ z) * E.indicator 1 z ∂μ =
        E.indicator 1 z * μ {g | L.ρ g⁻¹ (Hyperboloid.origin n) ∈ A} := by
      filter_upwards [PB_aeH] with z hz
      obtain ⟨h, rfl⟩ := PB_trans L hz
      have hmz : Measurable fun g : G => L.ρ g⁻¹ (L.ρ h (Hyperboloid.origin n)) :=
        hj'.comp (measurable_id.prodMk measurable_const)
      have hmo : Measurable fun g : G => L.ρ g⁻¹ (Hyperboloid.origin n) :=
        hj'.comp (measurable_id.prodMk measurable_const)
      have hq : Measurable fun g : G => A.indicator (1 : Minkowski n → ENNReal)
          (L.ρ g⁻¹ (L.ρ h (Hyperboloid.origin n))) := (measurable_one.indicator hA).comp hmz
      rw [lintegral_mul_const _ hq, mul_comm]
      congr 1
      have e := lintegral_mul_left_eq_self (μ := μ)
        (fun g => A.indicator (1 : Minkowski n → ENNReal) (L.ρ g⁻¹ (Hyperboloid.origin n))) h⁻¹
      simp only [mul_inv_rev, inv_inv, map_mul] at e
      refine Eq.trans e ?_
      exact lintegral_indicator_one (μ := μ) (hmo hA)
    rw [lintegral_congr_ae this, lintegral_mul_const _ (measurable_one.indicator hE),
      lintegral_indicator_one hE]
  rw [← key1, key2]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PB_norm (g : G) : ‖L.ρ g‖ ≤ 14 * ‖L.ρ g⁻¹ (Hyperboloid.origin n)‖ := by
  set o : Minkowski n := (Hyperboloid.origin n : Minkowski n) with ho
  have ho' : o = (1, 0) := Hyperboloid.coe_origin
  set x := L.ρ g⁻¹ o with hx
  have hform : ∀ v, lorentzForm o v = - v.1 := by intro v; rw [ho', lorentzForm_apply]; simp
  have hadj : ∀ v, lorentzForm o (L.ρ g v) = lorentzForm x v := by
    intro v
    rw [← L.form g⁻¹ o (L.ρ g v), PB_inv_apply]
  have key : ∀ u : Minkowski n, IsFutureTimelike u → ‖L.ρ g u‖ ≤ 2 * ‖x‖ * ‖u‖ := by
    intro u hu
    have h1 := (isFutureTimelike_iff _).1 ((L.pos g).2 _ hu)
    have h2 := ((L.pos g).2 _ hu).2
    have h3 : (L.ρ g u).1 = -(inner ℝ x.2 u.2 - x.1 * u.1) := by
      rw [← lorentzForm_apply, ← hadj, hform, neg_neg]
    have h4 : |inner ℝ x.2 u.2| ≤ ‖x‖ * ‖u‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_snd_le x) (norm_snd_le u) (norm_nonneg _) (norm_nonneg _))
    have h5 : |x.1 * u.1| ≤ ‖x‖ * ‖u‖ := by
      rw [abs_mul]
      exact mul_le_mul (norm_fst_le x) (norm_fst_le u) (abs_nonneg _) (norm_nonneg _)
    have h6 : (L.ρ g u).1 ≤ 2 * ‖x‖ * ‖u‖ := by
      rw [h3]; linarith [(abs_le.1 h4).1, (abs_le.1 h5).2]
    rw [Prod.norm_def]
    refine max_le ?_ (h1.le.trans h6)
    rw [Real.norm_eq_abs, abs_of_pos h2]; exact h6
  have hon : ‖o‖ = 1 := by rw [ho', Prod.norm_def]; simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hof : IsFutureTimelike o := Hyperboloid.isFutureTimelike _
  have hu : IsFutureTimelike (v + (3 * ‖v‖) • o) := by
    rw [isFutureTimelike_iff, ho']
    have a1 := norm_snd_le v
    have a2 := norm_fst_le v
    rw [Real.norm_eq_abs] at a2
    have a3 := (abs_le.1 a2).1
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul, mul_one]
    linarith
  have k1 := key _ hu
  have k2 := key _ hof
  have hun : ‖v + (3 * ‖v‖) • o‖ ≤ 4 * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hon, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hve : L.ρ g v = L.ρ g (v + (3 * ‖v‖) • o) - (3 * ‖v‖) • L.ρ g o := by simp
  rw [hve]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * ‖v‖)]
  rw [hon] at k2
  have k3 : 2 * ‖x‖ * ‖v + (3 * ‖v‖) • o‖ ≤ 2 * ‖x‖ * (4 * ‖v‖) := by gcongr
  have k4 : 3 * ‖v‖ * ‖L.ρ g o‖ ≤ 3 * ‖v‖ * (2 * ‖x‖ * 1) := by gcongr
  nlinarith [norm_nonneg x]

private theorem PB_ineq (n : ℕ) {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (h : b ^ 2 = a ^ 2 - 1) :
    a ^ n - b ^ n ≤ n * a ^ n / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hba : b ≤ a := by nlinarith
  have hx : (a - b) / a ≤ 1 / a ^ 2 := by
    rw [div_le_div_iff₀ ha0 (by positivity)]
    have : (a - b) * (a + b) = 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hba) hb]
  have h1 := one_add_mul_le_pow (a := (b / a - 1)) (by have := div_nonneg hb ha0.le; linarith) n
  have h2 : (1 + (b / a - 1)) ^ n = b ^ n / a ^ n := by rw [← div_pow]; congr 1; ring
  rw [h2] at h1
  have h3 : b / a - 1 = -((a - b) / a) := by field_simp; ring
  rw [h3] at h1
  have hp : 0 < a ^ n := by positivity
  have h4 : 1 - n * (1 / a ^ 2) ≤ b ^ n / a ^ n := by
    have := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)
    linarith
  rw [le_div_iff₀ hp] at h4
  have : (1 - n * (1 / a ^ 2)) * a ^ n = a ^ n - n * a ^ n / a ^ 2 := by ring
  linarith

private theorem PB_shell {a : ℝ} (ha : 1 < a) :
    volume {w : EuclideanSpace ℝ (Fin n) | a ^ 2 - 1 < ‖w‖ ^ 2 ∧ ‖w‖ < a} ≤
      ENNReal.ofReal (n * a ^ n / a ^ 2) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ a ^ 2 - 1 := by nlinarith
  set b := √(a ^ 2 - 1) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = a ^ 2 - 1 := Real.sq_sqrt h0
  have hba : b ≤ a := by nlinarith
  have hsub : {w : EuclideanSpace ℝ (Fin n) | a ^ 2 - 1 < ‖w‖ ^ 2 ∧ ‖w‖ < a} ⊆
      Metric.closedBall 0 a \ Metric.closedBall 0 b := by
    rintro w ⟨h1, h2⟩
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le]
    refine ⟨h2.le, ?_⟩
    rw [← hb2] at h1
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1
  refine (measure_mono hsub).trans ?_
  rw [measure_sdiff (Metric.closedBall_subset_closedBall hba)
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
    (isCompact_closedBall _ _).measure_lt_top.ne,
    Measure.addHaar_closedBall _ _ ha0.le, Measure.addHaar_closedBall _ _ hb0,
    ← ENNReal.sub_mul (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne),
    ← ENNReal.ofReal_sub _ (by positivity)]
  gcongr
  simpa using PB_ineq n ha hb0 hb2

private theorem PB_fin {s : ℝ} (hs : (n : ℝ) - 1 < s) (hs0 : 0 < s) :
    ∫⁻ y in PB_B n, ENNReal.ofReal ((PB_p y).1 ^ (-s)) < ⊤ := by
  set S : Set (Minkowski n) := {y | 1 < y.1 ∧ y.1 ^ 2 - 1 < ‖y.2‖ ^ 2 ∧ ‖y.2‖ < y.1} with hS
  set Q : Set (Minkowski n) := Ioc (0:ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 with hQ
  have hSm : MeasurableSet S := by
    have c1 : Measurable fun y : Minkowski n => y.1 := measurable_fst
    have c2 : Measurable fun y : Minkowski n => ‖y.2‖ := measurable_snd.norm
    have t1 : MeasurableSet {y : Minkowski n | 1 < y.1} := measurableSet_lt measurable_const c1
    have t2 : MeasurableSet {y : Minkowski n | y.1 ^ 2 - 1 < ‖y.2‖ ^ 2} :=
      measurableSet_lt ((c1.pow_const 2).sub_const 1) (c2.pow_const 2)
    have t3 : MeasurableSet {y : Minkowski n | ‖y.2‖ < y.1} := measurableSet_lt c2 c1
    exact t1.inter (t2.inter t3)
  have hQm : MeasurableSet Q := measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have hbd : ∀ y ∈ PB_B n, ENNReal.ofReal ((PB_p y).1 ^ (-s)) ≤
      Q.indicator (fun _ => 1) y + S.indicator (fun y => ENNReal.ofReal (y.1 ^ (-s))) y := by
    rintro y ⟨hy, hy1⟩
    have hp := hy.1.timeNorm_pos
    have hsq := hy.1.timeNorm_sq
    have hy0 := hy.2
    have hlt := (isFutureTimelike_iff _).mp hy
    rw [lorentzForm_self] at hsq
    have e : (PB_p y).1 = (timeNorm y)⁻¹ * y.1 := rfl
    have hinv : 1 < (timeNorm y)⁻¹ := (one_lt_inv₀ hp).2 hy1
    have hn := norm_nonneg y.2
    by_cases h1 : y.1 ≤ 1
    · have hyQ : y ∈ Q := ⟨⟨hy0, h1⟩, by simpa using lt_of_lt_of_le hlt h1⟩
      rw [indicator_of_mem hyQ]
      refine le_trans ?_ (le_add_right le_rfl)
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_one_of_one_le_of_nonpos _ (by linarith)
      rw [e, inv_mul_eq_div, one_le_div hp]
      nlinarith
    · push Not at h1
      have hyS : y ∈ S := ⟨h1, by nlinarith, hlt⟩
      rw [indicator_of_mem hyS]
      refine le_trans ?_ (le_add_left le_rfl)
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_nonpos hy0 _ (by linarith)
      rw [e]; nlinarith
  have hg : Measurable fun y : Minkowski n => ENNReal.ofReal (y.1 ^ (-s)) :=
    (measurable_fst.pow_const _).ennreal_ofReal
  calc _ ≤ ∫⁻ y in PB_B n, (Q.indicator (fun _ => 1) y +
        S.indicator (fun y => ENNReal.ofReal (y.1 ^ (-s))) y) := setLIntegral_mono' PB_Bm hbd
    _ ≤ ∫⁻ y : Minkowski n, (Q.indicator (fun _ => 1) y +
        S.indicator (fun y => ENNReal.ofReal (y.1 ^ (-s))) y) := setLIntegral_le_lintegral _ _
    _ = volume Q + ∫⁻ y : Minkowski n, S.indicator (fun y => ENNReal.ofReal (y.1 ^ (-s))) y := by
        rw [lintegral_add_left (measurable_const.indicator hQm), lintegral_indicator_const hQm,
          one_mul]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
        · rw [hQ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top (by simp) Metric.isBounded_ball.measure_lt_top
        · rw [Measure.volume_eq_prod, lintegral_prod _ (hg.indicator hSm).aemeasurable]
          have hle : ∀ a : ℝ, ∫⁻ w : EuclideanSpace ℝ (Fin n),
              S.indicator (fun y => ENNReal.ofReal (y.1 ^ (-s))) (a, w) ≤
              (Ioi (1:ℝ)).indicator (fun a => ENNReal.ofReal (n * a ^ ((n:ℝ) - 2 - s)) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) a := by
            intro a
            by_cases ha : 1 < a
            · rw [indicator_of_mem (mem_Ioi.2 ha)]
              set T : Set (EuclideanSpace ℝ (Fin n)) :=
                {w | a ^ 2 - 1 < ‖w‖ ^ 2 ∧ ‖w‖ < a} with hT
              have e1 : (fun w : EuclideanSpace ℝ (Fin n) =>
                  S.indicator (fun y => ENNReal.ofReal (y.1 ^ (-s))) (a, w)) =
                  T.indicator (fun _ => ENNReal.ofReal (a ^ (-s))) := by
                funext w
                have hST : (a, w) ∈ S ↔ w ∈ T := ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
                by_cases hw : w ∈ T
                · rw [indicator_of_mem hw, indicator_of_mem (hST.2 hw)]
                · rw [indicator_of_notMem hw, indicator_of_notMem (fun h => hw (hST.1 h))]
              rw [e1]
              refine (lintegral_indicator_const_le _ _).trans ?_
              refine (mul_le_mul_right (PB_shell ha) _).trans ?_
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              have ha0 : 0 < a := by linarith
              rw [show (n:ℝ) - 2 - s = -s + n - 2 by ring, Real.rpow_sub ha0, Real.rpow_add ha0,
                Real.rpow_natCast, Real.rpow_ofNat]
              apply le_of_eq; ring
            · rw [indicator_of_notMem (by simpa using ha)]
              refine le_of_eq ?_
              rw [← lintegral_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))]
              congr 1; funext w
              exact indicator_of_notMem (show (a, w) ∉ S from fun h => ha h.1) _
          refine (lintegral_mono hle).trans_lt ?_
          rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const' _ _
            Metric.isBounded_ball.measure_lt_top.ne]
          refine ENNReal.mul_lt_top ?_ Metric.isBounded_ball.measure_lt_top
          have hi : IntegrableOn (fun a : ℝ => n * a ^ ((n:ℝ) - 2 - s)) (Ioi 1) :=
            (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
          exact hi.lintegral_lt_top

private theorem PB_mA_top : PB_m n (Metric.ball 0 2) ≠ ⊤ := by
  unfold PB_m
  rw [Measure.map_apply PB_pm Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply (PB_pm Metric.isOpen_ball.measurableSet)]
  refine ((measure_mono ?_).trans_lt
    (Metric.isBounded_ball (x := (0 : Minkowski n)) (r := 2)).measure_lt_top).ne
  rintro y ⟨h1, h2, h3⟩
  have hp := h2.1.timeNorm_pos
  simp only [mem_preimage, PB_p, Metric.mem_ball, dist_zero_right, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_of_pos hp] at h1 ⊢
  rw [inv_mul_lt_iff₀ hp] at h1
  linarith

private theorem PB_mA_ne : PB_m n (Metric.ball 0 2) ≠ 0 := by
  unfold PB_m
  rw [Measure.map_apply PB_pm Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply (PB_pm Metric.isOpen_ball.measurableSet)]
  have hU : IsOpen (Ioo (1/2 : ℝ) (3/4) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1/4)) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  have hne : (Ioo (1/2 : ℝ) (3/4) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1/4)).Nonempty :=
    ⟨(5/8, 0), by constructor <;> norm_num⟩
  refine ((hU.measure_pos (volume : Measure (Minkowski n)) hne).trans_le (measure_mono ?_)).ne'
  rintro ⟨a, w⟩ ⟨⟨h1, h2⟩, h3⟩
  simp only [Metric.mem_ball, dist_zero_right] at h1 h2 h3
  have hw := norm_nonneg w
  have hf : IsFutureTimelike ((a, w) : Minkowski n) := by
    rw [isFutureTimelike_iff]; dsimp only; linarith
  have hp := hf.1.timeNorm_pos
  have hsq := hf.1.timeNorm_sq
  rw [lorentzForm_self] at hsq
  dsimp only at hsq
  refine ⟨?_, hf, ?_⟩
  · simp only [mem_preimage, PB_p, Metric.mem_ball, dist_zero_right, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hp]
    rw [inv_mul_lt_iff₀ hp, Prod.norm_def]
    have : a < timeNorm ((a, w) : Minkowski n) * 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, hsq]; nlinarith
    refine max_lt ?_ ?_
    · dsimp only; rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; exact this
    · dsimp only; linarith
  · refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [hsq]; nlinarith

private theorem PB_norm_o : ‖(Hyperboloid.origin n : Minkowski n)‖ = 1 := by
  rw [Hyperboloid.coe_origin, Prod.norm_def]; simp

omit [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
private theorem PB_c_ne : μ {g | L.ρ g⁻¹ (Hyperboloid.origin n) ∈ Metric.ball 0 2} ≠ 0 := by
  have hc : Continuous fun g : G => L.ρ g⁻¹ (Hyperboloid.origin n) :=
    (L.cont.comp continuous_inv).clm_apply continuous_const
  refine ((Metric.isOpen_ball.preimage hc).measure_pos μ ⟨1, ?_⟩).ne'
  simp

omit [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] in
private theorem PB_c_top : μ {g | L.ρ g⁻¹ (Hyperboloid.origin n) ∈ Metric.ball 0 2} ≠ ⊤ := by
  refine ((measure_mono ?_).trans_lt (L.proper 28).measure_lt_top).ne
  intro g hg
  have h1 := PB_norm L g
  simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at hg ⊢
  linarith

omit [T2Space G] in
/-- for right-invariant Haar measure `μ`, the orbit pushforward is a finite nonzero multiple of
the hyperboloid measure -/
private theorem PB_main [μ.IsMulRightInvariant] : ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
    μ.map (fun g => L.ρ g (Hyperboloid.origin n)) = c • PB_m n := by
  have hmo : Measurable fun g : G => L.ρ g (Hyperboloid.origin n) :=
    (PB_joint L).measurable.comp (measurable_id.prodMk measurable_const)
  refine ⟨μ {g | L.ρ g⁻¹ (Hyperboloid.origin n) ∈ Metric.ball 0 2} / PB_m n (Metric.ball 0 2),
    ENNReal.div_ne_zero.2 ⟨PB_c_ne μ L, PB_mA_top⟩, ENNReal.div_ne_top (PB_c_top μ L) PB_mA_ne, ?_⟩
  ext E hE
  rw [Measure.map_apply hmo hE, smul_apply, smul_eq_mul]
  have h := PB_swap μ L (Metric.isOpen_ball (x := (0 : Minkowski n)) (ε := 2)).measurableSet hE
  refine (ENNReal.mul_right_inj (PB_mA_ne (n := n)) (PB_mA_top (n := n))).1 ?_
  refine h.trans ?_
  rw [← mul_assoc, ENNReal.mul_div_cancel PB_mA_ne PB_mA_top, mul_comm]

/-- an auxiliary invariant measure: cone measure -/
private def vol (n : ℕ) (E : Set (Hyperboloid n)) : ENNReal :=
  volume {y : Minkowski n | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ z ∈ E, y = t • (z : Minkowski n)}

private theorem PB_vol {E : Set (Hyperboloid n)}
    (hE : MeasurableSet ((↑) '' E : Set (Minkowski n))) :
    PB_m n ((↑) '' E) = vol n E := by
  unfold PB_m vol
  rw [Measure.map_apply PB_pm hE, Measure.restrict_apply (PB_pm hE)]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨z, hz, hzy⟩, h2, h3⟩
    have hp := h2.1.timeNorm_pos
    refine ⟨timeNorm y, hp, h3, z, hz, ?_⟩
    rw [hzy, PB_p, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  · rintro ⟨t, ht0, ht1, z, hz, rfl⟩
    have htn : timeNorm (t • (z : Minkowski n)) = t := by
      unfold timeNorm
      rw [map_smul, map_smul, LinearMap.smul_apply, Hyperboloid.lorentzForm_self_eq_neg_one]
      simp only [smul_eq_mul]
      rw [show -(t * (t * -1)) = t ^ 2 by ring, Real.sqrt_sq ht0.le]
    refine ⟨⟨z, hz, ?_⟩, z.isFutureTimelike.smul ht0, by rw [htn]; exact ht1⟩
    rw [PB_p, htn, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]

omit [T2Space G] in
private theorem B2_push [μ.IsMulRightInvariant] : ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ E : Set (Hyperboloid n), MeasurableSet ((↑) '' E : Set (Minkowski n)) →
      μ {g | L.act g (Hyperboloid.origin n) ∈ E} = c * vol n E := by
  obtain ⟨c, h0, h1, h⟩ := PB_main μ L
  refine ⟨c, h0, h1, fun E hE => ?_⟩
  have hmo : Measurable fun g : G => L.ρ g (Hyperboloid.origin n) :=
    (PB_joint L).measurable.comp (measurable_id.prodMk measurable_const)
  have h2 := congrArg (fun m : Measure (Minkowski n) => m ((↑) '' E)) h
  simp only [smul_apply, smul_eq_mul] at h2
  rw [Measure.map_apply hmo hE, PB_vol hE] at h2
  rw [← h2]
  congr 1
  ext g
  constructor
  · intro hg; exact ⟨_, hg, rfl⟩
  · rintro ⟨z, hz, hzg⟩
    have : z = L.act g (Hyperboloid.origin n) := Hyperboloid.ext hzg
    change L.act g (Hyperboloid.origin n) ∈ E
    rw [← this]; exact hz

omit [T2Space G] in
private theorem B3_integrable [μ.IsMulRightInvariant] {s : ℝ} (hs : (n : ℝ) - 1 < s) (hs0 : 0 < s) :
    Integrable (fun g => (Real.cosh (dist (Hyperboloid.origin n)
      (L.act g (Hyperboloid.origin n)))) ^ (-s)) μ := by
  obtain ⟨c, h0, h1, h⟩ := PB_main μ L
  have hmo : Measurable fun g : G => L.ρ g (Hyperboloid.origin n) :=
    (PB_joint L).measurable.comp (measurable_id.prodMk measurable_const)
  have hF : Measurable fun z : Minkowski n => z.1 ^ (-s) := measurable_fst.pow_const _
  have e : (fun g => (Real.cosh (dist (Hyperboloid.origin n)
      (L.act g (Hyperboloid.origin n)))) ^ (-s)) =
      fun g => (L.ρ g (Hyperboloid.origin n)).1 ^ (-s) := by
    funext g; rw [Hyperboloid.cosh_dist_origin]; rfl
  rw [e]
  refine ⟨(hF.comp hmo).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal
    (f := fun g => (L.ρ g (Hyperboloid.origin n)).1 ^ (-s)) (Eventually.of_forall fun g =>
    Real.rpow_nonneg (L.act g (Hyperboloid.origin n)).fst_pos.le _)).2 ?_
  have e2 := lintegral_map (μ := μ) hF.ennreal_ofReal hmo
  refine lt_of_eq_of_lt e2.symm ?_
  rw [h, lintegral_smul_measure, PB_m, lintegral_map hF.ennreal_ofReal PB_pm]
  exact ENNReal.mul_lt_top h1.lt_top (PB_fin hs hs0)
end Mostow

end PartB

noncomputable section PartC0

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem PartC0_perp_sq (q : Sph n) (y : Minkowski n) (h : lorentzForm y (nul q) = 0) :
    lorentzForm y y = ‖(y - y.1 • nul q).2‖ ^ 2 := by
  have h1 := lorentzForm_self (y - y.1 • nul q)
  have h2 : (y - y.1 • nul q).1 = 0 := by simp [nul_fst]
  have h3 := nul_light q
  have h4 : lorentzForm (nul q) y = 0 := by rw [lorentzForm_comm]; exact h
  have h5 : lorentzForm (y - y.1 • nul q) (y - y.1 • nul q) = lorentzForm y y := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h, h3, h4]
    ring
  rw [h2, h5] at h1
  linarith

private theorem PartC0_perp_nonneg (q : Sph n) (y : Minkowski n) (h : lorentzForm y (nul q) = 0) :
    0 ≤ lorentzForm y y := by
  rw [PartC0_perp_sq q y h]; positivity

private theorem PartC0_perp_eq (q : Sph n) (y : Minkowski n) (h : lorentzForm y (nul q) = 0)
    (h0 : lorentzForm y y = 0) : ∃ a : ℝ, y = a • nul q := by
  refine ⟨y.1, ?_⟩
  rw [PartC0_perp_sq q y h] at h0
  have h1 : (y - y.1 • nul q).2 = 0 := by simpa using h0
  have h2 : (y - y.1 • nul q).1 = 0 := by simp [nul_fst]
  exact sub_eq_zero.mp (Prod.ext h2 h1)

private theorem PartC0_nul_inj {q q' : Sph n} (h : lorentzForm (nul q') (nul q) = 0) : q' = q := by
  obtain ⟨a, ha⟩ := PartC0_perp_eq q (nul q') h (nul_light q')
  have h1 := congrArg Prod.fst ha
  simp only [nul_fst, Prod.smul_fst, smul_eq_mul, mul_one] at h1
  rw [← h1, one_smul] at ha
  exact Subtype.ext (congrArg Prod.snd ha)

/-- if a quadratic form matches `1 + c * ⟨z, q⟩²` on the hyperboloid, its homogenised identity
holds on all of Minkowski space -/
private theorem PartC0_ext (A : Minkowski n →L[ℝ] Minkowski n) (q : Minkowski n) (c : ℝ)
    (h : ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (A z) =
      1 + c * (lorentzForm (z : Minkowski n) q) ^ 2) (v : Minkowski n) :
    lorentzForm v (A v) = lorentzForm v v - c * (lorentzForm v q) ^ 2 := by
  have key : ∀ y : Minkowski n, IsFutureTimelike y →
      lorentzForm y (A y) = lorentzForm y y - c * (lorentzForm y q) ^ 2 := by
    intro y hy
    have h1 := h (nrm y hy)
    have hpos := hy.1.timeNorm_pos
    have hsq := hy.1.timeNorm_sq
    have h2 : ((nrm y hy : Hyperboloid n) : Minkowski n) = (timeNorm y)⁻¹ • y := rfl
    rw [h2] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    field_simp at h1
    linarith
  set e : Minkowski n := (1, 0) with he
  have fut : ∀ t : ℝ, ‖v.2‖ - v.1 < t → IsFutureTimelike (v + t • e) := by
    intro t ht
    rw [isFutureTimelike_iff]
    simp only [he, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      smul_eq_mul, mul_one]
    linarith
  have hE := key e (by rw [isFutureTimelike_iff]; simp [he])
  have h1 := key _ (fut (‖v.2‖ - v.1 + 1) (by linarith))
  have h2 := key _ (fut (‖v.2‖ - v.1 + 2) (by linarith))
  have h3 := key _ (fut (‖v.2‖ - v.1 + 3) (by linarith))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2 h3
  generalize ‖v.2‖ - v.1 = t at h1 h2 h3
  set P0 := lorentzForm v (A v) - (lorentzForm v v - c * (lorentzForm v q) ^ 2) with hP0
  set P1 := lorentzForm v (A e) + lorentzForm e (A v) - (lorentzForm v e + lorentzForm e v
    - 2 * c * (lorentzForm v q) * (lorentzForm e q)) with hP1
  have e1 : P0 + (t + 1) * P1 = 0 := by
    rw [hP0, hP1]; linear_combination h1 - (t + 1) ^ 2 * hE
  have e2 : P0 + (t + 2) * P1 = 0 := by
    rw [hP0, hP1]; linear_combination h2 - (t + 2) ^ 2 * hE
  have : P0 = 0 := by linear_combination (t + 2) * e1 - (t + 1) * e2
  linarith

private theorem PartC0_polar (A : Minkowski n →L[ℝ] Minkowski n) (q : Minkowski n) (c : ℝ)
    (h : ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (A z) =
      1 + c * (lorentzForm (z : Minkowski n) q) ^ 2) (v w : Minkowski n) :
    lorentzForm v (A w) + lorentzForm w (A v) =
      2 * lorentzForm v w - 2 * c * (lorentzForm v q) * (lorentzForm w q) := by
  have h1 := PartC0_ext A q c h (v + w)
  have h2 := PartC0_ext A q c h v
  have h3 := PartC0_ext A q c h w
  have h4 := lorentzForm_comm v w
  simp only [map_add, LinearMap.add_apply] at h1
  linear_combination h1 - h2 - h3 - h4

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C0_uniq {u : G} {q q' : Sph n} {c t : ℝ} (h : L.Para u q c)
    (h' : L.ρ u (nul q') = t • nul q') : q' = q := by
  have h1 := PartC0_ext (L.ρ u) (nul q) c h.2.2 (nul q')
  rw [h', map_smul, nul_light, smul_zero, zero_sub] at h1
  have h2 : (lorentzForm (nul q') (nul q)) ^ 2 = 0 := by
    have := h.1
    have h3 : c * (lorentzForm (nul q') (nul q)) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left this.ne'
  exact PartC0_nul_inj (by simpa using h2)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C0_pow {u : G} {q : Sph n} {c : ℝ} (h : L.Para u q c) (k : ℕ) :
    ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (L.ρ (u ^ k) z) =
      1 + (k : ℝ) ^ 2 * c * (lorentzForm (z : Minkowski n) (nul q)) ^ 2 := by
  intro z
  have hs : ∀ j : ℕ, L.ρ (u ^ (j + 1)) z = L.ρ u (L.ρ (u ^ j) z) := by
    intro j; rw [pow_succ', map_mul]; rfl
  have hq : ∀ j : ℕ, lorentzForm (L.ρ (u ^ j) z) (nul q) =
      lorentzForm (z : Minkowski n) (nul q) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hs, ← ih]
      conv_lhs => rw [← h.2.1]
      exact L.form u _ _
  have key : ∀ j : ℕ, (-lorentzForm (z : Minkowski n) (L.ρ (u ^ j) z) =
      1 + (j : ℝ) ^ 2 * c * (lorentzForm (z : Minkowski n) (nul q)) ^ 2) ∧
      (-lorentzForm (z : Minkowski n) (L.ρ (u ^ (j + 1)) z) =
      1 + ((j + 1 : ℕ) : ℝ) ^ 2 * c * (lorentzForm (z : Minkowski n) (nul q)) ^ 2) := by
    intro j
    induction j with
    | zero =>
      constructor
      · simp [Hyperboloid.lorentzForm_self_eq_neg_one]
      · simpa using h.2.2 z
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := PartC0_polar (L.ρ u) (nul q) c h.2.2 z (L.ρ (u ^ (j + 1)) z)
      rw [← hs (j + 1), hq] at h1
      have h2 : lorentzForm (L.ρ (u ^ (j + 1)) z) (L.ρ u z) =
          lorentzForm (z : Minkowski n) (L.ρ (u ^ j) z) := by
        rw [hs, L.form, lorentzForm_comm]
      rw [h2] at h1
      obtain ⟨i1, i2⟩ := ih
      push_cast at i2 ⊢
      linear_combination -h1 + 2 * i2 - i1
  exact (key k).1

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC0_exists_null (u : G) (hu : L.Unip u) (h1 : u ≠ 1) :
    ∃ q : Sph n, L.ρ u (nul q) = nul q := by
  have hN : L.ρ u - 1 ≠ 0 := by
    intro h
    exact h1 (L.inj (by rw [map_one]; exact sub_eq_zero.mp h))
  obtain ⟨w, hw0, hw1⟩ : ∃ w, (L.ρ u - 1) w ≠ 0 ∧ (L.ρ u - 1) ((L.ρ u - 1) w) = 0 := by
    by_contra hcon
    push Not at hcon
    have : ∀ k : ℕ, ∃ w, (L.ρ u - 1) (((L.ρ u - 1) ^ k) w) ≠ 0 := by
      intro k
      obtain ⟨w0, hw0⟩ : ∃ w, (L.ρ u - 1) w ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hN (ContinuousLinearMap.ext hc)
      refine ⟨w0, ?_⟩
      induction k with
      | zero => simpa using hw0
      | succ k ih => rw [pow_succ']; exact hcon _ ih
    obtain ⟨k, hk⟩ := hu
    obtain ⟨w, hw⟩ := this k
    rw [hk] at hw
    simp at hw
  set p := (L.ρ u - 1) w with hp
  have hpp : L.ρ u p = p := by
    have : L.ρ u p - p = 0 := hw1
    exact sub_eq_zero.mp this
  have hform : lorentzForm p p = 0 := by
    have e1 : p = L.ρ u w - w := rfl
    have e2 := L.form u w p
    rw [hpp] at e2
    calc lorentzForm p p = lorentzForm (L.ρ u w - w) p := by rw [← e1]
      _ = 0 := by rw [map_sub, LinearMap.sub_apply, e2, sub_self]
  have hfst : p.1 ≠ 0 := by
    intro h0
    rw [lorentzForm_self, h0] at hform
    have : p.2 = 0 := by simpa using hform
    exact hw0 (Prod.ext h0 this)
  have hnorm : ‖p.2‖ = |p.1| := by
    rw [lorentzForm_self] at hform
    exact (abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : ‖p.2‖ ^ 2 = p.1 ^ 2))) ▸
      (abs_of_nonneg (norm_nonneg _)).symm
  let q : Sph n := ⟨p.1⁻¹ • p.2, by
    simp only [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, hnorm]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr hfst)⟩
  refine ⟨q, ?_⟩
  have hq : nul q = p.1⁻¹ • p := Prod.ext (by simp [nul_fst, hfst]) rfl
  rw [hq, map_smul, hpp]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C0_para (u : G) (hu : L.Unip u) (h1 : u ≠ 1) : ∃ q c, L.Para u q c := by
  obtain ⟨q, hq⟩ := PartC0_exists_null L u hu h1
  have hqN : ∀ y, lorentzForm (L.ρ u y) (nul q) = lorentzForm y (nul q) := by
    intro y
    conv_lhs => rw [← hq]
    exact L.form u _ _
  have hperp : ∀ y, lorentzForm ((L.ρ u - 1) y) (nul q) = 0 := by
    intro y
    change lorentzForm (L.ρ u y - y) (nul q) = 0
    rw [map_sub, LinearMap.sub_apply, hqN, sub_self]
  -- step
  have step : ∀ w, lorentzForm w (nul q) = 0 → ∀ a : ℝ, (L.ρ u - 1) ((L.ρ u - 1) w) = a • nul q →
      ∃ b : ℝ, (L.ρ u - 1) w = b • nul q := by
    intro w hw a ha
    refine PartC0_perp_eq q _ (hperp w) ?_
    set y := (L.ρ u - 1) w with hy
    have e1 : L.ρ u y = y + a • nul q := by
      have : L.ρ u y - y = a • nul q := ha
      rw [← this]; abel
    have e2 := L.form u w y
    rw [e1, map_add, map_smul, hqN, hw, smul_zero, add_zero] at e2
    have e3 : y = L.ρ u w - w := rfl
    calc lorentzForm y y = lorentzForm (L.ρ u w - w) y := by rw [← e3]
      _ = 0 := by rw [map_sub, LinearMap.sub_apply, e2, sub_self]
  have iter : ∀ k : ℕ, ∀ y, lorentzForm y (nul q) = 0 →
      (∃ a : ℝ, ((L.ρ u - 1) ^ (k + 1)) y = a • nul q) → ∃ b : ℝ, (L.ρ u - 1) y = b • nul q := by
    intro k
    induction k with
    | zero => intro y _ h; simpa using h
    | succ k ih =>
      intro y hy h
      obtain ⟨a, ha⟩ := h
      rw [pow_succ] at ha
      obtain ⟨b, hb⟩ := ih ((L.ρ u - 1) y) (hperp y) ⟨a, ha⟩
      exact step y hy b hb
  have all : ∀ y, lorentzForm y (nul q) = 0 → ∃ b : ℝ, (L.ρ u - 1) y = b • nul q := by
    intro y hy
    obtain ⟨k, hk⟩ := hu
    refine iter k y hy ⟨0, ?_⟩
    rw [pow_succ', hk]; simp
  set o : Minkowski n := (Hyperboloid.origin n : Minkowski n) with ho
  have hoq : lorentzForm o (nul q) = -1 := by
    rw [ho, Hyperboloid.coe_origin, lorentzForm_apply]; simp [nul_fst]
  set τ := L.ρ u - 1 with hτ
  have hform : ∀ z : Hyperboloid n, lorentzForm (τ z) (τ z) =
      (lorentzForm (z : Minkowski n) (nul q)) ^ 2 * lorentzForm (τ o) (τ o) := by
    intro z
    set s := lorentzForm (z : Minkowski n) (nul q) with hs
    obtain ⟨b, hb⟩ := all ((z : Minkowski n) + s • o) (by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hoq, ← hs]; simp)
    rw [map_add, map_smul] at hb
    have e1 : τ z = b • nul q - s • τ o := by rw [← hb]; abel
    have e2 : lorentzForm (nul q) (τ o) = 0 := by rw [lorentzForm_comm]; exact hperp o
    rw [e1]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, nul_light,
      hperp o, e2]
    ring
  have hz : ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (L.ρ u z) =
      1 + (lorentzForm (τ o) (τ o) / 2) * (lorentzForm (z : Minkowski n) (nul q)) ^ 2 := by
    intro z
    have e1 := hform z
    have e2 : τ z = L.ρ u z - z := rfl
    have e3 := L.form u (z : Minkowski n) z
    have e4 := Hyperboloid.lorentzForm_self_eq_neg_one z
    have e5 := lorentzForm_comm (L.ρ u z) (z : Minkowski n)
    rw [e2] at e1
    simp only [map_sub, LinearMap.sub_apply] at e1
    linear_combination e1 / 2 - e3 / 2 - e4 + e5 / 2
  refine ⟨q, lorentzForm (τ o) (τ o) / 2, ?_, hq, hz⟩
  have hnn := PartC0_perp_nonneg q _ (hperp o)
  rcases hnn.lt_or_eq with h | h
  · linarith
  exfalso
  have h0 : lorentzForm (τ o) (τ o) = 0 := h.symm
  have hfix : ∀ z : Hyperboloid n, L.ρ u z = z := by
    intro z
    have e1 := hz z
    rw [h0] at e1
    have e2 : lorentzForm (z : Minkowski n) (L.act u z) = -1 := by
      rw [L.coe_act]; linarith
    have := (Hyperboloid.lorentzForm_eq_neg_one_iff z (L.act u z)).mp e2
    rw [← L.coe_act, ← this]
  have hfut : ∀ y : Minkowski n, IsFutureTimelike y → L.ρ u y = y := by
    intro y hy
    have e1 := hfix (nrm y hy)
    have e2 : ((nrm y hy : Hyperboloid n) : Minkowski n) = (timeNorm y)⁻¹ • y := rfl
    rw [e2, map_smul] at e1
    exact smul_right_injective _ (inv_ne_zero hy.1.timeNorm_pos.ne') e1
  apply h1
  apply L.inj
  rw [map_one]
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 := hfix (Hyperboloid.origin n)
  have e2 := hfut (v + (‖v.2‖ - v.1 + 1) • o) (by
    rw [isFutureTimelike_iff, ho, Hyperboloid.coe_origin]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      smul_eq_mul, mul_one]
    linarith)
  rw [map_add, map_smul, e1] at e2
  exact add_right_cancel e2

end Mostow

end PartC0

noncomputable section PartC1

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
open scoped Pointwise
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] in
private theorem PartC1_nhd {η : ℝ} (hη : 0 < η) : ∃ U K : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ U ⊆ K ∧
    IsCompact K ∧ ∀ v ∈ U, ∀ w ∈ U, ‖L.ρ (v * w⁻¹) - 1‖ < η := by
  have hs : {g : G | ‖L.ρ g - 1‖ < η} ∈ 𝓝 (1 : G) := by
    have ho : IsOpen {g : G | ‖L.ρ g - 1‖ < η} :=
      isOpen_lt (L.cont.sub continuous_const).norm continuous_const
    exact ho.mem_nhds (by simp [hη])
  obtain ⟨V, hV, hV'⟩ := exists_nhds_split_inv hs
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨interior (V ∩ K), K, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hV hK1),
    fun x hx => (interior_subset hx).2, hK, ?_⟩
  intro v hv w hw
  have := hV' v (interior_subset hv).1 w (interior_subset hw).1
  rwa [div_eq_mul_inv] at this

omit [T2Space G] [LocallyCompactSpace G] in
private theorem PartC1_card {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D) {U : Set G} (hU : IsOpen U)
    (T : Finset G)
    (hinj : ∀ t ∈ T, ∀ t' ∈ T, ∀ γ ∈ Γ, ∀ v ∈ U, ∀ w ∈ U, γ * (t * v) = t' * w → γ = 1 ∧ t = t') :
    (T.card : ENNReal) * μ U ≤ μ D := by
  have : DiscreteTopology Γ := h.disc.to_subtype
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have hW : MeasurableSet (⋃ t ∈ T, t • U) :=
    T.measurableSet_biUnion fun t _ => (hU.smul t).measurableSet
  have hm : μ (⋃ t ∈ T, t • U) = (T.card : ENNReal) * μ U := by
    rw [measure_biUnion_finset _ fun t _ => (hU.smul t).measurableSet]
    · simp [measure_smul]
    · intro t ht t' ht' hne
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨v, hv, rfl⟩ ⟨w, hw, hxw⟩
      exact hne (hinj t ht t' ht' 1 Γ.one_mem v hv w hw (by simpa using hxw.symm)).2
  rw [← hm]
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, γ, hγ, hxy⟩ := h.fund.exists_ne_one_smul_eq hW.nullMeasurableSet hlt
  simp only [Set.mem_iUnion] at hx hy
  obtain ⟨t, ht, v, hv, rfl⟩ := hx
  obtain ⟨t', ht', w, hw, rfl⟩ := hy
  exact hγ (Subtype.ext (hinj t ht t' ht' γ γ.2 v hv w hw hxy).1)

omit [T2Space G] in
private theorem C1_thick {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set G, IsCompact K ∧ ∀ g, (∀ γ ∈ Γ, γ ≠ 1 → η ≤ L.size γ g) → ∃ γ ∈ Γ, γ⁻¹ * g ∈ K := by
  classical
  obtain ⟨U, K, hU, h1U, hUK, hK, hsm⟩ := PartC1_nhd L hη
  -- thick points embed
  have hthick : ∀ g, (∀ γ ∈ Γ, γ ≠ 1 → η ≤ L.size γ g) → ∀ γ ∈ Γ, ∀ v ∈ U, ∀ w ∈ U,
      γ * (g * v) = g * w → γ = 1 := by
    intro g hg γ hγ v hv w hw he
    by_contra hne
    have h1 := hg γ hγ hne
    have h2 : g⁻¹ * γ * g = w * v⁻¹ := by
      have : γ = g * w * (g * v)⁻¹ := by rw [← he]; group
      rw [this]; group
    unfold LM.size at h1
    rw [h2] at h1
    exact absurd (hsm w hw v hv) (not_lt.mpr h1)
  by_contra hcon
  push Not at hcon
  have hex : ∀ k : ℕ, ∃ T : Finset G, T.card = k ∧
      (∀ t ∈ T, ∀ γ ∈ Γ, γ ≠ 1 → η ≤ L.size γ t) ∧
      ∀ t ∈ T, ∀ t' ∈ T, ∀ γ ∈ Γ, ∀ v ∈ U, ∀ w ∈ U, γ * (t * v) = t' * w → γ = 1 ∧ t = t' := by
    intro k
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨T, hT, hT1, hT2⟩ := ih
      obtain ⟨g, hg, hgK⟩ := hcon ((T : Set G) * (K * K⁻¹))
        (T.finite_toSet.isCompact.mul (hK.mul hK.inv))
      have hsep : ∀ t ∈ T, ∀ γ ∈ Γ, ∀ v ∈ U, ∀ w ∈ U, γ * (g * v) ≠ t * w := by
        intro t ht γ hγ v hv w hw he
        apply hgK γ⁻¹ (Γ.inv_mem hγ)
        refine Set.mem_mul.mpr ⟨t, ht, w * v⁻¹, Set.mul_mem_mul (hUK hw)
          (Set.inv_mem_inv.mpr (hUK hv)), ?_⟩
        rw [inv_inv, ← mul_assoc, ← he]; group
      have hgT : g ∉ T := fun hgT => hsep g hgT 1 Γ.one_mem 1 h1U 1 h1U (by simp)
      refine ⟨insert g T, by rw [Finset.card_insert_of_notMem hgT, hT], ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hg
        · exact hT1 t ht
      · intro t ht t' ht' γ hγ v hv w hw he
        rcases Finset.mem_insert.mp ht with h1 | tT
        · rcases Finset.mem_insert.mp ht' with h2 | tT'
          · subst h1; subst h2
            exact ⟨hthick _ hg γ hγ v hv w hw he, rfl⟩
          · subst h1
            exact absurd he (hsep t' tT' γ hγ v hv w hw)
        · rcases Finset.mem_insert.mp ht' with h2 | tT'
          · subst h2
            refine absurd ?_ (hsep t tT γ⁻¹ (Γ.inv_mem hγ) w hw v hv)
            rw [← he]; group
          · exact hT2 t tT t' tT' γ hγ v hv w hw he
  have hpos : μ U ≠ 0 := (hU.measure_pos μ ⟨1, h1U⟩).ne'
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hpos h.fin
  obtain ⟨T, hT, -, hT2⟩ := hex k
  have := PartC1_card μ h hU T hT2
  rw [hT] at this
  exact absurd hk (not_lt.mpr this)

end Mostow

end PartC1

noncomputable section PartC2

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow

private theorem PartC2_nil_of_eig {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (g : Module.End ℂ V) (h : ∀ χ, g.HasEigenvalue χ → χ = 0) : IsNilpotent g := by
  rw [LinearMap.isNilpotent_iff_charpoly]
  have hs : (LinearMap.charpoly g).Splits := IsAlgClosed.splits _
  have hm := LinearMap.charpoly_monic g
  have hr : ∀ r ∈ (LinearMap.charpoly g).roots, r = 0 := fun r hr =>
    h r ((Module.End.hasEigenvalue_iff_isRoot_charpoly g r).2 (Polynomial.isRoot_of_mem_roots hr))
  have hc : Multiset.card (LinearMap.charpoly g).roots = Module.finrank ℂ V := by
    rw [Polynomial.splits_iff_card_roots.1 hs, LinearMap.charpoly_natDegree]
  have h2 := hs.eq_prod_roots_of_monic hm
  rw [Multiset.eq_replicate_card.2 hr, hc] at h2
  rw [h2]
  simp

private theorem PartC2_pow {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a b c : Module.End ℂ V) (ha : IsUnit a) (hb : IsUnit b) (hab : a * b = c * (b * a))
    (hca : c * a = a * c) (hcb : c * b = b * c) {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ d, 1 ≤ d → d ≤ Module.finrank ℂ V → d ∣ N) : IsNilpotent (c ^ N - 1) := by
  apply PartC2_nil_of_eig
  intro χ hχ
  have h1 : χ + 1 ∈ spectrum ℂ (c ^ N) := by
    have h := hχ.mem_spectrum
    rw [spectrum.mem_iff] at h ⊢
    convert h using 2
    rw [map_add, map_one]; abel
  cases subsingleton_or_nontrivial V with
  | inl hV =>
    exfalso
    obtain ⟨v, hv⟩ := hχ.exists_hasEigenvector
    exact hv.2 (Subsingleton.elim _ _)
  | inr hV =>
  rw [spectrum.map_pow_of_pos c hN0] at h1
  obtain ⟨x, hx, hxN⟩ := h1
  have hx' := Module.End.hasEigenvalue_iff_mem_spectrum.2 hx
  set W := Module.End.eigenspace c x with hW
  have key : ∀ f : Module.End ℂ V, c * f = f * c → ∀ v ∈ W, f v ∈ W := by
    intro f hf v hv
    replace hv := Module.End.mem_eigenspace_iff.1 hv
    refine Module.End.mem_eigenspace_iff.2 ?_
    have := congrArg (fun g : Module.End ℂ V => g v) hf
    simp only [mul_apply_eq_comp] at this
    rw [this, hv, map_smul]
  let a' : W →ₗ[ℂ] W := a.restrict (key a hca)
  let b' : W →ₗ[ℂ] W := b.restrict (key b hcb)
  have hdet : ∀ f : Module.End ℂ V, IsUnit f → ∀ hf : ∀ v ∈ W, f v ∈ W,
      LinearMap.det (f.restrict hf) ≠ 0 := by
    intro f hu hf h0
    have hinj : Function.Injective f := ((Module.End.isUnit_iff f).1 hu).1
    have hinj' : Function.Injective (f.restrict hf) := by
      intro v w hvw
      apply Subtype.ext
      apply hinj
      have := congrArg Subtype.val hvw
      simpa using this
    have h3 : IsUnit (f.restrict hf : Module.End ℂ W) :=
      (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hinj')
    have h4 := IsUnit.map (LinearMap.det : (W →ₗ[ℂ] W) →* ℂ) h3
    rw [h0] at h4
    exact not_isUnit_zero h4
  have hab' : a' ∘ₗ b' = x • (b' ∘ₗ a') := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have h3 := congrArg (fun g : Module.End ℂ V => g v) hab
    simp only [mul_apply_eq_comp] at h3
    have h4 := key b hcb _ (key a hca v v.2)
    replace h4 := Module.End.mem_eigenspace_iff.1 h4
    simp only [a', b', LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.coe_restrict_apply,
      Submodule.coe_smul]
    rw [h3, h4]
  have h5 := congrArg LinearMap.det hab'
  rw [LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_comp] at h5
  have ha0 : LinearMap.det a' ≠ 0 := hdet a ha _
  have hb0 : LinearMap.det b' ≠ 0 := hdet b hb _
  have h6 : x ^ Module.finrank ℂ W = 1 := by
    have : (x ^ Module.finrank ℂ W - 1) * (LinearMap.det b' * LinearMap.det a') = 0 := by
      rw [sub_mul, ← h5]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (mul_ne_zero hb0 ha0)
  have h7 : 1 ≤ Module.finrank ℂ W := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    exact hx'
  obtain ⟨k, hk⟩ := hN _ h7 (Submodule.finrank_le _)
  have h8 : x ^ N = 1 := by rw [hk, pow_mul, h6, one_pow]
  have h9 : x ^ N = χ + 1 := hxN
  rw [h8] at h9
  linear_combination -h9

private theorem PartC2_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) :
    IsOpen {c : E →L[ℝ] E | IsUnit (∑ i ∈ Finset.range N, c ^ i)} := by
  have h : IsOpen {c : E →L[ℝ] E | IsUnit c} := Units.isOpen
  exact h.preimage (f := fun c : E →L[ℝ] E => ∑ i ∈ Finset.range N, c ^ i)
    (continuous_finsetSum _ fun i _ => continuous_pow i)

private theorem PartC2_unip (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ a b c : Minkowski n →L[ℝ] Minkowski n,
    IsUnit a → IsUnit b → a * b = c * (b * a) → c * a = a * c → c * b = b * c → ‖c - 1‖ < δ →
    IsNilpotent (c - 1) := by
  let r := Module.finrank ℝ (Minkowski n)
  let N := Nat.factorial r
  let B : Module.Basis (Fin r) ℝ (Minkowski n) := Module.finBasis ℝ (Minkowski n)
  let Φ : (Minkowski n →L[ℝ] Minkowski n) →+* Module.End ℂ (Fin r → ℂ) :=
    ((Matrix.toLinAlgEquiv' : Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] _).toRingEquiv.toRingHom.comp
      (algebraMap ℝ ℂ).mapMatrix).comp
      ((LinearMap.toMatrixAlgEquiv B).toRingEquiv.toRingHom.comp
      ContinuousLinearMap.toLinearMapRingHom)
  have hΦ : Function.Injective Φ := by
    have h1 : Function.Injective ((algebraMap ℝ ℂ).mapMatrix : Matrix (Fin r) (Fin r) ℝ →+* _) :=
      Matrix.map_injective (algebraMap ℝ ℂ).injective
    have h2 : Function.Injective (ContinuousLinearMap.toLinearMapRingHom :
      (Minkowski n →L[ℝ] Minkowski n) →+* _) := ContinuousLinearMap.coe_injective
    exact ((Matrix.toLinAlgEquiv' : Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] _).injective.comp h1).comp
      ((LinearMap.toMatrixAlgEquiv B).injective.comp h2)
  have hN0 : 0 < N := Nat.factorial_pos r
  have hopen : IsOpen {c : Minkowski n →L[ℝ] Minkowski n | IsUnit (∑ i ∈ Finset.range N, c ^ i)} :=
    PartC2_open N
  have h1 : (1 : Minkowski n →L[ℝ] Minkowski n) ∈
      {c : Minkowski n →L[ℝ] Minkowski n | IsUnit (∑ i ∈ Finset.range N, c ^ i)} := by
    have h : (∑ i ∈ Finset.range N, (1 : Minkowski n →L[ℝ] Minkowski n) ^ i) =
        algebraMap ℝ (Minkowski n →L[ℝ] Minkowski n) (N : ℝ) := by simp
    change IsUnit _
    rw [h]
    exact (IsUnit.mk0 _ (by exact_mod_cast hN0.ne')).map
      (algebraMap ℝ (Minkowski n →L[ℝ] Minkowski n))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 1 h1
  refine ⟨δ, hδ, fun a b c ha hb hab hca hcb hc => ?_⟩
  have hu : IsUnit (∑ i ∈ Finset.range N, c ^ i) := hball (by rwa [Metric.mem_ball, dist_eq_norm])
  have hnil : IsNilpotent (c ^ N - 1) := by
    rw [← IsNilpotent.map_iff hΦ, map_sub, map_pow, map_one]
    refine PartC2_pow (Φ a) (Φ b) (Φ c) (ha.map Φ) (hb.map Φ) ?_ ?_ ?_ hN0 ?_
    · rw [← map_mul, hab, map_mul, map_mul]
    · rw [← map_mul, hca, map_mul]
    · rw [← map_mul, hcb, map_mul]
    · intro d h1 h2
      rw [Module.finrank_fin_fun] at h2
      exact Nat.dvd_factorial h1 h2
  obtain ⟨u, hu⟩ := hu
  have hcom : Commute (c ^ N - 1) (↑u⁻¹ : Minkowski n →L[ℝ] Minkowski n) := by
    apply Commute.units_inv_right
    rw [hu]
    apply Commute.sum_right
    intro i _
    exact ((Commute.refl c).pow_pow N i).sub_left (Commute.one_left _)
  have h3 : c - 1 = (c ^ N - 1) * (↑u⁻¹ : Minkowski n →L[ℝ] Minkowski n) := by
    rw [← mul_geom_sum c N, ← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [h3]
  exact hcom.isNilpotent_mul_right hnil
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem PartC2_null (q : Sph n) (x : Minkowski n) (h0 : lorentzForm x x = 0)
    (h1 : lorentzForm x (nul q) = 0) : x = x.1 • nul q := by
  have hq : ‖(q : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [lorentzForm_self] at h0
  rw [lorentzForm_apply, nul_fst, nul_snd] at h1
  have h2 : ‖x.2 - x.1 • (q : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hq, Real.norm_eq_abs, mul_one, sq_abs]
    linear_combination h0 - 2 * x.1 * h1
  have h3 : x.2 - x.1 • (q : EuclideanSpace ℝ (Fin n)) = 0 := by simpa using h2
  refine Prod.ext ?_ ?_
  · simp [nul_fst]
  · simpa [nul_snd] using sub_eq_zero.1 h3

private theorem PartC2_orig (q : Sph n) :
    lorentzForm (Hyperboloid.origin n : Minkowski n) (nul q) = -1 := by
  rw [lorentzForm_apply, Hyperboloid.coe_origin, nul_fst, nul_snd]
  simp

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
/-- for a horospherical translation `L.Para u q c` and `y, y'` on the hyperboloid with equal
height over `q`, `(u - 1)(y' - y)` is a multiple of `nul q` -/
private theorem PartC2_shift {u : G} {q : Sph n} {c : ℝ} (h : L.Para u q c) (y y' : Hyperboloid n)
    (hy : lorentzForm (y : Minkowski n) (nul q) = lorentzForm (y' : Minkowski n) (nul q)) :
    ∃ s : ℝ, (L.ρ u y' - y') - (L.ρ u y - y) = s • nul q := by
  obtain ⟨hc, hq, hz⟩ := h
  have hf : IsFutureTimelike ((y : Minkowski n) + (y' : Minkowski n)) :=
    y.isFutureTimelike.add y'.isFutureTimelike
  have h1 := hz y
  have h2 := hz y'
  have h3 := hz (nrm _ hf)
  have hpos := hf.1.timeNorm_pos
  have hsq := hf.1.timeNorm_sq
  have e3 : ((nrm _ hf : Hyperboloid n) : Minkowski n) =
      (timeNorm ((y : Minkowski n) + (y' : Minkowski n)))⁻¹ •
      ((y : Minkowski n) + (y' : Minkowski n)) := rfl
  rw [e3] at h3
  have hyy : lorentzForm (y : Minkowski n) y = -1 := y.2.1
  have hyy' : lorentzForm (y' : Minkowski n) y' = -1 := y'.2.1
  set T := timeNorm ((y : Minkowski n) + (y' : Minkowski n))
  have h4 : -lorentzForm ((y : Minkowski n) + (y' : Minkowski n))
      (L.ρ u ((y : Minkowski n) + (y' : Minkowski n))) =
      T ^ 2 + c * (lorentzForm ((y : Minkowski n) + (y' : Minkowski n)) (nul q)) ^ 2 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
    have hT : T * T⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    generalize lorentzForm ((y : Minkowski n) + (y' : Minkowski n))
      (L.ρ u ((y : Minkowski n) + (y' : Minkowski n))) = P at *
    generalize lorentzForm ((y : Minkowski n) + (y' : Minkowski n)) (nul q) = Q at *
    linear_combination T ^ 2 * h3 + (P - (-1) * c * Q ^ 2) * (T * T⁻¹ + 1) * hT
  have hform := L.form u
  have hyC := lorentzForm_comm (y : Minkowski n) y'
  have f1 := hform y y
  have f2 := hform y' y'
  have f3 := hform y y'
  have g1 := lorentzForm_comm (y : Minkowski n) (L.ρ u y)
  have g2 := lorentzForm_comm (y' : Minkowski n) (L.ρ u y')
  have g3 := lorentzForm_comm (y : Minkowski n) (L.ρ u y')
  have g4 := lorentzForm_comm (y' : Minkowski n) (L.ρ u y)
  have g5 := lorentzForm_comm (L.ρ u (y' : Minkowski n)) (L.ρ u y)
  have k1 : lorentzForm (L.ρ u (y : Minkowski n)) (nul q) =
      lorentzForm (y : Minkowski n) (nul q) := by
    conv_lhs => rw [← hq]
    exact hform _ _
  have k2 : lorentzForm (L.ρ u (y' : Minkowski n)) (nul q) =
      lorentzForm (y' : Minkowski n) (nul q) := by
    conv_lhs => rw [← hq]
    exact hform _ _
  refine ⟨_, PartC2_null q _ ?_ ?_⟩
  · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h4 hsq ⊢
    rw [hsq] at h4
    rw [hy] at h4 h1
    rw [← g1, ← g2, ← g3, ← g4, f1, f2, f3, g5, f3, ← hyC, hyy, hyy']
    rw [← hyC, hyy, hyy'] at h4
    linear_combination (-2) * h4 + 4 * h1 + 4 * h2
  · simp only [map_sub, LinearMap.sub_apply]
    rw [k1, k2]; ring

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC2_fix {u a : G} {q : Sph n} {c : ℝ} (h : L.Para u q c) (hua : u * a = a * u) :
    L.ρ a (nul q) = nul q := by
  have hcomm : ∀ v, L.ρ u (L.ρ a v) = L.ρ a (L.ρ u v) := by
    intro v
    have := congrArg (fun g => L.ρ g v) hua
    simpa using this
  have hp := L.rho_nul_pos a q
  set α := (L.ρ a (nul q)).1 with hα
  have h1 : L.ρ u (nul (L.bd a q)) = (1 : ℝ) • nul (L.bd a q) := by
    rw [L.nul_bd, map_smul, hcomm, h.2.1, one_smul]
  have h2 := C0_uniq L h h1
  have h3 : L.ρ a (nul q) = α • nul q := by
    have h4 := L.nul_bd a q
    rw [h2] at h4
    change nul q = α⁻¹ • L.ρ a (nul q) at h4
    have h5 := congrArg (fun v => α • v) h4
    simp only [smul_smul] at h5
    rw [mul_inv_cancel₀ hp.ne', one_smul] at h5
    exact h5.symm
  let z := Hyperboloid.origin n
  have h5 := h.2.2 (L.act a z)
  rw [L.coe_act, hcomm, L.form, h.2.2 z] at h5
  have h6 := L.form a z (nul q)
  rw [h3, map_smul, smul_eq_mul] at h6
  have h7 : lorentzForm (z : Minkowski n) (nul q) ≠ 0 := by
    have : lorentzForm (z : Minkowski n) (nul q) = -1 := PartC2_orig q
    rw [this]; norm_num
  have h8 : α ^ 2 = 1 := by
    have h9 : c * lorentzForm (z : Minkowski n) (nul q) ^ 2 * (α ^ 2 - 1) = 0 := by
      rw [← h6] at h5 ⊢
      linear_combination α ^ 2 * h5
    rcases mul_eq_zero.1 h9 with h | h
    · exact absurd h (mul_ne_zero (by have := ‹L.Para u q c›.1; exact this.ne') (pow_ne_zero _ h7))
    · linarith
  have h9 : α = 1 := by nlinarith
  rw [h3, h9, one_smul]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC2_final {a b u : G} (hab : a * b = u * (b * a)) (hua : u * a = a * u)
    (hub : u * b = b * u) (hu : L.Unip u) (h1 : u ≠ 1) : False := by
  obtain ⟨q, c, h⟩ := C0_para L u hu h1
  have hA := PartC2_fix L h hua
  have hB := PartC2_fix L h hub
  have horig : lorentzForm (Hyperboloid.origin n : Minkowski n) (nul q) = -1 := PartC2_orig q
  let z := Hyperboloid.origin n
  let y := L.act (b * a) z
  have hcomm : ∀ a : G, u * a = a * u → ∀ v, L.ρ u (L.ρ a v) = L.ρ a (L.ρ u v) := by
    intro a hua v
    have := congrArg (fun g => L.ρ g v) hua
    simpa using this
  have hht : ∀ a : G, L.ρ a (nul q) = nul q →
      ∀ x, lorentzForm (L.ρ a x) (nul q) = lorentzForm x (nul q) := by
    intro a ha x
    conv_lhs => rw [← ha]
    exact L.form a _ _
  set w : Minkowski n := L.ρ u y - y with hw
  have hwq : lorentzForm w (nul q) = 0 := by
    rw [hw, map_sub, LinearMap.sub_apply, hht u h.2.1, sub_self]
  -- the shift of `a`
  have hs : ∀ a : G, u * a = a * u → L.ρ a (nul q) = nul q → ∃ s : ℝ, L.ρ a w = w + s • nul q := by
    intro a hua ha
    obtain ⟨s, hs⟩ := PartC2_shift L h y (L.act a y) (by rw [L.coe_act a y, hht a ha])
    refine ⟨s, ?_⟩
    rw [← hs, L.coe_act a y, hcomm a hua, hw, map_sub]
    abel
  obtain ⟨s, hs1⟩ := hs a hua hA
  obtain ⟨t, ht1⟩ := hs b hub hB
  have fA : ∀ x, lorentzForm (L.ρ a x) w = lorentzForm x w - s * lorentzForm x (nul q) := by
    intro x
    have h2 := L.form a x w
    rw [hs1, map_add, map_smul, hht a hA, smul_eq_mul] at h2
    linarith
  have fB : ∀ x, lorentzForm (L.ρ b x) w = lorentzForm x w - t * lorentzForm x (nul q) := by
    intro x
    have h2 := L.form b x w
    rw [ht1, map_add, map_smul, hht b hB, smul_eq_mul] at h2
    linarith
  have e1 : L.ρ u y = L.ρ a (L.ρ b z) := by
    have := congrArg (fun g => L.ρ g (z : Minkowski n)) hab
    simp only [map_mul, mul_apply_eq_comp] at this
    rw [this]; simp [y, L.coe_act]
  have e2 : (y : Minkowski n) = L.ρ b (L.ρ a z) := by simp [y, L.coe_act]
  have h3 : lorentzForm w w = 0 := by
    have : lorentzForm w w = lorentzForm (L.ρ a (L.ρ b z)) w - lorentzForm (L.ρ b (L.ρ a z)) w := by
      rw [← e1, ← e2, ← LinearMap.sub_apply, ← map_sub]
    rw [this, fA, fB, fB, fA, hht a hA, hht b hB]; ring
  have h4 : lorentzForm w w = 2 * c * (lorentzForm (y : Minkowski n) (nul q)) ^ 2 := by
    have h5 := h.2.2 y
    have hyy : lorentzForm (y : Minkowski n) y = -1 := y.2.1
    have h6 := L.form u y y
    have h7 := lorentzForm_comm (y : Minkowski n) (L.ρ u y)
    simp only [hw, map_sub, LinearMap.sub_apply]
    rw [← h7, h6, hyy]
    linear_combination 2 * h5
  have h7 : lorentzForm (y : Minkowski n) (nul q) = -1 := by
    rw [e2, hht b hB, hht a hA]; exact horig
  rw [h3, h7] at h4
  have := h.1
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC2_inv_bd (a : G) (ha : ‖L.ρ a - 1‖ ≤ 1 / 2) : ‖L.ρ a⁻¹‖ ≤ 2 := by
  have h1 : L.ρ a⁻¹ = 1 - L.ρ a⁻¹ * (L.ρ a - 1) := by
    rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one]; abel
  have h2 : ‖L.ρ a⁻¹‖ ≤ 1 + ‖L.ρ a⁻¹‖ * (1 / 2) := by
    conv_lhs => rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    exact (norm_mul_le _ _).trans (by gcongr)
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC2_est (a b : G) (ha : ‖L.ρ a - 1‖ ≤ 1 / 2) (hb : ‖L.ρ b - 1‖ ≤ 1 / 2) :
    ‖L.ρ (a * b * a⁻¹ * b⁻¹) - 1‖ ≤ 8 * ‖L.ρ a - 1‖ * ‖L.ρ b - 1‖ := by
  have hA : L.ρ a * L.ρ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hB : L.ρ b * L.ρ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h1 : L.ρ (a * b * a⁻¹ * b⁻¹) - 1 =
      ((L.ρ a - 1) * (L.ρ b - 1) - (L.ρ b - 1) * (L.ρ a - 1)) * (L.ρ a⁻¹ * L.ρ b⁻¹) := by
    have h2 : (L.ρ a - 1) * (L.ρ b - 1) - (L.ρ b - 1) * (L.ρ a - 1) =
        L.ρ a * L.ρ b - L.ρ b * L.ρ a := by
      noncomm_ring
    rw [h2, sub_mul]
    have h3 : L.ρ b * L.ρ a * (L.ρ a⁻¹ * L.ρ b⁻¹) = 1 := by
      rw [mul_assoc, ← mul_assoc (L.ρ a), hA, one_mul, hB]
    rw [h3]; simp only [map_mul, mul_assoc]
  rw [h1]
  have h4 := PartC2_inv_bd L a ha
  have h5 := PartC2_inv_bd L b hb
  have h6 : ‖(L.ρ a - 1) * (L.ρ b - 1) - (L.ρ b - 1) * (L.ρ a - 1)‖ ≤
      2 * ‖L.ρ a - 1‖ * ‖L.ρ b - 1‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_mul_le (L.ρ a - 1) (L.ρ b - 1)
    have := norm_mul_le (L.ρ b - 1) (L.ρ a - 1)
    linarith [mul_comm ‖L.ρ a - 1‖ ‖L.ρ b - 1‖]
  have h7 : ‖L.ρ a⁻¹ * L.ρ b⁻¹‖ ≤ 4 := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (L.ρ a⁻¹), norm_nonneg (L.ρ b⁻¹)]
  calc _ ≤ ‖(L.ρ a - 1) * (L.ρ b - 1) - (L.ρ b - 1) * (L.ρ a - 1)‖ * ‖L.ρ a⁻¹ * L.ρ b⁻¹‖ :=
    norm_mul_le _ _
    _ ≤ (2 * ‖L.ρ a - 1‖ * ‖L.ρ b - 1‖) * 4 := by gcongr
    _ = _ := by ring

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem PartC2_fin (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G)) (g : G) :
    {γ : G | γ ∈ Γ ∧ ‖L.ρ (g⁻¹ * γ * g)‖ ≤ 2}.Finite := by
  have : DiscreteTopology Γ := hΓ.to_subtype
  have hcl : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hK : IsCompact ((fun x : G => g * x * g⁻¹) '' {x | ‖L.ρ x‖ ≤ 2}) :=
    (L.proper 2).image (by fun_prop)
  have hK2 : IsCompact ((Γ : Set G) ∩ (fun x : G => g * x * g⁻¹) '' {x | ‖L.ρ x‖ ≤ 2}) :=
    hK.inter_left hcl
  have hfin := hK2.finite (hΓ.mono inter_subset_left)
  refine hfin.subset ?_
  rintro γ ⟨h1, h2⟩
  exact ⟨h1, g⁻¹ * γ * g, h2, by group⟩

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem C2_comm : ∃ η0 : ℝ, 0 < η0 ∧ ∀ Γ : Subgroup G, IsDiscrete (Γ : Set G) → ∀ g : G,
    ∀ γ ∈ Γ, ∀ γ' ∈ Γ, L.size γ g < η0 → L.size γ' g < η0 → γ * γ' = γ' * γ := by
  obtain ⟨δ, hδ, hun⟩ := PartC2_unip n
  refine ⟨min δ (1 / 8), by positivity, fun Γ hΓ g => ?_⟩
  set η := min δ (1 / 8) with hη
  have hη1 : η ≤ 1 / 8 := min_le_right _ _
  have hη2 : η ≤ δ := min_le_left _ _
  by_contra hcon
  push Not at hcon
  let c : G × G → G := fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹
  let T : Set (G × G) :=
    {p | p.1 ∈ Γ ∧ p.2 ∈ Γ ∧ L.size p.1 g < η ∧ L.size p.2 g < η ∧ p.1 * p.2 ≠ p.2 * p.1}
  have hTne : T.Nonempty := by
    obtain ⟨γ, h1, γ', h2, h3, h4, h5⟩ := hcon
    exact ⟨(γ, γ'), h1, h2, h3, h4, h5⟩
  have hsm : ∀ γ, L.size γ g < η → ‖L.ρ (g⁻¹ * γ * g)‖ ≤ 2 := by
    intro γ h
    have h1 : L.ρ (g⁻¹ * γ * g) = (L.ρ (g⁻¹ * γ * g) - 1) + 1 := by abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(1 : Minkowski n →L[ℝ] Minkowski n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    unfold LM.size at h
    linarith
  have hTf : T.Finite := by
    refine ((PartC2_fin L Γ hΓ g).prod (PartC2_fin L Γ hΓ g)).subset ?_
    rintro ⟨x, y⟩ ⟨h1, h2, h3, h4, -⟩
    exact ⟨⟨h1, hsm x h3⟩, ⟨h2, hsm y h4⟩⟩
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hxs, hys, hxy⟩, hmin⟩ :=
    hTf.exists_minimalFor (fun p => L.size (c p) g) T hTne
  simp only at hx hy hxs hys hxy
  have hest : ∀ p q : G, L.size p g < η → L.size q g < η →
      L.size (p * q * p⁻¹ * q⁻¹) g ≤ 8 * L.size p g * L.size q g := by
    intro p q hp hq
    unfold LM.size at hp hq ⊢
    have h1 := PartC2_est L (g⁻¹ * p * g) (g⁻¹ * q * g) (by linarith) (by linarith)
    have h2 : g⁻¹ * (p * q * p⁻¹ * q⁻¹) * g =
      g⁻¹ * p * g * (g⁻¹ * q * g) * (g⁻¹ * p * g)⁻¹ * (g⁻¹ * q * g)⁻¹ := by group
    rwa [h2]
  have hnn : ∀ p, 0 ≤ L.size p g := fun p => norm_nonneg _
  set u := x * y * x⁻¹ * y⁻¹ with hu
  have huΓ : u ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hx hy) (Γ.inv_mem hx)) (Γ.inv_mem hy)
  have hu1 : u ≠ 1 := by
    intro h
    apply hxy
    have : x * y = u * (y * x) := by rw [hu]; group
    rw [this, h, one_mul]
  have hus : L.size u g < η := by
    have := hest x y hxs hys
    have h1 := hnn x
    have h2 := hnn y
    nlinarith
  have hup : 0 < L.size u g := by
    unfold LM.size
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    rw [← map_one L.ρ] at h
    have h2 := L.inj h
    apply hu1
    have h3 : u = g * (g⁻¹ * u * g) * g⁻¹ := by group
    rw [h3, h2]; group
  have hcomm : ∀ v ∈ Γ, L.size v g < η → u * v = v * u := by
    intro v hv hvs
    by_contra hne
    have hle := hmin (j := (u, v)) ⟨huΓ, hv, hus, hvs, hne⟩
    have h1 := hest u v hus hvs
    have h3 : L.size (u * v * u⁻¹ * v⁻¹) g < L.size u g := by nlinarith [hnn v]
    exact absurd (hle h3.le) (not_le.2 h3)
  have hux := hcomm x hx hxs
  have huy := hcomm y hy hys
  have hconj : ∀ p q : G, g⁻¹ * p * g * (g⁻¹ * q * g) = g⁻¹ * (p * q) * g := by intro p q; group
  have e1 : (g⁻¹ * x * g) * (g⁻¹ * y * g) = (g⁻¹ * u * g) * ((g⁻¹ * y * g) * (g⁻¹ * x * g)) := by
    simp only [hconj]
    have : x * y = u * (y * x) := by rw [hu]; group
    rw [this]
  have e2 : (g⁻¹ * u * g) * (g⁻¹ * x * g) = (g⁻¹ * x * g) * (g⁻¹ * u * g) := by
    simp only [hconj, hux]
  have e3 : (g⁻¹ * u * g) * (g⁻¹ * y * g) = (g⁻¹ * y * g) * (g⁻¹ * u * g) := by
    simp only [hconj, huy]
  refine PartC2_final L e1 e2 e3 ?_ ?_
  · refine hun (L.ρ (g⁻¹ * x * g)) (L.ρ (g⁻¹ * y * g)) _ ?_ ?_ ?_ ?_ ?_ (lt_of_lt_of_le hus hη2)
    · exact (Group.isUnit _).map L.ρ
    · exact (Group.isUnit _).map L.ρ
    · simp only [← map_mul, e1]
    · simp only [← map_mul, e2]
    · simp only [← map_mul, e3]
  · intro h
    apply hu1
    have h3 : u = g * (g⁻¹ * u * g) * g⁻¹ := by group
    rw [h3, h]; group
end Mostow

end PartC2

noncomputable section PartC3a

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ}

private theorem PartC3_clm (l : Filter ℕ) {f : ℕ → (Minkowski n →L[ℝ] Minkowski n)}
    {T : Minkowski n →L[ℝ] Minkowski n}
    {x : ℕ → Minkowski n} {z : Minkowski n} (h1 : Tendsto f l (𝓝 T)) (h2 : Tendsto x l (𝓝 z)) :
    Tendsto (fun k => f k (x k)) l (𝓝 (T z)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Minkowski n) (F := Minkowski n)).continuous.tendsto
  (T, z)).comp
    (h1.prodMk_nhds h2)

private theorem PartC3_null_eq (x : Minkowski n) (v : Sph n) (hx : lorentzForm x x = 0)
    (hxv : lorentzForm x (nul v) = 0) : x = x.1 • nul v := by
  have h1 : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [lorentzForm_self] at hx
  rw [lorentzForm_apply, nul_fst, nul_snd] at hxv
  have h2 : ‖x.2 - x.1 • (v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs,
      show inner ℝ x.2 (v : EuclideanSpace ℝ (Fin n)) = x.1 by linarith]
    nlinarith
  have h3 : x.2 - x.1 • (v : EuclideanSpace ℝ (Fin n)) = 0 := by
    simpa using h2
  refine Prod.ext ?_ ?_
  · simp [nul_fst]
  · simpa [nul_snd] using sub_eq_zero.mp h3

private theorem PartC3_nul_ne {v v' : Sph n} (h : v ≠ v') : lorentzForm (nul v) (nul v') ≠ 0 := by
  intro h0
  have := PartC3_null_eq (nul v) v' (nul_light v) h0
  apply h
  have h2 := congrArg Prod.snd this
  apply Subtype.ext
  simpa [nul_fst, nul_snd] using h2

private theorem PartC3_semi {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Ultrafilter ℕ) (φ : ℕ → E →ₗ[ℝ] F)
    (φ0 : E →ₗ[ℝ] F)
    (hφ : ∀ (y : ℕ → E) (z : E), Tendsto y U (𝓝 z) → Tendsto (fun k => φ k (y k)) U (𝓝 (φ0 z)))
    (hd : ∀ k, Module.finrank ℝ (LinearMap.ker φ0) ≤ Module.finrank ℝ (LinearMap.ker (φ k)))
    (X : E) (hX : X ≠ 0) (hX0 : φ0 X = 0) :
    ∃ (y : ℕ → E) (c : ℝ), c ≠ 0 ∧ (∀ k, φ k (y k) = 0) ∧ Tendsto y U (𝓝 (c • X)) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker φ0)
  set D : Submodule ℝ E := Submodule.span ℝ {X} ⊔ C with hD
  have h1 : Module.finrank ℝ D = Module.finrank ℝ C + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {X}) C
    have h0 : Submodule.span ℝ {X} ⊓ C = ⊥ := by
      rw [eq_bot_iff, ← hC.inf_eq_bot]
      refine inf_le_inf_right _ ?_
      rw [Submodule.span_singleton_le_iff_mem]; exact hX0
    rw [h0, finrank_bot, finrank_span_singleton hX] at h
    rw [hD]; omega
  have h2 := Submodule.finrank_add_eq_of_isCompl hC
  have h3 : ∀ k, ∃ y : E, ‖y‖ = 1 ∧ φ k y = 0 ∧ y ∈ D := by
    intro k
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (φ k)) D
    have h' := Submodule.finrank_le (LinearMap.ker (φ k) ⊔ D)
    have h4 := hd k
    have h5 : LinearMap.ker (φ k) ⊓ D ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at h
      omega
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h5
    refine ⟨‖y‖⁻¹ • y, norm_smul_inv_norm hy0, ?_, D.smul_mem _ hy.2⟩
    rw [map_smul, show φ k y = 0 from hy.1, smul_zero]
  choose y hy1 hy2 hy3 using h3
  obtain ⟨z, hz, hyz⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds (U.map y) (by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' (fun k => by simp [hy1 k])))
  have hyz' : Tendsto y U (𝓝 z) := hyz
  have hzD : z ∈ D :=
    (Submodule.isClosed_of_finiteDimensional D).mem_of_tendsto hyz'
    (Filter.Eventually.of_forall hy3)
  have hz0 : φ0 z = 0 := by
    have := hφ y z hyz'
    simp only [hy2] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hzD
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
  have hq0 : q = 0 := by
    have : q ∈ LinearMap.ker φ0 ⊓ C := by
      refine ⟨LinearMap.mem_ker.2 ?_, hq⟩
      have : q = z - c • X := by rw [← hpq]; abel
      rw [this, map_sub, map_smul, hz0, hX0]; simp
    rw [hC.inf_eq_bot] at this; simpa using this
  rw [hq0, add_zero] at hpq
  refine ⟨y, c, ?_, hy2, hpq ▸ hyz'⟩
  rintro rfl
  rw [zero_smul] at hpq
  rw [← hpq] at hz; simp at hz

/-- rational curve on the sphere -/
private theorem PartC3_curve (v : Sph n) (w : EuclideanSpace ℝ (Fin n))
    (hw : inner ℝ (v : EuclideanSpace ℝ (Fin n)) w = 0) (t : ℝ) :
    ∃ v' : Sph n, nul v' = nul v + (2 * t / (1 + t ^ 2 * ‖w‖ ^ 2)) •
      ((0, w - (t * ‖w‖ ^ 2) • (v : EuclideanSpace ℝ (Fin n))) : Minkowski n) := by
  have h1 : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hpos : 0 < 1 + t ^ 2 * ‖w‖ ^ 2 := by positivity
  have hw' : inner ℝ w (v : EuclideanSpace ℝ (Fin n)) = 0 := by rw [real_inner_comm]; exact hw
  refine ⟨⟨(v : EuclideanSpace ℝ (Fin n)) + (2 * t / (1 + t ^ 2 * ‖w‖ ^ 2)) •
      (w - (t * ‖w‖ ^ 2) • (v : EuclideanSpace ℝ (Fin n))), ?_⟩, ?_⟩
  · rw [mem_sphere_iff_norm, sub_zero]
    have : ‖(v : EuclideanSpace ℝ (Fin n)) + (2 * t / (1 + t ^ 2 * ‖w‖ ^ 2)) •
      (w - (t * ‖w‖ ^ 2) • (v : EuclideanSpace ℝ (Fin n)))‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, norm_sub_sq_real, inner_sub_right,
        inner_smul_right, inner_smul_right, hw, hw', norm_smul,
        real_inner_self_eq_norm_sq, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_one, sq_abs]
      field_simp
      ring
    have h0 := norm_nonneg ((v : EuclideanSpace ℝ (Fin n)) + (2 * t / (1 + t ^ 2 * ‖w‖ ^ 2)) •
      (w - (t * ‖w‖ ^ 2) • (v : EuclideanSpace ℝ (Fin n))))
    nlinarith
  · refine Prod.ext ?_ ?_
    · simp [nul]
    · simp [nul]

variable (W : Submodule ℝ (Minkowski n →L[ℝ] Minkowski n))

private def PartC3_phi (v : Sph n) : W →ₗ[ℝ] Minkowski n where
  toFun X := X.1 (nul v) - (X.1 (nul v)).1 • nul v
  map_add' X Y := by
    simp only [Submodule.coe_add, add_apply, Prod.fst_add, add_smul]; abel
  map_smul' c X := by
    simp only [Submodule.coe_smul, smul_apply, Prod.smul_fst, smul_sub, smul_smul,
      smul_eq_mul, RingHom.id_apply]

private theorem PartC3_key (hc : ∀ X ∈ W, ∀ Y ∈ W, ∀ x, X (Y x) = Y (X x)) (v : Sph n)
    (hv : ∀ v', Module.finrank ℝ (LinearMap.ker (PartC3_phi W v)) ≤
      Module.finrank ℝ (LinearMap.ker (PartC3_phi W v')))
    (X : Minkowski n →L[ℝ] Minkowski n) (hX : X ∈ W) (hX0 : X ≠ 0) (l : ℝ)
    (hl : X (nul v) = l • nul v)
    (w : EuclideanSpace ℝ (Fin n)) (hw : inner ℝ (v : EuclideanSpace ℝ (Fin n)) w = 0) :
    X (X (0, w) - l • (0, w)) = l • (X (0, w) - l • (0, w)) := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht0 : ∀ k, t k ≠ 0 := fun k => by positivity
  have ht : Tendsto t U (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  choose vv hvv using fun k => PartC3_curve v w hw (t k)
  let d : ℕ → Minkowski n := fun k => (0, w - (t k * ‖w‖ ^ 2) • (v : EuclideanSpace ℝ (Fin n)))
  have hd : Tendsto d U (𝓝 (0, w)) := by
    have : Tendsto (fun s : ℝ =>
        ((0, w - (s * ‖w‖ ^ 2) • (v : EuclideanSpace ℝ (Fin n))) : Minkowski n))
        (𝓝 0) (𝓝 (0, w - ((0:ℝ) * ‖w‖ ^ 2) • (v : EuclideanSpace ℝ (Fin n)))) := by
      apply Continuous.tendsto; fun_prop
    have h := this.comp ht
    simp only [zero_mul, zero_smul, sub_zero] at h
    exact h
  have hvt : Tendsto (fun k => nul (vv k)) U (𝓝 (nul v)) := by
    have h1 :
        Tendsto (fun k => 2 * t k / (1 + t k ^ 2 * ‖w‖ ^ 2)) U
        (𝓝 (2 * 0 / (1 + 0 ^ 2 * ‖w‖ ^ 2))) :=
      (ht.const_mul 2).div (((ht.pow 2).mul_const _).const_add 1) (by norm_num)
    have := (h1.smul hd).const_add (nul v)
    rw [show nul v + (2 * 0 / (1 + 0 ^ 2 * ‖w‖ ^ 2)) • ((0, w) : Minkowski n) = nul v by simp]
      at this
    exact this.congr fun k => (hvv k).symm
  have hXp : PartC3_phi W v ⟨X, hX⟩ = 0 := by
    change X (nul v) - (X (nul v)).1 • nul v = 0
    rw [hl]; simp [nul_fst]
  obtain ⟨y, c, hc0, hy, hyt⟩ := PartC3_semi U (fun k => PartC3_phi W (vv k)) (PartC3_phi W v) (by
    intro y z hyz
    have hyz' : Tendsto (fun k => (y k).1) U (𝓝 z.1) := (continuous_subtype_val.tendsto z).comp hyz
    have h1 := PartC3_clm _ hyz' hvt
    exact h1.sub (((continuous_fst.tendsto _).comp h1).smul hvt)) (fun k => hv (vv k)) ⟨X, hX⟩
    (by intro h; exact hX0 (congrArg Subtype.val h)) hXp
  have hyt' : Tendsto (fun k => (y k).1) U (𝓝 (c • X)) :=
    (continuous_subtype_val.tendsto _).comp hyt
  let m : ℕ → ℝ := fun k => ((y k).1 (nul (vv k))).1
  have hm : Tendsto m U (𝓝 (c * l)) := by
    have h1 := (continuous_fst.tendsto _).comp (PartC3_clm _ hyt' hvt)
    have h2 : ((c • X) (nul v)).1 = c * l := by
      rw [smul_apply, hl]; simp [nul_fst]
    rw [h2] at h1; exact h1
  have hz : ∀ k, (y k).1 (X (d k) - l • d k) - m k • (X (d k) - l • d k) = 0 := by
    intro k
    have e1 : (y k).1 (nul (vv k)) = m k • nul (vv k) := sub_eq_zero.1 (hy k)
    have hs : (2 * t k / (1 + t k ^ 2 * ‖w‖ ^ 2)) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (ht0 k)) (by positivity)
    set r := (2 * t k / (1 + t k ^ 2 * ‖w‖ ^ 2)) with hr
    have e2 : r • d k = nul (vv k) - nul v := by rw [hvv k]; simp [d, hr]
    have e3 : r • (X (d k) - l • d k) = X (nul (vv k)) - l • nul (vv k) := by
      rw [smul_sub, ← map_smul, smul_comm, e2, map_sub, hl, smul_sub]; abel
    have e4 : r • ((y k).1 (X (d k) - l • d k) - m k • (X (d k) - l • d k)) = 0 := by
      rw [smul_sub, ← map_smul, smul_comm r (m k), e3, map_sub, map_smul, hc _ (y k).2 _ hX,
        e1, map_smul, smul_sub, smul_comm l]
      abel
    exact (smul_eq_zero.1 e4).resolve_left hs
  have hb : Tendsto (fun k => X (d k) - l • d k) U (𝓝 (X (0, w) - l • (0, w))) :=
    ((X.continuous.tendsto _).comp hd).sub (hd.const_smul l)
  have hlim := (PartC3_clm _ hyt' hb).sub (hm.smul hb)
  simp only [hz] at hlim
  have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [smul_apply, mul_smul, ← smul_sub] at h0
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hc0)

private theorem PartC3_step (hn : 3 ≤ n) (hc : ∀ X ∈ W, ∀ Y ∈ W, ∀ x, X (Y x) = Y (X x))
    (hs : ∀ X ∈ W, ∀ x y, lorentzForm (X x) y = -lorentzForm x (X y)) (v : Sph n)
    (hv : ∀ v', Module.finrank ℝ (LinearMap.ker (PartC3_phi W v)) ≤
      Module.finrank ℝ (LinearMap.ker (PartC3_phi W v')))
    (X : Minkowski n →L[ℝ] Minkowski n) (hX : X ∈ W) (hX0 : X ≠ 0) (l : ℝ)
    (hl : X (nul v) = l • nul v) :
    l = 0 ∧ ∀ y, lorentzForm y (nul v) = 0 → ∃ r : ℝ, X y = r • nul v := by
  have hsk : ∀ x, lorentzForm (X x) x = 0 := fun x => by
    have := hs X hX x x
    rw [lorentzForm_comm x] at this; linarith
  have hperp : ∀ w : EuclideanSpace ℝ (Fin n), inner ℝ (v : EuclideanSpace ℝ (Fin n)) w = 0 →
      lorentzForm ((0, w) : Minkowski n) (nul v) = 0 := fun w hw => by
    rw [lorentzForm_apply, nul_fst, nul_snd, real_inner_comm]; simp [hw]
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n), inner ℝ (v : EuclideanSpace ℝ (Fin n)) w = 0 →
      ∃ r : ℝ, X (0, w) - l • (0, w) = r • nul v := by
    intro w hw
    have hk := PartC3_key W hc v hv X hX hX0 l hl w hw
    set b : Minkowski n := X (0, w) - l • (0, w) with hb
    refine ⟨b.1, PartC3_null_eq b v ?_ ?_⟩
    · by_cases h0 : l = 0
      · have hb' : b = X (0, w) := by rw [hb, h0]; simp
        rw [h0, zero_smul] at hk
        nth_rw 1 [hb']
        rw [hs X hX, hk]; simp
      · have := hsk b
        rw [hk] at this
        simpa [h0] using this
    · rw [hb, map_sub, LinearMap.sub_apply, hs X hX, hl, map_smul, map_smul, LinearMap.smul_apply,
        hperp w hw]
      simp
  have hl0 : l = 0 := by
    have hker : LinearMap.ker ((innerSL ℝ (v : EuclideanSpace ℝ (Fin n))).toLinearMap) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hw' : inner ℝ (v : EuclideanSpace ℝ (Fin n)) w = 0 := by simpa using hw
    obtain ⟨r, hr⟩ := h1 w hw'
    have h2 := hsk (0, w)
    rw [sub_eq_iff_eq_add.1 hr, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, lorentzForm_comm (nul v), hperp w hw',
      lorentzForm_self] at h2
    simpa [hw0] using h2
  refine ⟨hl0, fun y hy => ?_⟩
  have h1' : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [lorentzForm_apply, nul_fst, nul_snd, mul_one] at hy
  obtain ⟨r, hr⟩ := h1 (y.2 - y.1 • (v : EuclideanSpace ℝ (Fin n))) (by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h1',
      real_inner_comm]; linarith)
  refine ⟨r, ?_⟩
  have hy' : y = y.1 • nul v + (0, y.2 - y.1 • (v : EuclideanSpace ℝ (Fin n))) := by
    refine Prod.ext ?_ ?_ <;> simp [nul]
  rw [hy', map_add, map_smul, hl, hl0]
  rw [hl0] at hr
  simpa using hr

private theorem PartC3_kill (X : Minkowski n →L[ℝ] Minkowski n)
    (hs : ∀ x y, lorentzForm (X x) y = -lorentzForm x (X y)) (v v' : Sph n) (hne : v ≠ v')
    (h : ∀ y, lorentzForm y (nul v) = 0 → ∃ r : ℝ, X y = r • nul v) (h' : X (nul v') = 0) :
    X = 0 := by
  have h0 := PartC3_nul_ne hne
  have h0' := PartC3_nul_ne hne.symm
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨r, hr⟩ := h (x - (lorentzForm x (nul v) / lorentzForm (nul v') (nul v)) • nul v') (by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ h0', sub_self])
  rw [map_sub, map_smul, h', smul_zero, sub_zero] at hr
  have h2 := hs x (nul v')
  rw [hr, h', map_smul, LinearMap.smul_apply, map_zero, neg_zero, smul_eq_mul] at h2
  rw [hr, (mul_eq_zero.1 h2).resolve_right h0]; simp

private theorem PartC3_E0 (hn : 3 ≤ n) (hc : ∀ X ∈ W, ∀ Y ∈ W, ∀ x, X (Y x) = Y (X x))
    (hs : ∀ X ∈ W, ∀ x y, lorentzForm (X x) y = -lorentzForm x (X y)) :
    ∃ v : Sph n, ∀ X ∈ W, X ≠ 0 → ∀ t : ℝ, X (nul v) ≠ t • nul v := by
  by_contra hcon
  push Not at hcon
  have hne : (Set.univ : Set (Sph n)).Nonempty :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩, trivial⟩
  obtain ⟨v, -, hv⟩ := WellFounded.has_min
    (measure (fun v => Module.finrank ℝ (LinearMap.ker (PartC3_phi W v)))).wf _ hne
  have hv' : ∀ v', Module.finrank ℝ (LinearMap.ker (PartC3_phi W v)) ≤
      Module.finrank ℝ (LinearMap.ker (PartC3_phi W v')) := fun v' => not_lt.1 (hv v' trivial)
  obtain ⟨X, hX, hX0, l, hl⟩ := hcon v
  obtain ⟨rfl, hXr⟩ := PartC3_step W hn hc hs v hv' X hX hX0 l hl
  rw [zero_smul] at hl
  have hvn : v ≠ -v := by
    intro h
    have h1 : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have h2 : (v : EuclideanSpace ℝ (Fin n)) = -v := congrArg Subtype.val h
    have h3 : (2 : ℝ) • (v : EuclideanSpace ℝ (Fin n)) = 0 := by
      rw [two_smul]; nth_rw 1 [h2]; simp
    rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero] at h1; simp at h1
  obtain ⟨X', hX', hX0', m, hm⟩ := hcon (-v)
  have hn0 := PartC3_nul_ne hvn
  set a := X (nul (-v)) with ha
  have ha0 : a ≠ 0 := fun h => hX0 (PartC3_kill X (hs X hX) v (-v) hvn hXr h)
  have hav : lorentzForm a (nul v) = 0 := by rw [ha, hs X hX, hl]; simp
  obtain ⟨s, hs'⟩ := hXr a hav
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hs'
    have h1 : lorentzForm a a = 0 := by nth_rw 1 [ha]; rw [hs X hX, hs']; simp
    have h2 := PartC3_null_eq a v h1 hav
    have h3 : lorentzForm a (nul (-v)) = 0 := by
      have := hs X hX (nul (-v)) (nul (-v))
      rw [lorentzForm_comm (nul (-v))] at this; rw [ha]; linarith
    rw [h2, map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
    rw [(mul_eq_zero.1 h3).resolve_right hn0, zero_smul] at h2
    exact ha0 h2
  have h1 : X' (nul v) = m • nul v := by
    have e1 : X' a = m • a := by rw [ha, hc X' hX' X hX, hm, map_smul]
    have e2 : X' (X a) = m • X a := by rw [hc X' hX' X hX, e1, map_smul]
    rw [hs', map_smul, smul_comm m] at e2
    exact smul_right_injective _ hs0 e2
  obtain ⟨rfl, hr'⟩ := PartC3_step W hn hc hs v hv' X' hX' hX0' m h1
  exact hX0' (PartC3_kill X' (hs X' hX') v (-v) hvn hr' (by simpa using hm))

end Mostow

end PartC3a

noncomputable section PartC3b

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private def PartC3_al (v : Sph n) (z : Minkowski n) : ℝ :=
  (z.1 + inner ℝ (v : EuclideanSpace ℝ (Fin n)) z.2) / 2
private def PartC3_be (v : Sph n) (z : Minkowski n) : ℝ :=
  (z.1 - inner ℝ (v : EuclideanSpace ℝ (Fin n)) z.2) / 2
private def PartC3_boost (v : Sph n) (s : ℝ) (z : Minkowski n) : Minkowski n :=
  z + ((s - 1) * PartC3_al v z) • nul v + ((s⁻¹ - 1) * PartC3_be v z) • nul (-v)

private theorem PartC3_norm (v : Sph n) : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp

private theorem PartC3_norm_nul (v : Sph n) : ‖nul v‖ = 1 := by
  rw [Prod.norm_def, nul_fst, nul_snd, PartC3_norm]; simp

private theorem PartC3_al_le (v : Sph n) (z : Minkowski n) :
    |PartC3_al v z| ≤ ‖z‖ ∧ |PartC3_be v z| ≤ ‖z‖ := by
  have h1 := abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin n)) z.2
  rw [PartC3_norm, one_mul] at h1
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h3 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h4 := abs_le.1 (h1.trans h2)
  have h5 := abs_le.1 h3
  unfold PartC3_al PartC3_be
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

private theorem PartC3_boost_al (v : Sph n) {s : ℝ} (_hs : 0 < s) (z : Minkowski n) :
    PartC3_al v (PartC3_boost v s z) = s * PartC3_al v z ∧
    PartC3_be v (PartC3_boost v s z) = s⁻¹ * PartC3_be v z := by
  have h1 : inner ℝ (v : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) = 1 := by
    rw [real_inner_self_eq_norm_sq, PartC3_norm]; norm_num
  have h2 : (PartC3_boost v s z).1 = z.1 + (s - 1) * PartC3_al v z + (s⁻¹ - 1) * PartC3_be v z := by
    simp [PartC3_boost, nul]
  have h3 : inner ℝ (v : EuclideanSpace ℝ (Fin n)) (PartC3_boost v s z).2 =
      inner ℝ (v : EuclideanSpace ℝ (Fin n)) z.2 + (s - 1) * PartC3_al v z -
      (s⁻¹ - 1) * PartC3_be v z := by
    simp only [PartC3_boost, nul, Prod.snd_add, Prod.smul_snd, inner_add_right,
      inner_smul_right, h1, coe_neg_sphere, inner_neg_right]
    ring
  constructor
  · rw [PartC3_al, h2, h3, PartC3_al, PartC3_be]; ring
  · rw [PartC3_be, h2, h3, PartC3_al, PartC3_be]; ring

private theorem PartC3_boost_boost (v : Sph n) {s : ℝ} (hs : 0 < s) (z : Minkowski n) :
    PartC3_boost v s (PartC3_boost v s⁻¹ z) = z := by
  obtain ⟨h1, h2⟩ := PartC3_boost_al v (inv_pos.2 hs) z
  rw [PartC3_boost, h1, h2, PartC3_boost, inv_inv]
  have e1 : (s - 1) * (s⁻¹ * PartC3_al v z) = -((s⁻¹ - 1) * PartC3_al v z) := by field_simp; ring
  have e2 : (s⁻¹ - 1) * (s * PartC3_be v z) = -((s - 1) * PartC3_be v z) := by field_simp; ring
  rw [e1, e2, neg_smul, neg_smul]; abel

private theorem PartC3_boost_pos (v : Sph n) {s : ℝ} (hs : 0 < s) :
    IsPositiveLorentzMap (PartC3_boost v s) := by
  have hform : ∀ x y, lorentzForm (PartC3_boost v s x) (PartC3_boost v s y) = lorentzForm x y := by
    intro x y
    have a1 : lorentzForm (nul v) (nul (-v)) = -2 := by
      rw [lorentzForm_apply, nul_fst, nul_fst, nul_snd, nul_snd, coe_neg_sphere, inner_neg_right,
        real_inner_self_eq_norm_sq, PartC3_norm]; norm_num
    have a2 : ∀ z, lorentzForm z (nul v) = -2 * PartC3_be v z := fun z => by
      rw [lorentzForm_apply, nul_fst, nul_snd, PartC3_be, real_inner_comm]; ring
    have a3 : ∀ z, lorentzForm z (nul (-v)) = -2 * PartC3_al v z := fun z => by
      rw [lorentzForm_apply, nul_fst, nul_snd, PartC3_al, coe_neg_sphere, inner_neg_right,
        real_inner_comm]; ring
    have h1 : inner ℝ (v : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) = 1 := by
      rw [real_inner_self_eq_norm_sq, PartC3_norm]; norm_num
    have b1 : PartC3_al v (nul v) = 1 := by rw [PartC3_al, nul_fst, nul_snd, h1]; norm_num
    have b2 : PartC3_be v (nul v) = 0 := by rw [PartC3_be, nul_fst, nul_snd, h1]; norm_num
    have b3 : PartC3_al v (nul (-v)) = 0 := by
      rw [PartC3_al, nul_fst, nul_snd, coe_neg_sphere, inner_neg_right, h1]; norm_num
    have b4 : PartC3_be v (nul (-v)) = 1 := by
      rw [PartC3_be, nul_fst, nul_snd, coe_neg_sphere, inner_neg_right, h1]; norm_num
    simp only [PartC3_boost, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, a1, b2, b3, lorentzForm_comm (nul (-v)) (nul v), lorentzForm_comm (nul v) y,
      lorentzForm_comm (nul (-v)) y, a2, a3]
    field_simp
    ring
  refine ⟨hform, fun x hx => ⟨?_, ?_⟩⟩
  · unfold IsTimelike; rw [hform]; exact hx.1
  · have h := (isFutureTimelike_iff x).1 hx
    have h1 := abs_real_inner_le_norm (v : EuclideanSpace ℝ (Fin n)) x.2
    rw [PartC3_norm, one_mul] at h1
    have h2 := abs_le.1 h1
    have h3 : 0 < PartC3_al v x := by unfold PartC3_al; linarith [h2.1]
    have h4 : 0 < PartC3_be v x := by unfold PartC3_be; linarith [h2.2]
    have h5 : (PartC3_boost v s x).1 = s * PartC3_al v x + s⁻¹ * PartC3_be v x := by
      simp only [PartC3_boost, nul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      unfold PartC3_al PartC3_be; ring
    rw [h5]; positivity

private theorem PartC3_boost_norm (v : Sph n) {s : ℝ} (hs : 0 < s) (z : Minkowski n) :
    ‖PartC3_boost v s z‖ ≤ (3 + s + s⁻¹) * ‖z‖ := by
  obtain ⟨h1, h2⟩ := PartC3_al_le v z
  have hi : 0 < s⁻¹ := inv_pos.2 hs
  have e1 : |s - 1| ≤ s + 1 := by rw [abs_le]; constructor <;> linarith
  have e2 : |s⁻¹ - 1| ≤ s⁻¹ + 1 := by rw [abs_le]; constructor <;> linarith
  calc _ ≤ ‖z‖ + |s - 1| * |PartC3_al v z| + |s⁻¹ - 1| * |PartC3_be v z| := by
        refine (norm_add₃_le).trans ?_
        rw [norm_smul, norm_smul, PartC3_norm_nul, PartC3_norm_nul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, mul_one, mul_one]
    _ ≤ ‖z‖ + (s + 1) * ‖z‖ + (s⁻¹ + 1) * ‖z‖ := by gcongr
    _ = _ := by ring

private theorem PartC3_boost_low (v : Sph n) {s : ℝ} (hs : 1 ≤ s) (z : Minkowski n) :
    ∃ t : ℝ, ‖PartC3_boost v s z - t • nul v‖ ≤ 4 * ‖z‖ := by
  obtain ⟨h1, h2⟩ := PartC3_al_le v z
  refine ⟨s * PartC3_al v z, ?_⟩
  have hi : 0 < s⁻¹ := inv_pos.2 (by linarith)
  have hi1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have e2 : |s⁻¹ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e : PartC3_boost v s z - (s * PartC3_al v z) • nul v =
      z + (-PartC3_al v z) • nul v + ((s⁻¹ - 1) * PartC3_be v z) • nul (-v) := by
    rw [PartC3_boost, sub_mul, one_mul, sub_smul, neg_smul]; abel
  rw [e]
  calc _ ≤ ‖z‖ + |PartC3_al v z| + |s⁻¹ - 1| * |PartC3_be v z| := by
        refine (norm_add₃_le).trans ?_
        rw [norm_smul, norm_smul, PartC3_norm_nul, PartC3_norm_nul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_neg, abs_mul, mul_one, mul_one]
    _ ≤ ‖z‖ + ‖z‖ + 1 * ‖z‖ := by gcongr
    _ ≤ _ := by linarith [norm_nonneg z]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC3_sep (hn : 3 ≤ n) : ∃ c : ℝ, 0 < c ∧ ∀ A : Set G,
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, ‖L.ρ a - 1‖ < c) →
    ∃ v : Sph n, ∀ a ∈ A, ∀ t : ℝ, c * ‖L.ρ a - 1‖ ≤ ‖(L.ρ a - 1) (nul v) - t • nul v‖ := by
  by_contra hcon
  push Not at hcon
  choose A hA hsm hv using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  have hU0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) U (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  let N : G → (Minkowski n →L[ℝ] Minkowski n) := fun a => ‖L.ρ a - 1‖⁻¹ • (L.ρ a - 1)
  let Y : Set (Minkowski n →L[ℝ] Minkowski n) :=
    {X | ∃ a : ℕ → G, (∀ k, a k ∈ A k ∧ L.ρ (a k) - 1 ≠ 0) ∧ Tendsto (fun k => N (a k)) U (𝓝 X)}
  have hYc : ∀ X ∈ Y, ∀ X' ∈ Y, X * X' = X' * X := by
    rintro X ⟨a, ha, haX⟩ X' ⟨b, hb, hbX⟩
    have h1 := haX.mul hbX
    have h2 := hbX.mul haX
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    have h3 : Commute (L.ρ (a k)) (L.ρ (b k)) := by
      change L.ρ (a k) * L.ρ (b k) = L.ρ (b k) * L.ρ (a k)
      rw [← map_mul, ← map_mul, hA k _ (ha k).1 _ (hb k).1]
    have h4 : Commute (L.ρ (a k) - 1) (L.ρ (b k) - 1) :=
      (h3.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
    exact ((h4.smul_left _).smul_right _).symm.eq
  have hYs : ∀ X ∈ Y, ∀ x y, lorentzForm (X x) y = -lorentzForm x (X y) := by
    rintro X ⟨a, ha, haX⟩ x y
    have hcont : Continuous (fun p : Minkowski n × Minkowski n => lorentzForm p.1 p.2) := by
      simp only [lorentzForm_apply]; fun_prop
    have e0 : Tendsto (fun k => ‖L.ρ (a k) - 1‖) U (𝓝 0) :=
      squeeze_zero (fun k => norm_nonneg _) (fun k => (hsm k _ (ha k).1).le) hU0
    have hx := PartC3_clm _ haX (tendsto_const_nhds (x := x))
    have hy := PartC3_clm _ haX (tendsto_const_nhds (x := y))
    have l1 := (hcont.tendsto (X x, y)).comp (hx.prodMk_nhds tendsto_const_nhds)
    have l2 := (hcont.tendsto (x, X y)).comp ((tendsto_const_nhds (x := x)).prodMk_nhds hy)
    have l3 := (hcont.tendsto (X x, X y)).comp (hx.prodMk_nhds hy)
    have l4 := (l1.add l2).add (e0.mul l3)
    have h0 : ∀ k, lorentzForm (N (a k) x) y + lorentzForm x (N (a k) y) +
        ‖L.ρ (a k) - 1‖ * lorentzForm (N (a k) x) (N (a k) y) = 0 := by
      intro k
      have hne : ‖L.ρ (a k) - 1‖ ≠ 0 := norm_ne_zero_iff.2 (ha k).2
      have hr : ∀ z, L.ρ (a k) z = z + ‖L.ρ (a k) - 1‖ • N (a k) z := by
        intro z
        simp only [N, smul_apply, smul_smul, mul_inv_cancel₀ hne, one_smul]
        simp
      have h1 := L.form (a k) x y
      rw [hr x, hr y] at h1
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
      apply mul_left_cancel₀ hne
      linarith
    have h5 := tendsto_nhds_unique (l4.congr h0) tendsto_const_nhds
    simp only [zero_mul, add_zero] at h5
    linarith
  obtain ⟨v, hvv⟩ := PartC3_E0 (Submodule.span ℝ Y) hn (by
    intro X hX X' hX' x
    have h1 : X * X' = X' * X := by
      induction hX using Submodule.span_induction with
      | mem X hX =>
        induction hX' using Submodule.span_induction with
        | mem X' hX' => exact hYc X hX X' hX'
        | zero => simp
        | add p q _ _ hp hq => rw [mul_add, add_mul, hp, hq]
        | smul c p _ hp => rw [mul_smul_comm, smul_mul_assoc, hp]
      | zero => simp
      | add p q _ _ hp hq => rw [mul_add, add_mul, hp, hq]
      | smul c p _ hp => rw [mul_smul_comm, smul_mul_assoc, hp]
    exact congrArg (fun T : Minkowski n →L[ℝ] Minkowski n => T x) h1) (by
    intro X hX x y
    induction hX using Submodule.span_induction with
    | mem X hX => exact hYs X hX x y
    | zero => simp
    | add p q _ _ hp hq =>
      simp only [add_apply, map_add, LinearMap.add_apply, hp, hq]; ring
    | smul c p _ hp =>
      simp only [smul_apply, map_smul, LinearMap.smul_apply, hp, smul_eq_mul]; ring)
  choose a ha t ht using fun k => hv k v
  have hne : ∀ k, L.ρ (a k) - 1 ≠ 0 := by
    intro k h0
    have := ht k
    rw [h0, norm_zero, mul_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have hN1 : ∀ k, ‖N (a k)‖ = 1 := fun k => norm_smul_inv_norm (hne k)
  obtain ⟨X, hX, haX⟩ :=
    (isCompact_sphere (0 : Minkowski n →L[ℝ] Minkowski n) 1).ultrafilter_le_nhds
    (U.map (fun k => N (a k))) (by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' (fun k => by simp [hN1 k])))
  have haX' : Tendsto (fun k => N (a k)) U (𝓝 X) := haX
  have hX0 : X ≠ 0 := by rintro rfl; simp at hX
  refine hvv X (Submodule.subset_span ⟨a, fun k => ⟨ha k, hne k⟩, haX'⟩) hX0 (X (nul v)).1 ?_
  let m : ℕ → ℝ := fun k => ‖L.ρ (a k) - 1‖⁻¹ * t k
  have hz : Tendsto (fun k => N (a k) (nul v) - m k • nul v) U (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hU0
    have hp : 0 < ‖L.ρ (a k) - 1‖ := norm_pos_iff.2 (hne k)
    have e : N (a k) (nul v) - m k • nul v =
        ‖L.ρ (a k) - 1‖⁻¹ • ((L.ρ (a k) - 1) (nul v) - t k • nul v) := by
      change ‖L.ρ (a k) - 1‖⁻¹ • ((L.ρ (a k) - 1) (nul v)) - (‖L.ρ (a k) - 1‖⁻¹ * t k) • nul v = _
      rw [smul_sub, smul_smul]
    rw [e, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hp, mul_comm]
    exact (ht k).le
  have hNv := PartC3_clm _ haX' (tendsto_const_nhds (x := nul v))
  have hmv : Tendsto (fun k => m k • nul v) U (𝓝 (X (nul v))) := by
    simpa using hNv.sub hz
  have hm : Tendsto m U (𝓝 (X (nul v)).1) := by
    have := (continuous_fst.tendsto _).comp hmv
    refine this.congr fun k => ?_
    simp [nul]
  exact tendsto_nhds_unique hmv (hm.smul_const _)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C3_expand (hn : 3 ≤ n) : ∃ η0 : ℝ, 0 < η0 ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ A : Set G,
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, ‖L.ρ a - 1‖ < η0) →
    ∃ h : G, ‖L.ρ h‖ ≤ C0 ∧ ‖L.ρ h⁻¹‖ ≤ C0 ∧
    ∀ a ∈ A, 2 * ‖L.ρ a - 1‖ ≤ ‖L.ρ (h⁻¹ * a * h) - 1‖ := by
  obtain ⟨c, hc, hsep⟩ := PartC3_sep L hn
  set s : ℝ := 1 + 8 / c with hs
  have hs1 : 1 ≤ s := by rw [hs]; have : 0 < 8 / c := by positivity
                         linarith
  have hs0 : 0 < s := by linarith
  have hi : 0 < s⁻¹ := inv_pos.2 hs0
  refine ⟨c, hc, 3 + s + s⁻¹, by linarith, fun A hA hAs => ?_⟩
  obtain ⟨v, hv⟩ := hsep A hA hAs
  obtain ⟨h, hh⟩ := L.surj _ (PartC3_boost_pos v hs0)
  have hinv : ∀ z, L.ρ h⁻¹ (L.ρ h z) = z := fun z => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hinv' : ∀ z, L.ρ h (L.ρ h⁻¹ z) = z := fun z => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hh' : ∀ z, L.ρ h⁻¹ z = PartC3_boost v s⁻¹ z := fun z => by
    have := hinv (PartC3_boost v s⁻¹ z)
    rwa [hh, PartC3_boost_boost v hs0] at this
  refine ⟨h, ?_, ?_, fun a ha => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z => ?_
    rw [hh]; exact PartC3_boost_norm v hs0 z
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z => ?_
    rw [hh']; refine (PartC3_boost_norm v hi z).trans (le_of_eq ?_)
    rw [inv_inv]; ring
  · set X := L.ρ a - 1 with hX
    have hhv : L.ρ h (nul v) = s • nul v := by
      have h1 : inner ℝ (v : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) = 1 := by
        rw [real_inner_self_eq_norm_sq, PartC3_norm]; norm_num
      have h2 : PartC3_al v (nul v) = 1 := by rw [PartC3_al, nul_fst, nul_snd, h1]; norm_num
      have h3 : PartC3_be v (nul v) = 0 := by rw [PartC3_be, nul_fst, nul_snd, h1]; norm_num
      rw [hh, PartC3_boost, h2, h3, mul_zero, zero_smul, add_zero, mul_one, sub_smul,
        one_smul]; abel
    set z := L.ρ h⁻¹ (X (nul v)) with hzdef
    have e1 : (L.ρ (h⁻¹ * a * h) - 1) (nul v) = s • z := by
      have e2 : (L.ρ (h⁻¹ * a * h)) (nul v) = L.ρ h⁻¹ (L.ρ a (L.ρ h (nul v))) := by
        rw [map_mul, map_mul]; rfl
      have e3 : X (nul v) = L.ρ a (nul v) - nul v := by simp [hX]
      have e4 : L.ρ h⁻¹ (s • nul v) = nul v := by rw [← hhv, hinv]
      rw [_root_.sub_apply, e2, hhv, hzdef, e3, map_sub, smul_sub, ← map_smul (L.ρ h⁻¹) s (nul v),
        e4, map_smul, map_smul]
      simp
    have e5 : s * ‖z‖ ≤ ‖L.ρ (h⁻¹ * a * h) - 1‖ := by
      have := (L.ρ (h⁻¹ * a * h) - 1).le_opNorm (nul v)
      rwa [e1, PartC3_norm_nul, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at this
    obtain ⟨t, ht⟩ := PartC3_boost_low v hs1 z
    rw [← hh, hzdef, hinv'] at ht
    have e6 := (hv a ha t).trans ht
    rw [← hX, ← hzdef] at e6
    have e7 : 8 / c * ‖z‖ ≤ s * ‖z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); rw [hs]; linarith
    have e8 : 2 * ‖X‖ ≤ 8 / c * ‖z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    linarith

end Mostow

end PartC3b

noncomputable section PartC4

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
open scoped Pointwise
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem partC4_norm_one : ‖(1 : Minkowski n →L[ℝ] Minkowski n)‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

private theorem partC4_finmin {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℝ)
    (hf : ∀ a ∈ S, 0 < f a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, δ ≤ f a := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨a, ha, hm⟩ := hS.exists_minimalFor f S h
    refine ⟨f a, hf a ha, fun b hb => ?_⟩
    rcases le_total (f a) (f b) with h1 | h1
    · exact h1
    · exact hm hb h1

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem partC4_finite {Γ : Subgroup G} (hΓ : IsDiscrete (Γ : Set G)) {K : Set G}
    (hK : IsCompact K) (R : ℝ) : {φ : G | φ ∈ Γ ∧ ∃ k ∈ K, L.size φ k ≤ R}.Finite := by
  have hd : DiscreteTopology Γ := hΓ.to_subtype
  have hcl : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hC : IsCompact (K * {g | ‖L.ρ g‖ ≤ R + 1} * K⁻¹) := (hK.mul (L.proper _)).mul hK.inv
  have hfin : ((K * {g | ‖L.ρ g‖ ≤ R + 1} * K⁻¹) ∩ (Γ : Set G)).Finite :=
    (hC.inter_right hcl).finite (hΓ.mono inter_subset_right)
  refine hfin.subset ?_
  rintro φ ⟨hφ, k, hk, hs⟩
  refine ⟨⟨k * (k⁻¹ * φ * k), ⟨k, hk, _, ?_, rfl⟩, k⁻¹, by simpa using hk, by group⟩, hφ⟩
  change ‖L.ρ (k⁻¹ * φ * k)‖ ≤ R + 1
  have h1 : L.ρ (k⁻¹ * φ * k) = (L.ρ (k⁻¹ * φ * k) - 1) + 1 := by abel
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add hs partC4_norm_one)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partC4_size_pos {γ : G} (h : γ ≠ 1) (g : G) : 0 < L.size γ g := by
  unfold LM.size
  rw [norm_pos_iff, sub_ne_zero]
  intro h1
  rw [← map_one L.ρ] at h1
  have h2 := L.inj h1
  apply h
  have : γ = g * (g⁻¹ * γ * g) * g⁻¹ := by group
  rw [this, h2]; group

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem partC4_lower {Γ : Subgroup G} (hΓ : IsDiscrete (Γ : Set G)) (g : G) :
    ∃ m : ℝ, 0 < m ∧ ∀ γ ∈ Γ, γ ≠ 1 → m ≤ L.size γ g := by
  have h := partC4_finite L hΓ (isCompact_singleton (x := g)) 1
  obtain ⟨δ, hδ, hd⟩ := partC4_finmin (S := {φ | φ ∈ Γ ∧ L.size φ g ≤ 1 ∧ φ ≠ 1})
    (h.subset (fun φ hφ => ⟨hφ.1, g, rfl, hφ.2.1⟩)) (fun φ => L.size φ g)
    (fun φ hφ => partC4_size_pos L hφ.2.2 g)
  refine ⟨min δ 1, lt_min hδ one_pos, fun γ hγ h1 => ?_⟩
  rcases le_total (L.size γ g) 1 with h2 | h2
  · exact (min_le_left _ _).trans (hd γ ⟨hγ, h2, h1⟩)
  · exact (min_le_right _ _).trans h2

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partC4_size_conj (γ g h : G) : L.size (h⁻¹ * γ * h) (h⁻¹ * g) = L.size γ g := by
  unfold LM.size
  congr 3; group

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partC4_size_mul (γ g h : G) :
    L.size γ (g * h) ≤ ‖L.ρ h⁻¹‖ * L.size γ g * ‖L.ρ h‖ := by
  unfold LM.size
  have : L.ρ ((g * h)⁻¹ * γ * (g * h)) - 1 = L.ρ h⁻¹ * (L.ρ (g⁻¹ * γ * g) - 1) * L.ρ h := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
    congr 2; group
  rw [this]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partC4_nonunip {φ : G} (h : ¬ L.Unip φ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, δ ≤ L.size φ g := by
  by_contra hcon
  push Not at hcon
  apply h
  have key : ∀ t : ℝ, (t • (1 : Minkowski n →L[ℝ] Minkowski n) - (L.ρ φ - 1)).det =
      (t • (1 : Minkowski n →L[ℝ] Minkowski n) - 0).det := by
    intro t
    have hcl : IsClosed {A : Minkowski n →L[ℝ] Minkowski n |
        (t • (1 : Minkowski n →L[ℝ] Minkowski n) - A).det =
        (t • (1 : Minkowski n →L[ℝ] Minkowski n) - (L.ρ φ - 1)).det} :=
      isClosed_eq (ContinuousLinearMap.continuous_det.comp (continuous_const.sub continuous_id))
        continuous_const
    have h0 : (0 : Minkowski n →L[ℝ] Minkowski n) ∈ closure {A : Minkowski n →L[ℝ] Minkowski n |
        (t • (1 : Minkowski n →L[ℝ] Minkowski n) - A).det =
        (t • (1 : Minkowski n →L[ℝ] Minkowski n) - (L.ρ φ - 1)).det} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨g, hg⟩ := hcon ε hε
      refine ⟨L.ρ (g⁻¹ * φ * g) - 1, ?_, by rw [dist_eq_norm, zero_sub, norm_neg]; exact hg⟩
      have e : t • (1 : Minkowski n →L[ℝ] Minkowski n) - (L.ρ (g⁻¹ * φ * g) - 1) =
          L.ρ g⁻¹ * (t • (1 : Minkowski n →L[ℝ] Minkowski n) - (L.ρ φ - 1)) * L.ρ g := by
        have h1 : L.ρ g⁻¹ * L.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        rw [mul_sub, sub_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, h1,
          map_mul, map_mul]
      have h1 : L.ρ g⁻¹ * L.ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have hm : ∀ A B : Minkowski n →L[ℝ] Minkowski n, (A * B).det = A.det * B.det := by
        intro A B
        exact map_mul LinearMap.det (A : Minkowski n →ₗ[ℝ] Minkowski n) B
      have h2 : (L.ρ g⁻¹).det * (L.ρ g).det = 1 := by
        rw [← hm, h1]; exact map_one LinearMap.det
      change (_ : Minkowski n →L[ℝ] Minkowski n).det = _
      rw [e, hm, hm, mul_right_comm, h2, one_mul]
    exact (hcl.closure_subset h0).symm
  set N : Minkowski n →ₗ[ℝ] Minkowski n := ((L.ρ φ - 1 : Minkowski n →L[ℝ] Minkowski n) :
    Minkowski n →ₗ[ℝ] Minkowski n) with hN
  have hchar : N.charpoly = Polynomial.X ^ Module.finrank ℝ (Minkowski n) := by
    apply Polynomial.funext
    intro t
    rw [LinearMap.eval_charpoly, Polynomial.eval_pow, Polynomial.eval_X]
    have h3 := key t
    have h4 : (t • (1 : Minkowski n →L[ℝ] Minkowski n) - 0).det =
        t ^ Module.finrank ℝ (Minkowski n) := by
      rw [sub_zero]
      change LinearMap.det (t • (1 : Minkowski n →ₗ[ℝ] Minkowski n)) = _
      rw [LinearMap.det_smul, map_one, mul_one]
    rw [← h4, ← h3]
    rfl
  have hz := LinearMap.aeval_self_charpoly N
  rw [hchar, map_pow, Polynomial.aeval_X] at hz
  refine ⟨Module.finrank ℝ (Minkowski n), ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have h5 := LinearMap.congr_fun hz x
  have h6 : ∀ k : ℕ, ∀ y, ((L.ρ φ - 1) ^ k) y = (N ^ k) y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [pow_succ, pow_succ]; exact ih _
  rw [h6, h5]; rfl

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
/-- for `n ≥ 3` and any discrete subgroup `Γ`, one step moving base point `g` to `g'` that at
least doubles `L.size γ` for every `γ ∈ Γ` with `L.size γ g < η0` -/
private theorem partC4_step (hn : 3 ≤ n) : ∃ η0 : ℝ, 0 < η0 ∧ ∃ C0 : ℝ, 1 ≤ C0 ∧
    ∀ Γ : Subgroup G, IsDiscrete (Γ : Set G) → ∀ g : G, ∃ g' : G,
      (∀ γ ∈ Γ, L.size γ g < η0 → 2 * L.size γ g ≤ L.size γ g') ∧
      (∀ γ, L.size γ g' ≤ C0 ^ 2 * L.size γ g) ∧ (∀ γ, L.size γ g ≤ C0 ^ 2 * L.size γ g') ∧
      ‖L.ρ (g'⁻¹ * g)‖ ≤ C0 := by
  obtain ⟨η2, h2, hcomm⟩ := C2_comm L
  obtain ⟨η3, h3, C0, hC0, hexp⟩ := C3_expand L hn
  refine ⟨min η2 η3, lt_min h2 h3, C0, hC0, fun Γ hΓ g => ?_⟩
  obtain ⟨h, hh1, hh2, hh⟩ := hexp {a | ∃ γ ∈ Γ, L.size γ g < min η2 η3 ∧ a = g⁻¹ * γ * g} (by
      rintro _ ⟨γ, hγ, hs, rfl⟩ _ ⟨γ', hγ', hs', rfl⟩
      have := hcomm Γ hΓ g γ hγ γ' hγ' (hs.trans_le (min_le_left _ _))
        (hs'.trans_le (min_le_left _ _))
      calc g⁻¹ * γ * g * (g⁻¹ * γ' * g) = g⁻¹ * (γ * γ') * g := by group
        _ = g⁻¹ * (γ' * γ) * g := by rw [this]
        _ = _ := by group) (by
      rintro _ ⟨γ, hγ, hs, rfl⟩
      exact hs.trans_le (min_le_right _ _))
  have hbd : ∀ (γ a b : G), ‖L.ρ b‖ ≤ C0 → ‖L.ρ b⁻¹‖ ≤ C0 →
      L.size γ (a * b) ≤ C0 ^ 2 * L.size γ a := by
    intro γ a b hb hb'
    refine (partC4_size_mul L γ a b).trans ?_
    have h0 : 0 ≤ L.size γ a := norm_nonneg _
    calc ‖L.ρ b⁻¹‖ * L.size γ a * ‖L.ρ b‖ ≤ C0 * L.size γ a * C0 := by gcongr
      _ = _ := by ring
  refine ⟨g * h, fun γ hγ hs => ?_, fun γ => hbd γ g h hh1 hh2, fun γ => ?_, ?_⟩
  · have := hh _ ⟨γ, hγ, hs, rfl⟩
    have e : (g * h)⁻¹ * γ * (g * h) = h⁻¹ * (g⁻¹ * γ * g) * h := by group
    unfold LM.size
    rw [e]; exact this
  · have := hbd γ (g * h) h⁻¹ hh2 (by rwa [inv_inv])
    rwa [mul_inv_cancel_right] at this
  · have e : (g * h)⁻¹ * g = h⁻¹ := by group
    rw [e]; exact hh2

private theorem C4_unip (hn : 3 ≤ n) {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : Set G, IsCompact K ∧ ∀ g, (∃ γ ∈ Γ, γ⁻¹ * g ∈ K) ∨
      ∃ u ∈ Γ, u ≠ 1 ∧ L.Unip u ∧ L.size u g < ε := by
  obtain ⟨η0, h0, C0, hC0, hstep⟩ := partC4_step L hn
  have hC2 : 0 < C0 ^ 2 := by positivity
  have h1 : 0 < η0 / C0 ^ 2 := by positivity
  obtain ⟨K1, hK1, hthick⟩ := C1_thick μ L h h1
  set η1 := η0 / C0 ^ 2 with hη1
  have hη : C0 ^ 2 * η1 = η0 := by rw [hη1]; field_simp
  have h10 : η1 ≤ η0 := by
    rw [← hη]; nlinarith [one_le_pow₀ hC0 (n := 2)]
  -- finite set and uniform bound
  have hΦ := partC4_finite L h.disc hK1 η0
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ φ ∈ {φ : G | φ ∈ Γ ∧ ∃ k ∈ K1, L.size φ k ≤ η0}, ¬ L.Unip φ →
      ∀ g, δ ≤ L.size φ g := by
    have hch : ∀ φ : G, ∃ δ : ℝ, 0 < δ ∧ (¬ L.Unip φ → ∀ g, δ ≤ L.size φ g) := by
      intro φ
      by_cases hu : L.Unip φ
      · exact ⟨1, one_pos, fun h => absurd hu h⟩
      · obtain ⟨δ, hd, hd'⟩ := partC4_nonunip L hu
        exact ⟨δ, hd, fun _ => hd'⟩
    choose d hd hd' using hch
    obtain ⟨δ, hd1, hd2⟩ := partC4_finmin hΦ d (fun φ _ => hd φ)
    exact ⟨δ, hd1, fun φ hφ hu g => (hd2 φ hφ).trans (hd' φ hu g)⟩
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  obtain ⟨J0, hJ0⟩ : ∃ J0 : ℕ, η1 / 2 ^ J0 < min δ ε := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (η1 / min δ ε) (one_lt_two (α := ℝ))
    refine ⟨N, ?_⟩
    have hm : 0 < min δ ε := lt_min hδ0 hε
    rw [div_lt_iff₀ hm] at hN
    rw [div_lt_iff₀ (by positivity)]
    linarith
  choose s hs1 hs2 hs3 hs4 using hstep Γ h.disc
  refine ⟨K1 * {g | ‖L.ρ g‖ ≤ C0 ^ J0}, hK1.mul (L.proper _), fun g => ?_⟩
  let a : ℕ → G := fun j => s^[j] g
  have ha0 : a 0 = g := rfl
  have hasucc : ∀ j, a (j + 1) = s (a j) := fun j => Function.iterate_succ_apply' s j g
  -- growth
  obtain ⟨m0, hm0, hm⟩ := partC4_lower L h.disc g
  have hgrow : ∀ j, ∀ γ ∈ Γ, γ ≠ 1 → min (2 ^ j * m0) η1 ≤ L.size γ (a j) := by
    intro j
    induction j with
    | zero => intro γ hγ h1; rw [ha0]; exact (min_le_left _ _).trans (by simpa using hm γ hγ h1)
    | succ j ih =>
      intro γ hγ hne
      have i1 := ih γ hγ hne
      rw [hasucc]
      by_cases hlt : L.size γ (a j) < η0
      · have i2 := hs1 (a j) γ hγ hlt
        have i3 : 0 < L.size γ (a j) := partC4_size_pos L hne _
        rcases min_le_iff.1 i1 with i4 | i4
        · refine (min_le_left _ _).trans ?_
          rw [pow_succ]; linarith
        · refine (min_le_right _ _).trans ?_
          linarith
      · refine (min_le_right _ _).trans ?_
        have i2 := hs3 (a j) γ
        have i3 : C0 ^ 2 * η1 ≤ C0 ^ 2 * L.size γ (s (a j)) := by rw [hη]; linarith
        exact le_of_mul_le_mul_left i3 hC2
  have hex : ∃ J, ∀ γ ∈ Γ, γ ≠ 1 → η1 ≤ L.size γ (a J) := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (η1 / m0) (one_lt_two (α := ℝ))
    refine ⟨N, fun γ hγ hne => ?_⟩
    have i1 := hgrow N γ hγ hne
    rw [div_lt_iff₀ hm0] at hN
    rwa [min_eq_right hN.le] at i1
  have hdist : ∀ j, ‖L.ρ ((a j)⁻¹ * g)‖ ≤ C0 ^ j := by
    intro j
    induction j with
    | zero => rw [ha0, inv_mul_cancel, map_one, pow_zero]; exact partC4_norm_one
    | succ j ih =>
      have e : (a (j + 1))⁻¹ * g = ((s (a j))⁻¹ * a j) * ((a j)⁻¹ * g) := by
        rw [hasucc]; group
      rw [e, map_mul, pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (hs4 _) ih (norm_nonneg _) (by linarith))
  classical
  obtain ⟨J, hJ, hJmin⟩ : ∃ J, (∀ γ ∈ Γ, γ ≠ 1 → η1 ≤ L.size γ (a J)) ∧
      ∀ i < J, ¬ ∀ γ ∈ Γ, γ ≠ 1 → η1 ≤ L.size γ (a i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  obtain ⟨γ₀, hγ₀, hk⟩ := hthick (a J) hJ
  rcases le_or_gt J J0 with hle | hgt
  · left
    refine ⟨γ₀, hγ₀, γ₀⁻¹ * a J, hk, (a J)⁻¹ * g, ?_, by group⟩
    exact (hdist J).trans (pow_le_pow_right₀ hC0 hle)
  · right
    obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    have hthin := hJmin i (by omega)
    push Not at hthin
    obtain ⟨u, hu, hu1, hus⟩ := hthin
    have hback : ∀ j ≤ i, L.size u (a (i - j)) < η1 / 2 ^ j := by
      intro j
      induction j with
      | zero => intro _; simpa using hus
      | succ j ih =>
        intro hj
        have i1 := ih (by omega)
        have e : a (i - j) = s (a (i - (j + 1))) := by
          rw [← hasucc]; congr 1; omega
        rw [e] at i1
        have hlt : η1 / 2 ^ j ≤ η1 := div_le_self h1.le (one_le_pow₀ one_le_two)
        have i2 : L.size u (a (i - (j + 1))) < η0 := by
          have i4 : C0 ^ 2 * L.size u (s (a (i - (j + 1)))) < C0 ^ 2 * η1 :=
            mul_lt_mul_of_pos_left (i1.trans_le hlt) hC2
          rw [hη] at i4
          exact (hs3 _ u).trans_lt i4
        have i3 := hs1 _ u hu i2
        rw [pow_succ, ← div_div]
        linarith
    have hsize : L.size u g < η1 / 2 ^ i := by
      have := hback i le_rfl
      rwa [Nat.sub_self, ha0] at this
    have hsmall : L.size u g < min δ ε := by
      refine hsize.trans (lt_of_le_of_lt ?_ hJ0)
      exact div_le_div_of_nonneg_left h1.le (by positivity)
        (pow_le_pow_right₀ one_le_two (by omega))
    refine ⟨u, hu, hu1, ?_, hsmall.trans_le (min_le_right _ _)⟩
    have hΦm : γ₀⁻¹ * u * γ₀ ∈ {φ : G | φ ∈ Γ ∧ ∃ k ∈ K1, L.size φ k ≤ η0} := by
      refine ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ₀) hu) hγ₀, _, hk, ?_⟩
      rw [partC4_size_conj, hasucc, ← hη]
      exact (hs2 _ _).trans (mul_le_mul_of_nonneg_left hus.le hC2.le)
    have hunip : L.Unip (γ₀⁻¹ * u * γ₀) := by
      by_contra hnot
      have i1 := hδ _ hΦm hnot (γ₀⁻¹ * g)
      rw [partC4_size_conj] at i1
      exact absurd (hsmall.trans_le (min_le_left _ _)) (not_lt.2 i1)
    obtain ⟨N, hN⟩ := hunip
    refine ⟨N, ?_⟩
    have hg1 : L.ρ γ₀⁻¹ * L.ρ γ₀ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hg2 : L.ρ γ₀ * L.ρ γ₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hpow : ∀ k : ℕ, (L.ρ u - 1) ^ k =
        L.ρ γ₀ * (L.ρ (γ₀⁻¹ * u * γ₀) - 1) ^ k * L.ρ γ₀⁻¹ := by
      have hb : L.ρ γ₀ * (L.ρ (γ₀⁻¹ * u * γ₀) - 1) * L.ρ γ₀⁻¹ = L.ρ u - 1 := by
        rw [mul_sub, sub_mul, mul_one, hg2, ← map_mul, ← map_mul]
        congr 2; group
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, mul_one, hg2]
      | succ k ih =>
        rw [pow_succ, ih, ← hb, pow_succ]
        calc _ = L.ρ γ₀ * (L.ρ (γ₀⁻¹ * u * γ₀) - 1) ^ k * (L.ρ γ₀⁻¹ * L.ρ γ₀) *
              (L.ρ (γ₀⁻¹ * u * γ₀) - 1) * L.ρ γ₀⁻¹ := by simp only [mul_assoc]
          _ = _ := by rw [hg1, mul_one]; simp only [mul_assoc]
    rw [hpow, hN, mul_zero, zero_mul]
end Mostow

end PartC4

noncomputable section PartC5

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem PartC5_q0 (M : Minkowski n →L[ℝ] Minkowski n) (k : Minkowski n)
    (h : ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (M z) =
      1 + (lorentzForm (z : Minkowski n) k) ^ 2) (z : Minkowski n) :
    lorentzForm z (M z) = lorentzForm z z - (lorentzForm z k) ^ 2 := by
  obtain ⟨a, w⟩ := z
  set o : Minkowski n := (1, 0) with ho
  set W : Minkowski n := (0, w) with hW
  have hz : ((a, w) : Minkowski n) = a • o + W := by
    simp [ho, hW]
  set s := √(1 + ‖w‖ ^ 2) with hs
  have hs2 : s ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have h0 := h (Hyperboloid.origin n)
  rw [Hyperboloid.coe_origin] at h0
  have h1 := h (Hyperboloid.ofSpace w)
  have h2 := h (Hyperboloid.ofSpace (-w))
  have e1 : ((Hyperboloid.ofSpace w : Hyperboloid n) : Minkowski n) = s • o + W := by
    change ((√(1 + ‖w‖ ^ 2), w) : Minkowski n) = _
    simp [ho, hW, hs]
  have e2 : ((Hyperboloid.ofSpace (-w) : Hyperboloid n) : Minkowski n) = s • o - W := by
    change ((√(1 + ‖-w‖ ^ 2), -w) : Minkowski n) = _
    simp [ho, hW, hs]
  have oo : lorentzForm o o = -1 := by simp [ho, lorentzForm_apply]
  have oW : lorentzForm o W = 0 := by simp [ho, hW, lorentzForm_apply]
  have Wo : lorentzForm W o = 0 := by simp [ho, hW, lorentzForm_apply]
  have WW : lorentzForm W W = ‖w‖ ^ 2 := by simp [hW, lorentzForm_self]
  rw [e1] at h1
  rw [e2] at h2
  rw [hz]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, oo, oW, Wo, WW] at h0 h1 h2 ⊢
  generalize lorentzForm o (M o) = a11 at *
  generalize lorentzForm o (M W) = a12 at *
  generalize lorentzForm W (M o) = a21 at *
  generalize lorentzForm W (M W) = a22 at *
  generalize lorentzForm o k = p at *
  generalize lorentzForm W k = r at *
  have h3 : s * (a12 + a21 + 2 * p * r) = 0 := by linarith
  have h4 : a12 + a21 + 2 * p * r = 0 := (mul_eq_zero.mp h3).resolve_left hs0.ne'
  have h11 : a11 = -1 - p ^ 2 := by linarith
  have h22 : a22 = ‖w‖ ^ 2 - r ^ 2 := by
    subst h11; nlinarith
  subst h11 h22
  linear_combination a * h4

private theorem PartC5_quad (M : Minkowski n →L[ℝ] Minkowski n) (k : Minkowski n)
    (h : ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (M z) =
      1 + (lorentzForm (z : Minkowski n) k) ^ 2) (x y : Minkowski n) :
    lorentzForm x (M y) + lorentzForm y (M x) =
      2 * lorentzForm x y - 2 * lorentzForm x k * lorentzForm y k := by
  have h1 := PartC5_q0 M k h (x + y)
  have h2 := PartC5_q0 M k h x
  have h3 := PartC5_q0 M k h y
  simp only [map_add, LinearMap.add_apply] at h1
  rw [lorentzForm_comm y x] at h1
  linear_combination h1 - h2 - h3

private theorem PartC5_norm (M : Minkowski n →L[ℝ] Minkowski n) (k : Minkowski n)
    (hM : ∀ x y, lorentzForm (M x) (M y) = lorentzForm x y)
    (h : ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (M z) =
      1 + (lorentzForm (z : Minkowski n) k) ^ 2) (hk : lorentzForm k k = 0) {r : ℝ}
    (hr : |k.1| ≤ r) (hr1 : r ≤ 1) : ‖M - 1‖ ≤ 7 * r := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hr
  set o : Minkowski n := (1, 0) with ho
  have hk2 : ‖k.2‖ ≤ r := by
    rw [lorentzForm_self] at hk
    have : ‖k.2‖ = |k.1| := by
      rw [← abs_of_nonneg (norm_nonneg k.2)]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith)
    rw [this]; exact hr
  have hksq : k.1 ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs k.1]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hrr : r ^ 2 ≤ r := by nlinarith
  have hMo1 : (M o).1 = 1 + k.1 ^ 2 := by
    have h0 := h (Hyperboloid.origin n)
    rw [Hyperboloid.coe_origin] at h0
    simp only [lorentzForm_apply, inner_zero_left] at h0
    change (M (1, 0)).1 = _
    linarith
  have hMo2 : ‖(M o).2‖ ≤ 2 * r := by
    have h0 := hM o o
    rw [lorentzForm_self, hMo1] at h0
    have oo : lorentzForm o o = -1 := by simp [ho, lorentzForm_apply]
    rw [oo] at h0
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    nlinarith [sq_nonneg k.1, norm_nonneg (M o).2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  obtain ⟨a, w⟩ := z
  set W : Minkowski n := (0, w) with hW
  have hz : ((a, w) : Minkowski n) = a • o + W := by simp [ho, hW]
  have ha : |a| ≤ ‖((a, w) : Minkowski n)‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  have hw : ‖w‖ ≤ ‖((a, w) : Minkowski n)‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  have b1 : ‖M o - o‖ ≤ 2 * r := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Prod.fst_sub, hMo1, Real.norm_eq_abs]
      change |1 + k.1 ^ 2 - 1| ≤ _
      rw [show 1 + k.1 ^ 2 - 1 = k.1 ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
      linarith
    · simpa [ho] using hMo2
  have hWk : |lorentzForm W k| ≤ r * ‖w‖ := by
    simp only [lorentzForm_apply, hW, zero_mul, sub_zero]
    calc _ ≤ ‖w‖ * ‖k.2‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := by rw [mul_comm]; gcongr
  have hWMo : |lorentzForm W (M o)| ≤ 2 * r * ‖w‖ := by
    simp only [lorentzForm_apply, hW, zero_mul, sub_zero]
    calc _ ≤ ‖w‖ * ‖(M o).2‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := by rw [mul_comm]; gcongr
  have t1 : |(M W).1| ≤ 4 * r * ‖w‖ := by
    have q := PartC5_quad M k h o W
    have e1 : lorentzForm o (M W) = -(M W).1 := by simp [ho, lorentzForm_apply]
    have e2 : lorentzForm o W = 0 := by simp [ho, hW, lorentzForm_apply]
    have e3 : lorentzForm o k = -k.1 := by simp [ho, lorentzForm_apply]
    rw [e1, e2, e3] at q
    have e4 : (M W).1 = lorentzForm W (M o) - 2 * k.1 * lorentzForm W k := by linarith
    rw [e4]
    have e5 : |2 * k.1 * lorentzForm W k| ≤ 2 * r * ‖w‖ := by
      rw [abs_mul, abs_mul, abs_two]
      have : |k.1| * |lorentzForm W k| ≤ r * (r * ‖w‖) := by gcongr
      have : r * (r * ‖w‖) ≤ r * ‖w‖ := by nlinarith [mul_nonneg hr0 (norm_nonneg w)]
      nlinarith
    have e6 := norm_sub_le (lorentzForm W (M o)) (2 * k.1 * lorentzForm W k)
    simp only [Real.norm_eq_abs] at e6
    linarith
  have t2 : ‖(M W).2 - w‖ ≤ 5 * r * ‖w‖ := by
    have q := PartC5_q0 M k h W
    have WW : lorentzForm W W = ‖w‖ ^ 2 := by simp [hW, lorentzForm_self]
    have q2 := hM W W
    rw [WW, lorentzForm_self] at q2
    have e1 : lorentzForm W (M W) = inner ℝ w (M W).2 := by simp [hW, lorentzForm_apply]
    rw [WW, e1] at q
    have e2 : ‖(M W).2 - w‖ ^ 2 = (M W).1 ^ 2 + 2 * (lorentzForm W k) ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
      linarith
    have e3 : (M W).1 ^ 2 ≤ (4 * r * ‖w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t1 2
    have e4 : (lorentzForm W k) ^ 2 ≤ (r * ‖w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hWk 2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [e2]
    nlinarith [sq_nonneg (r * ‖w‖)]
  have b2 : ‖M W - W‖ ≤ 5 * r * ‖w‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [Prod.fst_sub, hW, sub_zero, Real.norm_eq_abs]
      refine t1.trans ?_
      have := mul_nonneg hr0 (norm_nonneg w)
      nlinarith
    · simpa [hW] using t2
  have : (M - 1) ((a, w) : Minkowski n) = a • (M o - o) + (M W - W) := by
    rw [hz]
    simp only [_root_.sub_apply, map_add, map_smul, one_apply_eq_self,
      smul_sub]
  rw [this]
  calc _ ≤ ‖a • (M o - o)‖ + ‖M W - W‖ := norm_add_le _ _
    _ ≤ |a| * (2 * r) + 5 * r * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    _ ≤ ‖((a, w) : Minkowski n)‖ * (2 * r) + 5 * r * ‖((a, w) : Minkowski n)‖ := by gcongr
    _ = _ := by ring

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC5_form {v : G} {q : Sph n} {c : ℝ} (hv : L.Para v q c) (g : G)
    (z : Hyperboloid n) :
    -lorentzForm (z : Minkowski n) (L.ρ (g⁻¹ * v * g) z) =
      1 + (lorentzForm (z : Minkowski n) (√c • L.ρ g⁻¹ (nul q))) ^ 2 := by
  have h := hv.2.2 (L.act g z)
  have hz : (z : Minkowski n) = L.ρ g⁻¹ (L.ρ g z) := by
    rw [← mul_apply_eq_comp, ← map_mul]; simp
  have h1 : L.ρ (g⁻¹ * v * g) z = L.ρ g⁻¹ (L.ρ v (L.ρ g z)) := by simp
  have h2 : ∀ y, lorentzForm (z : Minkowski n) (L.ρ g⁻¹ y) = lorentzForm (L.ρ g z) y := by
    intro y
    conv_lhs => rw [hz]
    exact L.form _ _ _
  rw [h1, h2, map_smul, h2, smul_eq_mul, mul_pow, Real.sq_sqrt hv.1.le]
  exact h

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
/-- height -/
private theorem PartC5_ht (g : G) (q : Sph n) :
    (L.ρ g⁻¹ (nul q)).1 = -lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q) := by
  have h2 : lorentzForm (Hyperboloid.origin n : Minkowski n) (L.ρ g⁻¹ (nul q)) =
      lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q) := by
    rw [← L.form g, LM.coe_act, ← mul_apply_eq_comp, ← map_mul]; simp
  rw [← h2, Hyperboloid.coe_origin]
  simp [lorentzForm_apply]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC5_small {v : G} {q : Sph n} {c : ℝ} (hv : L.Para v q c) (g : G) {r : ℝ}
    (hr1 : r ≤ 1)
    (hr : √c * |lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q)| ≤ r) :
    L.size v g ≤ 7 * r := by
  refine PartC5_norm _ (√c • L.ρ g⁻¹ (nul q)) (L.form _) (PartC5_form L hv g) ?_ ?_ hr1
  · simp only [map_smul, LinearMap.smul_apply, L.form, nul_light, smul_zero]
  · rw [Prod.smul_fst, PartC5_ht, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg c)]
    exact hr

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartC5_large {v : G} {q : Sph n} {c : ℝ} (hv : L.Para v q c) (g : G) :
    c * (lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q)) ^ 2 ≤ L.size v g := by
  have h := PartC5_form L hv g (Hyperboloid.origin n)
  have h3 : lorentzForm (Hyperboloid.origin n : Minkowski n) (√c • L.ρ g⁻¹ (nul q)) =
      √c * lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q) := by
    rw [map_smul, smul_eq_mul, ← L.form g, LM.coe_act, ← mul_apply_eq_comp, ← map_mul]
    simp
  rw [h3, mul_pow, Real.sq_sqrt hv.1.le] at h
  have h4 : ((L.ρ (g⁻¹ * v * g) - 1) (Hyperboloid.origin n : Minkowski n)).1 =
      c * (lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q)) ^ 2 := by
    rw [_root_.sub_apply, Prod.fst_sub, one_apply_eq_self]
    have : -lorentzForm (Hyperboloid.origin n : Minkowski n)
        (L.ρ (g⁻¹ * v * g) (Hyperboloid.origin n)) =
        (L.ρ (g⁻¹ * v * g) (Hyperboloid.origin n : Minkowski n)).1 := by
      rw [Hyperboloid.coe_origin]; simp [lorentzForm_apply]
    rw [← this, h, Hyperboloid.coe_origin]; ring
  rw [← h4]
  have h5 : ‖(Hyperboloid.origin n : Minkowski n)‖ ≤ 1 := by
    rw [Hyperboloid.coe_origin, Prod.norm_def]; simp
  calc _ ≤ ‖((L.ρ (g⁻¹ * v * g) - 1) (Hyperboloid.origin n : Minkowski n)).1‖ := le_abs_self _
    _ ≤ ‖(L.ρ (g⁻¹ * v * g) - 1) (Hyperboloid.origin n : Minkowski n)‖ := norm_fst_le _
    _ ≤ ‖L.ρ (g⁻¹ * v * g) - 1‖ * ‖(Hyperboloid.origin n : Minkowski n)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ L.size v g := by
      unfold LM.size
      exact mul_le_of_le_one_right (norm_nonneg _) h5

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
/-- for `n ≥ 3` and a horospherical translation `L.Para u q c`, a nonzero fixed spacelike vector
orthogonal to `q` -/
private theorem PartC5_vec (hn : 3 ≤ n) {u : G} {q : Sph n} {c : ℝ} (hu : L.Para u q c) :
    ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ inner ℝ w (q : EuclideanSpace ℝ (Fin n)) = 0 ∧
      L.ρ u (0, w) = (0, w) := by
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ × ℝ :=
    (innerₛₗ ℝ (q : EuclideanSpace ℝ (Fin n))).prod
      ((LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))) ∘ₗ
        ((L.ρ u : Minkowski n →L[ℝ] Minkowski n) : Minkowski n →ₗ[ℝ] Minkowski n) ∘ₗ
        LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hw' : φ w = 0 := hw
  have a1 : inner ℝ (q : EuclideanSpace ℝ (Fin n)) w = 0 := congrArg Prod.fst hw'
  have a2 : (L.ρ u (0, w)).1 = 0 := congrArg Prod.snd hw'
  have a1' : inner ℝ w (q : EuclideanSpace ℝ (Fin n)) = 0 := by rw [real_inner_comm]; exact a1
  refine ⟨w, hw0, a1', ?_⟩
  have h : ∀ z : Hyperboloid n, -lorentzForm (z : Minkowski n) (L.ρ u z) =
      1 + (lorentzForm (z : Minkowski n) (√c • nul q)) ^ 2 := by
    intro z
    rw [hu.2.2 z, map_smul, smul_eq_mul, mul_pow, Real.sq_sqrt hu.1.le]
  have b1 := PartC5_q0 (L.ρ u) (√c • nul q) h (0, w)
  have b2 := L.form u (0, w) (0, w)
  have b3 : lorentzForm ((0, w) : Minkowski n) (√c • nul q) = 0 := by
    rw [map_smul, lorentzForm_apply, nul_snd]
    simp [a1']
  rw [b3] at b1
  rw [lorentzForm_self, a2] at b2
  have b4 : lorentzForm ((0, w) : Minkowski n) (0, w) = ‖w‖ ^ 2 := by simp [lorentzForm_self]
  rw [b4] at b1 b2
  have b5 : lorentzForm ((0, w) : Minkowski n) (L.ρ u (0, w)) = inner ℝ w (L.ρ u (0, w)).2 := by
    simp [lorentzForm_apply]
  rw [b5] at b1
  have b6 : ‖(L.ρ u (0, w)).2 - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_comm]
    linarith
  have b7 : (L.ρ u (0, w)).2 = w := by
    have := pow_eq_zero_iff (two_ne_zero) |>.mp b6
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  exact Prod.ext a2 b7

private theorem PartC5_pt (q : Sph n) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    (hq : inner ℝ w (q : EuclideanSpace ℝ (Fin n)) = 0) {t : ℝ} (ht : 0 < t) (R : ℝ) :
    ∃ x : Hyperboloid n, -lorentzForm (x : Minkowski n) (nul q) = t ∧
      R < lorentzForm (x : Minkowski n) (0, w) := by
  have hwn : 0 < ‖w‖ ^ 2 := by positivity
  have hqn : ‖(q : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hq' : inner ℝ (q : EuclideanSpace ℝ (Fin n)) w = 0 := by rw [real_inner_comm]; exact hq
  set r : ℝ := (|R| + 1) / ‖w‖ ^ 2 with hr
  set A : ℝ := (1 + r ^ 2 * ‖w‖ ^ 2) / (2 * t) with hA
  have hA0 : 0 < A := by positivity
  have hA1 : 2 * A * t = 1 + r ^ 2 * ‖w‖ ^ 2 := by rw [hA]; field_simp
  have hr1 : r * ‖w‖ ^ 2 = |R| + 1 := by rw [hr]; field_simp
  let y : Minkowski n := (A + t / 2, (A - t / 2) • (q : EuclideanSpace ℝ (Fin n)) + r • w)
  have hy1 : lorentzForm y y = -1 := by
    simp only [lorentzForm_apply, y, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hq, hq', real_inner_self_eq_norm_sq, hqn, RCLike.conj_to_real]
    linear_combination -hA1
  refine ⟨⟨y, hy1, by simp only [y]; positivity⟩, ?_, ?_⟩
  · change -lorentzForm y (nul q) = t
    simp only [lorentzForm_apply, y, nul_fst, nul_snd, inner_add_left, inner_smul_left, hq,
      real_inner_self_eq_norm_sq, hqn, RCLike.conj_to_real]
    ring
  · change R < lorentzForm y (0, w)
    simp only [lorentzForm_apply, y, inner_add_left, inner_smul_left, hq',
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    have := le_abs_self R
    linarith

private theorem PartC5_horo (hn : 3 ≤ n) {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D) {u : G}
    (hu : u ∈ Γ) {q : Sph n} {c : ℝ} (hq : L.Para u q c)
    (hmin : ∀ v ∈ Γ, ∀ c', L.Para v q c' → c ≤ c') :
    ∃ t : ℝ, 0 < t ∧ ∃ B : ℝ, ∃ K : Set G, IsCompact K ∧ ∀ g : G,
      -lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q) = t →
      ‖L.ρ (g⁻¹ * u * g)‖ ≤ B ∧ ∃ γ ∈ Γ, γ⁻¹ * g ∈ K := by
  obtain ⟨η0, hη0, hcomm⟩ := C2_comm (G := G) L
  have hc := hq.1
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  set r : ℝ := min 1 (η0 / 14) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : 7 * r < η0 := by
    have : r ≤ η0 / 14 := min_le_right _ _
    linarith
  have ht : 0 < r / √c := by positivity
  have hsm : ∀ g : G, -lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q) = r / √c →
      L.size u g < η0 := by
    intro g hg
    refine lt_of_le_of_lt (PartC5_small L hq g hr1 ?_) hr2
    rw [← abs_neg, hg, abs_of_pos ht]
    exact (mul_div_cancel₀ r hsc.ne').le
  set ε : ℝ := min η0 (c * (r / √c) ^ 2) with hε
  have hε0 : 0 < ε := lt_min hη0 (by positivity)
  obtain ⟨K, hK, hK'⟩ := C4_unip μ L hn h hε0
  refine ⟨r / √c, ht, η0 + 1, K, hK, fun g hg => ⟨?_, ?_⟩⟩
  · have h1 := hsm g hg
    unfold LM.size at h1
    have h2 := norm_add_le (L.ρ (g⁻¹ * u * g) - 1) 1
    rw [sub_add_cancel] at h2
    have h3 : ‖(1 : Minkowski n →L[ℝ] Minkowski n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  · refine (hK' g).resolve_right ?_
    rintro ⟨w, hwΓ, hw1, hwu, hws⟩
    obtain ⟨q', c', hw⟩ := C0_para L w hwu hw1
    have hcom := hcomm Γ h.disc g u hu w hwΓ (hsm g hg) (hws.trans_le (min_le_left _ _))
    have hfix : L.ρ u (nul (L.bd w q)) = (1 : ℝ) • nul (L.bd w q) := by
      rw [L.nul_bd, map_smul, one_smul, ← mul_apply_eq_comp, ← map_mul, hcom, map_mul,
        mul_apply_eq_comp, hq.2.1]
    have hbd := C0_uniq L hq hfix
    have hwq : L.ρ w (nul q) = (L.ρ w (nul q)).1 • nul q := by
      have h1 := L.nul_bd w q
      rw [hbd] at h1
      have h2 := (L.rho_nul_pos w q).ne'
      calc L.ρ w (nul q) = (L.ρ w (nul q)).1 • ((L.ρ w (nul q)).1⁻¹ • L.ρ w (nul q)) := by
            rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
        _ = _ := by rw [← h1]
    have hqq := C0_uniq L hw hwq
    subst hqq
    have h1 := hmin w hwΓ c' hw
    have h2 := PartC5_large L hw g
    have h3 : lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) (nul q) = -(r / √c) := by
      linarith
    rw [h3, neg_sq] at h2
    have h4 := hws.trans_le (min_le_right _ _)
    have h5 : c * (r / √c) ^ 2 ≤ c' * (r / √c) ^ 2 := by gcongr
    linarith

private theorem C5_central (hn : 3 ≤ n) {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D) {u : G}
    (hu : u ∈ Γ)
    {q : Sph n} {c : ℝ} (hq : L.Para u q c)
    (hmin : ∀ v ∈ Γ, ∀ c', L.Para v q c' → c ≤ c') :
    ∀ T : Finset G, ∃ z ∈ Γ, z * u = u * z ∧ ∀ t ∈ T, ∀ k : ℤ, z ≠ t * u ^ k := by
  classical
  obtain ⟨t, ht, B, K, hK, hKg⟩ := PartC5_horo μ L hn h hu hq hmin
  obtain ⟨w, hw0, hwq, hwu⟩ := PartC5_vec L hn hq
  intro T
  by_contra H
  push Not at H
  have huk : ∀ k : ℤ, L.ρ (u ^ k) (0, w) = (0, w) := by
    have hinv : L.ρ u⁻¹ (0, w) = (0, w) := by
      conv_lhs => rw [← hwu]
      rw [← mul_apply_eq_comp, ← map_mul]; simp
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, map_mul, mul_apply_eq_comp, hwu, ih]
    | pred i ih => rw [zpow_sub_one, map_mul, mul_apply_eq_comp, hinv, ih]
  have hS : ((fun p : G × G × G => p.1 * p.2.1 * p.2.2⁻¹) '' (K ×ˢ {g | ‖L.ρ g‖ ≤ B} ×ˢ K) ∩
      (Γ : Set G)).Finite := by
    refine IsCompact.finite ?_ (h.disc.mono inter_subset_right)
    refine IsCompact.inter_right ?_ (Γ.isClosed_of_isDiscrete h.disc)
    exact (hK.prod ((L.proper B).prod hK)).image (by fun_prop)
  set Sf := (fun p : G × G × G => p.1 * p.2.1 * p.2.2⁻¹) '' (K ×ˢ {g | ‖L.ρ g‖ ≤ B} ×ˢ K) ∩
      (Γ : Set G) with hSf
  have hpk : ∀ v : G, ∃ γ : G, (∃ γ' ∈ Γ, γ'⁻¹ * u * γ' = v) → γ ∈ Γ ∧ γ⁻¹ * u * γ = v := by
    intro v
    by_cases hv : ∃ γ' ∈ Γ, γ'⁻¹ * u * γ' = v
    · obtain ⟨γ, h1, h2⟩ := hv
      exact ⟨γ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hv⟩
  choose pk hpk using hpk
  have hC : IsCompact ((fun p : G × G × G => p.1 * p.2.1 * p.2.2) ''
      ((T : Set G) ×ˢ (pk '' Sf) ×ˢ K)) :=
    (T.finite_toSet.isCompact.prod ((hS.image pk).isCompact.prod hK)).image (by fun_prop)
  have hφ : Continuous fun g : G =>
      lorentzForm (L.ρ g (Hyperboloid.origin n : Minkowski n)) (0, w) := by
    have h1 : Continuous (lorentzForm.flip ((0, w) : Minkowski n)) :=
      LinearMap.continuous_of_finiteDimensional _
    exact h1.comp (L.cont.clm_apply continuous_const)
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨x, hx1, hx2⟩ := PartC5_pt q hw0 hwq ht R
  obtain ⟨f, hf, hfx⟩ := Hyperboloid.exists_mem_positiveLorentzGroup_apply_eq
    (Hyperboloid.origin n) x
  obtain ⟨g, hg⟩ := L.surj f hf
  have hgx : L.act g (Hyperboloid.origin n) = x := by
    apply Hyperboloid.ext
    rw [LM.coe_act, hg]; exact hfx
  obtain ⟨hB, γ, hγ, hκ⟩ := hKg g (by rw [hgx]; exact hx1)
  have hv : γ⁻¹ * u * γ ∈ Sf := by
    refine ⟨⟨(γ⁻¹ * g, g⁻¹ * u * g, γ⁻¹ * g), ⟨hκ, hB, hκ⟩, ?_⟩, ?_⟩
    · simp only; group
    · exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hu) hγ
  obtain ⟨hp1, hp2⟩ := hpk (γ⁻¹ * u * γ) ⟨γ, hγ, rfl⟩
  set p := pk (γ⁻¹ * u * γ) with hp
  have hz : γ * p⁻¹ * u = u * (γ * p⁻¹) := by
    calc γ * p⁻¹ * u = γ * (p⁻¹ * u * p) * p⁻¹ := by group
      _ = γ * (γ⁻¹ * u * γ) * p⁻¹ := by rw [hp2]
      _ = _ := by group
  obtain ⟨s, hs, k, hzk⟩ := H (γ * p⁻¹) (Γ.mul_mem hγ (Γ.inv_mem hp1)) hz
  have hcz : Commute (γ * p⁻¹) (u ^ k) := Commute.zpow_right hz k
  have hg2 : g = u ^ k * (s * p * (γ⁻¹ * g)) := by
    have h1 : s = γ * p⁻¹ * (u ^ k)⁻¹ := by rw [hzk]; group
    have h2 : u ^ k * s = γ * p⁻¹ := by
      rw [h1, ← mul_assoc, ← hcz.eq]; group
    calc g = γ * p⁻¹ * p * (γ⁻¹ * g) := by group
      _ = _ := by rw [← h2]; group
  have h1 := hR (s * p * (γ⁻¹ * g)) ⟨(s, p, γ⁻¹ * g), ⟨hs, ⟨_, hv, rfl⟩, hκ⟩, rfl⟩
  have h2 : lorentzForm (x : Minkowski n) (0, w) =
      lorentzForm (L.ρ (s * p * (γ⁻¹ * g)) (Hyperboloid.origin n : Minkowski n)) (0, w) := by
    rw [← hgx, LM.coe_act]
    conv_lhs => rw [hg2, map_mul, mul_apply_eq_comp, ← huk k, L.form]
  rw [← h2] at h1
  have h3 := le_abs_self (lorentzForm (x : Minkowski n) (0, w))
  rw [Real.norm_eq_abs] at h1
  linarith
end Mostow

end PartC5

noncomputable section PartC6

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C6_bd {p : Minkowski n} (hp : IsFutureTimelike p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖L.ρ g‖ ≤ C * ‖L.ρ g p‖ := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_setOf_isFutureTimelike n) p hp
  refine ⟨6 / ε, by positivity, fun g => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  set w : Minkowski n := (ε / 2 / ‖x‖) • x with hw
  have hwn : ‖w‖ = ε / 2 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have h1 : IsFutureTimelike (p + w) := hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hwn]; linarith)
  have h2 : IsFutureTimelike (p - w) := hb (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hwn]; linarith)
  have h1' := (isFutureTimelike_iff _).1 (((L.pos g).isFutureTimelike_iff _).2 h1)
  have h2' := (isFutureTimelike_iff _).1 (((L.pos g).isFutureTimelike_iff _).2 h2)
  rw [map_add] at h1'
  rw [map_sub] at h2'
  have e1 : (L.ρ g p + L.ρ g w).1 = (L.ρ g p).1 + (L.ρ g w).1 := rfl
  have e2 : (L.ρ g p - L.ρ g w).1 = (L.ρ g p).1 - (L.ρ g w).1 := rfl
  have h3 : ‖(L.ρ g p).1‖ ≤ ‖L.ρ g p‖ := norm_fst_le _
  have h3' := le_trans (le_abs_self _) h3
  have n1 := norm_nonneg (L.ρ g p + L.ρ g w).2
  have n2 := norm_nonneg (L.ρ g p - L.ρ g w).2
  have h4 : ‖L.ρ g p + L.ρ g w‖ ≤ 2 * ‖L.ρ g p‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_of_nonneg (by linarith)]; linarith
    · linarith
  have h5 : ‖L.ρ g w‖ ≤ 3 * ‖L.ρ g p‖ := by
    have : L.ρ g w = (L.ρ g p + L.ρ g w) - L.ρ g p := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have h6 : ‖L.ρ g w‖ = ε / 2 / ‖x‖ * ‖L.ρ g x‖ := by
    rw [hw, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [h6] at h5
  have h7 : ‖L.ρ g x‖ = (2 * ‖x‖ / ε) * (ε / 2 / ‖x‖ * ‖L.ρ g x‖) := by field_simp
  rw [h7]
  calc _ ≤ (2 * ‖x‖ / ε) * (3 * ‖L.ρ g p‖) := by gcongr
    _ = _ := by ring

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] in
/-- a discrete subgroup meets norm balls in finite sets -/
private theorem C6_finite {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) (R : ℝ) :
    {g | g ∈ Γ ∧ ‖L.ρ g‖ ≤ R}.Finite := by
  have : DiscreteTopology Γ := h.to_subtype
  have hcl : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hc : IsCompact ((Γ : Set G) ∩ {g | ‖L.ρ g‖ ≤ R}) := (L.proper R).inter_left hcl
  exact hc.finite (h.mono inter_subset_left)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] in
/-- a discrete subgroup has finitely many elements mapping a future timelike vector `p` to a
vector of norm at most `R` -/
private theorem C6_finite' {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) {p : Minkowski n}
    (hp : IsFutureTimelike p) (R : ℝ) : {g | g ∈ Γ ∧ ‖L.ρ g p‖ ≤ R}.Finite := by
  obtain ⟨C, hC, hb⟩ := C6_bd L hp
  refine (C6_finite L h (C * R)).subset ?_
  rintro g ⟨hg, hgR⟩
  exact ⟨hg, (hb g).trans (by gcongr)⟩

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C6_inv {g : G} {v : Minkowski n} {a : ℝ} (ha : a ≠ 0) (h : L.ρ g v = a • v) :
    L.ρ g⁻¹ v = a⁻¹ • v := by
  have h1 : L.ρ g⁻¹ (L.ρ g v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul]; simp
  rw [h, map_smul] at h1
  rw [eq_inv_smul_iff₀ ha, h1]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C6_pow {g : G} {v : Minkowski n} {a : ℝ} (h : L.ρ g v = a • v) (k : ℕ) :
    L.ρ (g ^ k) v = a ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ,
      mul_comm]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C6_zpow {g : G} {v : Minkowski n} {a : ℝ} (ha : a ≠ 0) (h : L.ρ g v = a • v)
    (k : ℤ) : L.ρ (g ^ k) v = a ^ k • v := by
  cases k with
  | ofNat k => simpa using C6_pow L h k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    exact C6_inv L (pow_ne_zero _ ha) (C6_pow L h (k + 1))

private theorem C6_form_nonpos {v w : Minkowski n} (hv : IsLightlike v) (hv1 : 0 < v.1)
    (hw : IsLightlike w) (hw1 : 0 < w.1) : lorentzForm v w ≤ 0 := by
  have h1 := hv.norm_snd
  have h2 := hw.norm_snd
  rw [abs_of_pos hv1] at h1
  rw [abs_of_pos hw1] at h2
  have h3 := real_inner_le_norm v.2 w.2
  rw [h1, h2] at h3
  rw [lorentzForm_apply]
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
/-- an element commuting with `b` preserves the positive ray of a future lightlike eigenvector of
`b` with eigenvalue `a` satisfying `a² ≠ 1` -/
private theorem C6_line {b z : G} (hz : z * b = b * z) {v : Minkowski n} {a : ℝ} (ha : a ^ 2 ≠ 1)
    (hv : IsLightlike v) (hv1 : 0 < v.1) (h : L.ρ b v = a • v) :
    ∃ t : ℝ, 0 < t ∧ L.ρ z v = t • v := by
  have h1 := (L.pos z).isLightlike_apply hv hv1
  have h2 : L.ρ b (L.ρ z v) = a • L.ρ z v := by
    rw [← mul_apply_eq_comp, ← map_mul, ← hz, map_mul, mul_apply_eq_comp,
      h, map_smul]
  have h3 : lorentzForm v (L.ρ z v) = 0 := by
    have h4 := L.form b v (L.ρ z v)
    rw [h, h2] at h4
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
    have h5 : (a ^ 2 - 1) * lorentzForm v (L.ρ z v) = 0 := by linear_combination h4
    exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 ha)
  exact hv.exists_pos_smul_eq_of_lorentzForm_eq_zero hv1 h1.1 h1.2 h3

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] in
private theorem C6_lox {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) {b : G} (hb : b ∈ Γ)
    (hc : ∀ T : Finset G, ∃ z ∈ Γ, z * b = b * z ∧ ∀ t ∈ T, ∀ k : ℤ, z ≠ t * b ^ k)
    {a : ℝ} (ha : 1 < a) {v w : Minkowski n} (hv : IsLightlike v) (hv1 : 0 < v.1)
    (hw : IsLightlike w) (hw1 : 0 < w.1) (hbv : L.ρ b v = a • v) (hbw : L.ρ b w = a⁻¹ • w) :
    False := by
  have ha0 : 0 < a := by linarith
  have ha2 : a ^ 2 ≠ 1 := by nlinarith
  have ha2' : a⁻¹ ^ 2 ≠ 1 := by rw [inv_pow]; simpa using ha2
  have hvw : lorentzForm v w < 0 := by
    refine lt_of_le_of_ne (C6_form_nonpos hv hv1 hw hw1) fun h0 => ?_
    obtain ⟨t, ht, rfl⟩ := hv.exists_pos_smul_eq_of_lorentzForm_eq_zero hv1 hw hw1 h0
    rw [map_smul, hbv] at hbw
    have h1 := congrArg Prod.fst hbw
    simp only [Prod.smul_fst, smul_eq_mul] at h1
    have h2 : a = a⁻¹ := by
      have : t * v.1 ≠ 0 := by positivity
      exact mul_right_cancel₀ this (by linear_combination h1)
    apply ha2
    rw [sq]; nth_rewrite 2 [h2]; exact mul_inv_cancel₀ ha0.ne'
  have hp : IsFutureTimelike (v + w) := by
    refine ⟨?_, by simpa using add_pos hv1 hw1⟩
    have hv' : lorentzForm v v = 0 := hv
    have hw' : lorentzForm w w = 0 := hw
    unfold IsTimelike
    simp only [map_add, LinearMap.add_apply]
    rw [hv', hw', lorentzForm_comm w v]; linarith
  have hfin := C6_finite' L h hp (a * ‖v‖ + ‖w‖)
  obtain ⟨z, hz, hzb, hzT⟩ := hc hfin.toFinset
  obtain ⟨t, ht, hzv⟩ := C6_line L hzb ha2 hv hv1 hbv
  obtain ⟨t', ht', hzw⟩ := C6_line L hzb ha2' hw hw1 hbw
  have htt : t * t' = 1 := by
    have h1 := L.form z v w
    rw [hzv, hzw] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ hvw.ne (by linear_combination h1)
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow ht ha
  have hak : 0 < a ^ k := zpow_pos ha0 k
  have hak' : a ^ (-k) * a ^ k = 1 := by rw [zpow_neg]; exact inv_mul_cancel₀ hak.ne'
  refine hzT (z * b ^ (-k)) ?_ k (by group)
  rw [Set.Finite.mem_toFinset]
  refine ⟨Γ.mul_mem hz (Γ.zpow_mem hb _), ?_⟩
  have e1 : L.ρ (z * b ^ (-k)) (v + w) = (a ^ (-k) * t) • v + (a⁻¹ ^ (-k) * t') • w := by
    rw [map_mul, mul_apply_eq_comp, map_add, C6_zpow L ha0.ne' hbv,
      C6_zpow L (inv_ne_zero ha0.ne') hbw, map_add, map_smul, map_smul, hzv, hzw, smul_smul,
      smul_smul]
  have e2 : a⁻¹ ^ (-k) = a ^ k := by rw [inv_zpow', neg_neg]
  have hs1 : a ^ (-k) * t ≤ a := by
    rw [zpow_add_one₀ ha0.ne'] at hk2
    have : 0 < a ^ (-k) := zpow_pos ha0 _
    calc a ^ (-k) * t ≤ a ^ (-k) * (a ^ k * a) := by gcongr
      _ = a := by rw [← mul_assoc, hak', one_mul]
  have hs2 : a ^ k * t' ≤ 1 := by
    calc a ^ k * t' ≤ t * t' := by gcongr
      _ = 1 := htt
  rw [e1, e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_right hs1 (norm_nonneg v)
  have := mul_le_mul_of_nonneg_right hs2 (norm_nonneg w)
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
/-- given a future eigenvector `v` of `b` with `v.1 > 0` and eigenvalue `a > 0`, `a² ≠ 1`, there
exists a future lightlike eigenvector of `b` with reciprocal eigenvalue `a⁻¹` -/
private theorem C6_second {b : G} {a : ℝ} (ha : 0 < a) (ha2 : a ^ 2 ≠ 1) {v : Minkowski n}
    (hv1 : 0 < v.1) (hbv : L.ρ b v = a • v) :
    ∃ w : Minkowski n, IsLightlike w ∧ 0 < w.1 ∧ L.ρ b w = a⁻¹ • w := by
  let T : Minkowski n →ₗ[ℝ] Minkowski n :=
    (L.ρ b : Minkowski n →ₗ[ℝ] Minkowski n) - a⁻¹ • LinearMap.id
  have hT : ∀ x, T x = L.ρ b x - a⁻¹ • x := fun x => rfl
  have horth : ∀ x, lorentzForm (T x) v = 0 := by
    intro x
    have h1 := L.form b x v
    rw [hbv] at h1
    simp only [map_smul, smul_eq_mul] at h1
    rw [hT]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← h1]; field_simp; ring
  have hns : ¬ Function.Surjective T := by
    intro hs
    have : v = 0 := forall_lorentzForm_eq_zero_iff.1 fun y => by
      obtain ⟨x, rfl⟩ := hs y
      rw [lorentzForm_comm]; exact horth x
    rw [this] at hv1; exact lt_irrefl _ hv1
  have hni : ¬ Function.Injective T := fun hi => hns (LinearMap.injective_iff_surjective.1 hi)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hni
  push Not at hni
  obtain ⟨w, hw, hw0⟩ := hni
  have hw' : L.ρ b w = a⁻¹ • w := by
    have := LinearMap.mem_ker.1 hw
    rw [hT] at this; exact sub_eq_zero.1 this
  have hl : IsLightlike w := by
    have h1 := L.form b w w
    rw [hw'] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have h2 : (a ^ 2 - 1) * lorentzForm w w = 0 := by
      have h3 : a ^ 2 * (a⁻¹ * (a⁻¹ * lorentzForm w w)) = lorentzForm w w := by field_simp
      rw [h1] at h3; linear_combination h3
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ha2)
  have hw1 : w.1 ≠ 0 := by
    intro h0
    apply hw0
    have h1 := hl.norm_snd
    rw [h0, abs_zero, norm_eq_zero] at h1
    exact Prod.ext h0 h1
  rcases lt_or_gt_of_ne hw1 with h1 | h1
  · refine ⟨-w, ?_, by simpa using h1, by rw [map_neg, hw', smul_neg]⟩
    unfold IsLightlike at hl ⊢
    simpa using hl
  · exact ⟨w, hl, h1, hw'⟩

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem C6_fix {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) {b : G} (hb : b ∈ Γ)
    (hinf : ∀ k : ℕ, 0 < k → b ^ k ≠ 1)
    (hc : ∀ T : Finset G, ∃ z ∈ Γ, z * b = b * z ∧ ∀ t ∈ T, ∀ k : ℤ, z ≠ t * b ^ k) :
    L.FixNull b := by
  rcases (L.pos b).exists_fixed_or_lightlike_eigenvector
    with ⟨p, hp, hbp⟩ | ⟨v, a, ha, hv, hv1, hbv⟩
  · exfalso
    have hfin := C6_finite' L h hp ‖p‖
    have hinj : Function.Injective fun k : ℕ => b ^ k := by
      rw [injective_pow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
      rintro ⟨k, hk, hk1⟩
      exact hinf k hk hk1
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨Γ.pow_mem hb k, ?_⟩
    have := C6_pow L (a := 1) (by rw [hbp, one_smul]) k
    simp only
    rw [this, one_pow, one_smul]
  · by_cases ha1 : a = 1
    · subst ha1
      have hn2 := hv.norm_snd
      rw [abs_of_pos hv1] at hn2
      refine ⟨⟨v.1⁻¹ • v.2, by
        simp only [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos hv1, hn2]
        exact inv_mul_cancel₀ hv1.ne'⟩, ?_⟩
      have e : nul (⟨v.1⁻¹ • v.2, by
        simp only [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos hv1, hn2]
        exact inv_mul_cancel₀ hv1.ne'⟩ : Sph n) = v.1⁻¹ • v := by
        refine Prod.ext ?_ rfl
        simp [nul_fst, hv1.ne']
      rw [e, map_smul, hbv, one_smul]
    · exfalso
      have ha2 : a ^ 2 ≠ 1 := fun h2 => ha1 (by nlinarith)
      obtain ⟨w, hw, hw1, hbw⟩ := C6_second L ha ha2 hv1 hbv
      rcases lt_or_gt_of_ne ha1 with h1 | h1
      · exact C6_lox L h hb hc ((one_lt_inv₀ ha).2 h1) hw hw1 hv hv1 hbw (by rw [inv_inv, hbv])
      · exact C6_lox L h hb hc h1 hv hv1 hw hw1 hbv hbw
end Mostow

end PartC6

noncomputable section PartC7

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C7_form_o (g : G) :
    -lorentzForm (Hyperboloid.origin n : Minkowski n) (L.ρ g (Hyperboloid.origin n : Minkowski n)) =
      (L.ρ g (Hyperboloid.origin n : Minkowski n)).1 := by
  rw [lorentzForm_apply, Hyperboloid.coe_origin]; simp

private theorem C7_o_nul (q : Sph n) :
    lorentzForm (Hyperboloid.origin n : Minkowski n) (nul q) = -1 := by
  rw [lorentzForm_apply, Hyperboloid.coe_origin]; simp [nul_fst]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
/-- operator norm is controlled by the displacement of the origin -/
private theorem C7_bd (g : G) :
    ‖L.ρ g‖ ≤ 8 * (L.ρ g (Hyperboloid.origin n : Minkowski n)).1 := by
  set o : Minkowski n := (Hyperboloid.origin n : Minkowski n) with ho
  have ho' : o = (1, 0) := Hyperboloid.coe_origin
  have hop : 0 < (L.ρ g o).1 := (L.act g (Hyperboloid.origin n)).fst_pos
  have hoo : ‖(L.ρ g o).2‖ ≤ (L.ρ g o).1 := (L.act g (Hyperboloid.origin n)).norm_snd_le_fst
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le _
  have hx2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le _
  rw [Real.norm_eq_abs, abs_le] at hx1
  have key : ∀ y : Minkowski n, y = x ∨ y = -x → IsFutureTimelike ((3 * ‖x‖) • o + y) := by
    intro y hy
    rw [isFutureTimelike_iff, ho']
    rcases hy with rfl | rfl <;> simp <;> linarith [hx1.1, hx1.2]
  have h1' := (isFutureTimelike_iff _).1 (((L.pos g).isFutureTimelike_iff _).2 (key x (.inl rfl)))
  have h2' :=
    (isFutureTimelike_iff _).1 (((L.pos g).isFutureTimelike_iff _).2 (key (-x) (.inr rfl)))
  rw [map_add, map_smul] at h1' h2'
  rw [map_neg] at h2'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg,
    smul_eq_mul] at h1' h2'
  have n1 := norm_nonneg ((3 * ‖x‖) • (L.ρ g o).2 + (L.ρ g x).2)
  have n2 := norm_nonneg ((3 * ‖x‖) • (L.ρ g o).2 + -(L.ρ g x).2)
  have hm : 0 < ‖x‖ * (L.ρ g o).1 := by positivity
  have h5 : ‖(2:ℝ) • (L.ρ g x).2‖ ≤ 6 * ‖x‖ * (L.ρ g o).1 := by
    have : (2:ℝ) • (L.ρ g x).2 = ((3 * ‖x‖) • (L.ρ g o).2 + (L.ρ g x).2) -
      ((3 * ‖x‖) • (L.ρ g o).2 + -(L.ρ g x).2) := by rw [two_smul]; abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h5
  rw [Prod.norm_def]
  refine max_le ?_ (by linarith)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] in
private theorem C7_finite {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) (R : ℝ) :
    {g | g ∈ Γ ∧ ‖L.ρ g‖ ≤ R}.Finite := by
  have : DiscreteTopology Γ := h.to_subtype
  have hcl : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hc : IsCompact ((Γ : Set G) ∩ {g | ‖L.ρ g‖ ≤ R}) := (L.proper R).inter_left hcl
  exact hc.finite (h.mono inter_subset_left)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem C7_para_o {u : G} {q : Sph n} {c : ℝ} (h : L.Para u q c) :
    (L.ρ u (Hyperboloid.origin n : Minkowski n)).1 = 1 + c := by
  rw [← C7_form_o, h.2.2, C7_o_nul]; ring

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
/-- in a discrete subgroup `Γ` containing a horospherical translation at `q`, there exists one
with minimal parameter `c0` -/
private theorem C7_min {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) {u : G} (hu : u ∈ Γ)
    {q : Sph n} {c : ℝ} (hq : L.Para u q c) :
    ∃ u0 ∈ Γ, ∃ c0, L.Para u0 q c0 ∧ c0 ≤ c ∧ ∀ v ∈ Γ, ∀ c', L.Para v q c' → c0 ≤ c' := by
  let S : Set G := {v | v ∈ Γ ∧ ∃ c', L.Para v q c' ∧ c' ≤ c}
  have hS : S.Finite := by
    refine (C7_finite L h (8 * (1 + c))).subset ?_
    rintro v ⟨hv, c', hc', hcc⟩
    refine ⟨hv, (C7_bd L v).trans ?_⟩
    rw [C7_para_o L hc']; linarith
  obtain ⟨u0, ⟨hu0, c0, hc0, hc0c⟩, hmin⟩ := Set.exists_min_image S
    (fun v => (L.ρ v (Hyperboloid.origin n : Minkowski n)).1) hS ⟨u, hu, c, hq, le_rfl⟩
  refine ⟨u0, hu0, c0, hc0, hc0c, fun v hv c' hc' => ?_⟩
  rcases le_total c' c with h1 | h1
  · have := hmin v ⟨hv, c', hc', h1⟩
    simp only [C7_para_o L hc', C7_para_o L hc0] at this
    linarith
  · linarith

private theorem C7_cusp (hn : 3 ≤ n) {Γ Λ : Subgroup G} {D : Set G} (h : Lat μ Γ D)
    (hΛ : IsDiscrete (Λ : Set G)) (f : Γ ≃* Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set G, IsCompact K ∧ ∀ g, (∃ γ ∈ Γ, γ⁻¹ * g ∈ K) ∨
      ∃ u : Γ, ∃ q c, L.Para (u : G) q c ∧ L.FixNull (f u : G) ∧
        dist (L.act g (Hyperboloid.origin n)) (L.act (u * g) (Hyperboloid.origin n)) ≤ ε := by
  have hε' : 0 < Real.cosh ε - 1 := sub_pos.2 (Real.one_lt_cosh.2 hε.ne')
  obtain ⟨K, hK, hK'⟩ := C4_unip μ L hn h hε'
  refine ⟨K, hK, fun g => (hK' g).imp id ?_⟩
  rintro ⟨u, hu, hu1, hun, hsz⟩
  obtain ⟨q, c, hq⟩ := C0_para L u hun hu1
  obtain ⟨u0, hu0, c0, hq0, hcc, hmin⟩ := C7_min L h.disc hu hq
  refine ⟨⟨u0, hu0⟩, q, c0, hq0, ?_, ?_⟩
  · refine C6_fix L hΛ (f ⟨u0, hu0⟩).2 ?_ ?_
    · intro k hk h1
      have h2 : u0 ^ k = 1 := by
        have h3 : f (⟨u0, hu0⟩ ^ k) = 1 := by
          rw [map_pow]; exact Subtype.ext (by simpa using h1)
        have h4 := (map_eq_one_iff f f.injective).1 h3
        simpa using congrArg Subtype.val h4
      have h5 := C0_pow L hq0 k (Hyperboloid.origin n)
      rw [C7_form_o, h2, C7_o_nul, map_one, one_apply_eq_self,
        Hyperboloid.coe_origin] at h5
      have h6 : 0 < (k : ℝ) ^ 2 * c0 := by
        have := hq0.1
        positivity
      norm_num at h5
      rcases h5 with h5 | h5
      · omega
      · exact hq0.1.ne' h5
    · intro T
      classical
      let ψ : G → G := fun t => if ht : t ∈ Λ then (f.symm ⟨t, ht⟩ : G) else 1
      obtain ⟨z, hz, hzu, hzT⟩ := C5_central μ L hn h hu0 hq0 hmin (T.image ψ)
      refine ⟨f ⟨z, hz⟩, (f ⟨z, hz⟩).2, ?_, ?_⟩
      · have h1 : (⟨z, hz⟩ : Γ) * ⟨u0, hu0⟩ = ⟨u0, hu0⟩ * ⟨z, hz⟩ := Subtype.ext hzu
        have h2 := congrArg f h1
        rw [map_mul, map_mul] at h2
        simpa using congrArg Subtype.val h2
      · intro t ht k hzt
        have h1 : t = ((f (⟨z, hz⟩ * ⟨u0, hu0⟩ ^ (-k)) : Λ) : G) := by
          rw [map_mul, map_zpow]
          push_cast
          rw [hzt]; group
        have htΛ : t ∈ Λ := by rw [h1]; exact (f _).2
        have h2 : (⟨t, htΛ⟩ : Λ) = f (⟨z, hz⟩ * ⟨u0, hu0⟩ ^ (-k)) := Subtype.ext h1
        have h3 : ψ t = z * u0 ^ (-k) := by
          simp only [ψ, dite_eq_left htΛ]
          rw [h2, MulEquiv.symm_apply_apply]
          push_cast; rfl
        refine hzT (ψ t) (Finset.mem_image_of_mem ψ ht) k ?_
        rw [h3]; group
  · have hc1 : ∀ v : G, Real.cosh (dist (L.act g (Hyperboloid.origin n))
        (L.act (v * g) (Hyperboloid.origin n))) =
        -lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n)
          (L.ρ v (L.act g (Hyperboloid.origin n) : Minkowski n)) := by
      intro v
      rw [Hyperboloid.cosh_dist, L.act_mul]; rfl
    have h1 : Real.cosh (dist (L.act g (Hyperboloid.origin n))
        (L.act (u0 * g) (Hyperboloid.origin n))) ≤ Real.cosh (dist (L.act g (Hyperboloid.origin n))
        (L.act (u * g) (Hyperboloid.origin n))) := by
      rw [hc1, hc1, hq0.2.2, hq.2.2]
      gcongr
    have h2 : dist (L.act g (Hyperboloid.origin n)) (L.act (u * g) (Hyperboloid.origin n)) =
        dist (Hyperboloid.origin n) (L.act (g⁻¹ * u * g) (Hyperboloid.origin n)) := by
      rw [← L.dist_act g (Hyperboloid.origin n), ← L.act_mul]
      congr 2; group
    have h3 : Real.cosh (dist (Hyperboloid.origin n) (L.act (g⁻¹ * u * g) (Hyperboloid.origin n)))
        ≤ Real.cosh ε := by
      rw [Hyperboloid.cosh_dist_origin, L.coe_act]
      set A := L.ρ (g⁻¹ * u * g) with hA
      have hs : ‖A - 1‖ < Real.cosh ε - 1 := hsz
      have h4 := (A - 1).le_opNorm (Hyperboloid.origin n : Minkowski n)
      have h5 : ‖(Hyperboloid.origin n : Minkowski n)‖ = 1 := by
        rw [Hyperboloid.coe_origin, Prod.norm_def]; simp
      rw [h5, mul_one] at h4
      have h6 := (norm_fst_le ((A - 1) (Hyperboloid.origin n : Minkowski n))).trans h4
      have h7 : ((A - 1) (Hyperboloid.origin n : Minkowski n)).1 =
          (A (Hyperboloid.origin n : Minkowski n)).1 - 1 := by
        rw [_root_.sub_apply, one_apply_eq_self, Prod.fst_sub,
          Hyperboloid.coe_origin]
      rw [h7, Real.norm_eq_abs] at h6
      have := le_abs_self ((A (Hyperboloid.origin n : Minkowski n)).1 - 1)
      linarith
    rw [← h2] at h3
    have h8 := h1.trans h3
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε] at h8
    exact h8
end Mostow

end PartC7

noncomputable section PartD1a

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ}

private def PD1Psi (p : Minkowski n × (Minkowski n × ℝ)) : ℝ :=
  Real.exp (p.2.2 * (Real.log (-lorentzForm p.1 p.1) / 2 - Real.log (-lorentzForm p.1 p.2.1)))

private def PD1Om (n : ℕ) : Set (Minkowski n × (Minkowski n × ℝ)) :=
  {p | 0 < -lorentzForm p.1 p.1 ∧ 0 < -lorentzForm p.1 p.2.1}

private def PD1A (p : Minkowski n × (Minkowski n × ℝ)) : Minkowski n →L[ℝ] ℝ :=
  (fderiv ℝ PD1Psi p).comp (ContinuousLinearMap.inl ℝ (Minkowski n) (Minkowski n × ℝ))

private def PD1Z (n : ℕ) : Set (Minkowski n) := {z | z.1 = 1 ∧ ‖z.2‖ ≤ 1}

private theorem PD1a_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Minkowski n}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun e => lorentzForm (f e) (g e)) := by
  simp only [lorentzForm_apply]
  exact ((hf.snd).inner ℝ hg.snd).sub (hf.fst.mul hg.fst)

private theorem PD1a_f1 : ContDiff ℝ 2
    (fun p : Minkowski n × (Minkowski n × ℝ) => -lorentzForm p.1 p.1) :=
  (PD1a_form contDiff_fst contDiff_fst).neg

private theorem PD1a_f2 : ContDiff ℝ 2
    (fun p : Minkowski n × (Minkowski n × ℝ) => -lorentzForm p.1 p.2.1) :=
  (PD1a_form contDiff_fst contDiff_snd.fst).neg

private theorem PD1a_open : IsOpen (PD1Om n) := by
  have h1 : IsOpen {p : Minkowski n × (Minkowski n × ℝ) | 0 < -lorentzForm p.1 p.1} :=
    isOpen_lt continuous_const PD1a_f1.continuous
  have h2 : IsOpen {p : Minkowski n × (Minkowski n × ℝ) | 0 < -lorentzForm p.1 p.2.1} :=
    isOpen_lt continuous_const PD1a_f2.continuous
  exact h1.inter h2

private theorem PD1a_smooth : ContDiffOn ℝ 2 (PD1Psi (n := n)) (PD1Om n) := by
  unfold PD1Psi
  refine ContDiffOn.exp ?_
  refine (contDiff_snd.snd.contDiffOn).mul ?_
  refine ContDiffOn.sub (ContDiffOn.div_const ?_ _) ?_
  · exact ContDiffOn.log PD1a_f1.contDiffOn (fun p hp => hp.1.ne')
  · exact ContDiffOn.log PD1a_f2.contDiffOn (fun p hp => hp.2.ne')

private theorem PD1a_Asmooth : ContDiffOn ℝ 1 (PD1A (n := n)) (PD1Om n) := by
  unfold PD1A
  exact (PD1a_smooth.fderiv_of_isOpen PD1a_open (by norm_num)).clm_comp contDiffOn_const

private theorem PD1a_hasFDeriv {y : Minkowski n} {q : Minkowski n × ℝ} (h : (y, q) ∈ PD1Om n) :
    HasFDerivAt (fun y' => PD1Psi (y', q)) (PD1A (y, q)) y := by
  have h1 : HasFDerivAt (PD1Psi (n := n)) (fderiv ℝ PD1Psi (y, q)) (y, q) :=
    ((PD1a_smooth.contDiffAt (PD1a_open.mem_nhds h)).differentiableAt (by norm_num)).hasFDerivAt
  exact HasFDerivAt.comp (f := fun e : Minkowski n => (e, q)) y h1 (hasFDerivAt_prodMk_left y q)

private theorem PD1a_mem {y z : Minkowski n} (hy : y ∈ Cone n) (hz : z ∈ PD1Z n) (s : ℝ) :
    (y, (z, s)) ∈ PD1Om n := by
  have h := (isFutureTimelike_iff _).1 hy
  refine ⟨neg_pos.2 hy.1, ?_⟩
  change 0 < -lorentzForm y z
  rw [lorentzForm_apply, hz.1]
  have := real_inner_le_norm y.2 z.2
  have h2 : ‖y.2‖ * ‖z.2‖ ≤ ‖y.2‖ * 1 := mul_le_mul_of_nonneg_left hz.2 (norm_nonneg _)
  linarith

private theorem PD1a_K_cone {R : ℝ} (hR : 0 < R) : ConeK n R ⊆ Cone n := by
  intro y hy
  have := inv_pos.2 hR
  exact (isFutureTimelike_iff _).2 (by linarith [hy.2])

private theorem PD1a_K_compact (R : ℝ) : IsCompact (ConeK n R) := by
  refine (isCompact_closedBall (0 : Minkowski n) R).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {y : Minkowski n | ‖y‖ ≤ R} := isClosed_le continuous_norm continuous_const
    have h2 : IsClosed {y : Minkowski n | ‖y.2‖ + R⁻¹ ≤ y.1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter h2
  · intro y hy
    simpa using hy.1

private theorem PD1a_K_convex (R : ℝ) : Convex ℝ (ConeK n R) := by
  intro x hx y hy a b ha hb hab
  constructor
  · calc ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * R + b * R := by gcongr <;> [exact hx.1; exact hy.1]
      _ = R := by rw [← add_mul, hab, one_mul]
  · have h1 : ‖(a • x + b • y).2‖ ≤ a * ‖x.2‖ + b * ‖y.2‖ := by
      rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h2 : (a • x + b • y).1 = a * x.1 + b * y.1 := by simp
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hx.2 ha
    have h4 := mul_le_mul_of_nonneg_left hy.2 hb
    have h5 : a * R⁻¹ + b * R⁻¹ = R⁻¹ := by rw [← add_mul, hab, one_mul]
    nlinarith

private theorem PD1a_Z_compact : IsCompact (PD1Z n) := by
  refine (isCompact_closedBall (0 : Minkowski n) 1).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le (continuous_snd.norm) continuous_const)
  · intro y hy
    rw [mem_closedBall_zero_iff, Prod.norm_def, hy.1]
    simpa using hy.2

private theorem PD1a_Z_convex : Convex ℝ (PD1Z n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · simp [hx.1, hy.1, hab]
  · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith [hx.2, hy.2]

private theorem PD1a_nhds {y : Minkowski n} (hy : y ∈ Cone n) :
    ∃ R : ℝ, 0 < R ∧ ConeK n R ∈ 𝓝 y := by
  have h := (isFutureTimelike_iff _).1 hy
  set d := y.1 - ‖y.2‖ with hd
  have hd0 : 0 < d := by linarith
  refine ⟨‖y‖ + 1 + 2 / d, by positivity, ?_⟩
  have hR : (‖y‖ + 1 + 2 / d)⁻¹ < d := by
    rw [inv_lt_comm₀ (by positivity) hd0]
    have : d⁻¹ < 2 / d := by rw [div_eq_mul_inv]; nlinarith [inv_pos.2 hd0]
    have := norm_nonneg y
    linarith
  have h1 : ∀ᶠ z in 𝓝 y, ‖z‖ < ‖y‖ + 1 + 2 / d :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by have : 0 < 2 / d := by positivity
          linarith)
  have h2 : ∀ᶠ z : Minkowski n in 𝓝 y, ‖z.2‖ + (‖y‖ + 1 + 2 / d)⁻¹ < z.1 :=
    ((continuous_snd.norm).add continuous_const).continuousAt.eventually_lt
      continuous_fst.continuousAt (by change ‖y.2‖ + _ < y.1; linarith)
  filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1.le, hz2.le⟩

/-- the uniform bounds -/
private def PD1Bd (n : ℕ) (a b : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ R, 0 < R → 0 ≤ B R ∧ ∀ s ∈ Icc a b, ∀ z ∈ PD1Z n,
    (∀ y ∈ ConeK n R, |PD1Psi (y, (z, s))| ≤ B R ∧ ‖PD1A (y, (z, s))‖ ≤ B R) ∧
    ∀ y ∈ ConeK n R, ∀ y' ∈ ConeK n R,
      ‖PD1A (y, (z, s)) - PD1A (y', (z, s))‖ ≤ B R * ‖y - y'‖

private theorem PD1a_bound (a b : ℝ) : ∃ B, PD1Bd n a b B := by
  have key : ∀ R : ℝ, ∃ B : ℝ, 0 < R → 0 ≤ B ∧ ∀ s ∈ Icc a b, ∀ z ∈ PD1Z n,
    (∀ y ∈ ConeK n R, |PD1Psi (y, (z, s))| ≤ B ∧ ‖PD1A (y, (z, s))‖ ≤ B) ∧
    ∀ y ∈ ConeK n R, ∀ y' ∈ ConeK n R,
      ‖PD1A (y, (z, s)) - PD1A (y', (z, s))‖ ≤ B * ‖y - y'‖ := by
    intro R
    by_cases hR : 0 < R
    swap
    · exact ⟨0, fun h => absurd h hR⟩
    set K : Set (Minkowski n × (Minkowski n × ℝ)) := ConeK n R ×ˢ (PD1Z n ×ˢ Icc a b)
    have hKc : IsCompact K := (PD1a_K_compact R).prod (PD1a_Z_compact.prod isCompact_Icc)
    have hKv : Convex ℝ K := (PD1a_K_convex R).prod (PD1a_Z_convex.prod (convex_Icc a b))
    have hKO : K ⊆ PD1Om n := by
      rintro ⟨y, z, s⟩ ⟨h1, h2, h3⟩
      exact PD1a_mem (PD1a_K_cone hR h1) h2 s
    obtain ⟨C1, hC1⟩ := hKc.exists_bound_of_continuousOn (PD1a_smooth.continuousOn.mono hKO)
    obtain ⟨C2, hC2⟩ := hKc.exists_bound_of_continuousOn (PD1a_Asmooth.continuousOn.mono hKO)
    have h0 : ContDiffOn ℝ 0 (fderiv ℝ (PD1A (n := n))) (PD1Om n) :=
      PD1a_Asmooth.fderiv_of_isOpen PD1a_open (by norm_num)
    obtain ⟨C3, hC3⟩ := hKc.exists_bound_of_continuousOn (h0.continuousOn.mono hKO)
    refine ⟨max 0 (max C1 (max C2 C3)), fun _ =>
      ⟨le_max_left _ _, fun s hs z hz => ⟨fun y hy => ⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact (hC1 (y, z, s) ⟨hy, hz, hs⟩).trans (by simp)
    · exact (hC2 (y, z, s) ⟨hy, hz, hs⟩).trans (by simp)
    · intro y hy y' hy'
      have := hKv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := PD1A (n := n)) (C := C3)
        (fun p hp => (PD1a_Asmooth.contDiffAt (PD1a_open.mem_nhds (hKO hp))).differentiableAt
          (by norm_num)) hC3 (x := (y', z, s)) (y := (y, z, s)) ⟨hy', hz, hs⟩ ⟨hy, hz, hs⟩
      refine this.trans ?_
      have h4 : ‖((y, z, s) : Minkowski n × (Minkowski n × ℝ)) - (y', z, s)‖ = ‖y - y'‖ := by
        rw [Prod.mk_sub_mk, sub_self, Prod.norm_def]; simp
      rw [h4]
      gcongr
      simp
  choose B hB using key
  exact ⟨B, hB⟩

private theorem PD1a_meas_Psi : Measurable (PD1Psi (n := n)) := by
  unfold PD1Psi
  exact Real.measurable_exp.comp (measurable_snd.snd.mul
    (((Real.measurable_log.comp PD1a_f1.continuous.measurable).div_const _).sub
      (Real.measurable_log.comp PD1a_f2.continuous.measurable)))

private theorem PD1a_meas_A : Measurable (PD1A (n := n)) := by
  unfold PD1A
  have h : Continuous (fun T : (Minkowski n × (Minkowski n × ℝ)) →L[ℝ] ℝ =>
      T.comp (ContinuousLinearMap.inl ℝ (Minkowski n) (Minkowski n × ℝ))) := by fun_prop
  exact h.measurable.comp (measurable_fderiv ℝ _)

private theorem PD1a_main {α : Type*} [MeasurableSpace α] (m : Measure α) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (z : α → Minkowski n)
    (hz : Measurable z) (hzZ : ∀ a, z a ∈ PD1Z n) {a b s : ℝ} (hs : s ∈ Icc a b) {B : ℝ → ℝ}
    (hB : PD1Bd n a b B) (v : α → E) (hv : Integrable v m) (h1 : ∫ a, ‖v a‖ ∂m ≤ 1) :
    (∀ y ∈ Cone n, Integrable (fun a => PD1Psi (y, (z a, s)) • v a) m ∧
      Integrable (fun a => (PD1A (y, (z a, s))).smulRight (v a)) m ∧
      HasFDerivAt (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m)
        (∫ a, (PD1A (y, (z a, s))).smulRight (v a) ∂m) y) ∧
    ContDiffOn ℝ 1 (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m) (Cone n) ∧
    ∀ R : ℝ, 0 < R → (∀ y ∈ ConeK n R,
        ‖fderiv ℝ (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m) y‖ ≤ B R) ∧
      ∀ y ∈ ConeK n R, ∀ y' ∈ ConeK n R,
        ‖fderiv ℝ (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m) y -
          fderiv ℝ (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m) y'‖ ≤ B R * ‖y - y'‖ := by
  have hmz : ∀ y : Minkowski n, Measurable fun a =>
      ((y, (z a, s)) : Minkowski n × (Minkowski n × ℝ)) :=
    fun y => measurable_const.prodMk (hz.prodMk measurable_const)
  have mP : ∀ y : Minkowski n, AEStronglyMeasurable (fun a => PD1Psi (y, (z a, s)) • v a) m :=
    fun y => ((PD1a_meas_Psi.comp (hmz y)).aestronglyMeasurable).smul hv.1
  have hcs : Continuous fun p : (Minkowski n →L[ℝ] ℝ) × E => p.1.smulRight p.2 :=
    ((ContinuousLinearMap.smulRightL ℝ (Minkowski n) E).continuous₂)
  have mA : ∀ y : Minkowski n,
      AEStronglyMeasurable (fun a => (PD1A (y, (z a, s))).smulRight (v a)) m := fun y =>
    hcs.comp_aestronglyMeasurable (((PD1a_meas_A.comp (hmz y)).aestronglyMeasurable).prodMk hv.1)
  have bI : ∀ R, Integrable (fun a => B R * ‖v a‖) m := fun R => hv.norm.const_mul _
  have iP : ∀ y ∈ Cone n, Integrable (fun a => PD1Psi (y, (z a, s)) • v a) m := by
    intro y hy
    obtain ⟨R, hR, hyR⟩ := PD1a_nhds hy
    refine (bI R).mono' (mP y) (ae_of_all _ fun a => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (((hB R hR).2 s hs _ (hzZ a)).1 y (mem_of_mem_nhds hyR)).1
      (norm_nonneg _)
  have nA : ∀ R, 0 < R → ∀ y ∈ ConeK n R, ∀ a, ‖(PD1A (y, (z a, s))).smulRight (v a)‖ ≤
      B R * ‖v a‖ := by
    intro R hR y hy a
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (((hB R hR).2 s hs _ (hzZ a)).1 y hy).2 (norm_nonneg _)
  have iA : ∀ y ∈ Cone n, Integrable (fun a => (PD1A (y, (z a, s))).smulRight (v a)) m := by
    intro y hy
    obtain ⟨R, hR, hyR⟩ := PD1a_nhds hy
    exact (bI R).mono' (mA y) (ae_of_all _ (nA R hR y (mem_of_mem_nhds hyR)))
  have dT : ∀ y ∈ Cone n, HasFDerivAt (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m)
        (∫ a, (PD1A (y, (z a, s))).smulRight (v a) ∂m) y := by
    intro y hy
    obtain ⟨R, hR, hyR⟩ := PD1a_nhds hy
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := ConeK n R)
      (F' := fun y a => (PD1A (y, (z a, s))).smulRight (v a))
      (bound := fun a => B R * ‖v a‖) hyR (Eventually.of_forall mP) (iP y hy) (mA y)
      (ae_of_all _ fun a x hx => nA R hR x hx a) (bI R) (ae_of_all _ fun a x hx => ?_)
    exact (PD1a_hasFDeriv (PD1a_mem (PD1a_K_cone hR hx) (hzZ a) s)).smul_const (v a)
  have bd1 : ∀ R : ℝ, 0 < R → (∀ y ∈ ConeK n R,
        ‖fderiv ℝ (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m) y‖ ≤ B R) ∧
      ∀ y ∈ ConeK n R, ∀ y' ∈ ConeK n R,
        ‖fderiv ℝ (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m) y -
          fderiv ℝ (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m) y'‖ ≤ B R * ‖y - y'‖ := by
    intro R hR
    have hB0 := (hB R hR).1
    constructor
    · intro y hy
      rw [(dT y (PD1a_K_cone hR hy)).fderiv]
      refine (norm_integral_le_of_norm_le (bI R) (ae_of_all _ (nA R hR y hy))).trans ?_
      rw [integral_const_mul]
      nlinarith
    · intro y hy y' hy'
      rw [(dT y (PD1a_K_cone hR hy)).fderiv, (dT y' (PD1a_K_cone hR hy')).fderiv,
        ← integral_sub (iA y (PD1a_K_cone hR hy)) (iA y' (PD1a_K_cone hR hy'))]
      refine (norm_integral_le_of_norm_le (g := fun a => (B R * ‖y - y'‖) * ‖v a‖)
        (hv.norm.const_mul _) (ae_of_all _ fun a => ?_)).trans ?_
      · have : (PD1A (y, (z a, s))).smulRight (v a) - (PD1A (y', (z a, s))).smulRight (v a) =
            (PD1A (y, (z a, s)) - PD1A (y', (z a, s))).smulRight (v a) := by
          ext w <;> simp [sub_smul]
        rw [this, ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (((hB R hR).2 s hs _ (hzZ a)).2 y hy y' hy')
          (norm_nonneg _)
      · rw [integral_const_mul]
        have : 0 ≤ B R * ‖y - y'‖ := by positivity
        nlinarith
  refine ⟨fun y hy => ⟨iP y hy, iA y hy, dT y hy⟩, ?_, bd1⟩
  have hop : IsOpen (Cone n) := isOpen_setOf_isFutureTimelike n
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hop]
  refine ⟨fun y hy => (dT y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  intro y hy
  obtain ⟨R, hR, hyR⟩ := PD1a_nhds hy
  have hl : LipschitzOnWith (Real.toNNReal (B R))
      (fderiv ℝ (fun y => ∫ a, PD1Psi (y, (z a, s)) • v a ∂m)) (ConeK n R) :=
    LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (hB R hR).1]
      exact (bd1 R hR).2 p hp q hq
  exact (hl.continuousOn.continuousAt hyR).continuousWithinAt

/-- formula for the derivative at a point `x` of the hyperboloid in a tangent direction `u` with
`z ∈ PD1Z n` -/
private theorem PD1a_formula (x : Hyperboloid n) {u z : Minkowski n}
    (hu : lorentzForm (x : Minkowski n) u = 0)
    (hz : z ∈ PD1Z n) (s : ℝ) :
    PD1A ((x : Minkowski n), (z, s)) u =
      -s * (lorentzForm u z / lorentzForm (x : Minkowski n) z) *
      PD1Psi ((x : Minkowski n), (z, s)) := by
  have hm := PD1a_mem x.isFutureTimelike hz s
  have hne : lorentzForm (x : Minkowski n) z ≠ 0 := by
    have := hm.2; change 0 < -lorentzForm (x : Minkowski n) z at this; linarith
  have h0 : HasDerivAt (fun t : ℝ => (x : Minkowski n) + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (x : Minkowski n)
  have h1 : HasDerivAt (fun t : ℝ => PD1Psi ((x : Minkowski n) + t • u, (z, s)))
      (PD1A ((x : Minkowski n), (z, s)) u) 0 := by
    have h2 := PD1a_hasFDeriv hm
    have h3 : HasFDerivAt (fun y' => PD1Psi (y', (z, s))) (PD1A ((x : Minkowski n), (z, s)))
      ((x : Minkowski n) + (0 : ℝ) • u) := by simpa using h2
    exact h3.comp_hasDerivAt (0 : ℝ) h0
  have q1 : HasDerivAt (fun t : ℝ => -(-1 + t ^ 2 * lorentzForm u u)) 0 0 := by
    have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (lorentzForm u u)).const_add (-1)).neg
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  have q2 : HasDerivAt (fun t : ℝ => -(lorentzForm (x : Minkowski n) z + t * lorentzForm u z))
      (-lorentzForm u z) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (lorentzForm u z)).const_add
      (lorentzForm (x : Minkowski n) z)).neg
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  have q3 := ((((q1.log (by simp)).div_const 2).sub (q2.log (by simpa using hne))).const_mul s).exp
  have e : (fun t : ℝ => PD1Psi ((x : Minkowski n) + t • u, (z, s))) = fun t : ℝ =>
      Real.exp (s * (Real.log (-(-1 + t ^ 2 * lorentzForm u u)) / 2 -
        Real.log (-(lorentzForm (x : Minkowski n) z + t * lorentzForm u z)))) := by
    funext t
    simp only [PD1Psi]
    rw [lorentzForm_add_smul_self, x.lorentzForm_self_eq_neg_one, hu]
    simp
  rw [e] at h1
  rw [h1.unique q3]
  have hP : PD1Psi ((x : Minkowski n), (z, s)) =
      Real.exp (s * (Real.log (-(-1 + (0:ℝ) ^ 2 * lorentzForm u u)) / 2 -
        Real.log (-(lorentzForm (x : Minkowski n) z + 0 * lorentzForm u z)))) := by
    have := congrFun e 0
    simpa using this
  rw [hP]
  generalize Real.exp _ = E
  simp only [zero_mul, add_zero, zero_div, zero_sub, neg_div_neg_eq]
  ring

end Mostow

end PartD1a

noncomputable section PartD1c

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem PD1c_pos_of_map {f : Minkowski n → Minkowski n} (hf : IsLorentzMap f)
    (x y : Hyperboloid n)
    (h : f x = y) : IsPositiveLorentzMap f := by
  refine ⟨hf, fun v hv => y.isFutureTimelike.isFutureTimelike_of_lorentzForm_neg ?_ ?_⟩
  · rw [IsTimelike, hf]; exact hv.1
  · rw [← h, hf]; exact x.isFutureTimelike.lorentzForm_neg hv

private theorem PD1c_swap {v w : Minkowski n} (h : lorentzForm v v = lorentzForm w w)
    (h1 : lorentzForm (v - w) (v - w) ≠ 0) : lorentzReflection h1 v = w := by
  rw [lorentzReflection_apply]
  have : 2 * lorentzForm v (v - w) = lorentzForm (v - w) (v - w) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [lorentzForm_comm w v, h]; ring
  rw [this, div_self h1, one_smul]; abel

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1c_trans (x : Hyperboloid n) : ∃ g, L.act g (Hyperboloid.origin n) = x := by
  by_cases hx : Hyperboloid.origin n = x
  · exact ⟨1, by rw [L.act_one, hx]⟩
  have h1 : lorentzForm ((Hyperboloid.origin n : Minkowski n) - (x : Minkowski n))
      ((Hyperboloid.origin n : Minkowski n) - (x : Minkowski n)) ≠ 0 := by
    intro h
    apply hx
    apply (Hyperboloid.lorentzForm_eq_neg_one_iff _ _).1
    simp only [map_sub, LinearMap.sub_apply, Hyperboloid.lorentzForm_self_eq_neg_one] at h
    rw [lorentzForm_comm (x : Minkowski n)] at h
    linarith
  have h2 := PD1c_swap (v := (Hyperboloid.origin n : Minkowski n)) (w := x)
    (by rw [Hyperboloid.lorentzForm_self_eq_neg_one, Hyperboloid.lorentzForm_self_eq_neg_one]) h1
  obtain ⟨g, hg⟩ := L.surj _ (PD1c_pos_of_map (isLorentzMap_lorentzReflection h1) _ _ h2)
  exact ⟨g, Hyperboloid.ext (by rw [L.coe_act, hg, h2])⟩

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1c_move (x : Hyperboloid n) {v w : Minkowski n}
    (h : lorentzForm v v = lorentzForm w w)
    (hv : lorentzForm (x : Minkowski n) v = 0) (hw : lorentzForm (x : Minkowski n) w = 0) :
    ∃ g, L.act g x = x ∧ L.ρ g v = w := by
  by_cases hvw : v = w
  · exact ⟨1, L.act_one x, by simp [hvw]⟩
  have h0 : lorentzForm (x : Minkowski n) (v - w) = 0 := by rw [map_sub, hv, hw, sub_zero]
  have h1 : lorentzForm (v - w) (v - w) ≠ 0 :=
    (x.isFutureTimelike.1.isSpacelike_of_orthogonal (sub_ne_zero.2 hvw) h0).ne'
  have h2 := lorentzReflection_of_orthogonal h1 h0
  obtain ⟨g, hg⟩ := L.surj _ (PD1c_pos_of_map (isLorentzMap_lorentzReflection h1) _ _ h2)
  exact ⟨g, Hyperboloid.ext (by rw [L.coe_act, hg, h2]), by rw [hg, PD1c_swap h h1]⟩

private theorem PD1c_abs_le (x z : Hyperboloid n) {u : Minkowski n}
    (hu : lorentzForm (x : Minkowski n) u = 0) :
    (lorentzForm u z / lorentzForm (x : Minkowski n) z) ^ 2 ≤ lorentzForm u u := by
  -- z = -⟨x,z⟩ x + z', ⟨u,z⟩ = ⟨u,z'⟩, ⟨z',z'⟩ = ⟨x,z⟩² - 1
  set t := lorentzForm (x : Minkowski n) z with ht
  have ht1 : t ≤ -1 := Hyperboloid.lorentzForm_le_neg_one x z
  have hxx := x.lorentzForm_self_eq_neg_one
  have hzz := z.lorentzForm_self_eq_neg_one
  have e1 : lorentzForm (x : Minkowski n) ((z : Minkowski n) + t • (x : Minkowski n)) = 0 := by
    rw [map_add, map_smul, hxx, ← ht]; simp
  have e2 : lorentzForm u ((z : Minkowski n) + t • (x : Minkowski n)) = lorentzForm u z := by
    rw [map_add, map_smul, lorentzForm_comm u x, hu]; simp
  have e3 : lorentzForm ((z : Minkowski n) + t • (x : Minkowski n))
      ((z : Minkowski n) + t • (x : Minkowski n))
      = t ^ 2 - 1 := by
    rw [lorentzForm_add_smul_self, hxx, hzz, lorentzForm_comm (z : Minkowski n), ← ht]; ring
  have := x.isFutureTimelike.1.lorentzForm_sq_le_of_orthogonal hu e1
  rw [e2, e3] at this
  have h0 := x.isFutureTimelike.1.lorentzForm_self_nonneg_of_orthogonal hu
  rw [div_pow, div_le_iff₀ (by nlinarith)]
  nlinarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1c_cont :
    Continuous (fun g => (L.act g (Hyperboloid.origin n) : Minkowski n)) := by
  simp only [L.coe_act]
  exact L.cont.clm_apply continuous_const

omit [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1c_meas (u : Minkowski n) :
    Measurable (fun g => lorentzForm u (L.act g (Hyperboloid.origin n) : Minkowski n)) := by
  simp only [lorentzForm_apply]
  have h := PD1c_cont L
  exact ((continuous_const.inner h.snd).sub (continuous_const.mul h.fst)).measurable

/-- the kernel weight -/
private def PD1w (s : ℝ) (x z : Hyperboloid n) : ℝ := (-lorentzForm (x : Minkowski n) z) ^ (-s)

private theorem PD1w_pos (s : ℝ) (x z : Hyperboloid n) : 0 < PD1w s x z :=
  Real.rpow_pos_of_pos (by linarith [Hyperboloid.lorentzForm_le_neg_one x z]) _

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1w_act (s : ℝ) (g : G) (x z : Hyperboloid n) :
    PD1w s (L.act g x) (L.act g z) = PD1w s x z := by
  simp only [PD1w, L.coe_act, L.form]

private theorem PD1w_harn {s : ℝ} (hs : 0 ≤ s) (x x' z : Hyperboloid n) :
    PD1w s x' z ≤ Real.exp (s * dist x x') * PD1w s x z := by
  unfold PD1w
  rw [← Hyperboloid.cosh_dist, ← Hyperboloid.cosh_dist]
  have h1 : Real.cosh (dist x z) ≤ Real.exp (dist x x') * Real.cosh (dist x' z) := by
    have h2 : Real.cosh (dist x z) ≤ Real.cosh (dist x x' + dist x' z) :=
      Real.cosh_le_cosh.2 (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]; exact dist_triangle _ _ _)
    refine h2.trans ?_
    rw [Real.cosh_add, ← Real.cosh_add_sinh, add_mul]
    have : Real.sinh (dist x' z) ≤ Real.cosh (dist x' z) := (Real.sinh_lt_cosh _).le
    have h3 : 0 ≤ Real.sinh (dist x x') := Real.sinh_nonneg_iff.2 dist_nonneg
    nlinarith
  have hc := Real.cosh_pos (dist x z)
  have hc' := Real.cosh_pos (dist x' z)
  have h4 : (Real.exp (dist x x') * Real.cosh (dist x' z)) ^ (-s) ≤ Real.cosh (dist x z) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hc h1 (by linarith)
  rw [Real.mul_rpow (Real.exp_pos _).le hc'.le, ← Real.exp_mul] at h4
  calc Real.cosh (dist x' z) ^ (-s)
      = Real.exp (s * dist x x') * (Real.exp (dist x x' * -s) * Real.cosh (dist x' z) ^ (-s)) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
private theorem PD1c_wint {s : ℝ}
    (hk : Integrable (fun g => PD1w s (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n))) μ)
    (x : Hyperboloid n) :
    Integrable (fun g => PD1w s x (L.act g (Hyperboloid.origin n))) μ ∧
    ∫ g, PD1w s x (L.act g (Hyperboloid.origin n)) ∂μ =
      ∫ g, PD1w s (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n)) ∂μ := by
  obtain ⟨a, ha⟩ := PD1c_trans L x
  have e : (fun g => PD1w s x (L.act g (Hyperboloid.origin n))) =
      fun g => (fun g => PD1w s (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n)))
      (a⁻¹ * g) := by
    funext g
    simp only
    rw [← ha, L.act_mul, ← PD1w_act L s a _ (L.act a⁻¹ _), ← L.act_mul a a⁻¹,
      mul_inv_cancel, L.act_one]
  rw [e]
  exact ⟨hk.comp_mul_left a⁻¹, integral_mul_left_eq_self
    (fun g => PD1w s (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n))) a⁻¹⟩

private def PD1J (s : ℝ) (x : Hyperboloid n) (u : Minkowski n) : ℝ :=
  ∫ g, PD1w s x (L.act g (Hyperboloid.origin n)) *
    (lorentzForm u (L.act g (Hyperboloid.origin n)) /
      lorentzForm (x : Minkowski n) (L.act g (Hyperboloid.origin n))) ^ 2 ∂μ

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
private theorem PD1c_Jint {s : ℝ}
    (hk : Integrable (fun g => PD1w s (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n))) μ)
    (x : Hyperboloid n) {u : Minkowski n} (hu : lorentzForm (x : Minkowski n) u = 0) :
    Integrable (fun g => PD1w s x (L.act g (Hyperboloid.origin n)) *
    (lorentzForm u (L.act g (Hyperboloid.origin n)) /
      lorentzForm (x : Minkowski n) (L.act g (Hyperboloid.origin n))) ^ 2) μ := by
  have h1 := (PD1c_wint μ L hk x).1
  refine (h1.mul_const (lorentzForm u u)).mono'
    (h1.1.mul (((PD1c_meas L u).div (PD1c_meas L x)).pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun g => ?_)
  have hp := PD1w_pos s x (L.act g (Hyperboloid.origin n))
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (PD1c_abs_le x _ hu) hp.le

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
private theorem PD1c_Jinv (s : ℝ) (x : Hyperboloid n) (u : Minkowski n) {a : G}
    (ha : L.act a x = x) :
    PD1J μ L s x (L.ρ a u) = PD1J μ L s x u := by
  unfold PD1J
  rw [← integral_mul_left_eq_self (μ := μ) _ a]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have e1 : PD1w s x (L.act (a * g) (Hyperboloid.origin n)) =
      PD1w s x (L.act g (Hyperboloid.origin n)) := by
    conv_lhs => rw [← ha, L.act_mul]
    exact PD1w_act L s a _ _
  have e2 : lorentzForm (x : Minkowski n) (L.act (a * g) (Hyperboloid.origin n) : Minkowski n) =
      lorentzForm (x : Minkowski n) (L.act g (Hyperboloid.origin n) : Minkowski n) := by
    conv_lhs => rw [← ha, L.act_mul, L.coe_act, L.coe_act a, L.form]
  have e3 : lorentzForm (L.ρ a u) (L.act (a * g) (Hyperboloid.origin n) : Minkowski n) =
      lorentzForm u (L.act g (Hyperboloid.origin n) : Minkowski n) := by
    rw [L.act_mul, L.coe_act a, L.form]
  simp only [e1, e2, e3]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
private theorem PD1c_fisher (hn : 1 ≤ n) {s : ℝ}
    (hk : Integrable (fun g => PD1w s (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n))) μ)
    (x : Hyperboloid n) {u : Minkowski n} (hu : lorentzForm (x : Minkowski n) u = 0) :
    PD1J μ L s x u ≤ lorentzForm u u / n *
      ∫ g, PD1w s (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n)) ∂μ := by
  obtain ⟨a, ha⟩ := PD1c_trans L x
  have hu0 := x.isFutureTimelike.1.lorentzForm_self_nonneg_of_orthogonal hu
  set r := √(lorentzForm u u) with hr
  have hr2 : r ^ 2 = lorentzForm u u := Real.sq_sqrt hu0
  let e : Fin n → Minkowski n := fun i => L.ρ a (0, EuclideanSpace.single i 1)
  have hxa : (x : Minkowski n) = L.ρ a (1, 0) := by
    rw [← ha, L.coe_act, Hyperboloid.coe_origin]
  have hxe : ∀ i, lorentzForm (x : Minkowski n) (e i) = 0 := fun i => by
    rw [hxa, L.form, lorentzForm_apply]; simp
  have hee : ∀ i, lorentzForm (e i) (e i) = 1 := fun i => by
    simp only [e]; rw [L.form, lorentzForm_self]; simp
  have hJ : ∀ i, PD1J μ L s x u = lorentzForm u u * PD1J μ L s x (e i) := by
    intro i
    obtain ⟨g, hg, hg'⟩ := PD1c_move L x (v := r • e i) (w := u)
      (by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hee]; rw [← hr2]; ring)
      (by rw [map_smul, hxe]; simp) hu
    rw [← hg', PD1c_Jinv μ L s x _ hg, hg']
    unfold PD1J
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← hr2]; ring
  have hsum : ∑ i, PD1J μ L s x (e i) ≤
      ∫ g, PD1w s (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n)) ∂μ := by
    rw [← (PD1c_wint μ L hk x).2]
    unfold PD1J
    rw [← integral_finsetSum _ (fun i _ => PD1c_Jint μ L hk x (hxe i))]
    refine integral_mono (integrable_finsetSum _ (fun i _ => PD1c_Jint μ L hk x (hxe i)))
      (PD1c_wint μ L hk x).1 fun g => ?_
    simp only
    rw [← Finset.mul_sum]
    have hp := PD1w_pos s x (L.act g (Hyperboloid.origin n))
    refine mul_le_of_le_one_right hp.le ?_
    set z := L.act g (Hyperboloid.origin n)
    set z' := L.act a⁻¹ z
    have hz : (z : Minkowski n) = L.ρ a z' := by
      rw [← L.coe_act, ← L.act_mul, mul_inv_cancel, L.act_one]
    have h1 : ∀ i, lorentzForm (e i) (z : Minkowski n) = (z' : Minkowski n).2 i := fun i => by
      simp only [e]; rw [hz, L.form, lorentzForm_apply]
      simp [EuclideanSpace.inner_single_left]
    have h2 : lorentzForm (x : Minkowski n) (z : Minkowski n) = - (z' : Minkowski n).1 := by
      rw [hxa, hz, L.form, lorentzForm_apply]; simp
    have hz1 := z'.one_le_fst
    simp only [h1, h2, div_pow, ← Finset.sum_div]
    rw [div_le_one (by nlinarith), neg_sq]
    have h3 : ∑ i, (z' : Minkowski n).2 i ^ 2 = ‖(z' : Minkowski n).2‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [h3]
    exact pow_le_pow_left₀ (norm_nonneg _) z'.norm_snd_le_fst 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (n : ℝ) * PD1J μ L s x u = lorentzForm u u * ∑ i, PD1J μ L s x (e i) := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun i _ => hJ i)]; simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0, mul_comm _ (n : ℝ), hs]
  exact mul_le_mul_of_nonneg_left hsum hu0

end Mostow

end PartD1c

noncomputable section PartD1d

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem PD1b_pmap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}
    [IsProbabilityMeasure m] {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (m.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- for `3 ≤ n`, existence of a nonatomic probability measure on the `(n - 1)`-sphere -/
private theorem PD1b_nu (hn : 3 ≤ n) :
    ∃ ν : Measure (Sph n), IsProbabilityMeasure ν ∧ ∀ ξ, ν {ξ} = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t =>
    Real.cos t • EuclideanSpace.single i0 1 + Real.sin t • EuclideanSpace.single i1 1
  have hc : ∀ t, ‖c t‖ = 1 := by
    intro t
    have h : ‖c t‖ ^ 2 = 1 := by
      have h0 : inner ℝ (EuclideanSpace.single i0 (1:ℝ)) (EuclideanSpace.single i1 (1:ℝ)) = 0 := by
        rw [EuclideanSpace.inner_single_left]; simp [h01]
      have n0 : ‖(EuclideanSpace.single i0 (1:ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
      have n1 : ‖(EuclideanSpace.single i1 (1:ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
      simp only [c]
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h0,
        n0, n1]
      simp only [mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
      linarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (c t)]
  let C : ℝ → Sph n := fun t => ⟨c t, by simpa using hc t⟩
  have hCc : Continuous C := Continuous.subtype_mk (by fun_prop) _
  have hP : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩
  refine ⟨(volume.restrict (Icc (0:ℝ) 1)).map C,
    PD1b_pmap hCc.measurable, fun ξ => ?_⟩
  rw [Measure.map_apply hCc.measurable (measurableSet_singleton _),
    Measure.restrict_apply (hCc.measurable (measurableSet_singleton _))]
  refine Set.Subsingleton.measure_zero ?_ _
  rintro t ⟨ht, ht1⟩ t' ⟨ht', ht1'⟩
  have h1 : C t = C t' := by
    rw [mem_preimage, mem_singleton_iff] at ht ht'; rw [ht, ht']
  have h2 : (c t) i0 = (c t') i0 := by
    have := congrArg (fun p : Sph n => (p : EuclideanSpace ℝ (Fin n)) i0) h1
    exact this
  have h3 : Real.cos t = Real.cos t' := by
    simpa [c, h01] using h2
  have hpi := Real.pi_gt_three
  exact Real.injOn_cos ⟨ht1.1, by linarith [ht1.2]⟩ ⟨ht1'.1, by linarith [ht1'.2]⟩ h3

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1b_bd_cont (b : G) : Continuous (L.bd b) := by
  unfold LM.bd
  have h1 : Continuous (fun ξ : Sph n => L.ρ b (nul ξ)) :=
    (L.ρ b).continuous.comp (continuous_const.prodMk continuous_subtype_val)
  exact Continuous.subtype_mk ((h1.fst.inv₀ fun ξ => (L.rho_nul_pos b ξ).ne').smul h1.snd) _

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1b_bd_mul (a b : G) (ξ : Sph n) : L.bd (a * b) ξ = L.bd a (L.bd b ξ) := by
  apply Subtype.ext
  have hp := L.rho_nul_pos b ξ
  have h1 : L.ρ (a * b) (nul ξ) = L.ρ a (L.ρ b (nul ξ)) := by rw [map_mul]; rfl
  change (L.ρ (a * b) (nul ξ)).1⁻¹ • (L.ρ (a * b) (nul ξ)).2 =
    (L.ρ a (nul (L.bd b ξ))).1⁻¹ • (L.ρ a (nul (L.bd b ξ))).2
  rw [h1, L.nul_bd, map_smul, Prod.smul_fst, Prod.smul_snd, smul_smul, smul_eq_mul]
  congr 1
  field_simp

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1b_bd_one (ξ : Sph n) : L.bd 1 ξ = ξ := by
  apply Subtype.ext
  change (L.ρ 1 (nul ξ)).1⁻¹ • (L.ρ 1 (nul ξ)).2 = ξ
  rw [map_one]
  simp [nul]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1b_bd_inj (b : G) : Function.Injective (L.bd b) := by
  intro ξ ξ' h
  rw [← PD1b_bd_one L ξ, ← PD1b_bd_one L ξ', ← inv_mul_cancel b, PD1b_bd_mul, PD1b_bd_mul, h]

/-- the functional of `bd b _* ν` -/
private def PD1l (ν : Measure (Sph n)) [IsProbabilityMeasure ν] (b : G) : C(Sph n, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ ξ, ψ (L.bd b ξ) ∂ν
      map_add' := fun ψ φ => by
        simp only [ContinuousMap.add_apply]
        exact integral_add
          ((ψ.continuous.comp (PD1b_bd_cont L b)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((φ.continuous.comp (PD1b_bd_cont L b)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := fun t ψ => by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply]
        exact integral_smul _ _ } 1 (fun ψ => by
      change ‖∫ ξ, ψ (L.bd b ξ) ∂ν‖ ≤ _
      have := norm_integral_le_of_norm_le_const (μ := ν) (C := ‖ψ‖)
        (f := fun ξ => ψ (L.bd b ξ)) (ae_of_all _ fun ξ => ψ.norm_coe_le_norm _)
      simpa using this)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1l_apply (ν : Measure (Sph n)) [IsProbabilityMeasure ν] (b : G)
    (ψ : C(Sph n, ℝ)) :
    PD1l L ν b ψ = ∫ ξ, ψ (L.bd b ξ) ∂ν := rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PD1l_norm (ν : Measure (Sph n)) [IsProbabilityMeasure ν] (b : G) :
    ‖PD1l L ν b‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- weighted Cauchy-Schwarz -/
private theorem PD1b_cs {α : Type*} [MeasurableSpace α] (m : Measure α) {W q l : α → ℝ}
    (hW : ∀ a, 0 ≤ W a)
    (h1 : Integrable (fun a => W a * q a ^ 2) m) (h2 : Integrable (fun a => W a * (q a * l a)) m)
    (h3 : Integrable (fun a => W a * l a ^ 2) m) :
    (∫ a, W a * (q a * l a) ∂m) ^ 2 ≤ (∫ a, W a * q a ^ 2 ∂m) * ∫ a, W a * l a ^ 2 ∂m := by
  have key : ∀ t : ℝ, 0 ≤ (∫ a, W a * q a ^ 2 ∂m) * (t * t) + (2 * ∫ a, W a * (q a * l a) ∂m) * t +
      ∫ a, W a * l a ^ 2 ∂m := by
    intro t
    have : (∫ a, W a * q a ^ 2 ∂m) * (t * t) + (2 * ∫ a, W a * (q a * l a) ∂m) * t +
      ∫ a, W a * l a ^ 2 ∂m = ∫ a, W a * (t * q a + l a) ^ 2 ∂m := by
      have e : (fun a => W a * (t * q a + l a) ^ 2) = fun a => ((t * t) * (W a * q a ^ 2) +
        (2 * t) * (W a * (q a * l a))) + W a * l a ^ 2 := by funext a; ring
      have e1 := integral_add (μ := m) (f := fun a => ((t * t) * (W a * q a ^ 2) +
        (2 * t) * (W a * (q a * l a)))) ((h1.const_mul _).add (h2.const_mul _)) h3
      have e2 := integral_add (μ := m) (h1.const_mul (t * t)) (h2.const_mul (2 * t))
      rw [integral_const_mul, integral_const_mul] at e2
      rw [e, e1, e2]
      ring
    rw [this]
    exact integral_nonneg fun a => mul_nonneg (hW a) (sq_nonneg _)
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

private theorem PD1b_mp {Γ : Subgroup G} {D : Set G} [Countable Γ] (h : IsFundamentalDomain Γ D μ) :
    MeasurePreserving (fun a : Γ × G => (a.1 : G) * a.2) (Measure.count.prod (μ.restrict D)) μ := by
  have hm : Measurable (fun a : Γ × G => (a.1 : G) * a.2) :=
    (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
  refine ⟨hm, ?_⟩
  ext E hE
  rw [Measure.map_apply hm hE, Measure.prod_apply (hm hE), lintegral_count, h.measure_eq_tsum E,
    ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun γ => ?_
  rw [Measure.restrict_apply (measurable_prodMk_left (hm hE))]
  congr 2
  ext g
  simp only [mem_preimage, Equiv.inv_apply]
  rw [mem_smul_set_iff_inv_smul_mem]
  exact Iff.rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [T2Space G] in
private theorem PD1b_countable {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) : Countable Γ := by
  have : DiscreteTopology Γ := h.to_subtype
  exact countable_of_Lindelof_of_discrete

end Mostow

end PartD1d

noncomputable section PartD1b

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

/-- normalised direction of a point of the hyperboloid -/
private def PD1zeta (z : Hyperboloid n) : Minkowski n := (z : Minkowski n).1⁻¹ • (z : Minkowski n)

private theorem PD1zeta_mem (z : Hyperboloid n) : PD1zeta z ∈ PD1Z n := by
  have hz := z.fst_pos
  constructor
  · simp [PD1zeta, hz.ne']
  · rw [PD1zeta, Prod.smul_snd, norm_smul, norm_inv, Real.norm_of_nonneg hz.le,
      inv_mul_le_iff₀ hz, mul_one]
    exact z.norm_snd_le_fst

private theorem PD1zeta_quot (u : Minkowski n) (x z : Hyperboloid n) :
    lorentzForm u (PD1zeta z) / lorentzForm (x : Minkowski n) (PD1zeta z) =
      lorentzForm u (z : Minkowski n) / lorentzForm (x : Minkowski n) (z : Minkowski n) := by
  have hz := z.fst_pos
  rw [PD1zeta, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (inv_ne_zero hz.ne')]

private theorem PD1Psi_eq (s : ℝ) (x z : Hyperboloid n) :
    PD1Psi ((x : Minkowski n), (PD1zeta z, s)) * PD1w s (Hyperboloid.origin n) z = PD1w s x z := by
  have hz := z.fst_pos
  have h1 : lorentzForm (x : Minkowski n) (z : Minkowski n) ≤ -1 :=
    Hyperboloid.lorentzForm_le_neg_one x z
  have h2 : -lorentzForm (Hyperboloid.origin n : Minkowski n) (z : Minkowski n) =
      (z : Minkowski n).1 := by
    rw [Hyperboloid.coe_origin, lorentzForm_apply]; simp
  have h3 : -lorentzForm (x : Minkowski n) (PD1zeta z) =
      -lorentzForm (x : Minkowski n) (z : Minkowski n) / (z : Minkowski n).1 := by
    rw [PD1zeta, map_smul, smul_eq_mul]; field_simp
  simp only [PD1Psi, PD1w]
  rw [h2, h3, x.lorentzForm_self_eq_neg_one, Real.log_div (by linarith) hz.ne',
    Real.rpow_def_of_pos hz, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
  congr 1
  simp
  ring

private theorem PD1Psi_homog {y ζ : Minkowski n} (hy : y ∈ Cone n) (hζ : ζ ∈ PD1Z n) (s : ℝ) {t : ℝ}
    (ht : 0 < t) :
    PD1Psi (t • y, (ζ, s)) = PD1Psi (y, (ζ, s)) := by
  have h := PD1a_mem hy hζ s
  have h1 : 0 < -lorentzForm y y := h.1
  have h2 : 0 < -lorentzForm y ζ := h.2
  simp only [PD1Psi, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show -(t * (t * lorentzForm y y)) = t * (t * -lorentzForm y y) by ring,
    show -(t * lorentzForm y ζ) = t * -lorentzForm y ζ by ring, Real.log_mul ht.ne' (by positivity),
    Real.log_mul ht.ne' h1.ne', Real.log_mul ht.ne' h2.ne']
  congr 1; ring

/-- the measure -/
private def PD1sig {Γ Λ : Subgroup G} (D : Set G) (f : Γ ≃* Λ) (ν : Measure (Sph n)) (s c : ℝ)
    (x : Hyperboloid n) : Measure (Sph n) :=
  (((Measure.count.prod (μ.restrict D)).withDensity (fun a : Γ × G =>
    ENNReal.ofReal (PD1w s x (L.act (a.1 * a.2) (Hyperboloid.origin n)) / c))).prod ν).map
    (fun p => L.bd (f p.1.1) p.2)

set_option maxHeartbeats 4000000 in
-- One long construction: many integrability and measurability goals share the same local context.
private theorem D1_exists [μ.IsMulRightInvariant] (hn : 3 ≤ n) {Γ Λ : Subgroup G} {D : Set G}
    (h : Lat μ Γ D)
    (f : Γ ≃* Λ) : ∃ B : ℝ → ℝ, ∀ s : ℝ, (n : ℝ) - 1 < s → s ≤ n →
    ∃ σ, Adm L f s σ ∧ (∀ x ξ, σ x {ξ} = 0) ∧ Reg σ s B := by
  obtain ⟨B, hB⟩ := PD1a_bound (n := n) ((n : ℝ) - 1) n
  refine ⟨B, fun s hs hs' => ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by linarith
  obtain ⟨ν, hν, hν0⟩ := PD1b_nu hn
  have hΓ : Countable Γ := PD1b_countable h.disc
  set o := Hyperboloid.origin n with ho
  have hk : Integrable (fun g => PD1w s o (L.act g o)) μ := by
    have := B3_integrable μ L hs hs0
    simp only [Hyperboloid.cosh_dist] at this
    exact this
  set c := ∫ g, PD1w s o (L.act g o) ∂μ with hc
  have hc0 : 0 < c := by
    rw [hc, integral_pos_iff_support_of_nonneg (fun g => (PD1w_pos _ _ _).le) hk]
    have : Function.support (fun g => PD1w s o (L.act g o)) = univ :=
      eq_univ_of_forall fun g => (PD1w_pos _ _ _).ne'
    rw [this]
    exact Measure.measure_univ_pos.2 (NeZero.ne μ)
  have : IsFiniteMeasure (μ.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact h.fin.lt_top⟩
  set m : Measure (Γ × G) := Measure.count.prod (μ.restrict D) with hm
  have hπ : MeasurePreserving (fun a : Γ × G => (a.1 : G) * a.2) m μ := PD1b_mp μ h.fund
  have tr : ∀ F : G → ℝ, Integrable F μ → Integrable (fun a : Γ × G => F (a.1 * a.2)) m ∧
      ∫ a, F ((a.1 : G) * a.2) ∂m = ∫ g, F g ∂μ := by
    intro F hF
    refine ⟨hπ.integrable_comp_of_integrable hF, ?_⟩
    rw [← hπ.map_eq, integral_map hπ.aemeasurable (by rw [hπ.map_eq]; exact hF.1)]
  let z : Γ × G → Hyperboloid n := fun a => L.act (a.1 * a.2) o
  let W : Hyperboloid n → Γ × G → ℝ := fun x a => PD1w s x (z a) / c
  have hW0 : ∀ x a, 0 < W x a := fun x a => div_pos (PD1w_pos _ _ _) hc0
  have hWm : ∀ x, Measurable (W x) := fun x =>
    (((PD1c_meas L (x : Minkowski n)).neg.pow_const (-s)).comp hπ.measurable).div_const c
  have hWi : ∀ x, Integrable (W x) m ∧ ∫ a, W x a ∂m = 1 := by
    intro x
    have h1 := PD1c_wint μ L hk x
    have h2 := tr _ (h1.1.div_const c)
    refine ⟨h2.1, h2.2.trans ?_⟩
    rw [integral_div, h1.2, div_self hc0.ne']
  let m' : Hyperboloid n → Measure (Γ × G) :=
    fun x => m.withDensity (fun a => ENNReal.ofReal (W x a))
  have hWe : ∀ x, Measurable (fun a => ENNReal.ofReal (W x a)) := fun x => (hWm x).ennreal_ofReal
  have hm'P : ∀ x, IsProbabilityMeasure (m' x) := fun x => ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hWi x).1 (ae_of_all _ fun a => (hW0 x a).le),
      (hWi x).2, ENNReal.ofReal_one]⟩
  let κ : (Γ × G) × Sph n → Sph n := fun p => L.bd (f p.1.1) p.2
  have hκ : Measurable κ := by
    have h1 : Measurable (fun q : Sph n × Γ => L.bd (f q.2) q.1) :=
      measurable_from_prod_countable_left fun γ => (PD1b_bd_cont L (f γ : G)).measurable
    exact h1.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  let σ : Hyperboloid n → Measure (Sph n) := fun x => ((m' x).prod ν).map κ
  have hσP : ∀ x, IsProbabilityMeasure (σ x) := fun x => PD1b_pmap hκ
  -- integrals
  let ℓ : Γ × G → (C(Sph n, ℝ) →L[ℝ] ℝ) := fun a => PD1l L ν (f a.1)
  have hℓm : StronglyMeasurable ℓ := by
    have h1 : StronglyMeasurable (fun γ : Γ => PD1l L ν (f γ : G)) := StronglyMeasurable.of_discrete
    exact h1.comp_measurable measurable_fst
  have hℓψ : ∀ ψ : C(Sph n, ℝ), Measurable (fun a => ℓ a ψ) := fun ψ => by
    have h1 : Measurable (fun γ : Γ => PD1l L ν (f γ : G) ψ) := measurable_of_countable _
    exact h1.comp measurable_fst
  have hℓb : ∀ a (ψ : C(Sph n, ℝ)), |ℓ a ψ| ≤ ‖ψ‖ := fun a ψ => by
    have := (ℓ a).le_of_opNorm_le (PD1l_norm L ν _) ψ
    simpa using this
  have hWψ : ∀ x (ψ : C(Sph n, ℝ)), Integrable (fun a => W x a * ℓ a ψ) m := fun x ψ => by
    refine ((hWi x).1.mul_const ‖ψ‖).mono' ((hWm x).mul (hℓψ ψ)).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hW0 x a).le]
    exact mul_le_mul_of_nonneg_left (hℓb a ψ) (hW0 x a).le
  have hint : ∀ x (ψ : C(Sph n, ℝ)), ∫ ξ, ψ ξ ∂(σ x) = ∫ a, W x a * ℓ a ψ ∂m := by
    intro x ψ
    have hP := hm'P x
    have h1 : ∫ ξ, ψ ξ ∂(σ x) = ∫ p, ψ (κ p) ∂((m' x).prod ν) :=
      integral_map hκ.aemeasurable ψ.continuous.aestronglyMeasurable
    have h2 : Integrable (fun p => ψ (κ p)) ((m' x).prod ν) :=
      Integrable.of_bound (ψ.continuous.measurable.comp hκ).aestronglyMeasurable ‖ψ‖
        (ae_of_all _ fun p => ψ.norm_coe_le_norm _)
    rw [h1, integral_prod _ h2]
    have h3 := integral_withDensity_eq_integral_toReal_smul (μ := m) (hWe x)
      (ae_of_all _ fun a => ENNReal.ofReal_lt_top) (fun a => ∫ ξ, ψ (κ (a, ξ)) ∂ν)
    refine h3.trans (integral_congr_ae (ae_of_all _ fun a => ?_))
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hW0 x a).le]
    rfl
  -- the functional
  let v : Γ × G → (C(Sph n, ℝ) →L[ℝ] ℝ) := fun a => W o a • ℓ a
  have hvn : ∀ a, ‖v a‖ ≤ W o a := fun a => by
    rw [norm_smul, Real.norm_of_nonneg (hW0 o a).le]
    exact mul_le_of_le_one_right (hW0 o a).le (PD1l_norm L ν _)
  have hvi : Integrable v m :=
    (hWi o).1.mono' ((hWm o).aestronglyMeasurable.smul hℓm.aestronglyMeasurable)
    (ae_of_all _ hvn)
  have hv1 : ∫ a, ‖v a‖ ∂m ≤ 1 := by
    exact (integral_mono hvi.norm (hWi o).1 hvn).trans_eq (hWi o).2
  let ζ : Γ × G → Minkowski n := fun a => PD1zeta (z a)
  have hζm : Measurable ζ := by
    have h1 : Continuous (fun g => PD1zeta (L.act g o)) := by
      have h2 := PD1c_cont L
      exact (h2.fst.inv₀ fun g => (Hyperboloid.fst_pos _).ne').smul h2
    exact h1.measurable.comp hπ.measurable
  obtain ⟨hT1, hT2, hT3⟩ := PD1a_main m ζ hζm (fun a => PD1zeta_mem _) (a := (n : ℝ) - 1) (b := n)
    (s := s) ⟨hs.le, hs'⟩ hB v hvi hv1
  set T : Minkowski n → (C(Sph n, ℝ) →L[ℝ] ℝ) := fun y => ∫ a, PD1Psi (y, (ζ a, s)) • v a ∂m with hT
  have hPW : ∀ (x : Hyperboloid n) (a : Γ × G), PD1Psi ((x : Minkowski n), (ζ a, s)) * W o a =
      W x a := fun x a => by
    simp only [W]
    rw [← mul_div_assoc, PD1Psi_eq]
  have hTx : ∀ (x : Hyperboloid n) ψ, T x ψ = ∫ ξ, ψ ξ ∂(σ x) := by
    intro x ψ
    rw [hint, hT]
    simp only
    rw [ContinuousLinearMap.integral_apply (hT1 x x.isFutureTimelike).1]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [v, smul_apply, smul_eq_mul]
    rw [← mul_assoc, hPW]
  have hTh : ∀ y ∈ Cone n, ∀ t : ℝ, 0 < t → T (t • y) = T y := by
    intro y hy t ht
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only
    rw [PD1Psi_homog hy (PD1zeta_mem _) s ht]
  have hTF : ∀ (x : Hyperboloid n) (u : Minkowski n), lorentzForm (x : Minkowski n) u = 0 →
      ∀ ψ : C(Sph n, ℝ),
      (fderiv ℝ T x u ψ) ^ 2 ≤ s ^ 2 / n * lorentzForm u u * ∫ ξ, ψ ξ ^ 2 ∂(σ x) := by
    intro x u hu ψ
    obtain ⟨-, h2, h3⟩ := hT1 x x.isFutureTimelike
    let q : Γ × G → ℝ := fun a => lorentzForm u (z a : Minkowski n) /
      lorentzForm (x : Minkowski n) (z a : Minkowski n)
    have hu0 := x.isFutureTimelike.1.lorentzForm_self_nonneg_of_orthogonal hu
    have hqm : Measurable q :=
      ((PD1c_meas L u).comp hπ.measurable).div ((PD1c_meas L (x : Minkowski n)).comp hπ.measurable)
    have hq2 : ∀ a, q a ^ 2 ≤ lorentzForm u u := fun a => PD1c_abs_le x (z a) hu
    have hqb : ∀ a, |q a| ≤ √(lorentzForm u u) := fun a => Real.abs_le_sqrt (hq2 a)
    have e1 : fderiv ℝ T x u ψ = -s * ∫ a, W x a * (q a * ℓ a ψ) ∂m := by
      rw [h3.fderiv, ContinuousLinearMap.integral_apply h2,
        ContinuousLinearMap.integral_apply (h2.apply_continuousLinearMap u), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, v]
      rw [PD1a_formula x hu (PD1zeta_mem _) s, PD1zeta_quot, ← hPW x a]
      ring
    have i1 : Integrable (fun a => W x a * q a ^ 2) m ∧
        ∫ a, W x a * q a ^ 2 ∂m ≤ lorentzForm u u / n := by
      have h4 := tr _ ((PD1c_Jint μ L hk x hu).div_const c)
      have e2 : (fun a => W x a * q a ^ 2) = fun a : Γ × G => (PD1w s x (L.act (a.1 * a.2) o) *
        (lorentzForm u (L.act (a.1 * a.2) o : Minkowski n) /
          lorentzForm (x : Minkowski n) (L.act (a.1 * a.2) o : Minkowski n)) ^ 2) / c := by
        funext a; simp only [W, q, z]; ring
      rw [e2]
      refine ⟨h4.1, h4.2.trans_le ?_⟩
      rw [integral_div, div_le_iff₀ hc0]
      exact PD1c_fisher μ L (by omega) hk x hu
    have i2 : Integrable (fun a => W x a * (q a * ℓ a ψ)) m := by
      refine ((hWi x).1.mul_const (√(lorentzForm u u) * ‖ψ‖)).mono'
        ((hWm x).mul (hqm.mul (hℓψ ψ))).aestronglyMeasurable (ae_of_all _ fun a => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hW0 x a).le, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hqb a) (hℓb a ψ) (norm_nonneg _)
        (Real.sqrt_nonneg _)) (hW0 x a).le
    have i3 : Integrable (fun a => W x a * ℓ a ψ ^ 2) m := by
      refine ((hWi x).1.mul_const (‖ψ‖ ^ 2)).mono'
        ((hWm x).mul ((hℓψ ψ).pow_const 2)).aestronglyMeasurable (ae_of_all _ fun a => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hW0 x a).le, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hℓb a ψ) 2) (hW0 x a).le
    have hcs := PD1b_cs m (fun a => (hW0 x a).le) i1.1 i2 i3
    have i4 : ∫ a, W x a * ℓ a ψ ^ 2 ∂m ≤ ∫ ξ, ψ ξ ^ 2 ∂(σ x) := by
      have h5 := hint x (ψ ^ 2)
      simp only [ContinuousMap.pow_apply] at h5
      rw [h5]
      refine integral_mono i3 (hWψ x (ψ ^ 2)) fun a => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hW0 x a).le
      have j : ∀ φ : C(Sph n, ℝ), Integrable (fun ξ => φ (L.bd (f a.1) ξ)) ν := fun φ =>
        Integrable.of_bound (φ.continuous.comp (PD1b_bd_cont L _)).aestronglyMeasurable ‖φ‖
          (ae_of_all _ fun p => φ.norm_coe_le_norm _)
      have := PD1b_cs ν (W := fun _ => 1) (q := fun _ => 1) (l := fun ξ => ψ (L.bd (f a.1) ξ))
        (fun _ => zero_le_one) (by simp) (by simpa using j ψ)
        (by simpa using (show Integrable (fun ξ => ψ (L.bd (f a.1) ξ) ^ 2) ν from j (ψ ^ 2)))
      simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
      exact this
    have h6 : 0 ≤ ∫ a, W x a * ℓ a ψ ^ 2 ∂m :=
      integral_nonneg fun a => mul_nonneg (hW0 x a).le (sq_nonneg _)
    rw [e1]
    calc (-s * ∫ a, W x a * (q a * ℓ a ψ) ∂m) ^ 2
        = s ^ 2 * (∫ a, W x a * (q a * ℓ a ψ) ∂m) ^ 2 := by ring
      _ ≤ s ^ 2 * ((lorentzForm u u / n) * ∫ ξ, ψ ξ ^ 2 ∂(σ x)) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg s)
          exact mul_le_mul i1.2 i4 h6 (by positivity)
      _ = _ := by ring
  refine ⟨σ, ⟨hσP, ?_, ?_, ⟨T, hT2, hTx, hTh, hTF⟩⟩, ?_, ⟨T, hT2, hTx, hTh, hTF, hT3⟩⟩
  · -- equivariance
    intro γ x
    have hP := hm'P x
    let S : Γ × G → Γ × G := Prod.map (fun γ' => γ * γ') id
    have hS : MeasurePreserving S m m :=
      (measurePreserving_mul_left Measure.count γ).prod (MeasurePreserving.id _)
    have hSm' : (m' x).map S = m' (L.act γ x) := by
      ext E hE
      rw [Measure.map_apply hS.measurable hE, withDensity_apply _ (hS.measurable hE),
        withDensity_apply _ hE, ← hS.setLIntegral_comp_preimage hE (hWe _)]
      refine lintegral_congr fun a => ?_
      have : W (L.act γ x) (S a) = W x a := by
        simp only [W, z, S, Prod.map, id, Subgroup.coe_mul, mul_assoc]
        rw [L.act_mul γ, PD1w_act]
      rw [this]
    have hbm : Measurable (L.bd (f γ)) := (PD1b_bd_cont L _).measurable
    change ((m' (L.act γ x)).prod ν).map κ = (((m' x).prod ν).map κ).map _
    rw [← hSm', Measure.map_map hbm hκ]
    have h1 : ((m' x).map S).prod ν = ((m' x).prod ν).map (Prod.map S id) := by
      have := Measure.map_prod_map (m' x) ν hS.measurable measurable_id
      rwa [Measure.map_id] at this
    rw [h1, Measure.map_map hκ (hS.measurable.prodMap measurable_id)]
    have h2 : κ ∘ Prod.map S id = L.bd (f γ) ∘ κ := by
      funext p
      change L.bd (f (γ * p.1.1) : G) p.2 = L.bd (f γ) (L.bd (f p.1.1) p.2)
      rw [map_mul, Subgroup.coe_mul, PD1b_bd_mul]
    rw [h2]
  · -- Harnack
    intro x x' E
    have h1 : m' x' ≤ ENNReal.ofReal (Real.exp (s * dist x x')) • m' x := by
      simp only [m']
      rw [← withDensity_smul _ (hWe x)]
      refine withDensity_mono (ae_of_all _ fun a => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [W]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (PD1w_harn hs0.le x x' (z a)) hc0.le
    have h2 : σ x' ≤ ENNReal.ofReal (Real.exp (s * dist x x')) • σ x := by
      simp only [σ]
      have hP := hm'P x
      have h3 : (m' x').prod ν ≤ ENNReal.ofReal (Real.exp (s * dist x x')) • (m' x).prod ν := by
        rw [← Measure.prod_smul_left]
        exact Measure.prod_mono h1 le_rfl
      refine Measure.le_iff.2 fun E hE => ?_
      rw [smul_apply, Measure.map_apply hκ hE, Measure.map_apply hκ hE]
      exact h3 _
    exact h2 E
  · -- no atoms
    intro x ξ
    have hP := hm'P x
    change ((m' x).prod ν).map κ {ξ} = 0
    rw [Measure.map_apply hκ (measurableSet_singleton ξ),
      Measure.prod_apply (hκ (measurableSet_singleton ξ))]
    refine (lintegral_congr fun a => ?_).trans lintegral_zero
    have hss : (Prod.mk a ⁻¹' (κ ⁻¹' {ξ})).Subsingleton := by
      intro η hη η' hη'
      have h1 : L.bd (f a.1) η = ξ := hη
      have h2 : L.bd (f a.1) η' = ξ := hη'
      exact PD1b_bd_inj L _ (h1.trans h2.symm)
    rcases hss.eq_empty_or_singleton with h1 | ⟨η, h1⟩
    · rw [h1, measure_empty]
    · rw [h1, hν0]

end Mostow

end PartD1b

noncomputable section PartD2

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow

section abstractCalc
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W]

private theorem partD2_lim_real (U : Ultrafilter ℕ) {a : ℕ → ℝ} {C : ℝ} (h : ∀ k, |a k| ≤ C) :
    ∃ l, Tendsto a U (𝓝 l) ∧ |l| ≤ C := by
  have hc : IsCompact (Icc (-C) C) := isCompact_Icc
  have hle : ((U.map a : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (-C) C) := by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.Eventually.of_forall fun k => abs_le.mp (h k)
  obtain ⟨l, hl, hl'⟩ := isCompact_iff_ultrafilter_le_nhds.mp hc _ hle
  exact ⟨l, hl', abs_le.mpr hl⟩

private theorem partD2_lim1 (U : Ultrafilter ℕ) {φ : ℕ → (W →L[ℝ] ℝ)} {C : ℝ} (h : ∀ k, ‖φ k‖ ≤ C) :
    ∃ l : W →L[ℝ] ℝ, ∀ w, Tendsto (fun k => φ k w) U (𝓝 (l w)) := by
  have h1 : ∀ w, ∃ a, Tendsto (fun k => φ k w) U (𝓝 a) ∧ |a| ≤ C * ‖w‖ := fun w =>
    partD2_lim_real U fun k => by
      have := (φ k).le_of_opNorm_le (h k) w
      simpa using this
  choose l hl hb using h1
  let L0 : W →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun v w => tendsto_nhds_unique (hl (v + w)) (by simpa using (hl v).add (hl w))
      map_smul' := fun c w => tendsto_nhds_unique (hl (c • w)) (by simpa using (hl w).const_mul c) }
  exact ⟨L0.mkContinuous C (fun w => by simpa [L0] using hb w), fun w => hl w⟩

private theorem partD2_lim2 (U : Ultrafilter ℕ) {φ : ℕ → (E →L[ℝ] W →L[ℝ] ℝ)} {C : ℝ}
    (h : ∀ k, ‖φ k‖ ≤ C) :
    ∃ l : E →L[ℝ] W →L[ℝ] ℝ, ∀ u w, Tendsto (fun k => φ k u w) U (𝓝 (l u w)) := by
  have h1 : ∀ u w, ∃ a, Tendsto (fun k => φ k u w) U (𝓝 a) ∧ |a| ≤ C * ‖u‖ * ‖w‖ := fun u w =>
    partD2_lim_real U fun k => by
      have := (φ k u).le_of_opNorm_le ((φ k).le_of_opNorm_le (h k) u) w
      simpa using this
  choose l hl hb using h1
  let L0 : E →ₗ[ℝ] W →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ l
    (fun u v w => tendsto_nhds_unique (hl (u + v) w) (by simpa using (hl u w).add (hl v w)))
    (fun c u w => tendsto_nhds_unique (hl (c • u) w) (by simpa using (hl u w).const_mul c))
    (fun u v w => tendsto_nhds_unique (hl u (v + w)) (by simpa using (hl u v).add (hl u w)))
    (fun c u w => tendsto_nhds_unique (hl u (c • w)) (by simpa using (hl u w).const_mul c))
  exact ⟨L0.mkContinuous₂ C (fun u w => by simpa [L0] using hb u w), fun u w => hl u w⟩

private theorem partD2_norm1 (U : Ultrafilter ℕ) {φ : ℕ → (W →L[ℝ] ℝ)} {l : W →L[ℝ] ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ k, ‖φ k‖ ≤ C) (hl : ∀ w, Tendsto (fun k => φ k w) U (𝓝 (l w))) :
    ‖l‖ ≤ C := by
  refine l.opNorm_le_bound hC fun w => ?_
  exact le_of_tendsto (hl w).norm (Filter.Eventually.of_forall fun k =>
    (φ k).le_of_opNorm_le (h k) w)

private theorem partD2_norm2 (U : Ultrafilter ℕ) {φ : ℕ → (E →L[ℝ] W →L[ℝ] ℝ)}
    {l : E →L[ℝ] W →L[ℝ] ℝ}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖φ k‖ ≤ C)
    (hl : ∀ u w, Tendsto (fun k => φ k u w) U (𝓝 (l u w))) :
    ‖l‖ ≤ C := by
  refine l.opNorm_le_bound hC fun u => ?_
  exact partD2_norm1 U (by positivity) (fun k => (φ k).le_of_opNorm_le (h k) u) (hl u)

private theorem partD2_calc (U : Ultrafilter ℕ) {O : Set E} (hO : IsOpen O)
    {T : ℕ → E → (W →L[ℝ] ℝ)}
    (hd : ∀ k, ∀ y ∈ O, DifferentiableAt ℝ (T k) y) (h1 : ∀ k, ∀ y ∈ O, ‖T k y‖ ≤ 1)
    (hK : ∀ x ∈ O, ∃ K : Set E, ∃ B : ℝ, K ∈ 𝓝 x ∧ K ⊆ O ∧ Convex ℝ K ∧ 0 ≤ B ∧
      ∀ k, (∀ y ∈ K, ‖fderiv ℝ (T k) y‖ ≤ B) ∧
        ∀ y ∈ K, ∀ y' ∈ K, ‖fderiv ℝ (T k) y - fderiv ℝ (T k) y'‖ ≤ B * ‖y - y'‖) :
    ∃ S : E → (W →L[ℝ] ℝ), ContDiffOn ℝ 1 S O ∧
      (∀ y ∈ O, ∀ w, Tendsto (fun k => T k y w) U (𝓝 (S y w))) ∧
      ∀ y ∈ O, ∀ u w, Tendsto (fun k => fderiv ℝ (T k) y u w) U (𝓝 (fderiv ℝ S y u w)) := by
  have hS : ∀ y, ∃ l : W →L[ℝ] ℝ, y ∈ O → ∀ w, Tendsto (fun k => T k y w) U (𝓝 (l w)) := by
    intro y
    by_cases hy : y ∈ O
    · obtain ⟨l, hl⟩ := partD2_lim1 U (fun k => h1 k y hy)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hy⟩
  have hD : ∀ y, ∃ l : E →L[ℝ] W →L[ℝ] ℝ, y ∈ O →
      ∀ u w, Tendsto (fun k => fderiv ℝ (T k) y u w) U (𝓝 (l u w)) := by
    intro y
    by_cases hy : y ∈ O
    · obtain ⟨K, B, hKn, -, -, -, hKB⟩ := hK y hy
      obtain ⟨l, hl⟩ := partD2_lim2 U (fun k => (hKB k).1 y (mem_of_mem_nhds hKn))
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose S hS using hS
  choose D hD using hD
  have hder : ∀ x ∈ O, HasFDerivAt S (D x) x := by
    intro x hx
    obtain ⟨K, B, hKn, hKO, hKc, hB, hKB⟩ := hK x hx
    have hxK := mem_of_mem_nhds hKn
    have key : ∀ y ∈ K, ‖S y - S x - D x (y - x)‖ ≤ B * ‖y - x‖ * ‖y - x‖ := by
      intro y hy
      have hk : ∀ k, ‖T k y - T k x - fderiv ℝ (T k) x (y - x)‖ ≤ B * ‖y - x‖ * ‖y - x‖ := by
        intro k
        refine Convex.norm_image_sub_le_of_norm_fderiv_le' (s := K ∩ Metric.closedBall x ‖y - x‖)
          (𝕜 := ℝ) (fun z hz => hd k z (hKO hz.1)) (fun z hz => ?_)
          (hKc.inter (convex_closedBall _ _)) ⟨hxK, by simp⟩ ⟨hy, by simp [dist_eq_norm]⟩
        refine ((hKB k).2 z hz.1 x hxK).trans ?_
        have := hz.2
        rw [Metric.mem_closedBall, dist_eq_norm] at this
        gcongr
      refine partD2_norm1 U (by positivity) hk fun w => ?_
      simpa using ((hS y (hKO hy) w).sub (hS x hx w)).sub (hD x hx (y - x) w)
    rw [hasFDerivAt_iff_isLittleO]
    have hbig : (fun y => S y - S x - D x (y - x)) =O[𝓝 x] fun y => ‖y - x‖ * ‖y - x‖ := by
      refine Asymptotics.IsBigO.of_bound B ?_
      filter_upwards [hKn] with y hy
      have := key y hy
      rw [norm_mul, norm_norm, ← mul_assoc]; exact this
    refine hbig.trans_isLittleO ?_
    have h0 : (fun y : E => ‖y - x‖) =o[𝓝 x] (fun _ => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have : Continuous fun y : E => ‖y - x‖ := by fun_prop
      simpa using this.tendsto x
    have h2 := h0.mul_isBigO (Asymptotics.isBigO_refl (fun y : E => ‖y - x‖) (𝓝 x))
    simp only [one_mul] at h2
    exact h2.of_norm_right
  have hfd : ∀ x ∈ O, fderiv ℝ S x = D x := fun x hx => (hder x hx).fderiv
  refine ⟨S, ?_, hS, fun y hy u w => by rw [hfd y hy]; exact hD y hy u w⟩
  have h01 : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
  rw [h01, contDiffOn_succ_iff_fderiv_of_isOpen hO]
  refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  intro x hx
  obtain ⟨K, B, hKn, hKO, hKc, hB, hKB⟩ := hK x hx
  have hxK := mem_of_mem_nhds hKn
  refine ContinuousAt.continuousWithinAt ?_
  have hlip : ∀ y ∈ K, ‖fderiv ℝ S y - fderiv ℝ S x‖ ≤ B * ‖y - x‖ := by
    intro y hy
    rw [hfd y (hKO hy), hfd x hx]
    refine partD2_norm2 U (by positivity) (fun k => (hKB k).2 y hy x hxK) fun u w => ?_
    simpa using (hD y (hKO hy) u w).sub (hD x hx u w)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (by filter_upwards [hKn] with y hy using hlip y hy) ?_
  have : Continuous fun y : E => B * ‖y - x‖ := by fun_prop
  simpa using this.tendsto x
end abstractCalc

section meas
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]

private theorem partD2_cont_bd (L : LM G n) (g : G) : Continuous (L.bd g) := by
  have h1 : Continuous fun ξ : Sph n => L.ρ g (nul ξ) :=
    (L.ρ g).continuous.comp (continuous_const.prodMk continuous_subtype_val)
  refine Continuous.subtype_mk ?_ _
  exact (h1.fst.inv₀ fun ξ => (L.rho_nul_pos g ξ).ne').smul h1.snd

private theorem partD2_domin {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] (m m' : Measure X)
    [IsProbabilityMeasure m] [IsProbabilityMeasure m']
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ ψ : C(X, ℝ), (∀ x, 0 ≤ ψ x) → ∫ x, ψ x ∂m' ≤ C * ∫ x, ψ x ∂m)
    (E : Set X) :
    m' E ≤ ENNReal.ofReal C * m E := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hop : ∀ V : Set X, IsOpen V → m' V ≤ ENNReal.ofReal C * m V := by
    intro V hV
    rw [hV.measure_eq_iSup_isClosed]
    refine iSup₂_le fun F hF => iSup_le fun hFc => ?_
    obtain ⟨φ, h0, h1, h01⟩ := exists_bounded_zero_one_of_closed hV.isClosed_compl hFc
      (disjoint_compl_left_iff_subset.mpr hF)
    have hle := h φ.toContinuousMap (fun x => (h01 x).1)
    have hi : ∀ (p : Measure X) [IsProbabilityMeasure p], Integrable (fun x => φ x) p :=
      fun p _ => φ.integrable p
    have a1 : m'.real F ≤ ∫ x, φ x ∂m' := by
      rw [← integral_indicator_one hFc.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hFc.measurableSet) (hi m') fun x =>
        ?_
      by_cases hx : x ∈ F
      · simp [hx, h1 hx]
      · simp [hx, (h01 x).1]
    have a2 : ∫ x, φ x ∂m ≤ m.real V := by
      rw [← integral_indicator_one hV.measurableSet]
      refine integral_mono (hi m) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun x =>
        ?_
      by_cases hx : x ∈ V
      · simp [hx, (h01 x).2]
      · simp [hx, h0 hx]
    have a3 : m'.real F ≤ C * m.real V :=
      a1.trans (hle.trans (mul_le_mul_of_nonneg_left a2 hC))
    have := ENNReal.ofReal_le_ofReal a3
    rw [ENNReal.ofReal_mul hC, ofReal_measureReal, ofReal_measureReal] at this
    exact this
  have hfin : IsFiniteMeasure (ENNReal.ofReal C • m) := by
    refine ⟨?_⟩
    simp
  refine le_of_forall_gt fun r hr => ?_
  have hr' : (ENNReal.ofReal C • m) E < r := by simpa using hr
  obtain ⟨V, hEV, hV, hVr⟩ := E.exists_isOpen_lt_of_lt r hr'
  exact (measure_mono hEV).trans_lt ((hop V hV).trans_lt (by simpa using hVr))

private theorem partD2_bcf (ψ : C(Sph n, ℝ)) :
    ∃ φ : BoundedContinuousFunction (Sph n) ℝ, ∀ x, φ x = ψ x :=
  ⟨BoundedContinuousFunction.mkOfCompact ψ, fun _ => rfl⟩

private theorem partD2_int (m : Measure (Sph n)) [IsProbabilityMeasure m] (ψ : C(Sph n, ℝ)) :
    Integrable (fun x => ψ x) m :=
  (BoundedContinuousFunction.mkOfCompact ψ).integrable m

private theorem partD2_meas (U : Ultrafilter ℕ) (m : ℕ → Measure (Sph n))
    (h : ∀ k, IsProbabilityMeasure (m k)) :
    ∃ τ : Measure (Sph n), IsProbabilityMeasure τ ∧
      ∀ ψ : C(Sph n, ℝ), Tendsto (fun k => ∫ ξ, ψ ξ ∂(m k)) U (𝓝 (∫ ξ, ψ ξ ∂τ)) := by
  let P : ℕ → ProbabilityMeasure (Sph n) := fun k => ⟨m k, h k⟩
  obtain ⟨τ, -, hτ⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_univ (X := ProbabilityMeasure (Sph n))) (U.map P) (by simp)
  refine ⟨τ, inferInstance, fun ψ => ?_⟩
  have h2 : Tendsto P U (𝓝 τ) := hτ
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h2
    (BoundedContinuousFunction.mkOfCompact ψ)
end meas

section cone
variable {n : ℕ}

private theorem partD2_coneK {x : Minkowski n} (hx : x ∈ Cone n) :
    ∃ R : ℝ, 0 < R ∧ ConeK n R ∈ 𝓝 x ∧ ConeK n R ⊆ Cone n ∧ Convex ℝ (ConeK n R) := by
  have hx' : ‖x.2‖ < x.1 := (isFutureTimelike_iff x).mp hx
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, ‖x‖ < R ∧ (x.1 - ‖x.2‖)⁻¹ < R :=
    ⟨max ‖x‖ (x.1 - ‖x.2‖)⁻¹ + 1, by linarith [le_max_left ‖x‖ (x.1 - ‖x.2‖)⁻¹],
      by linarith [le_max_right ‖x‖ (x.1 - ‖x.2‖)⁻¹]⟩
  have hR : 0 < R := (norm_nonneg x).trans_lt hR1
  have hR3 : R⁻¹ < x.1 - ‖x.2‖ := inv_lt_of_inv_lt₀ (by linarith) hR2
  refine ⟨R, hR, ?_, ?_, ?_⟩
  · have o1 : IsOpen ({y : Minkowski n | ‖y‖ < R} ∩ {y : Minkowski n | ‖y.2‖ + R⁻¹ < y.1}) :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_snd.norm.add continuous_const) continuous_fst)
    refine mem_of_superset (o1.mem_nhds ⟨hR1, by
      change ‖x.2‖ + R⁻¹ < x.1
      linarith⟩) fun y hy => ⟨hy.1.le, hy.2.le⟩
  · intro y hy
    have := inv_pos.mpr hR
    exact (isFutureTimelike_iff y).mpr (by linarith [hy.2])
  · intro y hy z hz a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc ‖a • y + b • z‖ ≤ ‖a • y‖ + ‖b • z‖ := norm_add_le _ _
        _ = a * ‖y‖ + b * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * R + b * R := by gcongr; exacts [hy.1, hz.1]
        _ = R := by rw [← add_mul, hab, one_mul]
    · have h1 : ‖(a • y + b • z).2‖ ≤ a * ‖y.2‖ + b * ‖z.2‖ := by
        rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h2 : (a • y + b • z).1 = a * y.1 + b * z.1 := by simp
      have h3 : R⁻¹ = a * R⁻¹ + b * R⁻¹ := by rw [← add_mul, hab, one_mul]
      have h4 := mul_le_mul_of_nonneg_left hy.2 ha
      have h5 := mul_le_mul_of_nonneg_left hz.2 hb
      rw [h2]
      nlinarith

private theorem partD2_smul_nrm {y : Minkowski n} (hy : IsFutureTimelike y) :
    y = timeNorm y • (nrm y hy : Minkowski n) := by
  have hpos := hy.1.timeNorm_pos
  change y = timeNorm y • ((timeNorm y)⁻¹ • y)
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
end cone

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem D2_limit (_hn : 3 ≤ n) {Γ Λ : Subgroup G} (f : Γ ≃* Λ) {s : ℕ → ℝ} {s' : ℝ}
    (_hs' : 0 < s')
    (hs : Tendsto s atTop (𝓝 s')) {σ : ℕ → Hyperboloid n → Measure (Sph n)} {B : ℝ → ℝ}
    (hσ : ∀ k, Adm L f (s k) (σ k)) (hB : ∀ k, Reg (σ k) (s k) B) :
    ∃ (U : Ultrafilter ℕ) (τ : Hyperboloid n → Measure (Sph n)), (U : Filter ℕ) ≤ atTop ∧
    Adm L f s' τ ∧
      ∀ x (ψ : C(Sph n, ℝ)), Tendsto (fun k => ∫ ξ, ψ ξ ∂(σ k x)) U (𝓝 (∫ ξ, ψ ξ ∂(τ x))) := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hsU : Tendsto s U (𝓝 s') := hs.mono_left hU
  have hτ := fun x => partD2_meas U (fun k => σ k x) (fun k => (hσ k).prob x)
  choose τ hτp hτ using hτ
  choose T hT1 hT2 hT3 hT4 hT5 using hB
  have hOpen : IsOpen (Cone n) := isOpen_setOf_isFutureTimelike n
  have hb : ∀ k, ∀ y ∈ Cone n, ‖T k y‖ ≤ 1 := by
    intro k y hy
    have hp := (hσ k).prob (nrm y hy)
    have e : T k y = T k (nrm y hy : Minkowski n) := by
      conv_lhs => rw [partD2_smul_nrm hy]
      exact hT3 k _ (nrm y hy).isFutureTimelike _ hy.1.timeNorm_pos
    rw [e]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
    rw [hT2 k]
    have := norm_integral_le_of_norm_le_const (μ := σ k (nrm y hy)) (f := fun ξ => ψ ξ) (C := ‖ψ‖)
      (Filter.Eventually.of_forall fun ξ => ψ.norm_coe_le_norm ξ)
    simpa using this
  obtain ⟨S, hS1, hS2, hS3⟩ := partD2_calc U hOpen
    (fun k y hy => ((hT1 k).contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by norm_num)) hb
    (by
      intro x hx
      obtain ⟨R, hR, h1, h2, h3⟩ := partD2_coneK hx
      have hB0 : 0 ≤ B R := (norm_nonneg _).trans ((hT5 0 R hR).1 x (mem_of_mem_nhds h1))
      exact ⟨ConeK n R, B R, h1, h2, h3, hB0, fun k => hT5 k R hR⟩)
  have hSτ : ∀ (x : Hyperboloid n) ψ, S x ψ = ∫ ξ, ψ ξ ∂(τ x) := by
    intro x ψ
    refine tendsto_nhds_unique (hS2 x x.isFutureTimelike ψ) ?_
    simp only [hT2]
    exact hτ x ψ
  refine ⟨U, τ, hU, ⟨hτp, ?_, ?_, S, hS1, hSτ, ?_, ?_⟩, hτ⟩
  · intro γ x
    have hc := partD2_cont_bd L (f γ : G)
    have : IsProbabilityMeasure ((τ x).map (L.bd (f γ))) :=
      (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr (hτp x)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    have h1 := hτ (L.act γ x) φ.toContinuousMap
    have h2 := hτ x (φ.toContinuousMap.comp ⟨L.bd (f γ), hc⟩)
    have hm : ∀ m : Measure (Sph n), ∫ ξ, φ ξ ∂(m.map (L.bd (f γ))) = ∫ ξ, φ (L.bd (f γ) ξ) ∂m :=
      fun m => integral_map hc.aemeasurable φ.continuous.aestronglyMeasurable
    rw [hm]
    refine tendsto_nhds_unique h1 ?_
    refine h2.congr fun k => ?_
    rw [(hσ k).equi γ x]
    exact (hm _).symm
  · intro x x' E
    have := hτp x
    have := hτp x'
    refine partD2_domin (τ x) (τ x') (Real.exp_pos _).le (fun ψ hψ => ?_) E
    have hlim : Tendsto (fun k => Real.exp (s k * dist x x') * ∫ ξ, ψ ξ ∂(σ k x)) U
        (𝓝 (Real.exp (s' * dist x x') * ∫ ξ, ψ ξ ∂(τ x))) :=
      ((Real.continuous_exp.tendsto _).comp (hsU.mul_const _)).mul (hτ x ψ)
    refine le_of_tendsto_of_tendsto (hτ x' ψ) hlim (Filter.Eventually.of_forall fun k => ?_)
    have := (hσ k).prob x
    have := (hσ k).prob x'
    have hle : σ k x' ≤ ENNReal.ofReal (Real.exp (s k * dist x x')) • σ k x :=
      Measure.le_iff'.mpr fun A => by simpa using (hσ k).harn x x' A
    have hi : Integrable (fun ξ => ψ ξ) (ENNReal.ofReal (Real.exp (s k * dist x x')) • σ k x) :=
      (partD2_int (σ k x) ψ).smul_measure ENNReal.ofReal_ne_top
    refine (integral_mono_measure hle (Filter.Eventually.of_forall hψ) hi).trans ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  · intro y hy t ht
    ext ψ
    refine tendsto_nhds_unique (hS2 (t • y) (hy.smul ht) ψ) ?_
    refine (hS2 y hy ψ).congr fun k => ?_
    rw [hT3 k y hy t ht]
  · intro x u hu ψ
    have h1 := (hS3 x x.isFutureTimelike u ψ).pow 2
    have h2 : Tendsto (fun k => (s k) ^ 2 / n * lorentzForm u u * ∫ ξ, ψ ξ ^ 2 ∂(σ k x)) U
        (𝓝 (s' ^ 2 / n * lorentzForm u u * ∫ ξ, ψ ξ ^ 2 ∂(τ x))) := by
      have h3 := hτ x (ψ ^ 2)
      simp only [ContinuousMap.coe_pow, Pi.pow_apply] at h3
      exact (((hsU.pow 2).div_const _).mul_const _).mul h3
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k => hT4 k x u hu ψ)

end Mostow

end PartD2

noncomputable section PartE1

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

/-- `-⟨y, ξ̂⟩` -/
private def E1a (y : Minkowski n) (ξ : Sph n) : ℝ := -lorentzForm y (nul ξ)

private theorem E1a_eq (y : Minkowski n) (ξ : Sph n) :
    E1a y ξ = y.1 - inner ℝ y.2 (ξ : EuclideanSpace ℝ (Fin n)) := by
  simp [E1a, lorentzForm_apply, nul_fst, nul_snd]

private theorem E1_norm (ξ : Sph n) : ‖(ξ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp

private theorem E1_cont_nul : Continuous (nul : Sph n → Minkowski n) :=
  continuous_const.prodMk continuous_subtype_val

private theorem E1_cont_form (z : Minkowski n) :
    Continuous fun ξ : Sph n => lorentzForm z (nul ξ) := by
  simp only [lorentzForm_apply, nul_fst, nul_snd]
  fun_prop

private theorem E1a_cont2 : Continuous fun p : Hyperboloid n × Sph n =>
    E1a (p.1 : Minkowski n) p.2 := by
  simp only [E1a_eq]
  have h1 : Continuous fun p : Hyperboloid n × Sph n => (p.1 : Minkowski n) :=
    Hyperboloid.continuous_coe.comp continuous_fst
  exact (continuous_fst.comp h1).sub
    ((continuous_snd.comp h1).inner (continuous_subtype_val.comp continuous_snd))

private theorem E1a_cont (y : Minkowski n) : Continuous (E1a y) := (E1_cont_form y).neg

private theorem E1a_ge (y : Minkowski n) (ξ : Sph n) : y.1 - ‖y.2‖ ≤ E1a y ξ := by
  rw [E1a_eq]
  have := real_inner_le_norm y.2 (ξ : EuclideanSpace ℝ (Fin n))
  rw [E1_norm, mul_one] at this
  linarith

private theorem E1a_pos (y : Hyperboloid n) (ξ : Sph n) : 0 < E1a (y : Minkowski n) ξ := by
  have := E1a_ge (y : Minkowski n) ξ
  have h2 := (isFutureTimelike_iff _).mp y.isFutureTimelike
  linarith

private theorem E1_intble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (m : Measure (Sph n)) [IsProbabilityMeasure m] {f : Sph n → E}
    (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem E1_vec_cont (y : Hyperboloid n) :
    Continuous fun ξ : Sph n => (E1a (y : Minkowski n) ξ)⁻¹ • nul ξ :=
  ((E1a_cont _).inv₀ fun ξ => (E1a_pos y ξ).ne').smul E1_cont_nul

/-- pairing the barycenter vector with a vector -/
private theorem E1_pair (m : Measure (Sph n)) [IsProbabilityMeasure m] (y : Hyperboloid n)
    (z : Minkowski n) :
    lorentzForm z (∫ ξ, (-lorentzForm (y : Minkowski n) (nul ξ))⁻¹ • nul ξ ∂m) =
      ∫ ξ, (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm z (nul ξ) ∂m := by
  have h := (LinearMap.toContinuousLinearMap (lorentzForm z)).integral_comp_comm
    (E1_intble m (E1_vec_cont y))
  have h2 : ∀ v : Minkowski n, (LinearMap.toContinuousLinearMap (lorentzForm z)) v =
      lorentzForm z v :=
    fun _ => rfl
  simp only [h2] at h
  change lorentzForm z (∫ ξ, (E1a (y : Minkowski n) ξ)⁻¹ • nul ξ ∂m) = _
  rw [← h]
  simp only [map_smul, smul_eq_mul]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E3_equi {m : Measure (Sph n)} [IsProbabilityMeasure m] {y : Hyperboloid n}
    (h : Bal m y) (g : G) :
    Bal (m.map (L.bd g)) (L.act g y) := by
  have hc : Continuous (L.bd g) := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun ξ : Sph n => L.ρ g (nul ξ) := (L.ρ g).continuous.comp E1_cont_nul
    exact ((continuous_fst.comp h1).inv₀ fun ξ => (L.rho_nul_pos g ξ).ne').smul
      (continuous_snd.comp h1)
  unfold Bal at h ⊢
  change ∫ ξ, (E1a (L.act g y : Minkowski n) ξ)⁻¹ • nul ξ ∂(m.map (L.bd g)) = _
  rw [integral_map hc.measurable.aemeasurable
    (E1_vec_cont (L.act g y)).aestronglyMeasurable]
  have h3 := (L.ρ g).integral_comp_comm (E1_intble m (E1_vec_cont y))
  change _ = L.ρ g (∫ ξ, (-lorentzForm (y : Minkowski n) (nul ξ))⁻¹ • nul ξ ∂m) at h3
  rw [h] at h3
  have h4 : ∀ ξ : Sph n, (E1a (L.act g y : Minkowski n) (L.bd g ξ))⁻¹ • nul (L.bd g ξ) =
      L.ρ g ((E1a (y : Minkowski n) ξ)⁻¹ • nul ξ) := by
    intro ξ
    have hp := L.rho_nul_pos g ξ
    have hq := E1a_pos y ξ
    unfold E1a at hq ⊢
    rw [L.nul_bd, map_smul, map_smul, L.coe_act, L.form, smul_smul]
    congr 1
    simp only [smul_eq_mul]
    rw [← mul_neg, mul_inv, inv_inv]
    field_simp
  simp only [h4]
  exact h3

/-! ### uniqueness -/

private theorem E1_perp (y : Hyperboloid n) {w : Minkowski n}
    (hyw : lorentzForm (y : Minkowski n) w = 0)
    (hw : lorentzForm w w = 1) (ξ : Sph n) :
    (lorentzForm w (nul ξ)) ^ 2 ≤ E1a (y : Minkowski n) ξ ^ 2 ∧
    ((lorentzForm w (nul ξ)) ^ 2 = E1a (y : Minkowski n) ξ ^ 2 →
      nul ξ = E1a (y : Minkowski n) ξ • (y : Minkowski n) + lorentzForm w (nul ξ) • w) := by
  set a := E1a (y : Minkowski n) ξ with ha
  set b := lorentzForm w (nul ξ) with hb
  have hya : lorentzForm (y : Minkowski n) (nul ξ) = -a := by rw [ha, E1a, neg_neg]
  have hyy := y.lorentzForm_self_eq_neg_one
  have h0 := nul_light ξ
  have hya' := (lorentzForm_comm (nul ξ) (y : Minkowski n)).trans hya
  have hb' := (lorentzForm_comm (nul ξ) w).trans hb.symm
  have hwy := (lorentzForm_comm w (y : Minkowski n)).trans hyw
  have ho : lorentzForm (y : Minkowski n) (nul ξ - a • (y : Minkowski n) - b • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, hya, hyy, hyw]; ring
  have hs : lorentzForm (nul ξ - a • (y : Minkowski n) - b • w)
      (nul ξ - a • (y : Minkowski n) - b • w) = a ^ 2 - b ^ 2 := by
    simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply, hya, hyy,
      hyw, h0, hya', hb', hwy, hw, ← hb]
    ring
  refine ⟨?_, fun he => ?_⟩
  · have := y.isFutureTimelike.1.lorentzForm_self_nonneg_of_orthogonal ho
    linarith
  · have := y.isFutureTimelike.1.eq_zero_of_orthogonal ho (by rw [hs]; linarith)
    rw [sub_sub, sub_eq_zero] at this
    exact this

private theorem E1_sub (m : Measure (Sph n)) (ha : ∀ ξ, m {ξ} < 1 / 2) {A : Set (Sph n)}
    (hA : A.Subsingleton) : m A < 1 / 2 := by
  rcases hA.eq_empty_or_singleton with h | ⟨x, h⟩
  · rw [h, measure_empty]; simp
  · rw [h]; exact ha x

private theorem E1_ray {v : Minkowski n} : {ξ : Sph n | ∃ a : ℝ, nul ξ = a • v}.Subsingleton := by
  rintro ξ ⟨a, ha⟩ ξ' ⟨b, hb⟩
  have h1 := congrArg Prod.fst ha
  have h2 := congrArg Prod.fst hb
  simp only [nul_fst, Prod.smul_fst, smul_eq_mul] at h1 h2
  have hv : v.1 ≠ 0 := by rintro h; rw [h] at h1; simp at h1
  have hab : a = b := mul_right_cancel₀ hv (h1.symm.trans h2)
  apply Subtype.ext
  have := congrArg Prod.snd (ha.trans (hab ▸ hb.symm))
  exact this

private theorem E1_uniq (m : Measure (Sph n)) [IsProbabilityMeasure m]
    (ha : ∀ ξ, m {ξ} < 1 / 2) {y y' : Hyperboloid n} (h : Bal m y) (h' : Bal m y') : y' = y := by
  by_contra hne
  obtain ⟨w, hyw, hw, hy'⟩ := Hyperboloid.exists_geodesicLine (Ne.symm hne)
  set d := dist y y' with hd
  have hdp : 0 < d := dist_pos.mpr (Ne.symm hne)
  have hS : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hdp
  have hCS := Real.cosh_sq d
  have hy'2 : (y' : Minkowski n) = Real.cosh d • (y : Minkowski n) + Real.sinh d • w := by
    rw [← hy']; rfl
  have hC : lorentzForm (y : Minkowski n) y' = -Real.cosh d := by
    rw [Hyperboloid.cosh_dist, neg_neg]
  have e1 := E1_pair m y (y' : Minkowski n)
  have e2 := E1_pair m y' (y : Minkowski n)
  unfold Bal at h h'
  rw [h, lorentzForm_comm, hC] at e1
  rw [h', hC] at e2
  have c1 : Continuous fun ξ : Sph n =>
      (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm (y' : Minkowski n) (nul ξ) :=
    ((E1a_cont _).inv₀ fun ξ => (E1a_pos y ξ).ne').mul (E1_cont_form _)
  have c2 : Continuous fun ξ : Sph n =>
      (E1a (y' : Minkowski n) ξ)⁻¹ * lorentzForm (y : Minkowski n) (nul ξ) :=
    ((E1a_cont _).inv₀ fun ξ => (E1a_pos y' ξ).ne').mul (E1_cont_form _)
  set f : Sph n → ℝ := fun ξ => 2 * Real.cosh d +
    ((E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm (y' : Minkowski n) (nul ξ) +
      (E1a (y' : Minkowski n) ξ)⁻¹ * lorentzForm (y : Minkowski n) (nul ξ)) with hf
  have i1 : Integrable (fun ξ =>
      (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm (y' : Minkowski n) (nul ξ)) m :=
    E1_intble m c1
  have i2 : Integrable (fun ξ =>
      (E1a (y' : Minkowski n) ξ)⁻¹ * lorentzForm (y : Minkowski n) (nul ξ)) m :=
    E1_intble m c2
  have i3 :
      Integrable (fun ξ => (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm (y' : Minkowski n) (nul ξ) +
      (E1a (y' : Minkowski n) ξ)⁻¹ * lorentzForm (y : Minkowski n) (nul ξ)) m := i1.add i2
  have hfi : ∫ ξ, f ξ ∂m = 0 := by
    simp only [hf]
    rw [integral_add (integrable_const _) i3, integral_add i1 i2, ← e1, ← e2]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have key :
      ∀ ξ, f ξ = Real.sinh d ^ 2 * (E1a (y : Minkowski n) ξ ^ 2 - lorentzForm w (nul ξ) ^ 2) /
      (E1a (y : Minkowski n) ξ * E1a (y' : Minkowski n) ξ) := by
    intro ξ
    have p1 := E1a_pos y ξ
    have p2 := E1a_pos y' ξ
    have q1 : lorentzForm (y : Minkowski n) (nul ξ) = -E1a (y : Minkowski n) ξ := by
      rw [E1a, neg_neg]
    have q2 : lorentzForm (y' : Minkowski n) (nul ξ) = -E1a (y' : Minkowski n) ξ := by
      rw [E1a, neg_neg]
    have q3 : E1a (y' : Minkowski n) ξ = Real.cosh d * E1a (y : Minkowski n) ξ -
        Real.sinh d * lorentzForm w (nul ξ) := by
      unfold E1a
      rw [hy'2]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    simp only [hf, q1, q2]
    rw [eq_div_iff (by positivity)]
    field_simp
    rw [q3]
    linear_combination (E1a (y : Minkowski n) ξ ^ 2) * hCS
  have hfn : 0 ≤ f := by
    intro ξ
    rw [key ξ]
    have p1 := E1a_pos y ξ
    have p2 := E1a_pos y' ξ
    have := (E1_perp y hyw hw ξ).1
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr this)) (by positivity)
  have hae := (integral_eq_zero_iff_of_nonneg hfn
    (E1_intble m (continuous_const.add (c1.add c2)))).mp hfi
  set A := {ξ : Sph n | ∃ a : ℝ, nul ξ = a • ((y : Minkowski n) + w)}
  set B := {ξ : Sph n | ∃ a : ℝ, nul ξ = a • ((y : Minkowski n) - w)}
  have hAB : ∀ᵐ ξ ∂m, ξ ∈ A ∪ B := by
    filter_upwards [hae] with ξ hξ
    have p1 := E1a_pos y ξ
    have p2 := E1a_pos y' ξ
    have h0 : f ξ = 0 := hξ
    rw [key ξ, div_eq_zero_iff] at h0
    have h1 : lorentzForm w (nul ξ) ^ 2 = E1a (y : Minkowski n) ξ ^ 2 := by
      rcases h0 with h0 | h0
      · rcases mul_eq_zero.mp h0 with h0 | h0
        · exact absurd h0 (by positivity)
        · linarith
      · exact absurd h0 (by positivity)
    have h2 := (E1_perp y hyw hw ξ).2 h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h3 | h3
    · left
      exact ⟨_, h2.trans (by rw [h3]; module)⟩
    · right
      exact ⟨_, h2.trans (by rw [h3]; module)⟩
  have h1 : 1 ≤ m (A ∪ B) := by
    rw [← measure_univ (μ := m)]
    exact measure_mono_ae (hAB.mono fun ξ h _ => h)
  have h2 : m (A ∪ B) < 1 := by
    calc m (A ∪ B) ≤ m A + m B := measure_union_le _ _
      _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add (E1_sub m ha E1_ray) (E1_sub m ha E1_ray)
      _ = 1 := ENNReal.add_halves 1
  exact absurd h1 (not_le.mpr h2)

/-! ### existence -/

private theorem E1_crit (m : Measure (Sph n)) [IsProbabilityMeasure m] {y : Hyperboloid n}
    (hmin : ∀ y' : Hyperboloid n, ∫ ξ, Real.log (E1a (y : Minkowski n) ξ) ∂m ≤
      ∫ ξ, Real.log (E1a (y' : Minkowski n) ξ) ∂m) : Bal m y := by
  have clog : ∀ z : Hyperboloid n, Continuous fun ξ : Sph n => Real.log (E1a (z : Minkowski n) ξ) :=
    fun z => (E1a_cont _).log fun ξ => (E1a_pos z ξ).ne'
  have cq : ∀ w : Minkowski n, Continuous fun ξ : Sph n =>
      (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ) := fun w =>
    ((E1a_cont _).inv₀ fun ξ => (E1a_pos y ξ).ne').mul (E1_cont_form _)
  have hunit : ∀ w : Minkowski n, lorentzForm (y : Minkowski n) w = 0 → lorentzForm w w = 1 →
      ∫ ξ, (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ) ∂m = 0 := by
    intro w hyw hw
    set I := ∫ ξ, (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ) ∂m with hI
    have hineq : ∀ t : ℝ, 0 ≤ Real.cosh t - 1 - Real.sinh t * I := by
      intro t
      have h1 := hmin (Hyperboloid.geodesicLine y w hyw hw t)
      have h2 : ∫ ξ, Real.log (E1a (Hyperboloid.geodesicLine y w hyw hw t : Minkowski n) ξ) ∂m ≤
          ∫ ξ, (Real.log (E1a (y : Minkowski n) ξ) + ((Real.cosh t - 1) -
            Real.sinh t * ((E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ)))) ∂m := by
        refine integral_mono (E1_intble m (clog _)) (E1_intble m ((clog y).add
          (continuous_const.sub (continuous_const.mul (cq w))))) fun ξ => ?_
        have p1 := E1a_pos y ξ
        have p2 := E1a_pos (Hyperboloid.geodesicLine y w hyw hw t) ξ
        have q3 : E1a (Hyperboloid.geodesicLine y w hyw hw t : Minkowski n) ξ =
            Real.cosh t * E1a (y : Minkowski n) ξ - Real.sinh t * lorentzForm w (nul ξ) := by
          unfold E1a
          rw [Hyperboloid.coe_geodesicLine]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          ring
        have h3 := Real.log_le_sub_one_of_pos (div_pos p2 p1)
        rw [Real.log_div p2.ne' p1.ne'] at h3
        have h4 :
            E1a (Hyperboloid.geodesicLine y w hyw hw t : Minkowski n) ξ / E1a (y : Minkowski n) ξ
            = Real.cosh t -
            Real.sinh t * ((E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ)) := by
          rw [q3]; field_simp
        change Real.log _ ≤ _
        linarith
      have i1 : Integrable (fun ξ => Real.log (E1a (y : Minkowski n) ξ)) m := E1_intble m (clog y)
      have i2 : Integrable (fun ξ =>
          Real.sinh t * ((E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ))) m :=
        E1_intble m (continuous_const.mul (cq w))
      have i3 : Integrable (fun ξ => (Real.cosh t - 1) -
          Real.sinh t * ((E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ))) m :=
        (integrable_const _).sub i2
      rw [integral_add i1 i3, integral_sub (integrable_const _) i2,
        integral_const_mul, ← hI] at h2
      simp only [integral_const, probReal_univ, one_smul] at h2
      linarith
    have hder : HasDerivAt (fun t : ℝ => Real.cosh t - 1 - Real.sinh t * I)
        (Real.sinh 0 - Real.cosh 0 * I) 0 :=
      ((Real.hasDerivAt_cosh 0).sub_const 1).sub ((Real.hasDerivAt_sinh 0).mul_const I)
    have hloc : IsLocalMin (fun t : ℝ => Real.cosh t - 1 - Real.sinh t * I) 0 :=
      Filter.Eventually.of_forall fun t => by simpa using hineq t
    have := hloc.hasDerivAt_eq_zero hder
    simpa using this
  have hperp : ∀ w : Minkowski n, lorentzForm (y : Minkowski n) w = 0 →
      ∫ ξ, (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ) ∂m = 0 := by
    intro w hw
    by_cases h0 : w = 0
    · simp [h0]
    have hp : 0 < lorentzForm w w := y.isFutureTimelike.1.isSpacelike_of_orthogonal h0 hw
    have hr := Real.sqrt_pos.mpr hp
    have hr2 := Real.sq_sqrt hp.le
    set r := √(lorentzForm w w) with hrdef
    have := hunit (r⁻¹ • w) (by rw [map_smul, hw, smul_zero]) (by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← hr2]; field_simp)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    have h2 : ∀ ξ : Sph n, (E1a (y : Minkowski n) ξ)⁻¹ * (r⁻¹ * lorentzForm w (nul ξ)) =
        r⁻¹ * ((E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm w (nul ξ)) := fun ξ => by ring
    simp only [h2] at this
    rw [integral_const_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hr.ne')
  unfold Bal
  apply eq_of_forall_lorentzForm_eq
  intro z
  have hyy := y.lorentzForm_self_eq_neg_one
  rw [lorentzForm_comm, E1_pair]
  have h1 := hperp (z + lorentzForm (y : Minkowski n) z • (y : Minkowski n)) (by
    simp only [map_add, map_smul, smul_eq_mul, hyy]; ring)
  have h2 : ∀ ξ : Sph n, (E1a (y : Minkowski n) ξ)⁻¹ *
      lorentzForm (z + lorentzForm (y : Minkowski n) z • (y : Minkowski n)) (nul ξ) =
      (E1a (y : Minkowski n) ξ)⁻¹ * lorentzForm z (nul ξ) - lorentzForm (y : Minkowski n) z := by
    intro ξ
    have p1 := E1a_pos y ξ
    have q1 : lorentzForm (y : Minkowski n) (nul ξ) = -E1a (y : Minkowski n) ξ := by
      rw [E1a, neg_neg]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, q1]
    field_simp
    ring
  simp only [h2] at h1
  rw [integral_sub (E1_intble m (cq z)) (integrable_const _)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- uniform cap mass bound strictly below `1/2` for a probability measure whose atoms all have
mass `< 1/2` -/
private theorem E1_cap (m : Measure (Sph n)) [IsProbabilityMeasure m] (ha : ∀ ξ, m {ξ} < 1 / 2) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ e : Sph n, m.real (Metric.ball e r) ≤ 1 / 2 - δ := by
  have h1 : ∀ e : Sph n, ∃ U : Set (Sph n), e ∈ U ∧ IsOpen U ∧ m.real U < 1 / 2 := by
    intro e
    obtain ⟨U, hU, hUo, hUm⟩ := Set.exists_isOpen_lt_of_lt {e} _ (ha e)
    refine ⟨U, hU rfl, hUo, ?_⟩
    have := (ENNReal.toReal_lt_toReal (measure_ne_top m U) (by simp)).mpr hUm
    simpa [Measure.real] using this
  choose U hU hUo hUm using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun e _ => mem_iUnion.mpr ⟨e, hU e⟩)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ t, m.real (U e) ≤ 1 / 2 - δ := by
    rw [Filter.eventually_all_finset]
    intro e _
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (hUm e))] with δ hδ
    linarith [hδ.2]
  obtain ⟨δ, hδ, hδ0⟩ := (h2.and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, hr2⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Sph n)))
    (c := fun i : t => U i) isCompact_univ (fun i => hUo i) (fun e he => by
      obtain ⟨i, hi, hi2⟩ := mem_iUnion₂.mp (ht he)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hi2⟩)
  refine ⟨δ, hδ0, r, hr, fun e => ?_⟩
  obtain ⟨i, hi⟩ := hr2 e (mem_univ e)
  exact (measureReal_mono hi).trans (hδ i i.2)

private theorem E1_coer (m : Measure (Sph n)) [IsProbabilityMeasure m] {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 < r)
    (h : ∀ e : Sph n, m.real (Metric.ball e r) ≤ 1 / 2 - δ) :
    ∃ C : ℝ, ∀ y : Hyperboloid n, 2 * δ * Real.log (y : Minkowski n).1 - C ≤
      ∫ ξ, Real.log (E1a (y : Minkowski n) ξ) ∂m := by
  set κ := min 1 (r ^ 2 / 2) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ r ^ 2 / 2 := min_le_right _ _
  obtain ⟨e0⟩ : Nonempty (Sph n) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : m univ = 0 := by rw [univ_eq_empty_iff.mpr hne, measure_empty]
    rw [measure_univ] at this
    exact one_ne_zero this
  refine ⟨Real.log 2 - Real.log κ, fun y => ?_⟩
  set t := (y : Minkowski n).1 with ht
  have ht1 : 1 ≤ t := y.one_le_fst
  have ht0 : 0 < t := by linarith
  have hyy := y.lorentzForm_self_eq_neg_one
  rw [lorentzForm_self, ← ht] at hyy
  have hst : ‖(y : Minkowski n).2‖ ≤ t := y.norm_snd_le_fst
  have hs0 := norm_nonneg (y : Minkowski n).2
  obtain ⟨e, he⟩ : ∃ e : Sph n, (y : Minkowski n).2 =
      ‖(y : Minkowski n).2‖ • (e : EuclideanSpace ℝ (Fin n)) := by
    by_cases h0 : (y : Minkowski n).2 = 0
    · exact ⟨e0, by rw [h0]; simp⟩
    · have h1 := norm_ne_zero_iff.mpr h0
      refine ⟨⟨‖(y : Minkowski n).2‖⁻¹ • (y : Minkowski n).2, ?_⟩, ?_⟩
      · rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [smul_smul, mul_inv_cancel₀ h1, one_smul]
  set s := ‖(y : Minkowski n).2‖ with hs
  have b1 : ∀ ξ : Sph n, -Real.log (2 * t) ≤ Real.log (E1a (y : Minkowski n) ξ) := by
    intro ξ
    rw [← Real.log_inv]
    refine Real.log_le_log (by positivity) (le_trans ?_ (E1a_ge _ ξ))
    rw [← ht, ← hs, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have b2 : ∀ ξ : Sph n, ξ ∉ Metric.ball e r →
      Real.log (κ * t) ≤ Real.log (E1a (y : Minkowski n) ξ) := by
    intro ξ hξ
    refine Real.log_le_log (by positivity) ?_
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, dist_eq_norm] at hξ
    have h1 := norm_sub_sq_real (ξ : EuclideanSpace ℝ (Fin n)) (e : EuclideanSpace ℝ (Fin n))
    rw [E1_norm, E1_norm] at h1
    have h2 : r ^ 2 ≤ ‖(ξ : EuclideanSpace ℝ (Fin n)) - e‖ ^ 2 := pow_le_pow_left₀ hr.le hξ 2
    rw [E1a_eq, he, inner_smul_left, real_inner_comm, ← ht]
    have h3 : inner ℝ (ξ : EuclideanSpace ℝ (Fin n)) (e : EuclideanSpace ℝ (Fin n)) ≤ 1 - κ := by
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hs0
    have h5 := mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr hκ1)
    simp only [conj_trivial]
    linarith
  have hB : MeasurableSet (Metric.ball e r) := Metric.isOpen_ball.measurableSet
  have i1 : Integrable (fun ξ => (Metric.ball e r).indicator
      (fun _ => Real.log (κ * t) + Real.log (2 * t)) ξ) m := (integrable_const _).indicator hB
  have h3 : ∫ ξ, (Real.log (κ * t) - (Metric.ball e r).indicator
      (fun _ => Real.log (κ * t) + Real.log (2 * t)) ξ) ∂m ≤
      ∫ ξ, Real.log (E1a (y : Minkowski n) ξ) ∂m := by
    refine integral_mono ((integrable_const _).sub i1)
      (E1_intble m ((E1a_cont _).log fun ξ => (E1a_pos y ξ).ne')) fun ξ => ?_
    by_cases hξ : ξ ∈ Metric.ball e r
    · simp only [indicator_of_mem hξ]
      linarith [b1 ξ]
    · simp only [indicator_of_notMem hξ, sub_zero]
      exact b2 ξ hξ
  rw [integral_sub (integrable_const _) i1, integral_indicator_const _ hB] at h3
  simp only [integral_const, probReal_univ, smul_eq_mul] at h3
  rw [Real.log_mul hκ0.ne' ht0.ne', Real.log_mul two_ne_zero ht0.ne'] at h3
  have p0 : 0 ≤ m.real (Metric.ball e r) := measureReal_nonneg
  have p1 := h e
  have l1 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have l2 : Real.log κ ≤ 0 := Real.log_nonpos hκ0.le hκ1
  have l3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  generalize m.real (Metric.ball e r) = p at *
  have q1 := mul_nonneg (show 0 ≤ 1 - 2 * p - 2 * δ by linarith) l1
  have q2 := mul_nonneg p0 (neg_nonneg.mpr l2)
  have q3 := mul_nonneg (show 0 ≤ 1 - p by linarith) l3
  linarith

private theorem E1_bary (_hn : 2 ≤ n) (m : Measure (Sph n)) [IsProbabilityMeasure m]
    (ha : ∀ ξ, m {ξ} < 1 / 2) : ∃! y, Bal m y := by
  obtain ⟨δ, hδ, r, hr, h⟩ := E1_cap m ha
  obtain ⟨C, hC⟩ := E1_coer m hδ hr h
  set J : Hyperboloid n → ℝ := fun y => ∫ ξ, Real.log (E1a (y : Minkowski n) ξ) ∂m with hJ
  have hJc : Continuous J := by
    have := continuous_parametric_integral_of_continuous (μ := m)
      (f := fun (y : Hyperboloid n) (ξ : Sph n) => Real.log (E1a (y : Minkowski n) ξ))
      (E1a_cont2.log fun p => (E1a_pos p.1 p.2).ne') isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have hJ0 : J (Hyperboloid.origin n) = 0 := by
    simp [hJ, E1a_eq]
  set T := Real.exp (|C| / (2 * δ)) with hT
  have hT1 : 1 ≤ T := Real.one_le_exp (by positivity)
  obtain ⟨y, hy⟩ := hJc.exists_forall_le' (Hyperboloid.origin n) (by
    have hK := Hyperboloid.isCompact_closedBall (Hyperboloid.origin n) (Real.arcosh T)
    filter_upwards [hK.compl_mem_cocompact] with y hy
    rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm] at hy
    have h1 : T < (y : Minkowski n).1 := by
      rw [← Hyperboloid.cosh_dist_origin, ← Real.cosh_arcosh hT1]
      exact Real.cosh_lt_cosh.mpr (by
        rw [abs_of_nonneg (Real.arcosh_nonneg hT1), abs_of_nonneg dist_nonneg]; exact hy)
    have h2 : |C| / (2 * δ) ≤ Real.log (y : Minkowski n).1 := by
      rw [← Real.log_exp (|C| / (2 * δ))]
      exact Real.log_le_log (Real.exp_pos _) h1.le
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 := hC y
    rw [hJ0]
    have h4 := le_abs_self C
    change 0 ≤ ∫ ξ, Real.log (E1a (y : Minkowski n) ξ) ∂m
    linarith)
  exact ⟨y, E1_crit m hy, fun y' hy' => E1_uniq m ha (E1_crit m hy) hy'⟩

end Mostow

end PartE1

noncomputable section PartE2

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem E2_nul_cont : Continuous (nul : Sph n → Minkowski n) := by
  unfold nul; fun_prop

private theorem E2_form_cont (z : Minkowski n) :
    Continuous (fun ξ : Sph n => lorentzForm z (nul ξ)) := by
  simp only [lorentzForm_apply, nul_fst, nul_snd]; fun_prop

private def E2ell : Minkowski n →L[ℝ] C(Sph n, ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun z => ⟨fun ξ => -lorentzForm z (nul ξ), (E2_form_cont z).neg⟩
    map_add' := fun a b => by ext ξ; simp; ring
    map_smul' := fun a b => by ext ξ; simp }

private theorem E2ell_apply (z : Minkowski n) (ξ : Sph n) :
    E2ell z ξ = -lorentzForm z (nul ξ) := rfl

private def E2c (i : Fin n) : C(Sph n, ℝ) :=
  ⟨fun ξ => (ξ : EuclideanSpace ℝ (Fin n)) i, by fun_prop⟩

private theorem E2c_apply (i : Fin n) (ξ : Sph n) :
    E2c i ξ = (ξ : EuclideanSpace ℝ (Fin n)) i := rfl

private def E2vec (S : C(Sph n, ℝ) →L[ℝ] ℝ) (φ : C(Sph n, ℝ)) : Minkowski n :=
  S φ • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
    ∑ i, S (φ * E2c i) • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))

private theorem E2ell_eq (v : Minkowski n) : E2ell v = v.1 • 1 - ∑ i, v.2 i • E2c i := by
  ext ξ
  simp only [E2ell_apply, lorentzForm_eq_sum, nul_fst, nul_snd, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.sum_apply, E2c_apply,
    smul_eq_mul]
  ring

private theorem E2pair (S : C(Sph n, ℝ) →L[ℝ] ℝ) (φ : C(Sph n, ℝ)) (v : Minkowski n) :
    lorentzForm v (E2vec S φ) = - S (φ * E2ell v) := by
  have h : φ * E2ell v = v.1 • φ - ∑ i, v.2 i • (φ * E2c i) := by
    rw [E2ell_eq, mul_sub, Finset.mul_sum]
    simp
  rw [h, map_sub, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul]
  unfold E2vec
  rw [map_add, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul]
  have h1 : lorentzForm v ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) = - v.1 := by
    simp [lorentzForm_apply]
  have h2 : ∀ i, lorentzForm v ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) = v.2 i := by
    intro i; simp [lorentzForm_apply, EuclideanSpace.inner_single_right]
  rw [h1]
  simp only [h2]
  have h3 : ∑ i, S (φ * E2c i) * v.2 i = ∑ i, v.2 i * S (φ * E2c i) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h3]; ring

private theorem E2_nondeg {a b : Minkowski n} (h : ∀ v, lorentzForm v a = lorentzForm v b) :
    a = b := by
  have h1 := h (-(a - b).1, (a - b).2)
  have h2 : lorentzForm (-(a - b).1, (a - b).2) (a - b) = 0 := by rw [map_sub, h1, sub_self]
  rw [lorentzForm_apply] at h2
  simp only [real_inner_self_eq_norm_sq] at h2
  have h3 : ‖(a - b).2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(a - b).2‖, sq_nonneg (a - b).1]
  have h4 : (a - b).1 ^ 2 = 0 := by nlinarith [sq_nonneg ‖(a - b).2‖, sq_nonneg (a - b).1]
  have h5 : (a - b).2 = 0 := by simpa using h3
  have h6 : (a - b).1 = 0 := by simpa using h4
  exact sub_eq_zero.mp (Prod.ext h6 h5)

private theorem E2_neg {z : Minkowski n} (hz : IsFutureTimelike z) (ξ : Sph n) :
    lorentzForm z (nul ξ) < 0 := by
  have h : ‖(ξ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have h1 := real_inner_le_norm z.2 (ξ : EuclideanSpace ℝ (Fin n))
  rw [h, mul_one] at h1
  have h2 := (isFutureTimelike_iff z).mp hz
  rw [lorentzForm_apply, nul_fst, nul_snd]; linarith

private theorem E2_unit {z : Minkowski n} (hz : IsFutureTimelike z) : IsUnit (E2ell z) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro ξ; rw [E2ell_apply]; exact (neg_pos.mpr (E2_neg hz ξ)).ne'

private theorem E2_inv {z : Minkowski n} (hz : IsFutureTimelike z) (ξ : Sph n) :
    Ring.inverse (E2ell z) ξ = (-lorentzForm z (nul ξ))⁻¹ := by
  have h := Ring.mul_inverse_cancel _ (E2_unit hz)
  have h1 := congrArg (fun φ : C(Sph n, ℝ) => φ ξ) h
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, E2ell_apply] at h1
  exact eq_inv_of_mul_eq_one_right h1

private def E2Psi (T : Minkowski n → (C(Sph n, ℝ) →L[ℝ] ℝ)) (p : Minkowski n × Minkowski n) :
    Minkowski n :=
  E2vec (T p.1) (Ring.inverse (E2ell p.2)) + lorentzForm p.2 p.2 • p.2

private theorem E2_int {m : Measure (Sph n)} [IsProbabilityMeasure m] {f : Sph n → ℝ}
    (hf : Continuous f) :
    Integrable f m := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem E2_bal_iff {m : Measure (Sph n)} [IsProbabilityMeasure m] {S : C(Sph n, ℝ) →L[ℝ] ℝ}
    (hS : ∀ ψ, S ψ = ∫ ξ, ψ ξ ∂m) (z : Hyperboloid n) :
    Bal m z ↔ E2vec S (Ring.inverse (E2ell (z : Minkowski n))) = z := by
  have hz : IsFutureTimelike (z : Minkowski n) := by
    refine ⟨?_, z.fst_pos⟩
    unfold IsTimelike; rw [z.lorentzForm_self_eq_neg_one]; norm_num
  have hcont :
      Continuous (fun ξ : Sph n => (-lorentzForm (z : Minkowski n) (nul ξ))⁻¹ • nul ξ) := by
    refine Continuous.smul ((E2_form_cont _).neg.inv₀ fun ξ =>
      (neg_pos.mpr (E2_neg hz ξ)).ne') E2_nul_cont
  have hint : Integrable (fun ξ : Sph n => (-lorentzForm (z : Minkowski n) (nul ξ))⁻¹ • nul ξ) m :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : ∫ ξ, (-lorentzForm (z : Minkowski n) (nul ξ))⁻¹ • nul ξ ∂m =
      E2vec S (Ring.inverse (E2ell (z : Minkowski n))) := by
    apply E2_nondeg
    intro v
    rw [E2pair, hS]
    have h := (LinearMap.toContinuousLinearMap (lorentzForm v)).integral_comp_comm hint
    simp only [LinearMap.coe_toContinuousLinearMap'] at h
    rw [← h, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [ContinuousMap.mul_apply, E2_inv hz, E2ell_apply, map_smul, smul_eq_mul]
    ring
  unfold Bal; rw [key]

private theorem E2_q_contDiff : ContDiff ℝ 1 (fun p : Minkowski n => lorentzForm p p) := by
  simp only [lorentzForm_self]
  exact (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.pow 2)

private theorem E2Psi_contDiff {T : Minkowski n → (C(Sph n, ℝ) →L[ℝ] ℝ)} {y z : Minkowski n}
    (hT : ContDiffAt ℝ 1 T y) (hz : IsFutureTimelike z) : ContDiffAt ℝ 1 (E2Psi T) (y, z) := by
  have h1 : ContDiffAt ℝ 1 (fun p : Minkowski n × Minkowski n => T p.1) (y, z) :=
    ContDiffAt.comp (y, z) (g := T) (f := Prod.fst) hT contDiffAt_fst
  have h2 :
      ContDiffAt ℝ 1 (fun p : Minkowski n × Minkowski n => Ring.inverse (E2ell p.2)) (y, z) := by
    obtain ⟨u, hu⟩ := E2_unit hz
    have h3 : ContDiffAt ℝ 1 (Ring.inverse : C(Sph n, ℝ) → C(Sph n, ℝ)) (E2ell z) := by
      rw [← hu]; exact contDiffAt_ringInverse ℝ u
    exact ContDiffAt.comp (y, z) (g := Ring.inverse)
      (f := fun p : Minkowski n × Minkowski n => E2ell p.2)
      h3 (E2ell.contDiff.contDiffAt.comp _ contDiffAt_snd)
  unfold E2Psi E2vec
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_
  · exact (h1.clm_apply h2).smul contDiffAt_const
  · refine ContDiffAt.sum fun i _ => ?_
    exact (h1.clm_apply (h2.mul contDiffAt_const)).smul contDiffAt_const
  · exact (E2_q_contDiff.contDiffAt.comp (y, z) contDiffAt_snd).smul contDiffAt_snd

private theorem E2_fut (z : Hyperboloid n) : IsFutureTimelike (z : Minkowski n) := by
  refine ⟨?_, z.fst_pos⟩
  unfold IsTimelike; rw [z.lorentzForm_self_eq_neg_one]; norm_num

/-- the z-derivative paired with `v` -/
private theorem E2_deriv {T : Minkowski n → (C(Sph n, ℝ) →L[ℝ] ℝ)} {y z : Minkowski n}
    (hT : ContDiffAt ℝ 1 T y) (hz : IsFutureTimelike z) (v w : Minkowski n) :
    lorentzForm v (fderiv ℝ (E2Psi T) (y, z) (0, w)) =
      T y (Ring.inverse (E2ell z) * E2ell w * Ring.inverse (E2ell z) * E2ell v)
        + (2 * lorentzForm z w * lorentzForm v z + lorentzForm z z * lorentzForm v w) := by
  have hline : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hline0 : z + (0 : ℝ) • w = z := by simp
  have h1 : HasDerivAt (fun t : ℝ => lorentzForm v (E2Psi T (y, z + t • w)))
      (lorentzForm v (fderiv ℝ (E2Psi T) (y, z) (0, w))) 0 := by
    have hd : HasFDerivAt (E2Psi T) (fderiv ℝ (E2Psi T) (y, z)) (y, z + (0 : ℝ) • w) := by
      rw [hline0]
      exact ((E2Psi_contDiff hT hz).differentiableAt (by norm_num)).hasFDerivAt
    have hl2 : HasDerivAt (fun t : ℝ => (y, z + t • w)) (0, w) 0 :=
      (hasDerivAt_const (0 : ℝ) y).prodMk hline
    have h3 := hd.comp_hasDerivAt (0 : ℝ) hl2
    exact ((LinearMap.toContinuousLinearMap (lorentzForm v)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h3
  refine h1.unique ?_
  have he : (fun t : ℝ => lorentzForm v (E2Psi T (y, z + t • w))) = fun t : ℝ =>
      -(T y (Ring.inverse (E2ell (z + t • w)) * E2ell v)) +
      (lorentzForm z z + 2 * t * lorentzForm z w + t ^ 2 * lorentzForm w w) *
        (lorentzForm v z + t * lorentzForm v w) := by
    funext t
    unfold E2Psi
    simp only []
    have h0 : lorentzForm v (z + t • w) = lorentzForm v z + t * lorentzForm v w := by
      rw [map_add, map_smul, smul_eq_mul]
    rw [map_add, E2pair, map_smul, smul_eq_mul, lorentzForm_add_smul_self, h0]
  rw [he]
  obtain ⟨u, hu⟩ := E2_unit hz
  have hi : Ring.inverse (E2ell z) = ↑u⁻¹ := by rw [← hu, Ring.inverse_unit]
  have h4 : HasDerivAt (fun t : ℝ => Ring.inverse (E2ell (z + t • w)))
      (-(Ring.inverse (E2ell z) * E2ell w * Ring.inverse (E2ell z))) 0 := by
    have h5 : HasDerivAt (fun t : ℝ => E2ell (z + t • w)) (E2ell w) 0 :=
      E2ell.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have h6 : HasFDerivAt (𝕜 := ℝ) (Ring.inverse : C(Sph n, ℝ) → C(Sph n, ℝ))
        (-ContinuousLinearMap.mulLeftRight ℝ C(Sph n, ℝ) ↑u⁻¹ ↑u⁻¹) (E2ell (z + (0 : ℝ) • w)) := by
      rw [hline0, ← hu]; exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
    have h7 := h6.comp_hasDerivAt (0 : ℝ) h5
    have h10 : (-ContinuousLinearMap.mulLeftRight ℝ C(Sph n, ℝ) ↑u⁻¹ ↑u⁻¹) (E2ell w) =
        -((↑u⁻¹ : C(Sph n, ℝ)) * E2ell w * (↑u⁻¹ : C(Sph n, ℝ))) := by simp
    rw [hi, ← h10]
    exact h7
  have h8 : HasDerivAt (fun t : ℝ => T y (Ring.inverse (E2ell (z + t • w)) * E2ell v))
      (T y (-(Ring.inverse (E2ell z) * E2ell w * Ring.inverse (E2ell z)) * E2ell v)) 0 :=
    (T y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h4.mul_const (E2ell v))
  have h9 : HasDerivAt (fun t : ℝ =>
      (lorentzForm z z + 2 * t * lorentzForm z w + t ^ 2 * lorentzForm w w) *
        (lorentzForm v z + t * lorentzForm v w))
      (2 * lorentzForm z w * lorentzForm v z + lorentzForm z z * lorentzForm v w) 0 := by
    have ha : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
    have hb := (((((ha.const_mul 2).mul_const (lorentzForm z w)).const_add (lorentzForm z z)).add
      ((ha.pow 2).mul_const (lorentzForm w w)))).mul
      ((ha.mul_const (lorentzForm v w)).const_add (lorentzForm v z))
    convert hb using 1
    simp
  convert h8.neg.add h9 using 1
  rw [neg_mul, map_neg, neg_neg]

private theorem E2_cs (z : Hyperboloid n) (w : Minkowski n)
    (hzw : lorentzForm (z : Minkowski n) w = 0)
    (ξ : Sph n) :
    0 ≤ lorentzForm w w - (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 ∧
    (lorentzForm w w - (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 = 0 →
      (lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 • w = lorentzForm w (nul ξ) •
        (nul ξ + lorentzForm (z : Minkowski n) (nul ξ) • (z : Minkowski n))) := by
  have hb := E2_neg (E2_fut z) ξ
  have hk := nul_light ξ
  have hzz := z.lorentzForm_self_eq_neg_one
  set b := lorentzForm (z : Minkowski n) (nul ξ) with hbdef
  set a := lorentzForm w (nul ξ) with hadef
  have hwz : lorentzForm w (z : Minkowski n) = 0 := by rw [lorentzForm_comm]; exact hzw
  have hkw : lorentzForm (nul ξ) w = a := lorentzForm_comm _ _
  have hkz : lorentzForm (nul ξ) (z : Minkowski n) = b := lorentzForm_comm _ _
  set u : Minkowski n := b ^ 2 • w - a • (nul ξ + b • (z : Minkowski n)) with hu
  have hzu : lorentzForm (z : Minkowski n) u = 0 := by
    rw [hu]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hzw, hzz, ← hbdef]; ring
  have huu : lorentzForm u u = b ^ 2 * (b ^ 2 * lorentzForm w w - a ^ 2) := by
    rw [hu]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, hzw, hwz, hkw, hkz, hzz, hk, ← hbdef, ← hadef]; ring
  have hb2 : 0 < b ^ 2 := (sq_pos_of_neg hb)
  have hform : lorentzForm w w - (a / b) ^ 2 = (b ^ 2 * lorentzForm w w - a ^ 2) / b ^ 2 := by
    have := hb.ne
    field_simp
  have hnn := (E2_fut z).1.lorentzForm_self_nonneg_of_orthogonal hzu
  rw [huu] at hnn
  have h1 : 0 ≤ b ^ 2 * lorentzForm w w - a ^ 2 := nonneg_of_mul_nonneg_right hnn hb2
  rw [hform]
  refine ⟨div_nonneg h1 hb2.le, fun h => ?_⟩
  have h2 : b ^ 2 * lorentzForm w w - a ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h hb2.ne'
  have h3 : lorentzForm u u = 0 := by rw [huu, h2, mul_zero]
  exact sub_eq_zero.mp ((E2_fut z).1.eq_zero_of_orthogonal hzu h3)

/-- for a probability measure `m` whose atoms all have mass `< 1/2`, if `w` is Lorentz-orthogonal
to `z`, equality in the integral identity forces `w = 0` -/
private theorem E2_inj (m : Measure (Sph n)) [IsProbabilityMeasure m] (ha : ∀ ξ, m {ξ} < 1 / 2)
    (z : Hyperboloid n) (w : Minkowski n) (hzw : lorentzForm (z : Minkowski n) w = 0)
    (h : ∫ ξ, (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 ∂m =
    lorentzForm w w) :
    w = 0 := by
  by_contra hw
  have hr : 0 < lorentzForm w w := (E2_fut z).1.isSpacelike_of_orthogonal hw hzw
  have hc : Continuous (fun ξ : Sph n =>
      (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2) :=
    ((E2_form_cont w).div (E2_form_cont _) fun ξ => (E2_neg (E2_fut z) ξ).ne).pow 2
  have h0 : ∫ ξ, (lorentzForm w w -
      (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2) ∂m = 0 := by
    rw [integral_sub (integrable_const _) (E2_int hc), h]; simp
  have hae := (integral_eq_zero_iff_of_nonneg (fun ξ => (E2_cs z w hzw ξ).1)
    ((integrable_const _).sub (E2_int hc))).mp h0
  -- the set of equality lies in two points
  set r := √(lorentzForm w w) with hrd
  have hr0 : 0 < r := Real.sqrt_pos.mpr hr
  have hrr : r ^ 2 = lorentzForm w w := Real.sq_sqrt hr.le
  -- a point with a = ε r b is determined by ε
  have key : ∀ (ε : ℝ), ε ^ 2 = 1 → ∀ ξ : Sph n,
      lorentzForm w w - (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 = 0 →
      lorentzForm w (nul ξ) = ε * r * lorentzForm (z : Minkowski n) (nul ξ) →
      nul ξ = lorentzForm (z : Minkowski n) (nul ξ) • ((ε / r) • w - (z : Minkowski n)) := by
    intro ε hε ξ h1 h2
    have h3 := (E2_cs z w hzw ξ).2 h1
    have hb := (E2_neg (E2_fut z) ξ).ne
    set b := lorentzForm (z : Minkowski n) (nul ξ) with hbd
    rw [h2] at h3
    have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
    have hne : ε * r * b ≠ 0 := mul_ne_zero (mul_ne_zero hε0 hr0.ne') hb
    have h4 : nul ξ + b • (z : Minkowski n) = (ε * r * b)⁻¹ • (b ^ 2 • w) := by
      rw [h3, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have h5 : (ε * r * b)⁻¹ * b ^ 2 = b * (ε / r) := by
      have hr1 := hr0.ne'
      field_simp
      linear_combination (-1 : ℝ) * hε
    rw [smul_smul, h5] at h4
    rw [smul_sub, smul_smul, ← h4]; abel
  have huniq : ∀ (ε : ℝ), ε ^ 2 = 1 → ({ξ : Sph n |
      lorentzForm w w - (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 = 0 ∧
      lorentzForm w (nul ξ) = ε * r * lorentzForm (z : Minkowski n) (nul ξ)}).Subsingleton := by
    intro ε hε ξ hξ ζ hζ
    have h1 := key ε hε ξ hξ.1 hξ.2
    have h2 := key ε hε ζ hζ.1 hζ.2
    set d := (ε / r) • w - (z : Minkowski n) with hd
    have h3 := congrArg Prod.fst h1
    have h4 := congrArg Prod.fst h2
    rw [nul_fst, Prod.smul_fst, smul_eq_mul] at h3 h4
    have hd0 : d.1 ≠ 0 := by intro h; rw [h, mul_zero] at h3; norm_num at h3
    have h5 : lorentzForm (z : Minkowski n) (nul ξ) = lorentzForm (z : Minkowski n) (nul ζ) :=
      mul_right_cancel₀ hd0 (h3.symm.trans h4)
    have h6 : nul ξ = nul ζ := by rw [h1, h2, h5]
    exact Subtype.ext (congrArg Prod.snd h6)
  have hsm : ∀ s : Set (Sph n), s.Subsingleton → m s < 1 / 2 := by
    intro s hs
    rcases hs.eq_empty_or_singleton with h | ⟨ξ, h⟩
    · rw [h]; simp
    · rw [h]; exact ha ξ
  have hcov : ∀ᵐ ξ ∂m, ξ ∈ ({ξ : Sph n |
      lorentzForm w w - (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 = 0 ∧
      lorentzForm w (nul ξ) = 1 * r * lorentzForm (z : Minkowski n) (nul ξ)} ∪ {ξ : Sph n |
      lorentzForm w w - (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 = 0 ∧
      lorentzForm w (nul ξ) = (-1) * r * lorentzForm (z : Minkowski n) (nul ξ)}) := by
    filter_upwards [hae] with ξ hξ
    have hξ' : lorentzForm w w -
      (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 = 0 := hξ
    have hb := (E2_neg (E2_fut z) ξ).ne
    have h1 : (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 = r ^ 2 := by
      rw [hrr]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
    · left; refine ⟨hξ', ?_⟩
      rw [div_eq_iff hb] at h2; rw [h2]; ring
    · right; refine ⟨hξ', ?_⟩
      rw [div_eq_iff hb] at h2; rw [h2]; ring
  have h2 := measure_mono_ae (μ := m) (s := univ) (hcov.mono fun ξ h _ => h)
  rw [measure_univ] at h2
  have h3 := (h2.trans (measure_union_le _ _)).trans_lt
    (ENNReal.add_lt_add (hsm _ (huniq 1 (by norm_num))) (hsm _ (huniq (-1) (by norm_num))))
  rw [ENNReal.add_halves] at h3
  exact lt_irrefl _ h3

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E2_smooth (hn : 2 ≤ n) {Γ Λ : Subgroup G} (f : Γ ≃* Λ) {s : ℝ}
    {σ : Hyperboloid n → Measure (Sph n)}
    (hσ : Adm L f s σ) (ha : ∀ x ξ, σ x {ξ} < 1 / 2) {F : Hyperboloid n → Hyperboloid n}
    (hF : ∀ x, Bal (σ x) (F x)) : ContDiffOn ℝ 1 (hat F) (Cone n) := by
  obtain ⟨T, hT, hTσ, hThom, -⟩ := hσ.smooth
  have hopen : IsOpen (Cone n) := isOpen_setOf_isFutureTimelike n
  have hTn : ∀ (y : Minkowski n) (hy : IsFutureTimelike y), T y = T (nrm y hy) := by
    intro y hy
    exact (hThom y hy _ (inv_pos.mpr hy.1.timeNorm_pos)).symm
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hTy : ContDiffAt ℝ 1 T y := hT.contDiffAt (hopen.mem_nhds hy)
  set x := nrm y hy with hx
  set z := F x with hz
  have hzf := E2_fut z
  have hP := E2Psi_contDiff hTy hzf
  have := hσ.prob x
  have hS : ∀ ψ, T y ψ = ∫ ξ, ψ ξ ∂(σ x) := fun ψ => by rw [hTn y hy]; exact hTσ x ψ
  have hbal : E2vec (T y) (Ring.inverse (E2ell (z : Minkowski n))) = z := (E2_bal_iff hS z).1 (hF x)
  have h0 : E2Psi T (y, z) = 0 := by
    unfold E2Psi; simp only []
    rw [hbal, z.lorentzForm_self_eq_neg_one]; simp
  have hinj : ∀ w, fderiv ℝ (E2Psi T) (y, z) (0, w) = 0 → w = 0 := by
    intro w hw
    have hd := fun v => E2_deriv hTy hzf v w
    simp only [hw, map_zero, z.lorentzForm_self_eq_neg_one] at hd
    have h1 := hd z
    have h2 :
        Ring.inverse (E2ell (z : Minkowski n)) * E2ell w * Ring.inverse (E2ell (z : Minkowski n)) *
        E2ell (z : Minkowski n) = Ring.inverse (E2ell (z : Minkowski n)) * E2ell w := by
      rw [mul_assoc, Ring.inverse_mul_cancel _ (E2_unit hzf), mul_one]
    rw [h2, z.lorentzForm_self_eq_neg_one] at h1
    have h3 := E2pair (T y) (Ring.inverse (E2ell (z : Minkowski n))) w
    rw [hbal, lorentzForm_comm] at h3
    have h4 : lorentzForm (z : Minkowski n) w = 0 := by linarith
    refine E2_inj (σ x) (ha x) z w h4 ?_
    have h5 := hd w
    rw [h4, hS] at h5
    have h6 : ∫ ξ, (lorentzForm w (nul ξ) / lorentzForm (z : Minkowski n) (nul ξ)) ^ 2 ∂(σ x) =
        ∫ ξ, (Ring.inverse (E2ell (z : Minkowski n)) * E2ell w *
        Ring.inverse (E2ell (z : Minkowski n)) *
        E2ell w) ξ ∂(σ x) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [ContinuousMap.mul_apply, E2_inv hzf, E2ell_apply]
      have := (E2_neg hzf ξ).ne
      field_simp
    rw [h6]; linarith
  have hinv : (fderiv ℝ (E2Psi T) (y, z) ∘L .inr ℝ (Minkowski n) (Minkowski n)).IsInvertible := by
    set A := fderiv ℝ (E2Psi T) (y, z) ∘L .inr ℝ (Minkowski n) (Minkowski n) with hA
    have hAi : Function.Injective (A : Minkowski n →ₗ[ℝ] Minkowski n) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      exact hinj w (by simpa [hA] using hw)
    refine ⟨(LinearEquiv.ofInjectiveEndo _ hAi).toContinuousLinearEquiv, ?_⟩
    ext w <;> simp
  set g := hP.implicitFunction one_ne_zero hinv with hg
  have hgc : ContDiffAt ℝ 1 g y := hP.contDiffAt_implicitFunction one_ne_zero hinv
  have hgy : g y = z := hP.implicitFunction_apply_self one_ne_zero hinv
  have hge : ∀ᶠ y' in 𝓝 y, E2Psi T (y', g y') = 0 := by
    have := hP.eventually_apply_implicitFunction one_ne_zero hinv
    rw [h0] at this; exact this
  have hgf : ∀ᶠ y' in 𝓝 y, IsFutureTimelike (g y') := by
    refine hgc.continuousAt.eventually_mem (hopen.mem_nhds ?_)
    rw [hgy]; exact hzf
  have hloc : hat F =ᶠ[𝓝 y] fun y' => timeNorm y' • g y' := by
    filter_upwards [hge, hgf, hopen.mem_nhds hy] with y' h1 h2 h3
    have h3' : IsFutureTimelike y' := h3
    have hS' : ∀ ψ, T y' ψ = ∫ ξ, ψ ξ ∂(σ (nrm y' h3')) := fun ψ => by
      rw [hTn y' h3']; exact hTσ _ ψ
    have := hσ.prob (nrm y' h3')
    unfold E2Psi at h1
    simp only [] at h1
    have h4 := congrArg (lorentzForm (g y')) h1
    rw [map_add, E2pair, Ring.inverse_mul_cancel _ (E2_unit h2), hS', map_smul, map_zero] at h4
    simp only [ContinuousMap.one_apply, integral_const, probReal_univ, smul_eq_mul, mul_one] at h4
    have h5 : lorentzForm (g y') (g y') < 0 := h2.1
    have h6 : lorentzForm (g y') (g y') = -1 := by nlinarith
    let q : Hyperboloid n := ⟨g y', h6, h2.2⟩
    have hq : Bal (σ (nrm y' h3')) q := by
      rw [E2_bal_iff hS']
      change E2vec (T y') (Ring.inverse (E2ell (g y'))) = g y'
      rw [h6, neg_one_smul ℝ] at h1
      exact add_neg_eq_zero.mp h1
    have h7 : F (nrm y' h3') = q :=
      (E1_bary hn (σ (nrm y' h3')) (ha _)).unique (hF _) hq
    unfold hat
    rw [dite_eq_left h3', h7]; rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
  have hq : ContDiffAt ℝ 1 (fun p : Minkowski n => -lorentzForm p p) y :=
    E2_q_contDiff.contDiffAt.neg
  have ht : ContDiffAt ℝ 1 (fun p : Minkowski n => timeNorm p) y :=
    hq.sqrt (neg_pos.mpr hy.1).ne'
  exact ht.smul hgc

end Mostow

end PartE2

noncomputable section PartE4s

set_option maxSynthPendingDepth 3
namespace Mostow
open Finset

private def E4s_h (N t : ℝ) : ℝ :=
  Real.log (N / (N - 1) ^ 2) + 2 * Real.log (1 - t) + N * (N + 1) / (N - 1) * (t - 1 / N) -
    Real.log t

private theorem E4s_deriv {N t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (E4s_h N) (-2 / (1 - t) + N * (N + 1) / (N - 1) - 1 / t) t := by
  have a : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have b := (a.log (by linarith : (1 - t) ≠ 0)).const_mul 2
  have c := ((hasDerivAt_id t).sub_const (1 / N)).const_mul (N * (N + 1) / (N - 1))
  have d := Real.hasDerivAt_log h0.ne'
  have e := ((b.const_add (Real.log (N / (N - 1) ^ 2))).add c).sub d
  refine (e.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [mul_one, one_div]; ring
  · exact Filter.Eventually.of_forall fun x => by simp [E4s_h]

private theorem E4s_fact {N t : ℝ} (hN : 3 ≤ N) (h0 : 0 < t) (h1 : t < 1) :
    -2 / (1 - t) + N * (N + 1) / (N - 1) - 1 / t =
      (t - 1 / N) * ((N - 1) / (N + 1) - t) * (N * (N + 1) / (N - 1)) / (t * (1 - t)) := by
  have : N - 1 ≠ 0 := by linarith
  have : N + 1 ≠ 0 := by linarith
  have : N ≠ 0 := by linarith
  have : 1 - t ≠ 0 := by linarith
  field_simp
  ring

private theorem E4s_half {N : ℝ} (hN : 3 ≤ N) : 1 / 2 ≤ (N - 1) / (N + 1) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

private theorem E4s_inv {N : ℝ} (hN : 3 ≤ N) : 0 < 1 / N ∧ 1 / N ≤ 1 / 3 :=
  ⟨by positivity, by gcongr⟩

private theorem E4s_mono {N : ℝ} (hN : 3 ≤ N) :
    StrictMonoOn (E4s_h N) (Set.Icc (1 / N) (1 / 2)) := by
  have hi := E4s_inv hN
  have hh := E4s_half hN
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro x hx
    exact (E4s_deriv (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h0 : 0 < x := by linarith [hx.1]
    have h1 : x < 1 := by linarith [hx.2]
    rw [(E4s_deriv h0 h1).deriv, E4s_fact hN h0 h1]
    have : 0 < x - 1 / N := by linarith [hx.1]
    have : 0 < (N - 1) / (N + 1) - x := by linarith [hx.2]
    have : 0 < N - 1 := by linarith
    have : 0 < 1 - x := by linarith
    positivity

private theorem E4s_anti {N : ℝ} (hN : 3 ≤ N) : StrictAntiOn (E4s_h N) (Set.Ioc 0 (1 / N)) := by
  have hi := E4s_inv hN
  have hh := E4s_half hN
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
  · intro x hx
    exact (E4s_deriv hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have h0 : 0 < x := hx.1
    have h1 : x < 1 := by linarith [hx.2]
    rw [(E4s_deriv h0 h1).deriv, E4s_fact hN h0 h1]
    have a : x - 1 / N < 0 := by linarith [hx.2]
    have b : 0 < (N - 1) / (N + 1) - x := by linarith [hx.2]
    have c : 0 < N - 1 := by linarith
    have d : 0 < 1 - x := by linarith
    have e : 0 < N * (N + 1) / (N - 1) := by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos a b) e)
      (by positivity)

private theorem E4s_zero {N : ℝ} (hN : 3 ≤ N) : E4s_h N (1 / N) = 0 := by
  have h1 : 0 < N - 1 := by linarith
  have h2 : 0 < N := by linarith
  have h3 : 1 - 1 / N = (N - 1) / N := by field_simp
  rw [E4s_h, h3, Real.log_div h2.ne' (by positivity), Real.log_div h1.ne' h2.ne', Real.log_pow,
    one_div, Real.log_inv]
  push_cast; ring

private theorem E4s_pos {N t : ℝ} (hN : 3 ≤ N) (h0 : 0 < t) (h1 : t ≤ 1 / 2) (hne : t ≠ 1 / N) :
    0 < E4s_h N t := by
  have hi := E4s_inv hN
  rw [← E4s_zero hN]
  rcases lt_or_gt_of_ne hne with h | h
  · exact E4s_anti hN ⟨h0, h.le⟩ ⟨hi.1, le_rfl⟩ h
  · exact E4s_mono hN ⟨le_rfl, by linarith⟩ ⟨h.le, h1⟩ h

private theorem E4s_rep {N t : ℝ} (hN : 3 ≤ N) (h0 : 0 < t) (h1 : t < 1) :
    t = N / (N - 1) ^ 2 * (1 - t) ^ 2 * Real.exp (N * (N + 1) / (N - 1) * (t - 1 / N)) *
      Real.exp (-E4s_h N t) := by
  have a : 0 < N / (N - 1) ^ 2 := by
    have : 0 < N - 1 := by linarith
    positivity
  have b : 0 < 1 - t := by linarith
  nth_rewrite 1 [← Real.exp_log h0]
  rw [← Real.exp_log a, ← Real.exp_log (pow_pos b 2), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, Real.log_pow, E4s_h]
  congr 1; push_cast; ring

/-- product inequality used in the small-entries case (applied by callers when all `l i ≤ 1/2`) -/
private theorem E4s_caseA {n : ℕ} (hn : 3 ≤ n) (l q : Fin n → ℝ) (h1 : ∑ i, l i = 1)
    (h0 : ∀ i, 0 ≤ l i)
    (hq : ∀ i, l i ≤ (n : ℝ) / ((n : ℝ) - 1) ^ 2 * (1 - l i) ^ 2 *
      Real.exp ((n : ℝ) * (n + 1) / (n - 1) * (l i - 1 / n)) * q i) :
    ∏ i, l i ≤ ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n * (∏ i, (1 - l i) ^ 2) * ∏ i, q i := by
  have hN : (n : ℝ) ≠ 0 := by positivity
  refine (prod_le_prod₀ (fun i _ => h0 i) fun i _ => hq i).trans (le_of_eq ?_)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, ← mul_sum,
    sum_sub_distrib, h1, sum_const, nsmul_eq_mul]
  rw [mul_one_div_cancel hN]; simp

private theorem E4s_num {m : ℕ} (hm : 3 ≤ m) :
    (1 / 2 : ℝ) ^ (m - 2) * (m : ℝ) ^ (m + 2) ≤ 19 / 20 * ((m : ℝ) + 1) ^ (m + 1) * (1 / 2) := by
  rcases Nat.lt_or_ge m 5 with h | h
  · interval_cases m <;> norm_num
  · have hm0 : (0 : ℝ) < m := by positivity
    have a : ∀ k : ℕ, (((k + 5 : ℕ) : ℝ)) * (1 / 2) ^ (k + 3) ≤ 19 / 20 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        push_cast at ih ⊢
        have : (0 : ℝ) < (1 / 2) ^ (k + 3) := by positivity
        have e : (1 / 2 : ℝ) ^ (k + 1 + 3) = (1 / 2) ^ (k + 3) * (1 / 2) := by ring
        rw [e]
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have b := a k
    have c : (2 : ℝ) * ((5 + k : ℕ) : ℝ) ^ (5 + k + 1) ≤ (((5 + k : ℕ) : ℝ) + 1) ^ (5 + k + 1) := by
      have h2 := one_add_mul_le_pow (a := 1 / ((5 + k : ℕ) : ℝ))
        (by have : 0 ≤ 1 / ((5 + k : ℕ) : ℝ) := by positivity
            linarith) (5 + k + 1)
      have h3 : (((5 + k : ℕ) : ℝ) + 1) ^ (5 + k + 1) =
          ((5 + k : ℕ) : ℝ) ^ (5 + k + 1) * (1 + 1 / ((5 + k : ℕ) : ℝ)) ^ (5 + k + 1) := by
        rw [← mul_pow]; congr 1; field_simp
      have h4 : (2 : ℝ) ≤ 1 + ((5 + k + 1 : ℕ) : ℝ) * (1 / ((5 + k : ℕ) : ℝ)) := by
        have : ((5 + k + 1 : ℕ) : ℝ) * (1 / ((5 + k : ℕ) : ℝ)) = 1 + 1 / ((5 + k : ℕ) : ℝ) := by
          push_cast; field_simp
        rw [this]
        have : 0 ≤ 1 / ((5 + k : ℕ) : ℝ) := by positivity
        linarith
      rw [h3, mul_comm]
      gcongr
      exact h4.trans h2
    have e1 : (5 + k - 2) = k + 3 := by omega
    have e2 : ((5 + k : ℕ) : ℝ) ^ (5 + k + 2) =
        ((5 + k : ℕ) : ℝ) ^ (5 + k + 1) * ((k + 5 : ℕ) : ℝ) := by
      rw [pow_succ]; congr 1; push_cast; ring
    rw [e1, e2]
    have d : (0 : ℝ) < ((5 + k : ℕ) : ℝ) ^ (5 + k + 1) := by positivity
    calc _ = ((5 + k : ℕ) : ℝ) ^ (5 + k + 1) * (((k + 5 : ℕ) : ℝ) * (1 / 2) ^ (k + 3)) := by ring
      _ ≤ ((5 + k : ℕ) : ℝ) ^ (5 + k + 1) * (19 / 20) := by gcongr
      _ ≤ _ := by linarith

/-- one entry above one half -/
private theorem E4s_caseB {n : ℕ} (hn : 3 ≤ n) (l : Fin n → ℝ) (h0 : ∀ i, 0 ≤ l i)
    (h1 : ∑ i, l i = 1) (hl : ∀ i, l i < 1) (i₀ : Fin n) (hi : 1 / 2 < l i₀) :
    ∏ i, l i ≤ 19 / 20 * ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n * ∏ i, (1 - l i) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  rw [Fin.sum_univ_succAbove _ i₀] at h1
  rw [Fin.prod_univ_succAbove _ i₀, Fin.prod_univ_succAbove (fun i => (1 - l i) ^ 2) i₀]
  set x := l i₀ with hx
  set a : Fin m → ℝ := fun j => l (i₀.succAbove j) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => h0 _
  have hsum : ∑ j, a j = 1 - x := by linarith
  have hx1 : x < 1 := hl i₀
  have hd : 0 < 1 - x := by linarith
  have hcast : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  rw [hcast]
  change x * ∏ j, a j ≤ 19 / 20 * _ * ((1 - x) ^ 2 * ∏ j, (1 - a j) ^ 2)
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · obtain rfl : m = 2 := by omega
    rw [Fin.sum_univ_two] at hsum
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have hp := ha0 0
    have hr := ha0 1
    generalize a 0 = p at *
    generalize a 1 = r at *
    have hx2 : x = 1 - p - r := by linarith
    have hpr : p * r ≤ (1 - x) ^ 2 / 4 := by rw [hx2]; nlinarith [sq_nonneg (p - r)]
    have e : (1 - p) * (1 - r) = x + p * r := by rw [hx2]; ring
    have key : x * (p * r) ≤ 19 / 20 * (27 / 64) * (1 - x) ^ 2 * (x + p * r) ^ 2 := by
      set y := p * r
      set D := (1 - x) ^ 2 with hD
      have hy : 0 ≤ y := mul_nonneg hp hr
      have hDp : 0 < D := by positivity
      have s1 : 4 * y / D * (x + D / 4) ^ 2 ≤ (x + y) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hDp]
        have hD4 : D ≤ 1 / 4 := by rw [hD]; nlinarith
        have : 0 ≤ (D - 4 * y) * (x ^ 2 - y * D / 4) := by
          apply mul_nonneg (by linarith); nlinarith
        nlinarith
      have s2 : x ≤ 19 / 20 * (27 / 16) * (x + D / 4) ^ 2 := by
        have : x + D / 4 = (1 + x) ^ 2 / 4 := by rw [hD]; ring
        rw [this]
        nlinarith [mul_pos hd hd, sq_nonneg (x - 1 / 2), sq_nonneg (x * x - 1 / 4),
          mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1 / 2) (sq_nonneg (1 + x))]
      have s3 : 4 * y / D * (x + D / 4) ^ 2 * D = 4 * y * (x + D / 4) ^ 2 := by field_simp
      calc x * y ≤ 19 / 20 * (27 / 16) * (x + D / 4) ^ 2 * y := by gcongr
        _ = 19 / 20 * (27 / 64) * (4 * y / D * (x + D / 4) ^ 2 * D) := by rw [s3]; ring
        _ ≤ 19 / 20 * (27 / 64) * ((x + y) ^ 2 * D) := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := key
      _ = 19 / 20 * (27 / 64) * (1 - x) ^ 2 * ((1 - p) * (1 - r)) ^ 2 := by rw [e]
      _ = _ := by push_cast; ring
  · have hm0 : (0 : ℝ) < m := by positivity
    have s1 : ∏ j, a j ≤ ((1 - x) / m) ^ m := by
      have hw := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin m => (1 : ℝ) / m) a
        (fun _ _ => by positivity) (by simp [hm0.ne']) (fun j _ => ha0 j)
      rw [← mul_sum, hsum, Real.finsetProd_rpow _ _ (fun j _ => ha0 j)] at hw
      have hP : 0 ≤ ∏ j, a j := prod_nonneg fun j _ => ha0 j
      calc ∏ j, a j = ((∏ j, a j) ^ ((1 : ℝ) / m)) ^ m := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP, one_div_mul_cancel hm0.ne', Real.rpow_one]
        _ ≤ (1 / m * (1 - x)) ^ m := by gcongr
        _ = _ := by congr 1; ring
    have s2 : x ≤ ∏ j, (1 - a j) := by
      have h : ∀ s : Finset (Fin m), 1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [sum_insert hj, prod_insert hj]
          have : 0 ≤ 1 - a j := by have := hl (i₀.succAbove j); simp only [ha]; linarith
          nlinarith [ha0 j, sum_nonneg fun j (_ : j ∈ s) => ha0 j,
            mul_le_mul_of_nonneg_left ih this,
            mul_nonneg (ha0 j) (sum_nonneg fun j (_ : j ∈ s) => ha0 j)]
      have := h univ
      linarith
    rw [prod_pow]
    have s3 : x ^ 2 ≤ (∏ j, (1 - a j)) ^ 2 := by gcongr
    have s4 : ((1 - x) / m) ^ m ≤ 19 / 20 * ((((m + 1 : ℕ) : ℝ)) / (m : ℝ) ^ 2) ^ (m + 1) *
        ((1 - x) ^ 2 * x) := by
      have e1 : (1 - x) ^ m = (1 - x) ^ (m - 2) * (1 - x) ^ 2 := by rw [← pow_add]; congr 1; omega
      have e2 : (1 - x) ^ (m - 2) ≤ (1 / 2) ^ (m - 2) := by gcongr; linarith
      have e3 := E4s_num h3
      rw [div_pow, div_pow, e1, div_le_iff₀ (by positivity)]
      have e4 : (1 / 2 : ℝ) ^ (m - 2) ≤
          19 / 20 * (((m : ℝ) + 1) ^ (m + 1) / ((m : ℝ) ^ 2) ^ (m + 1)) * (1 / 2) *
          (m : ℝ) ^ m := by
        have : ((m : ℝ) ^ 2) ^ (m + 1) = (m : ℝ) ^ (m + 2) * (m : ℝ) ^ m := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        rw [this]
        have hp : (0 : ℝ) < (m : ℝ) ^ (m + 2) := by positivity
        have hp' : (0 : ℝ) < (m : ℝ) ^ m := by positivity
        rw [show 19 / 20 * (((m : ℝ) + 1) ^ (m + 1) / ((m : ℝ) ^ (m + 2) * (m : ℝ) ^ m)) * (1 / 2) *
          (m : ℝ) ^ m = 19 / 20 * ((m : ℝ) + 1) ^ (m + 1) * (1 / 2) / (m : ℝ) ^ (m + 2) by
            field_simp,
          le_div_iff₀ hp]
        exact e3
      push_cast
      calc _ ≤ (1 / 2 : ℝ) ^ (m - 2) * (1 - x) ^ 2 := by gcongr
        _ ≤ (19 / 20 * (((m : ℝ) + 1) ^ (m + 1) / ((m : ℝ) ^ 2) ^ (m + 1)) * (1 / 2) *
          (m : ℝ) ^ m) *
            (1 - x) ^ 2 := by gcongr
        _ ≤ (19 / 20 * (((m : ℝ) + 1) ^ (m + 1) / ((m : ℝ) ^ 2) ^ (m + 1)) * x * (m : ℝ) ^ m) *
            (1 - x) ^ 2 := by gcongr
        _ = _ := by ring
    calc x * ∏ j, a j ≤ x * (19 / 20 * ((((m + 1 : ℕ) : ℝ)) / (m : ℝ) ^ 2) ^ (m + 1) *
          ((1 - x) ^ 2 * x)) := by gcongr; exact s1.trans s4
      _ = 19 / 20 * ((((m + 1 : ℕ) : ℝ)) / (m : ℝ) ^ 2) ^ (m + 1) * ((1 - x) ^ 2 * x ^ 2) := by ring
      _ ≤ _ := by gcongr

private theorem E4s_rpos {n : ℕ} (hn : 3 ≤ n) (l : Fin n → ℝ) (hl : ∀ i, l i < 1) :
    0 < ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n * ∏ i, (1 - l i) ^ 2 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h : 0 < ∏ i, (1 - l i) ^ 2 := prod_pos fun i _ => pow_pos (by linarith [hl i]) 2
  positivity

private theorem E4a_scalar_strict {n : ℕ} (hn : 3 ≤ n) : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ (l : Fin n → ℝ),
    (∀ i, 0 ≤ l i) → (∑ i, l i = 1) → (∀ i, l i < 1) → (∃ i, 2 / 5 < l i) →
    ∏ i, l i ≤ κ * ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n * ∏ i, (1 - l i) ^ 2 := by
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hi := E4s_inv hN
  have hη := E4s_pos hN (t := 2 / 5) (by norm_num) (by norm_num) (by linarith)
  set η := E4s_h n (2 / 5) with hηd
  refine ⟨max (19 / 20) (Real.exp (-η)), by positivity,
    max_lt (by norm_num) (Real.exp_lt_one_iff.2 (by linarith)), ?_⟩
  intro l h0 h1 hl ⟨i₁, hi₁⟩
  have hR := E4s_rpos hn l hl
  by_cases hbig : ∃ i₀, 1 / 2 < l i₀
  · obtain ⟨i₀, h⟩ := hbig
    refine (E4s_caseB hn l h0 h1 hl i₀ h).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le
  · push Not at hbig
    have h := E4s_caseA hn l (fun i => if 2 / 5 < l i then Real.exp (-η) else 1) h1 h0 fun i => by
      have hc : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) ^ 2 * (1 - l i) ^ 2 *
          Real.exp ((n : ℝ) * (n + 1) / (n - 1) * (l i - 1 / n)) := by positivity
      rcases (h0 i).eq_or_lt with h | h
      · rw [← h] at hc ⊢
        split_ifs with h'
        · norm_num at h'
        · linarith
      · refine (E4s_rep hN h (hl i)).le.trans (mul_le_mul_of_nonneg_left ?_ hc)
        split_ifs with h'
        · refine Real.exp_le_exp.2 (neg_le_neg ?_)
          exact (E4s_mono hN).monotoneOn ⟨by linarith, by norm_num⟩ ⟨by linarith, hbig i⟩ h'.le
        · refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
          by_cases he : l i = 1 / n
          · rw [he, E4s_zero hN]
          · exact (E4s_pos hN h (hbig i) he).le
    have hq : ∏ i, (if 2 / 5 < l i then Real.exp (-η) else 1) ≤ Real.exp (-η) := by
      have he : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [← mul_prod_erase _ _ (mem_univ i₁), ite_eq_left hi₁]
      refine mul_le_of_le_one_right (Real.exp_pos _).le (prod_le_one₀ (fun i _ => ?_) fun i _ => ?_)
      · split_ifs <;> positivity
      · split_ifs <;> linarith
    refine h.trans ?_
    calc _ ≤ ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n * (∏ i, (1 - l i) ^ 2) *
          max (19 / 20) (Real.exp (-η)) :=
          mul_le_mul_of_nonneg_left (hq.trans (le_max_right _ _)) hR.le
      _ = _ := by ring

private theorem E4s_A1 {n : ℕ} (hn : 3 ≤ n) (l : Fin n → ℝ) (h0 : ∀ i, 0 ≤ l i)
    (hs : ∀ i, l i ≤ 1 / 2) (i : Fin n) :
    l i ≤ (n : ℝ) / ((n : ℝ) - 1) ^ 2 * (1 - l i) ^ 2 *
      Real.exp ((n : ℝ) * (n + 1) / (n - 1) * (l i - 1 / n)) *
        (if l i = 1 / n ∨ l i = 0 then 1 else Real.exp (-E4s_h n (l i))) := by
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) ^ 2 * (1 - l i) ^ 2 *
      Real.exp ((n : ℝ) * (n + 1) / (n - 1) * (l i - 1 / n)) := by positivity
  rcases (h0 i).eq_or_lt with h | h
  · rw [← h] at hc ⊢; simpa using hc
  · have hr := E4s_rep hN h (by linarith [hs i])
    split_ifs with h'
    · have h'' := h'.resolve_right h.ne'
      rw [mul_one]
      nth_rewrite 1 [hr]
      rw [h'', E4s_zero hN]; simp
    · exact hr.le

private theorem E4a_scalar {n : ℕ} (hn : 3 ≤ n) (l : Fin n → ℝ) (h0 : ∀ i, 0 ≤ l i)
    (h1 : ∑ i, l i = 1)
    (hl : ∀ i, l i < 1) :
    ∏ i, l i ≤ ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n * ∏ i, (1 - l i) ^ 2 := by
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hR := E4s_rpos hn l hl
  by_cases hbig : ∃ i₀, 1 / 2 < l i₀
  · obtain ⟨i₀, h⟩ := hbig
    refine (E4s_caseB hn l h0 h1 hl i₀ h).trans ?_
    rw [mul_assoc]; linarith
  · push Not at hbig
    refine (E4s_caseA hn l _ h1 h0 (E4s_A1 hn l h0 hbig)).trans ?_
    refine mul_le_of_le_one_right hR.le (prod_le_one₀ (fun i _ => ?_) fun i _ => ?_)
    · split_ifs <;> positivity
    · split_ifs with h
      · exact le_rfl
      · push Not at h
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
        exact (E4s_pos hN (lt_of_le_of_ne (h0 i) (Ne.symm h.2)) (hbig i) h.1).le

private theorem E4a_scalar_eq {n : ℕ} (hn : 3 ≤ n) (l : Fin n → ℝ) (h0 : ∀ i, 0 ≤ l i)
    (h1 : ∑ i, l i = 1) (hl : ∀ i, l i < 1)
    (he : ∏ i, l i = ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n * ∏ i, (1 - l i) ^ 2) (i) :
    l i = 1 / n := by
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hR := E4s_rpos hn l hl
  by_contra hne
  have hpos : ∀ j, 0 < l j := fun j => by
    refine lt_of_le_of_ne (h0 j) fun hj => ?_
    rw [prod_eq_zero (mem_univ j) hj.symm] at he
    exact hR.ne he
  by_cases hbig : ∃ i₀, 1 / 2 < l i₀
  · obtain ⟨i₀, h⟩ := hbig
    have := E4s_caseB hn l h0 h1 hl i₀ h
    rw [he, mul_assoc] at this
    linarith
  · push Not at hbig
    have h := E4s_caseA hn l _ h1 h0 (E4s_A1 hn l h0 hbig)
    have hq : ∏ j, (if l j = 1 / n ∨ l j = 0 then 1 else Real.exp (-E4s_h n (l j))) < 1 := by
      rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_right (by push Not; exact ⟨hne, (hpos i).ne'⟩)]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le
        (prod_le_one₀ (fun j _ => ?_) fun j _ => ?_)).trans_lt
        (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (E4s_pos hN (hpos i) (hbig i) hne)))
      · split_ifs <;> positivity
      · split_ifs with h'
        · exact le_rfl
        · push Not at h'
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (E4s_pos hN (hpos j) (hbig j) h'.1).le)
    rw [he] at h
    nlinarith

end Mostow

end PartE4s

noncomputable section PartE4a

set_option maxSynthPendingDepth 3
namespace Mostow
open Matrix Finset

variable {n : ℕ}

/-- hypotheses on the pair `(A, K)` -/
private structure E4Pair (n : ℕ) (a : ℝ) (A K : Matrix (Fin n) (Fin n) ℝ) : Prop where
  psd : K.PosSemidef
  tr : K.trace = 1
  pd : (1 - K).PosDef
  bd : ∀ u w : Fin n → ℝ, (w ⬝ᵥ ((1 - K) * A) *ᵥ u) ^ 2 ≤ a * (u ⬝ᵥ u) * (w ⬝ᵥ K *ᵥ w)

private theorem E4a_eig {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (i : Fin n) :
    ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ P *ᵥ v = hP.eigenvalues i • v := by
  refine ⟨WithLp.ofLp (hP.eigenvectorBasis i), ?_, hP.mulVec_eigenvectorBasis i⟩
  have h := hP.eigenvectorBasis.orthonormal.1 i
  have h2 : ‖hP.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [dotProduct, sq] using h2

private theorem E4a_eig_le (N : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ u w : Fin n → ℝ, (w ⬝ᵥ N *ᵥ u) ^ 2 ≤ a * (u ⬝ᵥ u) * (w ⬝ᵥ w))
    (hP : (Nᵀ * N).IsHermitian) (i) :
    0 ≤ hP.eigenvalues i ∧ hP.eigenvalues i ≤ a := by
  obtain ⟨v, hv, hv2⟩ := E4a_eig hP i
  have h1 : hP.eigenvalues i = (N *ᵥ v) ⬝ᵥ (N *ᵥ v) := by
    have : v ⬝ᵥ ((Nᵀ * N) *ᵥ v) = hP.eigenvalues i := by rw [hv2, dotProduct_smul, hv]; simp
    rw [← this, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 := h v (N *ᵥ v)
  rw [← h1, hv] at h2
  have h0 : 0 ≤ hP.eigenvalues i := by
    rw [h1]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine ⟨h0, ?_⟩
  by_contra hc
  push Not at hc
  nlinarith

/-- contraction bound -/
private theorem E4a_contr (N : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ u w : Fin n → ℝ, (w ⬝ᵥ N *ᵥ u) ^ 2 ≤ a * (u ⬝ᵥ u) * (w ⬝ᵥ w)) : N.det ^ 2 ≤ a ^ n := by
  have hP : (Nᵀ * N).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_self N
  have h1 := hP.det_eq_prod_eigenvalues
  rw [Matrix.det_mul, Matrix.det_transpose] at h1
  rw [sq, h1]
  calc _ ≤ ∏ _i : Fin n, a := Finset.prod_le_prod₀ (fun i _ => (E4a_eig_le N a ha h hP i).1)
        (fun i _ => (E4a_eig_le N a ha h hP i).2)
    _ = a ^ n := by simp

private theorem E4a_contr_eq (N : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ u w : Fin n → ℝ, (w ⬝ᵥ N *ᵥ u) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w)) (hd : |N.det| = 1) :
    Nᵀ * N = 1 := by
  have hP : (Nᵀ * N).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_self N
  have he := E4a_eig_le N 1 zero_le_one (by simpa using h) hP
  have h1 := hP.det_eq_prod_eigenvalues
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, ← sq_abs, hd] at h1
  have h2 : ∀ i, hP.eigenvalues i = 1 := by
    intro i
    by_contra hne
    have hlt : hP.eigenvalues i < 1 := lt_of_le_of_ne (he i).2 hne
    have h3 : ∏ j, hP.eigenvalues j ≤ hP.eigenvalues i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (he i).1
        (Finset.prod_le_one₀ (fun j _ => (he j).1) fun j _ => (he j).2)
    simp at h1
    linarith
  have h3 := hP.spectral_theorem
  have h4 : (Matrix.diagonal (RCLike.ofReal ∘ hP.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [show (RCLike.ofReal ∘ hP.eigenvalues : Fin n → ℝ) = fun _ => 1 from
      funext fun i => by simp [h2]]
    exact Matrix.diagonal_one
  rw [h4, map_one] at h3
  exact h3

private theorem E4a_sqrt {K : Matrix (Fin n) (Fin n) ℝ} (h : K.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, K = Bᵀ * B := by
  have h8 := h.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h8
  set U : Matrix (Fin n) (Fin n) ℝ := (h.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  refine ⟨Matrix.diagonal (fun i => √(h.1.eigenvalues i)) * Uᵀ, ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have h9 : (Matrix.diagonal fun i => √(h.1.eigenvalues i) * √(h.1.eigenvalues i)) =
      Matrix.diagonal (RCLike.ofReal ∘ h.1.eigenvalues : Fin n → ℝ) := by
    congr 1; funext i; simp [Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  rw [h9, ← Matrix.mul_assoc]
  refine h8.trans ?_
  congr 1

/-- determinant bound -/
private theorem E4a_det {a : ℝ} (ha : 0 ≤ a) {A K : Matrix (Fin n) (Fin n) ℝ} (h : E4Pair n a A K) :
    ((1 - K) * A).det ^ 2 ≤ a ^ n * K.det := by
  set M := (1 - K) * A
  by_cases h0 : K.det = 0
  · obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : M.det = 0 := by
      apply Matrix.exists_vecMul_eq_zero_iff.1
      refine ⟨v, hv, ?_⟩
      have h2 := h.bd (v ᵥ* M) v
      rw [hv2, dotProduct_zero, mul_zero, Matrix.dotProduct_mulVec] at h2
      exact dotProduct_self_eq_zero.1
        (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
    rw [h1, h0]; simp
  · obtain ⟨B, hB⟩ := E4a_sqrt h.psd
    have hKB : K.det = B.det ^ 2 := by rw [hB, Matrix.det_mul, Matrix.det_transpose, sq]
    have hB0 : B.det ≠ 0 := by intro h; apply h0; rw [hKB, h]; simp
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hB0
    have h1 := E4a_contr ((B⁻¹)ᵀ * M) a ha (by
      intro u w
      have h2 := h.bd u (B⁻¹ *ᵥ w)
      have e1 : w ⬝ᵥ ((B⁻¹)ᵀ * M) *ᵥ u = (B⁻¹ *ᵥ w) ⬝ᵥ M *ᵥ u := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have e2 : (B⁻¹ *ᵥ w) ⬝ᵥ K *ᵥ (B⁻¹ *ᵥ w) = w ⬝ᵥ w := by
        rw [hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mulVec]
      rw [e1, ← e2]; exact h2)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h1
    rw [hKB]
    have : M.det ^ 2 = (B.det⁻¹ * M.det) ^ 2 * B.det ^ 2 := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

private theorem E4a_spec {a : ℝ} {A K : Matrix (Fin n) (Fin n) ℝ} (h : E4Pair n a A K) :
    (∀ i, 0 ≤ h.psd.1.eigenvalues i) ∧ ∑ i, h.psd.1.eigenvalues i = 1 ∧
    (∀ i, h.psd.1.eigenvalues i < 1) ∧
    K.det = ∏ i, h.psd.1.eigenvalues i ∧
    (1 - K).det ^ 2 = ∏ i, (1 - h.psd.1.eigenvalues i) ^ 2 := by
  refine ⟨h.psd.eigenvalues_nonneg, ?_, ?_, ?_, ?_⟩
  · have := h.psd.1.trace_eq_sum_eigenvalues; rw [h.tr] at this; simpa using this.symm
  · intro i
    obtain ⟨v, hv, hv2⟩ := E4a_eig h.psd.1 i
    have h1 := h.pd.dotProduct_mulVec_pos (x := v) (by rintro rfl; simp at hv)
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hv2, dotProduct_sub,
      dotProduct_smul, hv] at h1
    simpa using h1
  · simpa using h.psd.1.det_eq_prod_eigenvalues
  · have h1 := h.psd.1.charpoly_eq
    have h2 := Matrix.eval_charpoly K 1
    rw [h1, Polynomial.eval_prod] at h2
    have h3 : ∏ i, (1 - h.psd.1.eigenvalues i) = (1 - K).det := by simpa using h2
    rw [Finset.prod_pow, ← h3]

private theorem E4a_alg1 (hn : 3 ≤ n) {a : ℝ} (ha : 0 ≤ a) {A K : Matrix (Fin n) (Fin n) ℝ}
    (h : E4Pair n a A K) :
    A.det ^ 2 ≤ (a * n / ((n : ℝ) - 1) ^ 2) ^ n := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := E4a_spec h
  have h5 := E4a_det ha h
  have h6 := E4a_scalar hn _ h0 h1 h2
  have hd : 0 < (1 - K).det := h.pd.det_pos
  rw [← h4, ← h3] at h6
  rw [Matrix.det_mul, mul_pow] at h5
  have h7 := h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ a ^ n))
  rw [mul_div_assoc, mul_pow]
  have hd2 : 0 < (1 - K).det ^ 2 := by positivity
  nlinarith

private theorem E4a_alg2 (hn : 3 ≤ n) {A K : Matrix (Fin n) (Fin n) ℝ}
    (h : E4Pair n (((n : ℝ) - 1) ^ 2 / n) A K)
    (hd : |A.det| = 1) : Aᵀ * A = 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  obtain ⟨h0, h1, h2, h3, h4⟩ := E4a_spec h
  have h5 := E4a_det (by positivity) h
  have h6 := E4a_scalar hn _ h0 h1 h2
  rw [Matrix.det_mul, mul_pow, ← sq_abs A.det, hd, one_pow, mul_one] at h5
  have hc : (((n : ℝ) - 1) ^ 2 / n) ^ n * ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n = 1 := by
    rw [← mul_pow]; field_simp; simp
  have hc0 : 0 < (((n : ℝ) - 1) ^ 2 / n) ^ n := by positivity
  have h7 := E4a_scalar_eq hn _ h0 h1 h2 (le_antisymm h6 (by
    rw [← h3, ← h4]
    have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n)
    calc _ ≤ _ := h8
      _ = ((((n : ℝ) - 1) ^ 2 / n) ^ n * ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n) * K.det := by ring
      _ = K.det := by rw [hc, one_mul]))
  have hK : K = ((1 : ℝ) / n) • 1 := by
    have h8 := h.psd.1.spectral_theorem
    have h9 : (Matrix.diagonal (RCLike.ofReal ∘ h.psd.1.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) =
        ((1 : ℝ) / n) • 1 := by
      rw [show (RCLike.ofReal ∘ h.psd.1.eigenvalues : Fin n → ℝ) = fun _ => (1 : ℝ) / n from
        funext fun i => by simp [h7]]
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [h9, map_smul, map_one] at h8
    exact h8
  apply E4a_contr_eq A _ hd
  intro u w
  have h8 := h.bd u w
  have e1 : (1 : Matrix (Fin n) (Fin n) ℝ) - K = (((n : ℝ) - 1) / n) • 1 := by
    rw [hK]
    nth_rewrite 1 [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ)]
    rw [← sub_smul]; congr 1; field_simp
  rw [e1, hK, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_pow] at h8
  have h9 : 0 < (((n : ℝ) - 1) / n) ^ 2 := by positivity
  have h10 : ((n : ℝ) - 1) ^ 2 / n * (u ⬝ᵥ u) * (1 / n * (w ⬝ᵥ w)) =
      (((n : ℝ) - 1) / n) ^ 2 * ((u ⬝ᵥ u) * (w ⬝ᵥ w)) := by
    field_simp
  rw [h10] at h8
  exact le_of_mul_le_mul_left h8 h9

private theorem E4a_alg3 (hn : 3 ≤ n) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ {a : ℝ}, 0 ≤ a → ∀ {A K : Matrix (Fin n) (Fin n) ℝ},
    E4Pair n a A K → (∃ w : Fin n → ℝ, 2 / 5 * (w ⬝ᵥ w) < w ⬝ᵥ K *ᵥ w) →
    A.det ^ 2 ≤ κ * (a * n / ((n : ℝ) - 1) ^ 2) ^ n := by
  obtain ⟨κ, hk0, hk1, hk⟩ := E4a_scalar_strict hn
  refine ⟨κ, hk0, hk1, ?_⟩
  intro a ha A K h hw
  obtain ⟨h0, h1, h2, h3, h4⟩ := E4a_spec h
  have hbig : ∃ i, 2 / 5 < h.psd.1.eigenvalues i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := hw
    have hH : (((2 : ℝ) / 5) • (1 : Matrix (Fin n) (Fin n) ℝ) - K).PosSemidef := by
      have h8 := h.psd.1.spectral_theorem
      have h9 : ((2 : ℝ) / 5) • (1 : Matrix (Fin n) (Fin n) ℝ) - K =
          Unitary.conjStarAlgAut ℝ _ h.psd.1.eigenvectorUnitary
            (Matrix.diagonal fun i => 2 / 5 - h.psd.1.eigenvalues i) := by
        have : (Matrix.diagonal fun i => 2 / 5 - h.psd.1.eigenvalues i) =
            ((2 : ℝ) / 5) • (1 : Matrix (Fin n) (Fin n) ℝ) -
              Matrix.diagonal (RCLike.ofReal ∘ h.psd.1.eigenvalues) := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
        rw [this, map_sub, map_smul, map_one, ← h8]
      rw [h9, Unitary.conjStarAlgAut_apply]
      exact (Matrix.PosSemidef.diagonal (fun i =>
        sub_nonneg.2 (hcon i))).mul_mul_conjTranspose_same _
    have h9 := hH.dotProduct_mulVec_nonneg w
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h9
    linarith
  have h5 := E4a_det ha h
  have h6 := hk _ h0 h1 h2 hbig
  have hd : 0 < (1 - K).det := h.pd.det_pos
  rw [← h4, ← h3] at h6
  rw [Matrix.det_mul, mul_pow] at h5
  have h7 := h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ a ^ n))
  rw [mul_div_assoc, mul_pow]
  have hd2 : 0 < (1 - K).det ^ 2 := by positivity
  nlinarith
end Mostow

end PartE4a

noncomputable section PartE4b

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private def E4b_l (n : ℕ) : Minkowski n →ₗ[ℝ] C(Sph n, ℝ) where
  toFun w := ⟨fun ξ => lorentzForm w (nul ξ), by
    simp only [lorentzForm_apply, nul_fst, nul_snd]; fun_prop⟩
  map_add' a b := by ext ξ; simp
  map_smul' a b := by ext ξ; simp

private theorem E4b_l_apply (w : Minkowski n) (ξ : Sph n) :
    E4b_l n w ξ = lorentzForm w (nul ξ) := rfl

private theorem E4b_neg {y : Minkowski n} (hy : IsFutureTimelike y) (ξ : Sph n) :
    lorentzForm y (nul ξ) < 0 := by
  have h := (isFutureTimelike_iff _).1 hy
  have h1 : ‖(ξ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have h2 := real_inner_le_norm y.2 (ξ : EuclideanSpace ℝ (Fin n))
  rw [h1] at h2
  rw [lorentzForm_apply, nul_fst, nul_snd]; linarith

private theorem E4b_unit {y : Minkowski n} (hy : IsFutureTimelike y) : IsUnit (E4b_l n y) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro ξ; exact (E4b_neg hy ξ).ne

private theorem E4b_inv {y : Minkowski n} (hy : IsFutureTimelike y) (ξ : Sph n) :
    Ring.inverse (E4b_l n y) ξ = (lorentzForm y (nul ξ))⁻¹ := by
  have h := Ring.mul_inverse_cancel _ (E4b_unit hy)
  have h2 := congrArg (fun f : C(Sph n, ℝ) => f ξ) h
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, E4b_l_apply] at h2
  exact eq_inv_of_mul_eq_one_right h2

private def E4b_phi (y w : Minkowski n) : C(Sph n, ℝ) := E4b_l n w * Ring.inverse (E4b_l n y)

private theorem E4b_phi_apply {y : Minkowski n} (hy : IsFutureTimelike y) (w : Minkowski n)
    (ξ : Sph n) :
    E4b_phi y w ξ = lorentzForm w (nul ξ) / lorentzForm y (nul ξ) := by
  simp [E4b_phi, E4b_inv hy, E4b_l_apply, div_eq_mul_inv]

private theorem E4b_nrm_coe {y : Minkowski n} (hy : IsFutureTimelike y) :
    (nrm y hy : Minkowski n) = (timeNorm y)⁻¹ • y := rfl

private theorem E4b_hat_coe (F : Hyperboloid n → Hyperboloid n) (x : Hyperboloid n) :
    hat F (x : Minkowski n) = F x := by
  have hx := x.isFutureTimelike
  have ht : timeNorm (x : Minkowski n) = 1 := by
    rw [timeNorm, x.lorentzForm_self_eq_neg_one]; simp
  rw [hat, dite_eq_left hx, ht, one_smul]
  congr 2
  apply Hyperboloid.ext
  rw [E4b_nrm_coe, ht, inv_one, one_smul]

private theorem E4b_nrm_smul {y : Minkowski n} (hy : IsFutureTimelike y) :
    y = timeNorm y • (nrm y hy : Minkowski n) := by
  rw [E4b_nrm_coe, smul_smul, mul_inv_cancel₀ hy.1.timeNorm_pos.ne', one_smul]

private theorem E4b_hat_eq (F : Hyperboloid n → Hyperboloid n) {y : Minkowski n}
    (hy : IsFutureTimelike y) :
    hat F y = timeNorm y • (F (nrm y hy) : Minkowski n) := by rw [hat, dite_eq_left hy]

private theorem E4b_hat_smul (F : Hyperboloid n → Hyperboloid n) (x : Hyperboloid n) {t : ℝ}
    (ht : 0 < t) :
    hat F (t • (x : Minkowski n)) = t • (F x : Minkowski n) := by
  have hx := x.isFutureTimelike.smul ht
  have h1 : timeNorm (t • (x : Minkowski n)) = t := by
    rw [timeNorm]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      x.lorentzForm_self_eq_neg_one]
    rw [show -(t * (t * -1)) = t ^ 2 by ring, Real.sqrt_sq ht.le]
  rw [E4b_hat_eq F hx, h1]
  congr 3
  apply Hyperboloid.ext
  rw [E4b_nrm_coe, h1, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- derivative facts on the hyperboloid -/
private theorem E4b_euler {F : Hyperboloid n → Hyperboloid n} (x : Hyperboloid n)
    (hd : DifferentiableAt ℝ (hat F) (x : Minkowski n)) :
    fderiv ℝ (hat F) x x = F x := by
  have h1 : HasDerivAt (fun t : ℝ => t • (x : Minkowski n)) (x : Minkowski n) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (x : Minkowski n)
  have hd' : HasFDerivAt (hat F) (fderiv ℝ (hat F) x) ((1 : ℝ) • (x : Minkowski n)) := by
    rw [one_smul]; exact hd.hasFDerivAt
  have h2 := hd'.comp_hasDerivAt (1 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => t • (F x : Minkowski n)) (F x : Minkowski n) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (F x : Minkowski n)
  have h4 : (hat F ∘ fun t : ℝ => t • (x : Minkowski n)) =ᶠ[𝓝 1] fun t : ℝ =>
      t • (F x : Minkowski n) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact E4b_hat_smul F x ht
  exact h2.unique (h3.congr_of_eventuallyEq h4)

private def E4b_LF (n : ℕ) : Minkowski n →L[ℝ] Minkowski n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
  ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Minkowski n) (F' := ℝ)).toLinearMap ∘ₗ
    (lorentzForm : LinearMap.BilinForm ℝ (Minkowski n)))

private theorem E4b_LF_apply (u v : Minkowski n) : E4b_LF n u v = lorentzForm u v := rfl

private theorem E4b_form {F : Hyperboloid n → Hyperboloid n} (x : Hyperboloid n)
    (hd : DifferentiableAt ℝ (hat F) (x : Minkowski n)) (u : Minkowski n) :
    lorentzForm (F x : Minkowski n) (fderiv ℝ (hat F) x u) = lorentzForm (x : Minkowski n) u := by
  have h1 : HasFDerivAt (fun z => E4b_LF n (hat F z) (hat F z)) _ (x : Minkowski n) :=
    ((E4b_LF n).hasFDerivAt.comp (x : Minkowski n) hd.hasFDerivAt).clm_apply hd.hasFDerivAt
  have h2 : HasFDerivAt (fun z : Minkowski n => E4b_LF n z z) _ (x : Minkowski n) :=
    (E4b_LF n).hasFDerivAt.clm_apply (hasFDerivAt_id (x : Minkowski n))
  have h4 : (fun z => E4b_LF n (hat F z) (hat F z)) =ᶠ[𝓝 (x : Minkowski n)] fun z =>
      E4b_LF n z z := by
    filter_upwards [(isOpen_setOf_isFutureTimelike n).mem_nhds x.isFutureTimelike] with z hz
    have hz : IsFutureTimelike z := hz
    have := hz.1.timeNorm_sq
    rw [E4b_LF_apply, E4b_LF_apply, E4b_hat_eq F hz]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Hyperboloid.lorentzForm_self_eq_neg_one]
    linarith
  have h5 := congrArg (fun f : Minkowski n →L[ℝ] ℝ => f u) (h1.unique (h2.congr_of_eventuallyEq h4))
  simp [E4b_LF_apply, E4b_hat_coe] at h5
  linarith [lorentzForm_comm (fderiv ℝ (hat F) x u) (F x : Minkowski n),
    lorentzForm_comm u (x : Minkowski n)]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
/-- differentiated balance equation -/
private theorem E4b_key {s : ℝ} {Γ Λ : Subgroup G} (f : Γ ≃* Λ)
    {σ : Hyperboloid n → Measure (Sph n)}
    (hσ : Adm L f s σ) {F : Hyperboloid n → Hyperboloid n}
    (hF : ∀ x, Bal (σ x) (F x)) (x : Hyperboloid n)
    (hd : DifferentiableAt ℝ (hat F) (x : Minkowski n)) (u w : Minkowski n)
    (hu : lorentzForm (x : Minkowski n) u = 0) :
    (lorentzForm (fderiv ℝ (hat F) x u) w -
      ∫ ξ, E4b_phi (F x) w ξ * E4b_phi (F x) (fderiv ℝ (hat F) x u) ξ ∂(σ x)) ^ 2 ≤
      s ^ 2 / n * lorentzForm u u * ∫ ξ, E4b_phi (F x) w ξ ^ 2 ∂(σ x) := by
  obtain ⟨T, hT, hT1, hT2, hT3⟩ := hσ.smooth
  have hop : Cone n ∈ 𝓝 (x : Minkowski n) :=
    (isOpen_setOf_isFutureTimelike n).mem_nhds x.isFutureTimelike
  have hTd : DifferentiableAt ℝ T x := (hT.contDiffAt hop).differentiableAt (by simp)
  have hFx := (F x).isFutureTimelike
  let l : Minkowski n →L[ℝ] C(Sph n, ℝ) := LinearMap.toContinuousLinearMap (E4b_l n)
  have hl : ∀ v, l v = E4b_l n v := fun v => rfl
  have hid :
      (fun z => T z (E4b_l n w * Ring.inverse (l (hat F z))) * E4b_LF n z z) =ᶠ[𝓝 (x : Minkowski n)]
      fun z => E4b_LF n (hat F z) w := by
    filter_upwards [hop] with z hz
    have hz : IsFutureTimelike z := hz
    have := hσ.prob (nrm z hz)
    set τ := timeNorm z with hτ
    have hτ0 : 0 < τ := hz.1.timeNorm_pos
    have hsq : τ ^ 2 = -lorentzForm z z := hz.1.timeNorm_sq
    have e1 : T z = T (nrm z hz) :=
      (congrArg T (E4b_nrm_smul hz)).trans (hT2 _ (nrm z hz).isFutureTimelike _ hτ0)
    have hFz := (F (nrm z hz)).isFutureTimelike
    have hb := hF (nrm z hz)
    unfold Bal at hb
    have hint :
        Integrable (fun ξ : Sph n => (-lorentzForm (F (nrm z hz) : Minkowski n) (nul ξ))⁻¹ • nul ξ)
        (σ (nrm z hz)) := by
      have hc : Continuous (fun ξ : Sph n =>
          (-lorentzForm (F (nrm z hz) : Minkowski n) (nul ξ))⁻¹ • nul ξ) := by
        have h1 : Continuous fun ξ : Sph n => lorentzForm (F (nrm z hz) : Minkowski n) (nul ξ) :=
          (E4b_l n (F (nrm z hz) : Minkowski n)).continuous
        have h2 : Continuous fun ξ : Sph n => nul ξ := by unfold nul; fun_prop
        exact (h1.neg.inv₀ fun ξ => (neg_pos.2 (E4b_neg hFz ξ)).ne').smul h2
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hb2 := (E4b_LF n w).integral_comp_comm hint
    rw [hb] at hb2
    rw [e1, hT1]
    have e2 : ∀ ξ, (E4b_l n w * Ring.inverse (l (hat F z))) ξ =
        - τ⁻¹ * (E4b_LF n w) ((-lorentzForm (F (nrm z hz) : Minkowski n) (nul ξ))⁻¹ • nul ξ) := by
      intro ξ
      have hne := (E4b_neg hFz ξ).ne
      rw [ContinuousMap.mul_apply, hl, E4b_hat_eq F hz, E4b_inv (hFz.smul hτ0),
        E4b_l_apply, map_smul, E4b_LF_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul]
      field_simp
    simp_rw [e2]
    rw [integral_const_mul, hb2, E4b_LF_apply, E4b_LF_apply, E4b_LF_apply,
      E4b_hat_eq F hz, map_smul, LinearMap.smul_apply, smul_eq_mul, lorentzForm_comm w,
      show lorentzForm z z = -τ ^ 2 by linarith, ← hτ]
    field_simp
  obtain ⟨U, hU⟩ : IsUnit (l (hat F x)) := by rw [E4b_hat_coe]; exact E4b_unit hFx
  have hr := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hr
  have hinv : HasFDerivAt (fun z => Ring.inverse (l (hat F z))) _ (x : Minkowski n) :=
    HasFDerivAt.comp (x : Minkowski n) (g := Ring.inverse) hr
      (l.hasFDerivAt.comp (x : Minkowski n) hd.hasFDerivAt)
  have hL := (hTd.hasFDerivAt.clm_apply (hinv.const_mul (E4b_l n w))).mul
    ((E4b_LF n).hasFDerivAt.clm_apply (hasFDerivAt_id (x : Minkowski n)))
  have hR : HasFDerivAt (fun z => E4b_LF n (hat F z) w) _ (x : Minkowski n) :=
    ((E4b_LF n).hasFDerivAt.comp (x : Minkowski n) hd.hasFDerivAt).clm_apply (hasFDerivAt_const w _)
  have h5 :=
    congrArg (fun f : Minkowski n →L[ℝ] ℝ => f u) (hL.unique (hR.congr_of_eventuallyEq hid))
  have hUi : (↑U⁻¹ : C(Sph n, ℝ)) = Ring.inverse (E4b_l n (F x)) := by
    rw [← Ring.inverse_unit, hU, E4b_hat_coe, hl]
  have h6 : fderiv ℝ T x u (E4b_phi (F x) w) =
      - (lorentzForm (fderiv ℝ (hat F) x u) w -
      ∫ ξ, E4b_phi (F x) w ξ * E4b_phi (F x) (fderiv ℝ (hat F) x u) ξ ∂(σ x)) := by
    have e3 : ∫ ξ, E4b_phi (F x) w ξ * E4b_phi (F x) (fderiv ℝ (hat F) x u) ξ ∂(σ x) =
        T x (E4b_phi (F x) w * E4b_phi (F x) (fderiv ℝ (hat F) x u)) := by
      rw [hT1]; rfl
    rw [e3]
    have e4 : T x (E4b_l n w * (Ring.inverse (E4b_l n (F x)) *
        E4b_l n (fderiv ℝ (hat F) x u) * Ring.inverse (E4b_l n (F x)))) =
        T x (E4b_phi (F x) w * E4b_phi (F x) (fderiv ℝ (hat F) x u)) :=
      congrArg (T x) (by unfold E4b_phi; ring)
    simp [E4b_LF_apply, E4b_hat_coe, hu, lorentzForm_comm u, hUi, hl,
      x.lorentzForm_self_eq_neg_one] at h5
    unfold E4b_phi at e4 ⊢
    linarith
  have h7 := hT3 x u hu (E4b_phi (F x) w)
  rw [h6, neg_sq] at h7
  exact h7

private theorem E4b_single {p : Minkowski n} (hp : lorentzForm p p = 0) (h0 : p ≠ 0) (ξ ξ' : Sph n)
    (h : lorentzForm p (nul ξ) = 0) (h' : lorentzForm p (nul ξ') = 0) : ξ = ξ' := by
  have key : ∀ ζ : Sph n, lorentzForm p (nul ζ) = 0 →
      p.2 = p.1 • (ζ : EuclideanSpace ℝ (Fin n)) := by
    intro ζ hζ
    have h1 : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    rw [lorentzForm_apply, nul_fst, nul_snd] at hζ
    rw [lorentzForm_self] at hp
    have h2 : ‖p.2 - p.1 • (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 0 := by
      have h3 : inner ℝ p.2 (ζ : EuclideanSpace ℝ (Fin n)) = p.1 := by linarith
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, h3]
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2))
  have h1 : p.1 ≠ 0 := by
    intro h1
    apply h0
    have := key ξ h
    rw [h1, zero_smul] at this
    exact Prod.ext h1 this
  apply Subtype.ext
  exact smul_right_injective _ h1 ((key ξ h).symm.trans (key ξ' h'))

private theorem E4b_strict (m : Measure (Sph n)) [IsProbabilityMeasure m] (ha : ∀ ξ, m {ξ} < 1 / 2)
    (y : Hyperboloid n) (z : Minkowski n) (hz : lorentzForm (y : Minkowski n) z = 0)
    (hz0 : 0 < lorentzForm z z) :
    ∫ ξ, E4b_phi y z ξ ^ 2 ∂m < lorentzForm z z := by
  have hy := y.isFutureTimelike
  have hyy := y.lorentzForm_self_eq_neg_one
  have hb : ∀ ξ, E4b_phi y z ξ ^ 2 ≤ lorentzForm z z := by
    intro ξ
    rw [E4b_phi_apply hy, div_pow, div_le_iff₀ (by have := (E4b_neg hy ξ).ne; positivity)]
    have h1 := hy.1.lorentzForm_sq_le_of_orthogonal (u := z)
      (v := nul ξ + lorentzForm (y : Minkowski n) (nul ξ) • (y : Minkowski n)) hz
      (by simp [hyy])
    have h2 := nul_light ξ
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h2, hyy,
      lorentzForm_comm z (y : Minkowski n), hz, lorentzForm_comm (nul ξ) (y : Minkowski n)] at h1
    nlinarith
  have hi : Integrable (fun ξ => E4b_phi (y : Minkowski n) z ξ ^ 2) m :=
    ((E4b_phi (y : Minkowski n) z ^ 2).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  by_contra hcon
  push Not at hcon
  have h0 : ∫ ξ, (lorentzForm z z - E4b_phi (y : Minkowski n) z ξ ^ 2) ∂m = 0 := by
    apply le_antisymm
    · rw [integral_sub (integrable_const _) hi]; simpa using hcon
    · exact integral_nonneg fun ξ => sub_nonneg.2 (hb ξ)
  rw [integral_eq_zero_iff_of_nonneg (fun ξ => sub_nonneg.2 (hb ξ)) ((integrable_const _).sub hi)]
    at h0
  set r := √(lorentzForm z z) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hz0
  have hr2 : r ^ 2 = lorentzForm z z := Real.sq_sqrt hz0.le
  have hS : ∀ t : ℝ, t ^ 2 = 1 →
      m {ξ | lorentzForm (r • (y : Minkowski n) + t • z) (nul ξ) = 0} < 1 / 2 := by
    intro t ht
    have hsub : ({ξ | lorentzForm (r • (y : Minkowski n) + t • z) (nul ξ) = 0} :
        Set (Sph n)).Subsingleton := by
      intro ξ hξ ξ' hξ'
      refine E4b_single ?_ ?_ ξ ξ' hξ hξ'
      · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hyy, hz, lorentzForm_comm z (y : Minkowski n)]
        rw [← hr2]; linear_combination r ^ 2 * ht
      · intro h
        have := congrArg (fun v => lorentzForm (y : Minkowski n) v) h
        exact hr0.ne' (by simpa [hz, hyy] using this)
    rcases hsub.eq_empty_or_singleton with h | ⟨ξ, h⟩
    · rw [h]; simp
    · rw [h]; exact ha ξ
  have hu : m univ ≤ m ({ξ | lorentzForm (r • (y : Minkowski n) + (1 : ℝ) • z) (nul ξ) = 0} ∪
      {ξ | lorentzForm (r • (y : Minkowski n) + (-1 : ℝ) • z) (nul ξ) = 0}) := by
    apply measure_mono_ae
    filter_upwards [h0] with ξ hξ _
    have hne := (E4b_neg hy ξ).ne
    simp only [Pi.zero_apply, E4b_phi_apply hy] at hξ
    have h3 : (r * lorentzForm (y : Minkowski n) (nul ξ) + lorentzForm z (nul ξ)) *
      (r * lorentzForm (y : Minkowski n) (nul ξ) - lorentzForm z (nul ξ)) = 0 := by
      rw [← hr2] at hξ
      field_simp at hξ
      linarith
    change _ ∨ _
    simp only [Set.mem_ofPred_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rcases mul_eq_zero.1 h3 with h | h
    · left; linarith
    · right; linarith
  have h4 := hu.trans (measure_union_le _ _)
  rw [measure_univ] at h4
  have h5 := ENNReal.add_lt_add (hS 1 (by norm_num)) (hS (-1) (by norm_num))
  rw [ENNReal.add_halves] at h5
  exact absurd h4 (not_le.2 h5)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E4b_det_rho (g : G) : |(L.ρ g).det| = 1 := by
  let b := standardBasis n
  have h1 : (lorentzForm : LinearMap.BilinForm ℝ (Minkowski n)).comp
      (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n)
      (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n) = lorentzForm := by
    ext u v <;> simp [L.form]
  have h2 := congrArg (fun B => (LinearMap.BilinForm.toMatrix b B).det) h1
  simp only [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix] at h2
  have h3 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 (nondegenerate_lorentzForm (n := n))
  have h4 : (LinearMap.det (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n)) ^ 2 = 1 := by
    apply mul_right_cancel₀ h3; linarith
  rw [ContinuousLinearMap.det]
  rw [← sq_abs] at h4; exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h4

private def E4b_e (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Minkowski n where
  toFun u := (0, WithLp.toLp 2 u)
  map_add' a b := by ext <;> simp
  map_smul' a b := by ext <;> simp

private theorem E4b_e_form (u v : Fin n → ℝ) : lorentzForm (E4b_e n u) (E4b_e n v) = u ⬝ᵥ v := by
  rw [lorentzForm_eq_sum]; simp [E4b_e, dotProduct]

private theorem E4b_e_orth (u : Fin n → ℝ) :
    lorentzForm ((1, 0) : Minkowski n) (E4b_e n u) = 0 := by
  rw [lorentzForm_eq_sum]; simp [E4b_e]

private def E4b_p (n : ℕ) : Minkowski n →ₗ[ℝ] (Fin n → ℝ) where
  toFun z := WithLp.ofLp z.2
  map_add' a b := by ext; simp
  map_smul' a b := by ext; simp

private theorem E4b_e_p {z : Minkowski n} (h : lorentzForm ((1, 0) : Minkowski n) z = 0) :
    E4b_e n (E4b_p n z) = z := by
  rw [lorentzForm_eq_sum] at h
  simp at h
  exact Prod.ext h.symm rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E4b_inv_rho (g : G) (z : Minkowski n) : L.ρ g⁻¹ (L.ρ g z) = z := by
  have : L.ρ (g⁻¹ * g) z = z := by rw [inv_mul_cancel, map_one]; rfl
  rwa [map_mul] at this

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E4b_rho_inv (g : G) (z : Minkowski n) : L.ρ g (L.ρ g⁻¹ z) = z := by
  have : L.ρ (g * g⁻¹) z = z := by rw [mul_inv_cancel, map_one]; rfl
  rwa [map_mul] at this

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E4b_trans (x : Hyperboloid n) : ∃ g : G, L.ρ g ((1, 0) : Minkowski n) = x := by
  obtain ⟨g, hg, hgx⟩ :=
    Hyperboloid.exists_mem_positiveLorentzGroup_apply_eq (Hyperboloid.origin n) x
  obtain ⟨h, hh⟩ := L.surj g hg
  refine ⟨h, ?_⟩
  rw [hh, ← hgx, Hyperboloid.coe_origin]

private theorem E4b_det_block (N : Minkowski n →ₗ[ℝ] Minkowski n) (h1 : N (1, 0) = (1, 0))
    (h2 : ∀ u, lorentzForm ((1, 0) : Minkowski n) (N (E4b_e n u)) = 0) :
    LinearMap.det N = LinearMap.det (E4b_p n ∘ₗ N ∘ₗ E4b_e n) := by
  let φ : Minkowski n ≃ₗ[ℝ] ℝ × (Fin n → ℝ) :=
    (LinearEquiv.refl ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
  have h3 : φ.toLinearMap ∘ₗ N ∘ₗ φ.symm.toLinearMap =
      LinearMap.prodMap LinearMap.id (E4b_p n ∘ₗ N ∘ₗ E4b_e n) := by
    apply LinearMap.ext
    rintro ⟨t, u⟩
    have e1 : φ.symm (t, u) = t • ((1, 0) : Minkowski n) + E4b_e n u := by
      apply Prod.ext <;> simp [φ, E4b_e]
    have e2 :
        N (φ.symm (t, u)) = t • ((1, 0) : Minkowski n) + E4b_e n (E4b_p n (N (E4b_e n u))) := by
      rw [e1, map_add, map_smul, h1, E4b_e_p (h2 u)]
    change φ (N (φ.symm (t, u))) = _
    rw [e2]
    apply Prod.ext <;> simp [φ, E4b_e]
  rw [← LinearMap.det_conj N φ, h3, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E4b_geo {s : ℝ} {Γ Λ : Subgroup G} (f : Γ ≃* Λ)
    {σ : Hyperboloid n → Measure (Sph n)}
    (hσ : Adm L f s σ) (ha : ∀ x ξ, σ x {ξ} < 1 / 2) {F : Hyperboloid n → Hyperboloid n}
    (hF : ∀ x, Bal (σ x) (F x)) (x : Hyperboloid n)
    (hd : DifferentiableAt ℝ (hat F) (x : Minkowski n)) :
    ∃ A K : Matrix (Fin n) (Fin n) ℝ, E4Pair n (s ^ 2 / n) A K ∧
      |A.det| = |(fderiv ℝ (hat F) x).det| ∧
      (A.transpose * A = 1 → ∀ u v, lorentzForm (fderiv ℝ (hat F) x u) (fderiv ℝ (hat F) x v) =
      lorentzForm u v) ∧
      ((∀ w : Fin n → ℝ, w ⬝ᵥ K.mulVec w ≤ 2 / 5 * (w ⬝ᵥ w)) →
      ∀ w, lorentzForm (F x : Minkowski n) w = 0 →
        ∫ ξ, (lorentzForm w (nul ξ) / lorentzForm (F x : Minkowski n) (nul ξ)) ^ 2 ∂(σ x)
        ≤ 2 / 5 * lorentzForm w w) := by
  obtain ⟨g, hg⟩ := E4b_trans L x
  obtain ⟨g', hg'⟩ := E4b_trans L (F x)
  have := hσ.prob x
  have hy := (F x).isFutureTimelike
  set B := fderiv ℝ (hat F) x with hB
  have hform : ∀ u, lorentzForm (F x : Minkowski n) (B u) = lorentzForm (x : Minkowski n) u :=
    E4b_form x hd
  obtain ⟨T, -, hT1, -, -⟩ := hσ.smooth
  let N : Minkowski n →L[ℝ] Minkowski n := (L.ρ g'⁻¹).comp (B.comp (L.ρ g))
  have hN1 : N (1, 0) = (1, 0) := by
    change L.ρ g'⁻¹ (B (L.ρ g (1, 0))) = _
    rw [hg, E4b_euler x hd, ← hg', E4b_inv_rho]
  have hN2 : ∀ u, lorentzForm ((1, 0) : Minkowski n) (N (E4b_e n u)) = 0 := by
    intro u
    rw [← L.form g', hg']
    change lorentzForm _ (L.ρ g' (L.ρ g'⁻¹ (B (L.ρ g (E4b_e n u))))) = 0
    rw [E4b_rho_inv, hform, ← hg, L.form, E4b_e_orth]
  let A0 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    E4b_p n ∘ₗ (N : Minkowski n →ₗ[ℝ] Minkowski n) ∘ₗ E4b_e n
  have hA0 : ∀ u, B (L.ρ g (E4b_e n u)) = L.ρ g' (E4b_e n (A0 u)) := by
    intro u
    have : E4b_e n (A0 u) = N (E4b_e n u) := E4b_e_p (hN2 u)
    rw [this]
    exact (E4b_rho_inv L g' _).symm
  let q : (Fin n → ℝ) → Minkowski n := fun w => L.ρ g' (E4b_e n w)
  have hqo : ∀ w, lorentzForm (F x : Minkowski n) (q w) = 0 := fun w => by
    rw [← hg', L.form, E4b_e_orth]
  have hqq : ∀ w v, lorentzForm (q w) (q v) = w ⬝ᵥ v := fun w v => by
    rw [L.form, E4b_e_form]
  let ph : (Fin n → ℝ) → C(Sph n, ℝ) := fun w => E4b_phi (F x) (q w)
  have pha : ∀ a b, ph (a + b) = ph a + ph b := fun a b => by simp [ph, q, E4b_phi, add_mul]
  have phs : ∀ (c : ℝ) b, ph (c • b) = c • ph b := fun a b => by simp [ph, q, E4b_phi]
  let Hb : LinearMap.BilinForm ℝ (Fin n → ℝ) := LinearMap.mk₂ ℝ (fun w u => T x (ph w * ph u))
    (fun a b c => by rw [pha, add_mul, map_add])
    (fun c a b => by rw [phs, smul_mul_assoc, map_smul])
    (fun a b c => by rw [pha, mul_add, map_add]) (fun c a b => by rw [phs, mul_smul_comm, map_smul])
  have hHb : ∀ w u, Hb w u = T x (ph w * ph u) := fun _ _ => rfl
  have hHb1 : ∀ w u, Hb w u = ∫ ξ, ph w ξ * ph u ξ ∂(σ x) := fun w u => by rw [hHb, hT1]; rfl
  have hHb2 : ∀ w, Hb w w = ∫ ξ, ph w ξ ^ 2 ∂(σ x) := fun w => by rw [hHb1]; simp_rw [sq]
  let K : Matrix (Fin n) (Fin n) ℝ := LinearMap.BilinForm.toMatrix' Hb
  have hK : ∀ w u, w ⬝ᵥ K.mulVec u = Hb w u := fun w u => by
    rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  have hKs : K.IsHermitian := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, LinearMap.BilinForm.toMatrix'_apply, hHb,
      star_trivial, mul_comm]
  have hstr : ∀ w : Fin n → ℝ, w ≠ 0 → Hb w w < w ⬝ᵥ w := by
    intro w hw
    have h0 : 0 < w ⬝ᵥ w := by
      have := (Matrix.dotProduct_star_self_pos_iff (v := w)).2 hw
      simpa using this
    have := E4b_strict (σ x) (ha x) (F x) (q w) (hqo w) (by rw [hqq]; exact h0)
    rw [hqq] at this
    rw [hHb2]; exact this
  let A : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' A0
  have hAu : ∀ u, A.mulVec u = A0 u := fun u => LinearMap.toMatrix'_mulVec A0 u
  refine ⟨A, K, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hKs fun w => ?_
    rw [star_trivial, hK, hHb2]
    exact integral_nonneg fun ξ => sq_nonneg _
  · have h1 : K.trace = T x (∑ i, ph (Pi.single i 1) * ph (Pi.single i 1)) := by
      rw [map_sum]; rfl
    have h2 : ∑ i, ph (Pi.single i 1) * ph (Pi.single i 1) = 1 := by
      ext ξ
      rw [ContinuousMap.sum_apply]
      have hne := (E4b_neg hy ξ).ne
      set ν := L.ρ g'⁻¹ (nul ξ) with hν
      have hν2 : L.ρ g' ν = nul ξ := E4b_rho_inv L g' _
      have hνl : lorentzForm ν ν = 0 := by rw [L.form]; exact nul_light ξ
      have e1 : lorentzForm (F x : Minkowski n) (nul ξ) = -ν.1 := by
        rw [← hg', ← hν2, L.form, lorentzForm_eq_sum]; simp
      have e2 : ∀ i, lorentzForm (q (Pi.single i 1)) (nul ξ) = ν.2 i := by
        intro i
        rw [← hν2, L.form, lorentzForm_eq_sum]; simp [E4b_e]
      have e3 : ∑ i, ν.2 i * ν.2 i = ν.1 * ν.1 := by
        rw [lorentzForm_eq_sum] at hνl; linarith
      simp only [ContinuousMap.mul_apply, ph, E4b_phi_apply hy, e2, e1, ContinuousMap.one_apply]
      rw [e1] at hne
      have hne' : ν.1 ≠ 0 := by simpa using hne
      simp_rw [div_mul_div_comm]
      rw [← Finset.sum_div, e3]
      field_simp
    rw [h1, h2, hT1]; simp
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_one.sub hKs) fun w hw => ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hK]
    linarith [hstr w hw]
  · intro u w
    have hu : lorentzForm (x : Minkowski n) (L.ρ g (E4b_e n u)) = 0 := by
      rw [← hg, L.form, E4b_e_orth]
    have h1 := E4b_key L f hσ hF x hd (L.ρ g (E4b_e n u)) (q w) hu
    rw [L.form, E4b_e_form, ← hB, hA0] at h1
    rw [← Matrix.mulVec_mulVec, hAu, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hK, hK,
      hHb1, hHb2, dotProduct_comm w (A0 u), ← hqq]
    exact h1
  · have h1 : LinearMap.det A0 = LinearMap.det (N : Minkowski n →ₗ[ℝ] Minkowski n) :=
      (E4b_det_block _ hN1 hN2).symm
    have h2 : LinearMap.det (N : Minkowski n →ₗ[ℝ] Minkowski n) =
        (L.ρ g'⁻¹).det * (B.det * (L.ρ g).det) := by
      simp only [ContinuousLinearMap.det]
      rw [← LinearMap.det_comp, ← LinearMap.det_comp]; rfl
    rw [show A.det = LinearMap.det A0 from LinearMap.det_toMatrix' A0, h1, h2, abs_mul, abs_mul,
      E4b_det_rho, E4b_det_rho, one_mul, mul_one]
  · intro hAA u v
    have hiso : ∀ u v, A0 u ⬝ᵥ A0 v = u ⬝ᵥ v := by
      intro u v
      rw [← hAu, ← hAu, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hAA, Matrix.vecMul_one]
    have hdec : ∀ u, ∃ (t : ℝ) (a : Fin n → ℝ), u = t • (x : Minkowski n) + L.ρ g (E4b_e n a) := by
      intro u
      refine ⟨(L.ρ g⁻¹ u).1, E4b_p n (L.ρ g⁻¹ u), ?_⟩
      rw [← hg, ← map_smul, ← map_add]
      have : (L.ρ g⁻¹ u).1 • ((1, 0) : Minkowski n) + E4b_e n (E4b_p n (L.ρ g⁻¹ u)) =
          L.ρ g⁻¹ u := by
        apply Prod.ext <;> simp [E4b_e, E4b_p]
      rw [this, E4b_rho_inv]
    obtain ⟨t, a, rfl⟩ := hdec u
    obtain ⟨t', a', rfl⟩ := hdec v
    have ho : ∀ a, lorentzForm (x : Minkowski n) (L.ρ g (E4b_e n a)) = 0 := fun a => by
      rw [← hg, L.form, E4b_e_orth]
    have hE : B x = F x := E4b_euler x hd
    simp only [map_add, map_smul, hE, hA0, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Hyperboloid.lorentzForm_self_eq_neg_one, L.form, E4b_e_form, hiso, ho,
      lorentzForm_comm (L.ρ g (E4b_e n _)) (x : Minkowski n),
      lorentzForm_comm (L.ρ g' (E4b_e n _)) (F x : Minkowski n)]
    have ho' : ∀ a, lorentzForm (F x : Minkowski n) (L.ρ g' (E4b_e n a)) = 0 := hqo
    simp only [ho']
  · intro h w hw
    have hw2 : q (E4b_p n (L.ρ g'⁻¹ w)) = w := by
      change L.ρ g' (E4b_e n (E4b_p n (L.ρ g'⁻¹ w))) = w
      rw [E4b_e_p, E4b_rho_inv]
      rw [← L.form g', hg', E4b_rho_inv, hw]
    have h1 := h (E4b_p n (L.ρ g'⁻¹ w))
    rw [hK, hHb2, ← hqq, hw2] at h1
    simp only [ph, hw2, E4b_phi_apply hy] at h1
    exact h1

private theorem E4b_diff {F : Hyperboloid n → Hyperboloid n} (hsm : ContDiffOn ℝ 1 (hat F) (Cone n))
    {y : Minkowski n} (hy : y ∈ Cone n) : DifferentiableAt ℝ (hat F) y :=
  (hsm.contDiffAt ((isOpen_setOf_isFutureTimelike n).mem_nhds hy)).differentiableAt (by simp)

private theorem E4b_homog {F : Hyperboloid n → Hyperboloid n}
    (hsm : ContDiffOn ℝ 1 (hat F) (Cone n))
    {y : Minkowski n} (hy : IsFutureTimelike y) :
    fderiv ℝ (hat F) y = fderiv ℝ (hat F) (nrm y hy : Minkowski n) := by
  have ht := hy.1.timeNorm_pos
  set t := timeNorm y with htd
  set x := nrm y hy with hx
  have hyx : y = t • (x : Minkowski n) := E4b_nrm_smul hy
  have h1 : HasFDerivAt (fun z : Minkowski n => t • z) (t • ContinuousLinearMap.id ℝ (Minkowski n))
      (x : Minkowski n) :=
    (hasFDerivAt_id (x : Minkowski n)).const_smul t
  have h2 : HasFDerivAt (hat F) (fderiv ℝ (hat F) y) (t • (x : Minkowski n)) := by
    rw [← hyx]; exact (E4b_diff hsm hy).hasFDerivAt
  have h3 := h2.comp (x : Minkowski n) h1
  have h4 := (E4b_diff hsm (y := x) x.isFutureTimelike).hasFDerivAt.const_smul t
  have h5 : (hat F ∘ fun z : Minkowski n => t • z) =ᶠ[𝓝 (x : Minkowski n)] t • hat F := by
    filter_upwards [(isOpen_setOf_isFutureTimelike n).mem_nhds x.isFutureTimelike] with z hz
    have hz : IsFutureTimelike z := hz
    have hz' := hz.1.timeNorm_pos
    change hat F (t • z) = t • hat F z
    rw [E4b_hat_eq F hz]
    conv_lhs => rw [show t • z = (t * timeNorm z) • (nrm z hz : Minkowski n) by
      rw [mul_smul, ← E4b_nrm_smul hz]]
    rw [E4b_hat_smul F _ (mul_pos ht hz'), mul_smul]
  have h6 := h3.unique (h4.congr_of_eventuallyEq h5)
  refine ContinuousLinearMap.ext fun v => ?_
  have h7 := congrArg (fun f : Minkowski n →L[ℝ] Minkowski n => f v) h6
  exact smul_right_injective _ ht.ne' (by simpa using h7)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E4_jac (hn : 3 ≤ n) {Γ Λ : Subgroup G} (f : Γ ≃* Λ) {s : ℝ} (hs : 0 < s)
    {σ : Hyperboloid n → Measure (Sph n)}
    (hσ : Adm L f s σ) (ha : ∀ x ξ, σ x {ξ} < 1 / 2) {F : Hyperboloid n → Hyperboloid n}
    (hF : ∀ x, Bal (σ x) (F x)) (hsm : ContDiffOn ℝ 1 (hat F) (Cone n)) (y) (hy : y ∈ Cone n) :
    |(fderiv ℝ (hat F) y).det| ≤ (s / (n - 1)) ^ n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [E4b_homog hsm hy]
  obtain ⟨A, K, h, hd, -, -⟩ := E4b_geo L f hσ ha hF (nrm y hy)
    (E4b_diff hsm (Hyperboloid.isFutureTimelike _))
  rw [← hd]
  have h1 := E4a_alg1 hn (by positivity) h
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc A.det ^ 2 ≤ _ := h1
    _ = ((s / (n - 1)) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; congr 1; field_simp

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E5_rigid (hn : 3 ≤ n) {Γ Λ : Subgroup G} (f : Γ ≃* Λ)
    {σ : Hyperboloid n → Measure (Sph n)}
    (hσ : Adm L f ((n : ℝ) - 1) σ) (ha : ∀ x ξ, σ x {ξ} < 1 / 2) {F : Hyperboloid n → Hyperboloid n}
    (hF : ∀ x, Bal (σ x) (F x)) (hsm : ContDiffOn ℝ 1 (hat F) (Cone n)) (x : Hyperboloid n)
    (h1 : |(fderiv ℝ (hat F) x).det| = 1) (u v : Minkowski n) :
    lorentzForm (fderiv ℝ (hat F) x u) (fderiv ℝ (hat F) x v) = lorentzForm u v := by
  obtain ⟨A, K, h, hd, h2, -⟩ :=
    E4b_geo L f hσ ha hF x (E4b_diff hsm (Hyperboloid.isFutureTimelike _))
  exact h2 (E4a_alg2 hn h (hd.trans h1)) u v

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem E6_stab (hn : 3 ≤ n) :
    ∃ δ > (0 : ℝ), ∃ s1 > (n : ℝ) - 1, ∀ {Γ Λ : Subgroup G} (f : Γ ≃* Λ) {s : ℝ},
    (n : ℝ) - 1 < s → s < s1 → ∀ {σ : Hyperboloid n → Measure (Sph n)}, Adm L f s σ →
    (∀ x ξ, σ x {ξ} < 1 / 2) → ∀ {F : Hyperboloid n → Hyperboloid n}, (∀ x, Bal (σ x) (F x)) →
    ContDiffOn ℝ 1 (hat F) (Cone n) → ∀ x : Hyperboloid n, 1 - δ ≤ |(fderiv ℝ (hat F) x).det| →
    ∀ w : Minkowski n, lorentzForm (F x : Minkowski n) w = 0 →
      ∫ ξ, (lorentzForm w (nul ξ) / lorentzForm (F x : Minkowski n) (nul ξ)) ^ 2 ∂(σ x)
        ≤ 2 / 5 * lorentzForm w w := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := E4a_alg3 (n := n) hn
  have hc :
      ContinuousAt (fun s : ℝ => κ * (s ^ 2 / n * n / ((n : ℝ) - 1) ^ 2) ^ n) ((n : ℝ) - 1) := by
    fun_prop
  have hv : (fun s : ℝ => κ * (s ^ 2 / n * n / ((n : ℝ) - 1) ^ 2) ^ n) ((n : ℝ) - 1) <
      (1 - (1 - κ) / 4) ^ 2 := by
    have : ((n : ℝ) - 1) ^ 2 / n * n / ((n : ℝ) - 1) ^ 2 = 1 := by field_simp
    simp only [this, one_pow]; nlinarith [sq_nonneg (1 - κ)]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds hv))
  refine ⟨(1 - κ) / 4, by linarith, (n : ℝ) - 1 + ε, by linarith, ?_⟩
  intro Γ Λ f s hs1 hs2 σ hσ ha F hF hsm x hx
  obtain ⟨A, K, h, hd, -, h3⟩ :=
    E4b_geo L f hσ ha hF x (E4b_diff hsm (Hyperboloid.isFutureTimelike _))
  apply h3
  by_contra hcon
  push Not at hcon
  have h4 := hκ (by positivity) h hcon
  have h5 := hball (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [← hd] at hx
  have h6 : (1 - (1 - κ) / 4) ^ 2 ≤ |A.det| ^ 2 := pow_le_pow_left₀ (by linarith) hx 2
  rw [sq_abs] at h6
  linarith
end Mostow

end PartE4b

noncomputable section PartF1

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem PartF1_pos (y : Hyperboloid n) (ξ : Sph n) :
    0 < -lorentzForm (y : Minkowski n) (nul ξ) := by
  have h1 : ‖(y : Minkowski n).2‖ < (y : Minkowski n).1 :=
    (isFutureTimelike_iff _).mp y.isFutureTimelike
  have h2 : ‖(ξ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have h3 := real_inner_le_norm (y : Minkowski n).2 (ξ : EuclideanSpace ℝ (Fin n))
  rw [h2, mul_one] at h3
  rw [lorentzForm_apply, nul_fst, nul_snd]
  linarith

private def PartF1c (y : Hyperboloid n) (q ξ : Sph n) : ℝ :=
  -lorentzForm (nul ξ) (nul q) /
    (-lorentzForm (y : Minkowski n) (nul ξ) * -lorentzForm (y : Minkowski n) (nul q))

private theorem PartF1_nul_cont : Continuous (nul : Sph n → Minkowski n) :=
  continuous_const.prodMk continuous_subtype_val

private theorem PartF1_form_cont (v : Minkowski n) :
    Continuous (fun w : Minkowski n => lorentzForm v w) :=
  (lorentzForm v).continuous_of_finiteDimensional

private theorem PartF1_c_cont (y : Hyperboloid n) (q : Sph n) : Continuous (PartF1c y q) := by
  have hn : Continuous (fun ξ : Sph n => -lorentzForm (nul ξ) (nul q)) := by
    have e : (fun ξ : Sph n => -lorentzForm (nul ξ) (nul q)) =
        fun ξ => -lorentzForm (nul q) (nul ξ) := funext fun ξ => by rw [lorentzForm_comm]
    rw [e]
    exact ((PartF1_form_cont (nul q)).comp PartF1_nul_cont).neg
  have hd : Continuous (fun ξ : Sph n =>
      -lorentzForm (y : Minkowski n) (nul ξ) * -lorentzForm (y : Minkowski n) (nul q)) :=
    (((PartF1_form_cont (y : Minkowski n)).comp PartF1_nul_cont).neg).mul continuous_const
  exact hn.div hd fun ξ => (mul_pos (PartF1_pos y ξ) (PartF1_pos y q)).ne'

private theorem PartF1_le (y : Hyperboloid n) (q ξ : Sph n) : PartF1c y q ξ ≤ 2 := by
  have hy : IsTimelike (y : Minkowski n) := y.isFutureTimelike.1
  have hyy := y.lorentzForm_self_eq_neg_one
  have key : ∀ ζ : Sph n, ∃ u : Minkowski n, lorentzForm (y : Minkowski n) u = 0 ∧
      lorentzForm u u = 1 ∧
      nul ζ = (-lorentzForm (y : Minkowski n) (nul ζ)) • ((y : Minkowski n) + u) := by
    intro ζ
    have hp := PartF1_pos y ζ
    set a := -lorentzForm (y : Minkowski n) (nul ζ) with ha
    have ha' : lorentzForm (y : Minkowski n) (nul ζ) = -a := by rw [ha]; ring
    have ha'' : lorentzForm (nul ζ) (y : Minkowski n) = -a := by rw [lorentzForm_comm]; exact ha'
    refine ⟨a⁻¹ • nul ζ - (y : Minkowski n), ?_, ?_, ?_⟩
    · rw [map_sub, map_smul, hyy, ha', smul_eq_mul]
      field_simp; ring
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hyy, ha', ha'', nul_light]
      field_simp; ring
    · rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  obtain ⟨u, hu0, hu1, hu⟩ := key ξ
  obtain ⟨v, hv0, hv1, hv⟩ := key q
  have hpu := PartF1_pos y ξ
  have hpv := PartF1_pos y q
  have huv := hy.abs_lorentzForm_le_of_orthogonal hu0 hv0
  rw [hu1, hv1, Real.sqrt_one, one_mul] at huv
  have huv' := (abs_le.mp huv).1
  have hu0' : lorentzForm u (y : Minkowski n) = 0 := by rw [lorentzForm_comm]; exact hu0
  unfold PartF1c
  rw [div_le_iff₀ (mul_pos hpu hpv)]
  generalize -lorentzForm (y : Minkowski n) (nul ξ) = a at *
  generalize -lorentzForm (y : Minkowski n) (nul q) = b at *
  rw [hu, hv]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hyy, hu0', hv0]
  nlinarith [mul_pos hpu hpv]

private theorem PartF1_int {m : Measure (Sph n)} [IsProbabilityMeasure m] {y : Hyperboloid n}
    (h : Bal m y) (q : Sph n) : ∫ ξ, PartF1c y q ξ ∂m = 1 := by
  have hc : Continuous (fun ξ : Sph n => (-lorentzForm (y : Minkowski n) (nul ξ))⁻¹ • nul ξ) :=
    ((((PartF1_form_cont (y : Minkowski n)).comp PartF1_nul_cont).neg).inv₀
      (fun ξ => (PartF1_pos y ξ).ne')).smul PartF1_nul_cont
  have hi : Integrable (fun ξ : Sph n => (-lorentzForm (y : Minkowski n) (nul ξ))⁻¹ • nul ξ) m :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ℓ : Minkowski n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (lorentzForm (nul q))
  have h1 := ℓ.integral_comp_comm hi
  unfold Bal at h
  rw [h] at h1
  have hp := PartF1_pos y q
  have h2 : ∀ ξ, PartF1c y q ξ = -(-lorentzForm (y : Minkowski n) (nul q))⁻¹ *
      ℓ ((-lorentzForm (y : Minkowski n) (nul ξ))⁻¹ • nul ξ) := by
    intro ξ
    have hx := PartF1_pos y ξ
    change _ = _ * lorentzForm (nul q) _
    rw [map_smul, smul_eq_mul, lorentzForm_comm (nul q) (nul ξ)]
    unfold PartF1c
    rw [div_eq_mul_inv, mul_inv]
    ring
  simp_rw [h2]
  rw [integral_const_mul, h1]
  change _ * lorentzForm (nul q) (y : Minkowski n) = 1
  rw [lorentzForm_comm (nul q)]
  field_simp
  exact div_self (by linarith)

private theorem PartF1_E_meas (y : Hyperboloid n) (q : Sph n) :
    MeasurableSet {ξ | 1 / 2 ≤ PartF1c y q ξ} :=
  (isClosed_le continuous_const (PartF1_c_cont y q)).measurableSet

private theorem PartF1_mass {m : Measure (Sph n)} [IsProbabilityMeasure m] {y : Hyperboloid n}
    (h : Bal m y) (q : Sph n) : 1 / 3 ≤ m.real {ξ | 1 / 2 ≤ PartF1c y q ξ} := by
  have hE := PartF1_E_meas y q
  set E := {ξ | 1 / 2 ≤ PartF1c y q ξ} with hEdef
  have hi1 : Integrable (PartF1c y q) m :=
    (PartF1_c_cont y q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun ξ => 1 / 2 + E.indicator (fun _ => (3 / 2 : ℝ)) ξ) m :=
    (integrable_const _).add ((integrable_const _).indicator hE)
  have hle : ∫ ξ, PartF1c y q ξ ∂m ≤ ∫ ξ, (1 / 2 + E.indicator (fun _ => (3 / 2 : ℝ)) ξ) ∂m := by
    refine integral_mono hi1 hi2 fun ξ => ?_
    by_cases hξ : ξ ∈ E
    · simp only [indicator_of_mem hξ]
      linarith [PartF1_le y q ξ]
    · simp only [indicator_of_notMem hξ]
      have : ¬ (1 / 2 ≤ PartF1c y q ξ) := hξ
      linarith
  rw [PartF1_int h q, integral_add (integrable_const _) ((integrable_const _).indicator hE),
    integral_indicator_const _ hE] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartF1_pow {b : G} {q : Sph n} (h : L.ρ b (nul q) = nul q) (i : ℕ) :
    L.ρ (b ^ i) (nul q) = nul q := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, map_mul]; change L.ρ (b ^ i) (L.ρ b (nul q)) = _; rw [h, ih]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartF1_bd_cont (g : G) : Continuous (L.bd g) := by
  have h : Continuous (fun ξ : Sph n => L.ρ g (nul ξ)) := (L.ρ g).continuous.comp PartF1_nul_cont
  exact Continuous.subtype_mk (((continuous_fst.comp h).inv₀ fun ξ => (L.rho_nul_pos g ξ).ne').smul
    (continuous_snd.comp h)) _

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartF1_bd_mul (g h : G) (ξ : Sph n) : L.bd (g * h) ξ = L.bd g (L.bd h ξ) := by
  have h1 := L.rho_nul_pos h ξ
  have h2 := L.rho_nul_pos g (L.bd h ξ)
  have e : L.ρ g (nul (L.bd h ξ)) = (L.ρ h (nul ξ)).1⁻¹ • L.ρ (g * h) (nul ξ) := by
    rw [L.nul_bd, map_smul, map_mul]; rfl
  apply Subtype.ext
  change _ • _ = (L.ρ g (nul (L.bd h ξ))).1⁻¹ • (L.ρ g (nul (L.bd h ξ))).2
  rw [e]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv, inv_inv, smul_smul]
  congr 1
  field_simp

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartF1_point {b : G} {q : Sph n} (hb : L.ρ b (nul q) = nul q) (y : Hyperboloid n)
    (ζ : Sph n) (h1 : 1 / 2 ≤ PartF1c y q ζ) (h2 : 1 / 2 ≤ PartF1c y q (L.bd b ζ)) :
    dist y (L.act b y) ≤ 2 * Real.arcosh (5 / 2) := by
  have hq := PartF1_pos y q
  -- the point `p ζ`
  have key : ∀ ζ : Sph n, 1 / 2 ≤ PartF1c y q ζ → ∃ p : Hyperboloid n,
      (p : Minkowski n) =
      (-lorentzForm (y : Minkowski n) (nul q) / -lorentzForm (nul ζ) (nul q)) • nul ζ +
        (2 * -lorentzForm (y : Minkowski n) (nul q))⁻¹ • nul q ∧ dist y p ≤ Real.arcosh (5 / 2) ∧
        0 < -lorentzForm (nul ζ) (nul q) := by
    intro ζ h
    have hz := PartF1_pos y ζ
    have hzq : 0 < -lorentzForm (nul ζ) (nul q) := by
      unfold PartF1c at h
      rw [le_div_iff₀ (mul_pos hz hq)] at h
      have := mul_pos hz hq
      linarith
    have hq' : lorentzForm (y : Minkowski n) (nul q) ≠ 0 := by intro h0; rw [h0] at hq; simp at hq
    have hzq' : lorentzForm (nul ζ) (nul q) ≠ 0 := by intro h0; rw [h0] at hzq; simp at hzq
    have hc : (PartF1c y q ζ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    set P : Minkowski n :=
      (-lorentzForm (y : Minkowski n) (nul q) / -lorentzForm (nul ζ) (nul q)) • nul ζ +
        (2 * -lorentzForm (y : Minkowski n) (nul q))⁻¹ • nul q with hP
    have hPP : lorentzForm P P = -1 := by
      rw [hP]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, nul_light, lorentzForm_comm (nul q) (nul ζ)]
      field_simp
      ring
    have hP1 : 0 < P.1 := by
      rw [hP]
      simp only [Prod.fst_add, Prod.smul_fst, nul_fst, smul_eq_mul, mul_one]
      positivity
    let P' : Hyperboloid n := ⟨P, hPP, hP1⟩
    refine ⟨P', rfl, ?_, hzq⟩
    rw [Hyperboloid.dist_eq]
    have hyP : -lorentzForm (y : Minkowski n) P = (PartF1c y q ζ)⁻¹ + 1 / 2 := by
      rw [hP]
      simp only [map_add, map_smul, smul_eq_mul]
      unfold PartF1c
      field_simp
      ring
    have h1' := Hyperboloid.lorentzForm_le_neg_one y P'
    change lorentzForm (y : Minkowski n) P ≤ -1 at h1'
    change Real.arcosh (-lorentzForm (y : Minkowski n) P) ≤ _
    rw [Real.arcosh_le_arcosh (by linarith) (by norm_num), hyP]
    linarith
  obtain ⟨p, hp, hpd, hp0⟩ := key ζ h1
  obtain ⟨p', hp', hpd', hp0'⟩ := key _ h2
  have hbp : L.act b p = p' := by
    apply Hyperboloid.ext
    rw [L.coe_act, hp, hp', map_add, map_smul, map_smul, hb, L.nul_bd]
    have ht := L.rho_nul_pos b ζ
    have hf : lorentzForm (L.ρ b (nul ζ)) (nul q) = lorentzForm (nul ζ) (nul q) := by
      conv_lhs => rw [← hb]
      rw [L.form]
    congr 1
    rw [smul_smul]
    congr 1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hf]
    field_simp
  calc dist y (L.act b y) ≤ dist y p' + dist p' (L.act b y) := dist_triangle _ _ _
    _ = dist y p' + dist p y := by rw [← hbp, L.dist_act]
    _ ≤ _ := by rw [dist_comm p y]; linarith

private theorem PartF1_pigeon {ε : ℝ} (hε : 0 < ε) (r : ℝ) : ∃ M : ℕ, ∀ (y : Hyperboloid n)
    (z : ℕ → Hyperboloid n), (∀ j ≤ M, dist y (z j) ≤ r) →
    ∃ j j', j < j' ∧ j' ≤ M ∧ dist (z j) (z j') ≤ ε := by
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.mp
    (Hyperboloid.isCompact_closedBall (Hyperboloid.origin n) r).totallyBounded _ (half_pos hε)
  classical
  lift t to Finset (Hyperboloid n) using htf
  refine ⟨t.card, fun y z hz => ?_⟩
  obtain ⟨e, he⟩ := Hyperboloid.exists_isometryEquiv_apply_eq y (Hyperboloid.origin n)
  have hc : ∀ j : ℕ, j ≤ t.card → ∃ w ∈ t, dist (e (z j)) w < ε / 2 := by
    intro j hj
    have hm : e (z j) ∈ Metric.closedBall (Hyperboloid.origin n) r := by
      rw [Metric.mem_closedBall, ← he, e.dist_eq, dist_comm]; exact hz j hj
    have := ht hm
    simp only [mem_iUnion, Metric.mem_ball] at this
    obtain ⟨w, hw, hw'⟩ := this
    exact ⟨w, hw, hw'⟩
  have : Nonempty (Hyperboloid n) := ⟨y⟩
  choose! w hw hw' using hc
  obtain ⟨a, ha, b, hb, hab, hww⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (t.card + 1)) (t := t) (by simp)
    (f := w) (fun j hj => hw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hd : dist (z a) (z b) ≤ ε := by
    rw [← e.dist_eq]
    have h1 := hw' a ha'
    have h2 := hw' b hb'
    rw [← hww] at h2
    have := dist_triangle_right (e (z a)) (e (z b)) (w a)
    linarith
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, hb', hd⟩
  · exact ⟨b, a, h, ha', by rw [dist_comm]; exact hd⟩

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartF1_recur {m : Measure (Sph n)} [IsProbabilityMeasure m] {E : Set (Sph n)}
    (hE : MeasurableSet E) (hm : 1 / 3 ≤ m.real E) (b : G) (k : ℕ)
    (h : ∀ i ≤ 4 * k, m.real E - 1 / 20 ≤ m.real (L.bd (b ^ i) ⁻¹' E)) :
    ∃ i, 1 ≤ i ∧ i ≤ 4 ∧ ∃ ζ ∈ E, L.bd (b ^ (i * k)) ζ ∈ E := by
  by_contra hcon
  push Not at hcon
  let A : ℕ → Set (Sph n) := fun j => L.bd (b ^ (j * k)) ⁻¹' E
  have hA : ∀ j, MeasurableSet (A j) := fun j => (PartF1_bd_cont L _).measurable hE
  have hd : ∀ i j, i < j → j ≤ 4 → Disjoint (A i) (A j) := by
    intro i j hij hj
    rw [Set.disjoint_left]
    intro ξ h1 h2
    refine hcon (j - i) (by omega) (by omega) (L.bd (b ^ (i * k)) ξ) h1 ?_
    rw [← PartF1_bd_mul, ← pow_add, ← add_mul, Nat.sub_add_cancel hij.le]
    exact h2
  have hs : m.real (⋃ j ∈ Finset.range 5, A j) = ∑ j ∈ Finset.range 5, m.real (A j) := by
    refine measureReal_biUnion_finset ?_ (fun j _ => hA j)
    intro i hi j hj hij
    have hi' : i < 5 := by simpa using hi
    have hj' : j < 5 := by simpa using hj
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact hd i j h' (by omega)
    · exact (hd j i h' (by omega)).symm
  have h1 : m.real (⋃ j ∈ Finset.range 5, A j) ≤ 1 := measureReal_le_one
  have h2 : ∑ j ∈ Finset.range 5, (17 / 60 : ℝ) ≤ ∑ j ∈ Finset.range 5, m.real (A j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j < 5 := by simpa using hj
    have := h (j * k) (Nat.mul_le_mul_right k (by omega))
    change _ ≤ m.real (L.bd (b ^ (j * k)) ⁻¹' E)
    linarith
  rw [← hs] at h2
  have h3 : ∑ j ∈ Finset.range 5, (17 / 60 : ℝ) = 17 / 12 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem F1_thin {ε : ℝ} (hε : 0 < ε) : ∃ I : ℕ, ∃ δ > (0 : ℝ), ∀ (b : G), L.FixNull b →
    ∀ (m : Measure (Sph n)) [IsProbabilityMeasure m] (y : Hyperboloid n), Bal m y →
    (∀ i ≤ I, ∀ E, MeasurableSet E → m.real E - δ ≤ m.real (L.bd (b ^ i) ⁻¹' E)) →
    ∃ i, 1 ≤ i ∧ i ≤ I ∧ dist y (L.act (b ^ i) y) ≤ ε := by
  obtain ⟨M, hM⟩ := PartF1_pigeon (n := n) hε (2 * Real.arcosh (5 / 2))
  refine ⟨4 * 5 ^ M, 1 / 20, by norm_num, ?_⟩
  rintro b ⟨q, hq⟩ m _ y hy h
  have hstep : ∀ j ≤ M, ∃ i, 1 ≤ i ∧ i ≤ 4 ∧
      dist y (L.act (b ^ (i * 5 ^ j)) y) ≤ 2 * Real.arcosh (5 / 2) := by
    intro j hj
    obtain ⟨i, h1, h4, ζ, hζ, hζ'⟩ :=
      PartF1_recur L (PartF1_E_meas y q) (PartF1_mass hy q) b (5 ^ j)
      (fun i hi => h i (hi.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) hj))) _
        (PartF1_E_meas y q))
    exact ⟨i, h1, h4, PartF1_point L (PartF1_pow L hq _) y ζ hζ hζ'⟩
  choose! k hk1 hk4 hkd using hstep
  obtain ⟨j, j', hjj, hj', hd⟩ := hM y (fun j => L.act (b ^ (k j * 5 ^ j)) y) hkd
  have hlt : k j * 5 ^ j < k j' * 5 ^ j' := by
    calc k j * 5 ^ j ≤ 4 * 5 ^ j := Nat.mul_le_mul_right _ (hk4 j (hjj.le.trans hj'))
      _ < 5 ^ (j + 1) := by rw [pow_succ]; have : 0 < 5 ^ j := by positivity
                            omega
      _ ≤ 5 ^ j' := Nat.pow_le_pow_right (by norm_num) hjj
      _ ≤ k j' * 5 ^ j' := Nat.le_mul_of_pos_left _ (hk1 j' hj')
  have hle : k j' * 5 ^ j' ≤ 4 * 5 ^ M :=
    Nat.mul_le_mul (hk4 j' hj') (Nat.pow_le_pow_right (by norm_num) hj')
  refine ⟨k j' * 5 ^ j' - k j * 5 ^ j, by omega, by omega, ?_⟩
  have e : b ^ (k j' * 5 ^ j') = b ^ (k j * 5 ^ j) * b ^ (k j' * 5 ^ j' - k j * 5 ^ j) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le]
  simp only [e, L.act_mul, L.dist_act] at hd
  exact hd

end Mostow

end PartF1

noncomputable section PartF2

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow

private theorem PartF2_origin {n : ℕ} (h : Hyperboloid n → Hyperboloid n)
    (hc : Continuous h) (R : ℝ)
    (hR : ∀ x : Hyperboloid n, R ≤ dist x (Hyperboloid.origin n) →
      ¬ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        ((Hyperboloid.origin n : Hyperboloid n) : Minkowski n) =
        a • (x : Minkowski n) + b • (h x : Minkowski n)) :
    ∃ x, h x = Hyperboloid.origin n := by
  by_contra hne
  push Not at hne
  set S : ℝ := max R 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  set R' : ℝ := Real.sinh S with hR'
  have hR'0 : 0 < R' := Real.sinh_pos_iff.mpr (by linarith)
  have hv0 : ∀ x, (h x : Minkowski n).2 ≠ 0 := by
    intro x hx
    refine hne x (Hyperboloid.ext ?_)
    rw [Hyperboloid.coe_origin]
    refine Prod.ext ?_ hx
    rw [Hyperboloid.fst_eq, hx]; simp
  have hcs : Continuous (fun u : EuclideanSpace ℝ (Fin n) => Hyperboloid.ofSpace u) :=
    (Hyperboloid.spaceHomeomorph n).symm.continuous
  have hcv : Continuous (fun u : EuclideanSpace ℝ (Fin n) =>
      (h (Hyperboloid.ofSpace u) : Minkowski n).2) :=
    continuous_snd.comp (Hyperboloid.continuous_coe.comp (hc.comp hcs))
  have hφ : Continuous (fun u : EuclideanSpace ℝ (Fin n) =>
      (-(R' / ‖(h (Hyperboloid.ofSpace u) : Minkowski n).2‖)) •
        (h (Hyperboloid.ofSpace u) : Minkowski n).2) :=
    ((continuous_const.div hcv.norm (fun u => norm_ne_zero_iff.mpr (hv0 _))).neg).smul hcv
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(-(R' / ‖(h (Hyperboloid.ofSpace u) : Minkowski n).2‖)) •
        (h (Hyperboloid.ofSpace u) : Minkowski n).2‖ = R' := by
    intro u
    have := norm_ne_zero_iff.mpr (hv0 (Hyperboloid.ofSpace u))
    rw [norm_smul, norm_neg, norm_div, norm_norm, Real.norm_eq_abs, abs_of_pos hR'0]
    field_simp
  obtain ⟨u, -, hu⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R') (convex_closedBall _ _)
    ⟨0, by simp [hR'0.le]⟩ hφ.continuousOn
    (fun u _ => by rw [mem_closedBall_zero_iff]; exact (hnorm u).le)
  have hun : ‖u‖ = R' := by
    have h2 := hnorm u
    rwa [show _ = u from hu] at h2
  set x : Hyperboloid n := Hyperboloid.ofSpace u with hx
  have hx2 : (x : Minkowski n).2 = u := by rw [hx, Hyperboloid.coe_ofSpace]
  set v := (h x : Minkowski n).2 with hv
  set c : ℝ := R' / ‖v‖ with hcdef
  have hc0 : 0 < c := div_pos hR'0 (norm_pos_iff.mpr (hv0 x))
  have hu' : (-c) • v = u := hu
  have hd : dist x (Hyperboloid.origin n) = S := by
    rw [dist_comm]
    apply Real.sinh_injective
    rw [Hyperboloid.sinh_dist_origin, hx2, hun]
  refine hR x (by rw [hd]; exact le_max_left _ _) ?_
  have hx1 : 0 < (x : Minkowski n).1 := x.fst_pos
  have hh1 : 0 < (h x : Minkowski n).1 := (h x).fst_pos
  have hden : 0 < (x : Minkowski n).1 + c * (h x : Minkowski n).1 := by positivity
  refine ⟨((x : Minkowski n).1 + c * (h x : Minkowski n).1)⁻¹,
    ((x : Minkowski n).1 + c * (h x : Minkowski n).1)⁻¹ * c, by positivity, by positivity, ?_⟩
  rw [Hyperboloid.coe_origin]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
  · simp only [Prod.snd_add, Prod.smul_snd]
    rw [hx2, ← hu', ← hv]
    module

private theorem F2_onto {n : ℕ} (h : Hyperboloid n → Hyperboloid n) (hc : Continuous h)
    (p : Hyperboloid n) (R : ℝ)
    (hR : ∀ x : Hyperboloid n, R ≤ dist x p →
      ¬ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (p : Minkowski n) =
      a • (x : Minkowski n) + b • (h x : Minkowski n)) :
    ∃ x, h x = p := by
  obtain ⟨g, hg, hgp⟩ :=
    Hyperboloid.exists_mem_positiveLorentzGroup_apply_eq p (Hyperboloid.origin n)
  have hgP : IsPositiveLorentzMap g := hg
  let e : Hyperboloid n ≃ᵢ Hyperboloid n := Hyperboloid.restrictIsometryEquiv hgP
  have he : ∀ x : Hyperboloid n, (e x : Minkowski n) = g (x : Minkowski n) := fun x => rfl
  have hep : e p = Hyperboloid.origin n := Hyperboloid.ext (by rw [he, hgp])
  obtain ⟨x, hx⟩ := PartF2_origin (fun x => e (h (e.symm x)))
    (e.continuous.comp (hc.comp e.symm.continuous)) R (by
      rintro x hx ⟨a, b, ha, hb, hab⟩
      have hd : dist (e.symm x) p = dist x (Hyperboloid.origin n) := by
        rw [← e.dist_eq, e.apply_symm_apply, hep]
      refine hR (e.symm x) (by rw [hd]; exact hx) ⟨a, b, ha, hb, g.injective ?_⟩
      rw [map_add, map_smul, map_smul, ← he, ← he, ← he, hep, e.apply_symm_apply]
      exact hab)
  exact ⟨e.symm x, e.injective (by rw [hep]; exact hx)⟩

end Mostow

end PartF2

noncomputable section PartF3

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem partF3_future_norm {v : Minkowski n} (h : IsFutureTimelike v) : ‖v‖ ≤ v.1 := by
  have h1 := (isFutureTimelike_iff v).mp h
  have h2 : 0 ≤ v.1 := (norm_nonneg _).trans h1.le
  exact norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs, abs_of_nonneg h2], h1.le⟩

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_norm_le (g : G) :
    ‖L.ρ g‖ ≤ 13 * Real.cosh (dist (Hyperboloid.origin n) (L.act g (Hyperboloid.origin n))) := by
  rw [Hyperboloid.cosh_dist_origin, L.coe_act]
  set o : Minkowski n := (Hyperboloid.origin n : Minkowski n) with ho
  have ho1 : o = (1, 0) := Hyperboloid.coe_origin
  have hof : IsFutureTimelike o := (Hyperboloid.origin n).isFutureTimelike
  have ha : IsFutureTimelike (L.ρ g o) := (L.pos g).2 _ hof
  have han := partF3_future_norm ha
  have ha0 : 0 ≤ (L.ρ g o).1 := (norm_nonneg _).trans han
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv1 : |v.1| ≤ ‖v‖ := by simpa using norm_fst_le v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  obtain ⟨hl, hu⟩ := abs_le.mp hv1
  have hy : IsFutureTimelike (v + (3 * ‖v‖) • o) := by
    rw [isFutureTimelike_iff, ho1]; simp; linarith
  have hz : IsFutureTimelike ((10 * ‖v‖) • o - (v + (3 * ‖v‖) • o)) := by
    rw [isFutureTimelike_iff, ho1]; simp; linarith
  have hy' := (L.pos g).2 _ hy
  have hz' := (L.pos g).2 _ hz
  have hyn := partF3_future_norm hy'
  have hz1 : 0 < (L.ρ g ((10 * ‖v‖) • o - (v + (3 * ‖v‖) • o))).1 :=
    (norm_nonneg _).trans_lt ((isFutureTimelike_iff _).mp hz')
  have hz2 : (L.ρ g (v + (3 * ‖v‖) • o)).1 ≤ (10 * ‖v‖) * (L.ρ g o).1 := by
    rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at hz1
    linarith
  have he : L.ρ g v = L.ρ g (v + (3 * ‖v‖) • o) - (3 * ‖v‖) • L.ρ g o := by
    rw [map_add, map_smul]; abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * ‖v‖)]
  have := mul_le_mul_of_nonneg_left han (by positivity : 0 ≤ 3 * ‖v‖)
  nlinarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_para_dist {u : G} {q : Sph n} {c : ℝ} (h : L.Para u q c) (k : ℕ)
    (z : Hyperboloid n) : Real.cosh (dist z (L.act (u ^ k) z)) =
      1 + (k : ℝ) ^ 2 * c * (lorentzForm (z : Minkowski n) (nul q)) ^ 2 := by
  rw [Hyperboloid.cosh_dist, L.coe_act]
  exact C0_pow L h k z

private theorem partF3_nul_neg (z : Hyperboloid n) (q : Sph n) :
    lorentzForm (z : Minkowski n) (nul q) < 0 := by
  have h1 := (isFutureTimelike_iff _).mp z.isFutureTimelike
  have h2 : ‖(q : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have h3 := real_inner_le_norm (z : Minkowski n).2 (q : EuclideanSpace ℝ (Fin n))
  rw [h2, mul_one] at h3
  rw [lorentzForm_apply, nul_fst, nul_snd]
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_pow_fix {u : G} {q : Sph n} (h : L.ρ u (nul q) = nul q) (k : ℕ) :
    L.ρ (u ^ k) (nul q) = nul q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, map_mul, mul_apply_eq_comp, h, ih]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_para_pow {u : G} {q : Sph n} {c : ℝ} (h : L.Para u q c) {k : ℕ}
    (hk : 1 ≤ k) : L.Para (u ^ k) q ((k : ℝ) ^ 2 * c) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact ⟨mul_pos (by positivity) h.1, partF3_pow_fix L h.2.1 k, C0_pow L h k⟩

private theorem partF3_finmin {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℝ)
    (hf : ∀ a ∈ S, 0 < f a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, δ ≤ f a := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨a, ha, hm⟩ := hS.exists_minimalFor f S h
    refine ⟨f a, hf a ha, fun b hb => ?_⟩
    rcases le_total (f a) (f b) with h1 | h1
    · exact h1
    · exact hm hb h1

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem partF3_lower {Γ : Subgroup G} (hΓ : IsDiscrete (Γ : Set G)) (p : Hyperboloid n) :
    ∃ e : ℝ, 0 < e ∧ ∀ a ∈ Γ, ∀ q c, L.Para a q c → e < dist p (L.act a p) := by
  have hd : DiscreteTopology Γ := hΓ.to_subtype
  have hcl : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  set o := Hyperboloid.origin n
  have hfin : ({a : G | dist p (L.act a p) ≤ 1} ∩ (Γ : Set G)).Finite := by
    have hC := L.proper (13 * Real.cosh (dist o p + 1 + dist p o))
    refine ((hC.inter_right hcl).finite (hΓ.mono inter_subset_right)).subset ?_
    rintro a ⟨ha, haΓ⟩
    refine ⟨(partF3_norm_le L a).trans ?_, haΓ⟩
    have h1 : dist o (L.act a o) ≤ dist o p + 1 + dist p o := by
      have h2 := dist_triangle4 o p (L.act a p) (L.act a o)
      rw [L.dist_act] at h2
      have h3 : dist p (L.act a p) ≤ 1 := ha
      linarith
    have h4 : Real.cosh (dist o (L.act a o)) ≤ Real.cosh (dist o p + 1 + dist p o) :=
      Real.cosh_le_cosh.mpr
        (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (dist_nonneg.trans h1)])
    linarith
  obtain ⟨δ, hδ, hδ'⟩ := partF3_finmin
    (S := {a : G | (dist p (L.act a p) ≤ 1 ∧ a ∈ Γ) ∧ ∃ q c, L.Para a q c})
    (hfin.subset fun a ha => ha.1) (fun a => dist p (L.act a p)) (by
      rintro a ⟨-, q, c, hp⟩
      have h1 := partF3_para_dist L hp 1 p
      rw [pow_one] at h1
      have h2 := partF3_nul_neg p q
      have h3 : 0 < ((1 : ℕ) : ℝ) ^ 2 * c * (lorentzForm (p : Minkowski n) (nul q)) ^ 2 :=
        mul_pos (mul_pos (by norm_num) hp.1) (sq_pos_iff.mpr h2.ne)
      by_contra hcon
      have h4 : dist p (L.act a p) = 0 := le_antisymm (not_lt.mp hcon) dist_nonneg
      rw [h4, Real.cosh_zero] at h1
      linarith)
  refine ⟨min δ 1 / 2, by positivity, fun a ha q c hp => ?_⟩
  have hm : 0 < min δ 1 := by positivity
  by_cases h1 : dist p (L.act a p) ≤ 1
  · have := hδ' a ⟨⟨h1, ha⟩, q, c, hp⟩
    have := min_le_left δ 1
    linarith
  · have := min_le_right δ 1
    linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_pow_dist (g : G) (x : Hyperboloid n) (k : ℕ) :
    dist x (L.act (g ^ k) x) ≤ k * dist x (L.act g x) := by
  induction k with
  | zero => simp [L.act_one]
  | succ k ih =>
    have h := dist_triangle x (L.act (g ^ k) x) (L.act (g ^ (k + 1)) x)
    rw [pow_succ, L.act_mul, L.dist_act] at h
    push_cast
    rw [pow_succ, L.act_mul]
    linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_meas_bd (g : G) : Measurable (L.bd g) := by
  refine Continuous.measurable ?_
  have hn : Continuous (nul : Sph n → Minkowski n) := by unfold nul; fun_prop
  have h1 : Continuous fun ξ : Sph n => L.ρ g (nul ξ) := (L.ρ g).continuous.comp hn
  refine Continuous.subtype_mk ?_ _
  exact (h1.fst.inv₀ fun ξ => (L.rho_nul_pos g ξ).ne').smul h1.snd

private theorem partF3_small (s : ℝ) (I : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e > (0 : ℝ), Real.exp (s * (I * e)) - 1 ≤ δ := by
  have hc : Tendsto (fun e : ℝ => Real.exp (s * (I * e)) - 1) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun e : ℝ => Real.exp (s * (I * e)) - 1 := by fun_prop
    have h2 := this.tendsto 0
    simp only [mul_zero, Real.exp_zero, sub_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨e, he, he'⟩ := ((hc.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  exact ⟨e, he', he.le⟩

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_step {Γ Λ : Subgroup G} (f : Γ ≃* Λ) {s : ℝ} (hs : 0 < s)
    {σ : Hyperboloid n → Measure (Sph n)} (hσ : Adm L f s σ) {F : Hyperboloid n → Hyperboloid n}
    (hF : ∀ x, Bal (σ x) (F x)) {I : ℕ} {δ ε d : ℝ}
    (hI : ∀ (b : G), L.FixNull b →
      ∀ (m : Measure (Sph n)) [IsProbabilityMeasure m] (y : Hyperboloid n), Bal m y →
      (∀ i ≤ I, ∀ E, MeasurableSet E → m.real E - δ ≤ m.real (L.bd (b ^ i) ⁻¹' E)) →
      ∃ i, 1 ≤ i ∧ i ≤ I ∧ dist y (L.act (b ^ i) y) ≤ ε)
    (hd : Real.exp (s * (I * d)) - 1 ≤ δ) (u : Γ) (x : Hyperboloid n)
    (hu : L.FixNull (f u : G)) (hx : dist x (L.act (u : G) x) ≤ d) :
    ∃ i, 1 ≤ i ∧ i ≤ I ∧ dist (F x) (L.act ((f u : G) ^ i) (F x)) ≤ ε := by
  have := hσ.prob x
  refine hI _ hu (σ x) (F x) (hF x) fun i hi E hE => ?_
  set x' := L.act ((u ^ i : Γ) : G) x with hx'
  have := hσ.prob x'
  have h1 : σ x' = (σ x).map (L.bd ((f u : G) ^ i)) := by
    rw [hx', hσ.equi, map_pow, Subgroup.coe_pow]
  have h2 : (σ x).real (L.bd ((f u : G) ^ i) ⁻¹' E) = (σ x').real E := by
    rw [h1, map_measureReal_apply (partF3_meas_bd L _) hE]
  rw [h2]
  have h3 : dist x' x ≤ I * d := by
    rw [dist_comm, hx', Subgroup.coe_pow]
    refine (partF3_pow_dist L _ _ _).trans ?_
    exact mul_le_mul (by exact_mod_cast hi) hx dist_nonneg (by positivity)
  have h4 := hσ.harn x' x E
  have h5 : (σ x).real E ≤ Real.exp (s * dist x' x) * (σ x').real E := by
    have h6 := ENNReal.toReal_mono (by finiteness) h4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h6
  have h7 : Real.exp (s * dist x' x) ≤ Real.exp (s * (I * d)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h3 hs.le)
  have h8 : (σ x').real E ≤ 1 := measureReal_le_one
  have h9 : 0 ≤ (σ x').real E := measureReal_nonneg
  have h10 : 1 ≤ Real.exp (s * (I * d)) :=
    Real.one_le_exp (mul_nonneg hs.le (dist_nonneg.trans h3))
  nlinarith [mul_le_mul_of_nonneg_right h7 h9, mul_nonneg (sub_nonneg.mpr h10) (sub_nonneg.mpr h8)]

private theorem partF3_seg {x y p : Hyperboloid n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (p : Minkowski n) = a • (x : Minkowski n) + b • (y : Minkowski n)) :
    a + b ≤ 1 ∧ dist x p ≤ dist x y := by
  have hx := x.lorentzForm_self_eq_neg_one
  have hy := y.lorentzForm_self_eq_neg_one
  have hp := p.lorentzForm_self_eq_neg_one
  have hxy := Hyperboloid.lorentzForm_le_neg_one x y
  have hyx := lorentzForm_comm (y : Minkowski n) x
  have h1 : a + b ≤ 1 := by
    rw [h] at hp
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx, hy,
      hyx] at hp
    have := mul_nonneg ha hb
    nlinarith
  refine ⟨h1, ?_⟩
  have h2 : Real.cosh (dist x p) ≤ Real.cosh (dist x y) := by
    rw [Hyperboloid.cosh_dist, Hyperboloid.cosh_dist, h]
    simp only [map_add, map_smul, smul_eq_mul, hx]
    nlinarith
  have h3 := Real.cosh_le_cosh.mp h2
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h3

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_trans (x : Hyperboloid n) : ∃ g : G, x = L.act g (Hyperboloid.origin n) := by
  obtain ⟨g, hg, hgx⟩ := Hyperboloid.exists_mem_positiveLorentzGroup_apply_eq
    (Hyperboloid.origin n) x
  obtain ⟨g', hg'⟩ := L.surj g hg
  refine ⟨g', Hyperboloid.ext ?_⟩
  rw [L.coe_act, hg', hgx]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partF3_cont_act (x : Hyperboloid n) : Continuous fun g : G => L.act g x := by
  rw [Hyperboloid.isEmbedding_coe.continuous_iff]
  exact L.cont.clm_apply continuous_const

private theorem F3_surj (hn : 3 ≤ n) {Γ Λ : Subgroup G} {D D' : Set G} (h : Lat μ Γ D)
    (h' : Lat μ Λ D')
    (f : Γ ≃* Λ) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {σ σ' : Hyperboloid n → Measure (Sph n)}
    (hσ : Adm L f s σ) (hσ' : Adm L f.symm s' σ') {F F' : Hyperboloid n → Hyperboloid n}
    (hF : ∀ x, Bal (σ x) (F x)) (hF' : ∀ x, Bal (σ' x) (F' x)) (hFc : Continuous F)
    (hFc' : Continuous F')
    (hFe : ∀ (γ : Γ) x, F (L.act γ x) = L.act (f γ) (F x))
    (hFe' : ∀ (γ : Λ) x, F' (L.act γ x) = L.act (f.symm γ) (F' x)) : Function.Surjective F' := by
  intro p
  obtain ⟨e2, he2, hlow⟩ := partF3_lower L h.disc p
  obtain ⟨I', δ', hδ', hI'⟩ := F1_thin L he2
  obtain ⟨e1, he1, hle1⟩ := partF3_small s' I' hδ'
  obtain ⟨I, δ, hδ, hI⟩ := F1_thin L he1
  obtain ⟨e0, he0, hle0⟩ := partF3_small s I hδ
  have hII : (0 : ℝ) < I * I' + 1 := by positivity
  have he : 0 < min e0 (e2 / (I * I' + 1)) := lt_min he0 (div_pos he2 hII)
  obtain ⟨K, hK, hcusp⟩ := C7_cusp μ L hn h h'.disc f he
  set o := Hyperboloid.origin n
  have hHc : Continuous fun x => F' (F x) := hFc'.comp hFc
  have hKc : Continuous fun k : G => dist (L.act k o) (F' (F (L.act k o))) :=
    (partF3_cont_act L o).dist (hHc.comp (partF3_cont_act L o))
  obtain ⟨C, hC⟩ := hK.bddAbove_image hKc.continuousOn
  obtain ⟨x, hx⟩ := F2_onto (fun x => F' (F x)) hHc p (C + 1) (by
    rintro x hxp ⟨a, b, ha, hb, hab⟩
    obtain ⟨hab1, hseg⟩ := partF3_seg ha hb hab
    obtain ⟨g, rfl⟩ := partF3_trans L x
    rcases hcusp g with ⟨γ, hγ, hk⟩ | ⟨u, q, c, hP, hfix, hd⟩
    · have hC1 := hC ⟨_, hk, rfl⟩
      have h1 : L.act g o = L.act ((⟨γ, hγ⟩ : Γ) : G) (L.act (γ⁻¹ * g) o) := by
        rw [← L.act_mul]; congr 1; group
      have h2 : dist (L.act g o) (F' (F (L.act g o))) =
          dist (L.act (γ⁻¹ * g) o) (F' (F (L.act (γ⁻¹ * g) o))) := by
        rw [h1, hFe, hFe', MulEquiv.symm_apply_apply, L.dist_act]
      have hC2 : dist (L.act (γ⁻¹ * g) o) (F' (F (L.act (γ⁻¹ * g) o))) ≤ C := hC1
      linarith
    · rw [L.act_mul] at hd
      set x := L.act g o with hxdef
      have hd0 : dist x (L.act (u : G) x) ≤ e0 := hd.trans (min_le_left _ _)
      obtain ⟨i, hi1, hiI, hdi⟩ := partF3_step L f hs hσ hF hI hle0 u x hfix hd0
      have hfs : f.symm ((f u) ^ i) = u ^ i := by rw [map_pow, MulEquiv.symm_apply_apply]
      obtain ⟨j, hj1, hjI, hdj⟩ := partF3_step L f.symm hs' hσ' hF' hI' hle1 ((f u) ^ i) (F x)
        (by rw [hfs, Subgroup.coe_pow]; exact ⟨q, partF3_pow_fix L hP.2.1 i⟩)
        (by rw [Subgroup.coe_pow]; exact hdi)
      rw [hfs, Subgroup.coe_pow, ← pow_mul] at hdj
      have hk1 : 1 ≤ i * j := Nat.mul_pos hi1 hj1
      have hdx : dist x (L.act ((u : G) ^ (i * j)) x) ≤ e2 := by
        refine (partF3_pow_dist L _ _ _).trans ?_
        have h1 : ((i * j : ℕ) : ℝ) ≤ I * I' + 1 := by
          have : i * j ≤ I * I' := Nat.mul_le_mul hiI hjI
          have : ((i * j : ℕ) : ℝ) ≤ ((I * I' : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this ⊢
          linarith
        have h2 : dist x (L.act (u : G) x) ≤ e2 / (I * I' + 1) := hd.trans (min_le_right _ _)
        refine (mul_le_mul h1 h2 dist_nonneg hII.le).trans ?_
        rw [mul_div_cancel₀ _ hII.ne']
      have hdp := hlow _ (Γ.pow_mem u.2 (i * j)) q _ (partF3_para_pow L hP hk1)
      have hmono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → Real.cosh s ≤ Real.cosh t := fun h1 h2 =>
        Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)])
      have c1 := hmono dist_nonneg hdx
      have c2 := hmono dist_nonneg hdj
      have c3 : Real.cosh e2 < Real.cosh (dist p (L.act ((u : G) ^ (i * j)) p)) :=
        Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos he2, abs_of_nonneg dist_nonneg])
      rw [partF3_para_dist L hP] at c1 c2 c3
      have hc : 0 < ((i * j : ℕ) : ℝ) ^ 2 * c := (partF3_para_pow L hP hk1).1
      have n1 := partF3_nul_neg x q
      have n2 := partF3_nul_neg (F' (F x)) q
      have n3 := partF3_nul_neg p q
      have hpq : lorentzForm (p : Minkowski n) (nul q) =
          a * lorentzForm (x : Minkowski n) (nul q) +
            b * lorentzForm (F' (F x) : Minkowski n) (nul q) := by
        rw [hab]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
      have l1 := lt_of_mul_lt_mul_left (by linarith : _ * lorentzForm (x : Minkowski n) (nul q) ^ 2
        < _ * lorentzForm (p : Minkowski n) (nul q) ^ 2) hc.le
      have l2 := lt_of_mul_lt_mul_left (by linarith :
        _ * lorentzForm (F' (F x) : Minkowski n) (nul q) ^ 2
        < _ * lorentzForm (p : Minkowski n) (nul q) ^ 2) hc.le
      have m1 := (sq_lt_sq.mp l1)
      have m2 := (sq_lt_sq.mp l2)
      rw [abs_of_neg n1, abs_of_neg n3] at m1
      rw [abs_of_neg n2, abs_of_neg n3] at m2
      have m3 := max_lt m1 m2
      have m4 := mul_le_mul_of_nonneg_left (le_max_left (-lorentzForm (x : Minkowski n) (nul q))
        (-lorentzForm (F' (F x) : Minkowski n) (nul q))) ha
      have m5 := mul_le_mul_of_nonneg_left (le_max_right (-lorentzForm (x : Minkowski n) (nul q))
        (-lorentzForm (F' (F x) : Minkowski n) (nul q))) hb
      have m6 := (neg_pos.mpr n1).le.trans (le_max_left (-lorentzForm (x : Minkowski n) (nul q))
        (-lorentzForm (F' (F x) : Minkowski n) (nul q)))
      have m7 := mul_le_mul_of_nonneg_right hab1 m6
      linarith)
  exact ⟨F x, hx⟩

end Mostow

end PartF3

noncomputable section PartG

set_option maxSynthPendingDepth 3
open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
open scoped Pointwise
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private instance G_haar : (volume : Measure (Minkowski n)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! geometry -/
omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem G_abs_det (g : G) : |(L.ρ g).det| = 1 := by
  let T : Minkowski n →ₗ[ℝ] Minkowski n := (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n)
  let e := coordEquiv n
  let A := LinearMap.toMatrix' ((e : Minkowski n →ₗ[ℝ] (Fin (n + 1) → ℝ)) ∘ₗ T ∘ₗ
    (e.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] Minkowski n))
  have hA : matrixToLin A = T := by
    apply LinearMap.ext
    intro x
    apply (coordEquiv n).injective
    rw [coordEquiv_matrixToLin, LinearMap.toMatrix'_mulVec]
    simp [e]
  have hL : IsLorentzMap (matrixToLin A) := by rw [hA]; exact (L.pos g).1
  have hd : A.det = (L.ρ g).det := by
    simp only [A]
    rw [LinearMap.det_toMatrix', LinearMap.det_conj]
  rw [← hd]
  rcases det_eq_one_or_neg_one_of_isLorentzMap hL with h | h <;> rw [h] <;> norm_num

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem G_norm (g : G) :
    ‖L.ρ g‖ ≤ 12 * (L.act g (Hyperboloid.origin n) : Minkowski n).1 := by
  have hpos := Hyperboloid.fst_pos (L.act g (Hyperboloid.origin n))
  have key : ∀ w : Minkowski n, ‖w‖ < 1 / 2 →
      ‖L.ρ g w‖ ≤ 3 * (L.act g (Hyperboloid.origin n) : Minkowski n).1 := by
    intro w hw
    have h1 : |w.1| < 1 / 2 := lt_of_le_of_lt (norm_fst_le w) hw
    have h2 : ‖w.2‖ < 1 / 2 := lt_of_le_of_lt (norm_snd_le w) hw
    have h1' := abs_lt.mp h1
    have hp : IsFutureTimelike (((1, 0) : Minkowski n) + w) := by
      rw [isFutureTimelike_iff]; simp; linarith
    have hm : IsFutureTimelike (((1, 0) : Minkowski n) - w) := by
      rw [isFutureTimelike_iff]; simp; linarith
    have hp' := (isFutureTimelike_iff _).mp ((L.pos g).2 _ hp)
    have hm' := (isFutureTimelike_iff _).mp ((L.pos g).2 _ hm)
    rw [map_add] at hp'
    rw [map_sub] at hm'
    rw [LM.coe_act, Hyperboloid.coe_origin] at hpos ⊢
    have ho := Hyperboloid.norm_snd_le_fst (L.act g (Hyperboloid.origin n))
    rw [LM.coe_act, Hyperboloid.coe_origin] at ho
    set a := L.ρ g ((1, 0) : Minkowski n)
    set b := L.ρ g w
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hp' hm'
    have e1 := norm_nonneg (a.2 + b.2)
    have e2 := norm_nonneg (a.2 - b.2)
    have hb1 : |b.1| ≤ a.1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb2 : ‖b.2‖ ≤ ‖a.2 + b.2‖ + ‖a.2‖ := by
      calc ‖b.2‖ = ‖(a.2 + b.2) - a.2‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hb1' := (abs_le.mp hb1).2
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; linarith
    · linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h := key ((4 * ‖v‖)⁻¹ • v) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp; norm_num)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  have h2 : ‖L.ρ g v‖ = (4 * ‖v‖) * ((4 * ‖v‖)⁻¹ * ‖L.ρ g v‖) := by field_simp
  rw [h2]
  nlinarith

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem G_min {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) (x p : Hyperboloid n) :
    ∃ γ0 ∈ Γ, ∀ γ ∈ Γ, lorentzForm (x : Minkowski n) (L.ρ γ p) ≤
    lorentzForm (x : Minkowski n) (L.ρ γ0 p) := by
  let o := Hyperboloid.origin n
  let M := dist o x + dist x p + dist p o
  let S : Set G :=
    {γ | γ ∈ Γ ∧ lorentzForm (x : Minkowski n) p ≤ lorentzForm (x : Minkowski n) (L.ρ γ p)}
  have hS : S.Finite := by
    have hK := L.proper (12 * Real.cosh M)
    have hcl : IsClosed (Γ : Set G) := Γ.isClosed_of_isDiscrete h
    have hf := (hK.inter_right hcl).finite (h.mono inter_subset_right)
    refine hf.subset ?_
    rintro γ ⟨hγ, hle⟩
    refine ⟨?_, hγ⟩
    refine (G_norm L γ).trans ?_
    rw [← Hyperboloid.cosh_dist_origin]
    have h1 : dist x (L.act γ p) ≤ dist x p := by
      have := (Real.cosh_le_cosh (x := dist x (L.act γ p)) (y := dist x p)).mp (by
        rw [Hyperboloid.cosh_dist, Hyperboloid.cosh_dist, LM.coe_act]; linarith)
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at this
    have h2 : dist o (L.act γ o) ≤ M := by
      have a1 := dist_triangle o x (L.act γ o)
      have a2 := dist_triangle x (L.act γ p) (L.act γ o)
      rw [L.dist_act] at a2
      simp only [M]; linarith
    have h3 : Real.cosh (dist o (L.act γ o)) ≤ Real.cosh M := by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg]
      exact h2.trans (le_abs_self M)
    linarith
  have h1S : (1 : G) ∈ S := ⟨Γ.one_mem, by simp⟩
  obtain ⟨γ0, hγ0, hmax⟩ :=
    Set.exists_max_image S (fun γ => lorentzForm (x : Minkowski n) (L.ρ γ p)) hS ⟨1, h1S⟩
  refine ⟨γ0, hγ0.1, fun γ hγ => ?_⟩
  by_cases hc : γ ∈ S
  · exact hmax γ hc
  · have : ¬ lorentzForm (x : Minkowski n) p ≤ lorentzForm (x : Minkowski n) (L.ρ γ p) :=
      fun h' => hc ⟨hγ, h'⟩
    have := hγ0.2
    linarith

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup G] in
private theorem G_point {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) :
    ∃ p : Hyperboloid n, ∀ γ ∈ Γ, γ ≠ 1 → L.ρ γ p ≠ p := by
  have hdt : DiscreteTopology Γ := isDiscrete_iff_discreteTopology.mp h
  have hct : Countable Γ := by
    exact (TopologicalSpace.separableSpace_iff_countable (α := Γ)).mp inferInstance
  let W : Γ → Submodule ℝ (Minkowski n) := fun γ =>
    LinearMap.ker ((L.ρ γ - 1 : Minkowski n →L[ℝ] Minkowski n) : Minkowski n →ₗ[ℝ] Minkowski n)
  have hW : ∀ γ : Γ, γ ≠ 1 → volume (W γ : Set (Minkowski n)) = 0 := by
    intro γ hγ
    apply Measure.addHaar_submodule
    intro htop
    apply hγ
    apply Subtype.ext
    apply L.inj
    rw [Subgroup.coe_one, map_one]
    have := LinearMap.ker_eq_top.mp htop
    apply ContinuousLinearMap.ext
    intro v
    have h3 := LinearMap.congr_fun this v
    simpa [sub_eq_zero] using h3
  have hU : volume (⋃ γ : {γ : Γ // γ ≠ 1}, (W γ : Set (Minkowski n))) = 0 :=
    measure_iUnion_null fun γ => hW γ γ.2
  have hC : volume (Cone n) ≠ 0 :=
    ((isOpen_setOf_isFutureTimelike n).measure_pos volume
      ⟨(1, 0), by simp [isFutureTimelike_iff]⟩).ne'
  have hne : ¬ Cone n ⊆ ⋃ γ : {γ : Γ // γ ≠ 1}, (W γ : Set (Minkowski n)) := fun hs =>
    hC (measure_mono_null hs hU)
  obtain ⟨y, hy, hyn⟩ := Set.not_subset.mp hne
  refine ⟨nrm y hy, fun γ hγ h1 hfix => hyn ?_⟩
  refine mem_iUnion.mpr ⟨⟨⟨γ, hγ⟩, fun h => h1 (congrArg Subtype.val h)⟩, ?_⟩
  have hpos := inv_pos.mpr (IsTimelike.timeNorm_pos hy.1)
  change L.ρ γ ((timeNorm y)⁻¹ • y) = (timeNorm y)⁻¹ • y at hfix
  rw [map_smul] at hfix
  have h5 := smul_right_injective (Minkowski n) hpos.ne' hfix
  change (L.ρ γ - 1) y = 0
  simp [h5]

/-! hat -/
private theorem G_timeNorm (x : Hyperboloid n) : timeNorm (x : Minkowski n) = 1 := by
  rw [timeNorm, Hyperboloid.lorentzForm_self_eq_neg_one]; simp

private theorem G_timeNorm_smul (y : Minkowski n) {t : ℝ} (ht : 0 < t) :
    timeNorm (t • y) = t * timeNorm y := by
  rw [timeNorm, timeNorm]
  have : -lorentzForm (t • y) (t • y) = t ^ 2 * -lorentzForm y y := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

private theorem G_hat_smul (F : Hyperboloid n → Hyperboloid n) (x : Hyperboloid n) {t : ℝ}
    (ht : 0 < t) :
    hat F (t • (x : Minkowski n)) = t • (F x : Minkowski n) := by
  have hx : IsFutureTimelike (t • (x : Minkowski n)) := (Hyperboloid.isFutureTimelike x).smul ht
  rw [hat, dite_eq_left hx, G_timeNorm_smul _ ht, G_timeNorm, mul_one]
  congr 3
  apply Hyperboloid.ext
  change (timeNorm (t • (x : Minkowski n)))⁻¹ • t • (x : Minkowski n) = x
  rw [G_timeNorm_smul _ ht, G_timeNorm, mul_one, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

private theorem G_eq_smul {y : Minkowski n} (hy : y ∈ Cone n) :
    y = timeNorm y • (nrm y hy : Minkowski n) := by
  change y = timeNorm y • (timeNorm y)⁻¹ • y
  rw [smul_smul, mul_inv_cancel₀ (IsTimelike.timeNorm_pos hy.1).ne', one_smul]

private def GJ (F : Hyperboloid n → Hyperboloid n) (y : Minkowski n) : ENNReal :=
  ENNReal.ofReal |(fderiv ℝ (hat F) y).det|

private theorem GJ_meas (F : Hyperboloid n → Hyperboloid n) : Measurable (GJ F) := by
  refine ENNReal.measurable_ofReal.comp ?_
  exact (ContinuousLinearMap.continuous_det.abs).measurable.comp (measurable_fderiv ℝ (hat F))

private theorem G_diff {F : Hyperboloid n → Hyperboloid n} (hsm : ContDiffOn ℝ 1 (hat F) (Cone n))
    {y : Minkowski n} (hy : y ∈ Cone n) : DifferentiableAt ℝ (hat F) y :=
  (hsm.contDiffAt ((isOpen_setOf_isFutureTimelike n).mem_nhds hy)).differentiableAt (by norm_num)

private theorem GJ_smul {F : Hyperboloid n → Hyperboloid n} (hsm : ContDiffOn ℝ 1 (hat F) (Cone n))
    {y : Minkowski n} (hy : y ∈ Cone n) {t : ℝ} (ht : 0 < t) : GJ F (t • y) = GJ F y := by
  have h1 : fderiv ℝ (fun z => hat F (t • z)) y = t • fderiv ℝ (hat F) (t • y) := fderiv_comp_smul t
  have h2 : (fun z => hat F (t • z)) =ᶠ[𝓝 y] fun z => t • hat F z := by
    filter_upwards [(isOpen_setOf_isFutureTimelike n).mem_nhds hy] with z hz
    rw [G_eq_smul hz, smul_smul, G_hat_smul F _ (mul_pos ht (IsTimelike.timeNorm_pos hz.1)),
      G_hat_smul F _ (IsTimelike.timeNorm_pos hz.1), smul_smul]
  rw [h2.fderiv_eq, fderiv_fun_const_smul (G_diff hsm hy)] at h1
  have h3 := smul_right_injective (Minkowski n →L[ℝ] Minkowski n) ht.ne' h1
  rw [GJ, GJ, h3]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem GJ_equi {F : Hyperboloid n → Hyperboloid n} (hsm : ContDiffOn ℝ 1 (hat F) (Cone n))
    {g g' : G} (hF : ∀ x, F (L.act g x) = L.act g' (F x))
    {y : Minkowski n} (hy : y ∈ Cone n) : GJ F (L.ρ g y) = GJ F y := by
  have hy' : L.ρ g y ∈ Cone n := (L.pos g).2 _ hy
  have h1 := (G_diff hsm hy').hasFDerivAt.comp y (L.ρ g).hasFDerivAt
  have h2 := (L.ρ g').hasFDerivAt.comp y (G_diff hsm hy).hasFDerivAt
  have h3 : (hat F ∘ L.ρ g) =ᶠ[𝓝 y] (L.ρ g' ∘ hat F) := by
    filter_upwards [(isOpen_setOf_isFutureTimelike n).mem_nhds hy] with z hz
    have hz0 := IsTimelike.timeNorm_pos hz.1
    simp only [Function.comp]
    rw [G_eq_smul hz, map_smul, ← LM.coe_act, G_hat_smul F _ hz0, G_hat_smul F _ hz0, hF, map_smul]
    rfl
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 := congrArg ContinuousLinearMap.det h4
  have h6 : (fderiv ℝ (hat F) (L.ρ g y)).det * (L.ρ g).det =
      (L.ρ g').det * (fderiv ℝ (hat F) y).det := by
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h5
  have h7 := congrArg abs h6
  rw [abs_mul, abs_mul, G_abs_det, G_abs_det, mul_one, one_mul] at h7
  rw [GJ, GJ, h7]

/-! push-forward -/
private def GC (n : ℕ) : Set (Minkowski n) := {y | y ∈ Cone n ∧ timeNorm y < 1}

private theorem G_tn_cont : Continuous (timeNorm : Minkowski n → ℝ) := by
  unfold timeNorm
  simp only [lorentzForm_apply]
  fun_prop

private theorem GC_meas : MeasurableSet (GC n) :=
  (isOpen_setOf_isFutureTimelike n).measurableSet.inter
  (measurableSet_lt G_tn_cont.measurable measurable_const)

private theorem G_vol (E : Set (Hyperboloid n)) {B : Set (Minkowski n)}
    (hE : ∀ x : Hyperboloid n, x ∈ E ↔ (x : Minkowski n) ∈ B) :
    {y : Minkowski n | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ z ∈ E, y = t • (z : Minkowski n)} =
      (fun y : Minkowski n => (timeNorm y)⁻¹ • y) ⁻¹' B ∩ GC n := by
  ext y
  constructor
  · rintro ⟨t, h0, h1, z, hz, rfl⟩
    refine ⟨?_, (Hyperboloid.isFutureTimelike z).smul h0, ?_⟩
    · simp only [mem_preimage]
      rw [G_timeNorm_smul _ h0, G_timeNorm, mul_one, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
      exact (hE z).mp hz
    · rw [G_timeNorm_smul _ h0, G_timeNorm, mul_one]; exact h1
  · rintro ⟨h1, h2, h3⟩
    exact ⟨timeNorm y, IsTimelike.timeNorm_pos h2.1, h3, nrm y h2, (hE _).mpr h1, G_eq_smul h2⟩

private theorem G_hyp_closed : IsClosed (range ((↑) : Hyperboloid n → Minkowski n)) := by
  have : range ((↑) : Hyperboloid n → Minkowski n) =
      {y : Minkowski n | lorentzForm y y = -1} ∩ {y | 0 ≤ y.1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.2.1, x.2.2.le⟩
    · rintro ⟨h1, h2⟩
      have h3 : IsTimelike y := by rw [IsTimelike, show lorentzForm y y = -1 from h1]; norm_num
      exact ⟨⟨y, h1, lt_of_le_of_ne h2 (Ne.symm h3.fst_ne_zero)⟩, rfl⟩
  rw [this]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const)
    (isClosed_le continuous_const continuous_fst)
  simp only [lorentzForm_apply]
  fun_prop

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem G_pi_cont : Continuous fun g => (L.act g (Hyperboloid.origin n) : Minkowski n) :=
  L.cont.clm_apply continuous_const

omit [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure] in
private theorem G_push {c : ENNReal} (_hc : c ≠ ⊤)
    (h : ∀ E : Set (Hyperboloid n), MeasurableSet ((↑) '' E : Set (Minkowski n)) →
      μ {g | L.act g (Hyperboloid.origin n) ∈ E} = c * vol n E)
    {φ : Minkowski n → ENNReal} (hφ : Measurable φ)
    (hh : ∀ y ∈ Cone n, ∀ t : ℝ, 0 < t → φ (t • y) = φ y) :
    ∫⁻ g, φ (L.act g (Hyperboloid.origin n)) ∂μ = c * ∫⁻ y in GC n, φ y := by
  have hN : Measurable fun y : Minkowski n => (timeNorm y)⁻¹ • y :=
    (G_tn_cont.measurable.inv).smul measurable_id
  have hπ := (G_pi_cont L).measurable
  have hν : μ.map (fun g => (L.act g (Hyperboloid.origin n) : Minkowski n)) =
      c • (volume.restrict (GC n)).map (fun y : Minkowski n => (timeNorm y)⁻¹ • y) := by
    ext B hB
    rw [Measure.map_apply hπ hB, smul_apply, Measure.map_apply hN hB,
      Measure.restrict_apply (hN hB), smul_eq_mul]
    have h1 := h ((↑) ⁻¹' B) (by
      rw [image_preimage_eq_inter_range]; exact hB.inter G_hyp_closed.measurableSet)
    rw [vol, G_vol _ (B := B) (fun x => Iff.rfl)] at h1
    exact h1
  rw [← lintegral_map hφ hπ, hν, lintegral_smul_measure, lintegral_map hφ hN, smul_eq_mul]
  congr 1
  refine setLIntegral_congr_fun GC_meas fun y hy => ?_
  exact hh y hy.1 _ (inv_pos.mpr (IsTimelike.timeNorm_pos hy.1.1))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure] in
private theorem G_null {c : ENNReal}
    (h : ∀ E : Set (Hyperboloid n), MeasurableSet ((↑) '' E : Set (Minkowski n)) →
      μ {g | L.act g (Hyperboloid.origin n) ∈ E} = c * vol n E) {v : Minkowski n} (hv : v ≠ 0) :
    μ {g | lorentzForm (L.act g (Hyperboloid.origin n) : Minkowski n) v = 0} = 0 := by
  let B : Set (Minkowski n) := {y | lorentzForm y v = 0}
  have hB : IsClosed B := by
    refine isClosed_eq ?_ continuous_const
    simp only [lorentzForm_apply]
    fun_prop
  have h1 := h ((↑) ⁻¹' B) (by
    rw [image_preimage_eq_inter_range]; exact hB.measurableSet.inter G_hyp_closed.measurableSet)
  have h2 : vol n ((↑) ⁻¹' B) = 0 := by
    have h3 : volume ((LinearMap.ker (lorentzForm v) : Submodule ℝ (Minkowski n)) :
        Set (Minkowski n)) = 0 := by
      apply Measure.addHaar_submodule
      intro htop
      apply hv
      exact forall_lorentzForm_eq_zero_iff.mp fun y => by
        have := LinearMap.ker_eq_top.mp htop
        rw [this]; rfl
    refine measure_mono_null ?_ h3
    rintro y ⟨t, _, _, z, hz, rfl⟩
    have hz' : lorentzForm (z : Minkowski n) v = 0 := hz
    simp [lorentzForm_comm v, hz']
  rw [h2, mul_zero] at h1
  exact h1

/-- closed Dirichlet domain (cone version) -/
private def GE (Γ : Subgroup G) (p : Hyperboloid n) : Set (Minkowski n) :=
  {y | ∀ γ : Γ, lorentzForm y (L.ρ γ p) ≤ lorentzForm y p}

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem GE_closed (Γ : Subgroup G) (p : Hyperboloid n) : IsClosed (GE L Γ p) := by
  unfold GE
  rw [ofPred_forall]
  refine isClosed_iInter fun γ => isClosed_le ?_ ?_ <;>
  · simp only [lorentzForm_apply]
    fun_prop

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem GE_smul (Γ : Subgroup G) (p : Hyperboloid n) (y : Minkowski n) {t : ℝ}
    (ht : 0 < t) :
    t • y ∈ GE L Γ p ↔ y ∈ GE L Γ p := by
  unfold GE
  simp only [mem_ofPred_eq, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact forall_congr' fun γ => mul_le_mul_iff_right₀ ht

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem GE_cover {Γ : Subgroup G} (h : IsDiscrete (Γ : Set G)) (p x : Hyperboloid n) :
    ∃ γ : Γ, (L.act γ x : Minkowski n) ∈ GE L Γ p := by
  obtain ⟨γ0, h0, hm⟩ := G_min L h x p
  refine ⟨⟨γ0⁻¹, Γ.inv_mem h0⟩, fun γ => ?_⟩
  have h1 := hm (γ0 * γ) (Γ.mul_mem h0 γ.2)
  have e1 : ∀ v : Minkowski n, lorentzForm (L.act (γ0⁻¹) x : Minkowski n) v =
      lorentzForm (x : Minkowski n) (L.ρ γ0 v) := by
    intro v
    rw [← L.form γ0, ← LM.coe_act, ← L.act_mul, mul_inv_cancel, L.act_one]
  change lorentzForm (L.act (γ0⁻¹) x : Minkowski n) _ ≤ lorentzForm (L.act (γ0⁻¹) x : Minkowski n) _
  rw [e1, e1]
  rw [map_mul] at h1
  exact h1

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem GE_fund {Γ : Subgroup G} (hd : IsDiscrete (Γ : Set G)) {p : Hyperboloid n}
    (hp : ∀ γ ∈ Γ, γ ≠ 1 → L.ρ γ p ≠ p) {c : ENNReal}
    (h : ∀ E : Set (Hyperboloid n), MeasurableSet ((↑) '' E : Set (Minkowski n)) →
      μ {g | L.act g (Hyperboloid.origin n) ∈ E} = c * vol n E) :
    IsFundamentalDomain Γ {g | (L.act g (Hyperboloid.origin n) : Minkowski n) ∈ GE L Γ p} μ := by
  refine IsFundamentalDomain.mk'' ?_ ?_ ?_ ?_
  · exact (((GE_closed L Γ p).preimage (G_pi_cont L)).measurableSet).nullMeasurableSet
  · refine Eventually.of_forall fun g => ?_
    obtain ⟨γ, hγ⟩ := GE_cover L hd p (L.act g (Hyperboloid.origin n))
    refine ⟨γ, ?_⟩
    rw [← L.act_mul] at hγ
    exact hγ
  · intro γ hγ
    have hγ' : (γ : G) ≠ 1 := fun h' => hγ (Subtype.ext h')
    have hv : L.ρ γ p - p ≠ 0 := sub_ne_zero.mpr (hp γ γ.2 hγ')
    refine measure_mono_null ?_ (G_null μ L h hv)
    rintro g ⟨⟨g1, hg1, rfl⟩, hg⟩
    have a1 := hg γ
    have a2 := hg1 γ⁻¹
    change lorentzForm (L.act (γ * g1) (Hyperboloid.origin n) : Minkowski n) _ ≤
      lorentzForm (L.act (γ * g1) (Hyperboloid.origin n) : Minkowski n) _ at a1
    change lorentzForm (L.act (γ * g1) (Hyperboloid.origin n) : Minkowski n) _ = 0
    rw [map_sub]
    rw [← L.form γ, ← L.form γ (L.act g1 (Hyperboloid.origin n) : Minkowski n)] at a2
    rw [← LM.coe_act L (γ : G) (L.act g1 _), ← L.act_mul] at a2
    have e : L.ρ γ (L.ρ ((γ⁻¹ : Γ) : G) p) = p := by
      rw [← LM.coe_act, ← LM.coe_act, ← L.act_mul, Subgroup.coe_inv, mul_inv_cancel, L.act_one]
    rw [e] at a2
    linarith
  · intro γ
    exact (measurePreserving_mul_left μ (γ : G)).quasiMeasurePreserving

omit [LocallyCompactSpace G] [T2Space G] in
private theorem G_le_cover {Λ : Subgroup G} (hd : IsDiscrete (Λ : Set G)) {D' A : Set G}
    (h : IsFundamentalDomain Λ D' μ) (hA : ∀ g : G, ∃ γ : Λ, (γ : G) * g ∈ A) : μ D' ≤ μ A := by
  have hdt : DiscreteTopology Λ := isDiscrete_iff_discreteTopology.mp hd
  have hct : Countable Λ :=
    (TopologicalSpace.separableSpace_iff_countable (α := Λ)).mp inferInstance
  rw [h.measure_eq_tsum A]
  refine (measure_mono (t := ⋃ γ : Λ, γ • A ∩ D') ?_).trans (measure_iUnion_le _)
  intro g hg
  obtain ⟨γ, hγ⟩ := hA g
  refine mem_iUnion.mpr ⟨γ⁻¹, ?_, hg⟩
  exact ⟨γ * g, hγ, by change ((γ⁻¹ : Λ) : G) * (γ * g) = g; simp⟩

private theorem G1_covol [μ.IsMulRightInvariant] (_hn : 3 ≤ n) {Γ Λ : Subgroup G} {D D' : Set G}
    (h : Lat μ Γ D)
    (h' : Lat μ Λ D') (f : Γ ≃* Λ) {F : Hyperboloid n → Hyperboloid n}
    (hsm : ContDiffOn ℝ 1 (hat F) (Cone n)) (hs : Function.Surjective F)
    (hFe : ∀ (γ : Γ) x, F (L.act γ x) = L.act (f γ) (F x)) :
    μ D' ≤ ∫⁻ g in D,
    ENNReal.ofReal |(fderiv ℝ (hat F) (L.act g (Hyperboloid.origin n))).det| ∂μ := by
  obtain ⟨c, hc0, hct, hc⟩ := B2_push μ L
  obtain ⟨p, hp⟩ := G_point L h.disc
  have hdt : DiscreteTopology Γ := isDiscrete_iff_discreteTopology.mp h.disc
  have hcΓ : Countable Γ :=
    (TopologicalSpace.separableSpace_iff_countable (α := Γ)).mp inferInstance
  let E : Set (Hyperboloid n) := {x | (x : Minkowski n) ∈ GE L Γ p}
  have hEc : IsClosed E := (GE_closed L Γ p).preimage Hyperboloid.continuous_coe
  have hfund := GE_fund μ L h.disc hp hc
  have hA := (((GE_closed L Γ p).preimage (G_pi_cont L)).measurableSet)
  -- the covering inequality
  have s1 : μ D' ≤ μ {g | L.act g (Hyperboloid.origin n) ∈ F '' E} := by
    refine G_le_cover μ h'.disc h'.fund fun g => ?_
    obtain ⟨x, hx⟩ := hs (L.act g (Hyperboloid.origin n))
    obtain ⟨γ, hγ⟩ := GE_cover L h.disc p x
    refine ⟨f γ, L.act γ x, hγ, ?_⟩
    rw [hFe, hx, L.act_mul]
  have hmeas : MeasurableSet ((↑) '' (F '' E) : Set (Minkowski n)) := by
    have e1 : ((↑) '' (F '' E) : Set (Minkowski n)) =
        ⋃ k : ℕ, (fun x : Hyperboloid n => (F x : Minkowski n)) ''
        (E ∩ Metric.closedBall (Hyperboloid.origin n) k) := by
      rw [← image_iUnion, ← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ, image_image]
    rw [e1]
    refine MeasurableSet.iUnion fun k => ?_
    refine IsCompact.measurableSet ?_
    refine ((isCompact_closedBall _ _).inter_left hEc).image ?_
    have e2 : (fun x : Hyperboloid n => (F x : Minkowski n)) = fun x : Hyperboloid n =>
        hat F x := by
      funext x
      have := G_hat_smul F x one_pos
      simpa using this.symm
    rw [e2]
    exact hsm.continuousOn.comp_continuous Hyperboloid.continuous_coe fun x =>
      Hyperboloid.isFutureTimelike x
  rw [hc _ hmeas] at s1
  have s2 : vol n (F '' E) ≤ ∫⁻ y in GC n ∩ GE L Γ p, GJ F y := by
    refine (measure_mono (t := hat F '' (GC n ∩ GE L Γ p)) ?_).trans
      (addHaar_image_le_lintegral_abs_det_fderiv volume
      (GC_meas.inter (GE_closed L Γ p).measurableSet)
        fun y hy => (G_diff hsm hy.1.1).hasFDerivAt.hasFDerivWithinAt)
    rintro y ⟨t, h0, h1, z, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨t • (x : Minkowski n), ⟨⟨(Hyperboloid.isFutureTimelike x).smul h0, ?_⟩, ?_⟩,
      G_hat_smul F x h0⟩
    · rw [G_timeNorm_smul _ h0, G_timeNorm, mul_one]; exact h1
    · exact (GE_smul L Γ p _ h0).mpr hx
  have s3 := G_push μ L hct hc (φ := (GE L Γ p).indicator (GJ F))
    ((GJ_meas F).indicator (GE_closed L Γ p).measurableSet) (by
      intro y hy t ht
      by_cases hy' : y ∈ GE L Γ p
      · rw [indicator_of_mem hy', indicator_of_mem ((GE_smul L Γ p y ht).mpr hy'),
          GJ_smul hsm hy ht]
      · rw [indicator_of_notMem hy', indicator_of_notMem fun h => hy' ((GE_smul L Γ p y ht).mp h)])
  rw [lintegral_indicator (GE_closed L Γ p).measurableSet,
    Measure.restrict_restrict (GE_closed L Γ p).measurableSet, inter_comm] at s3
  have s4 : ∫⁻ g in D, GJ F (L.act g (Hyperboloid.origin n)) ∂μ =
      ∫⁻ g in {g | (L.act g (Hyperboloid.origin n) : Minkowski n) ∈ GE L Γ p},
      GJ F (L.act g (Hyperboloid.origin n)) ∂μ := by
    refine h.fund.setLIntegral_eq hfund _ fun γ g => ?_
    change GJ F (L.act (γ * g) (Hyperboloid.origin n)) = _
    rw [L.act_mul, LM.coe_act]
    exact GJ_equi L hsm (hFe γ) (Hyperboloid.isFutureTimelike _)
  have s5 : ∫⁻ g in {g | (L.act g (Hyperboloid.origin n) : Minkowski n) ∈ GE L Γ p},
      GJ F (L.act g (Hyperboloid.origin n)) ∂μ
      = ∫⁻ g, (GE L Γ p).indicator (GJ F) (L.act g (Hyperboloid.origin n)) ∂μ := by
    rw [← lintegral_indicator (by exact hA)]
    rfl
  change μ D' ≤ ∫⁻ g in D, GJ F (L.act g (Hyperboloid.origin n)) ∂μ
  rw [s4, s5, s3]
  exact s1.trans (mul_le_mul_right s2 c)
end Mostow

end PartG

noncomputable section PartH1

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
open scoped Pointwise
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

/-- linear map along the `i`-th axis (a positive Lorentz boost when `s² = 9/16`) -/
private def PartH1_M (i : Fin n) (s : ℝ) (z : Minkowski n) : Minkowski n :=
  (5 / 4 * z.1 + s * z.2 i, z.2 + (s * z.1 + 1 / 4 * z.2 i) • EuclideanSpace.single i (1 : ℝ))

private theorem PartH1_M_pos (i : Fin n) {s : ℝ} (hs : s ^ 2 = 9 / 16) :
    IsPositiveLorentzMap (PartH1_M i s) := by
  have hL : IsLorentzMap (PartH1_M i s) := by
    intro x y
    simp only [PartH1_M, lorentzForm_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp
    linear_combination (x.1 * y.1 - x.2 i * y.2 i) * hs
  rw [isPositiveLorentzMap_iff hL]
  simp [PartH1_M]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH1_boost (i : Fin n) : ∃ h : G, (∀ z, L.ρ h z = PartH1_M i (3 / 4) z) ∧
    ∀ z, L.ρ h⁻¹ z = PartH1_M i (-(3 / 4)) z := by
  obtain ⟨h, hh⟩ := L.surj _ (PartH1_M_pos (n := n) i (s := 3 / 4) (by norm_num))
  obtain ⟨h', hh'⟩ := L.surj _ (PartH1_M_pos (n := n) i (s := -(3 / 4)) (by norm_num))
  have h1 : h * h' = 1 := by
    apply L.inj
    refine ContinuousLinearMap.ext fun z => ?_
    rw [map_mul, map_one, mul_apply_eq_comp, hh, hh', one_apply_eq_self]
    refine Prod.ext ?_ ?_
    · simp [PartH1_M]; ring
    · simp only [PartH1_M]
      ext j
      simp
      split_ifs with hj
      · subst hj; ring
      · ring
  refine ⟨h, fun z => by rw [hh], fun z => ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1, hh']

/-- the Busemann type function -/
private def PartH1_b (q : Sph n) (g : G) : ℝ := Real.log (L.ρ g⁻¹ (nul q)).1

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH1_b_cont (q : Sph n) : Continuous (PartH1_b L q) := by
  have h1 : Continuous fun g : G => L.ρ g⁻¹ (nul q) :=
    (L.cont.comp continuous_inv).clm_apply continuous_const
  exact h1.fst.log fun g => (L.rho_nul_pos _ q).ne'

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH1_b_mul (q : Sph n) (g k : G) :
    PartH1_b L q (g * k) = Real.log (L.ρ k⁻¹ (L.ρ g⁻¹ (nul q))).1 := by
  rw [PartH1_b, mul_inv_rev, map_mul, mul_apply_eq_comp]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH1_b_inv {q : Sph n} {γ : G} (hγ : L.bd γ⁻¹ q = q) (g : G) :
    PartH1_b L q (γ * g) = Real.log (L.ρ γ⁻¹ (nul q)).1 + PartH1_b L q g := by
  have hpos := L.rho_nul_pos γ⁻¹ q
  have h1 : L.ρ γ⁻¹ (nul q) = (L.ρ γ⁻¹ (nul q)).1 • nul q := by
    have h2 := L.nul_bd γ⁻¹ q
    rw [hγ] at h2
    nth_rw 3 [h2]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [PartH1_b_mul]
  conv_lhs => rw [h1]
  rw [map_smul, Prod.smul_fst, smul_eq_mul, Real.log_mul hpos.ne' (L.rho_nul_pos _ q).ne']
  rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH1_coord (q : Sph n) (g : G) (i : Fin n) :
    |(L.ρ g (nul q)).2 i| ≤ (L.ρ g (nul q)).1 := by
  rw [← L.norm_rho_nul g q, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ i

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH1_bound (q : Sph n) (i : Fin n) {k : G} {s : ℝ} (hs : |s| ≤ 3 / 4)
    (hk : ∀ z, L.ρ k⁻¹ z = PartH1_M i s z) (g : G) :
    |PartH1_b L q (g * k) - PartH1_b L q g| ≤ Real.log 2 := by
  have hp := L.rho_nul_pos g⁻¹ q
  have hc := PartH1_coord L q g⁻¹ i
  have hsc : |s * (L.ρ g⁻¹ (nul q)).2 i| ≤ 3 / 4 * (L.ρ g⁻¹ (nul q)).1 := by
    rw [abs_mul]; exact mul_le_mul hs hc (abs_nonneg _) (by norm_num)
  rw [abs_le] at hsc
  rw [PartH1_b_mul, hk, PartH1_b]
  simp only [PartH1_M]
  set P := (L.ρ g⁻¹ (nul q)).1
  set Q := s * (L.ρ g⁻¹ (nul q)).2 i
  have h1 : 0 < 5 / 4 * P + Q := by linarith [hsc.1]
  rw [← Real.log_div h1.ne' hp.ne', abs_le]
  constructor
  · rw [← Real.log_inv]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hp]; linarith [hsc.1]
  · apply Real.log_le_log (div_pos h1 hp)
    rw [div_le_iff₀ hp]; linarith [hsc.2]

omit [T2Space G] in
private theorem PartH1_int [μ.IsMulRightInvariant] {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D)
    {q : Sph n} (hq : ∀ γ ∈ Γ, L.bd γ q = q) (k : G) :
    ∫ g in D, (PartH1_b L q (g * k⁻¹) - PartH1_b L q g) ∂μ =
      -∫ g in D, (PartH1_b L q (g * k) - PartH1_b L q g) ∂μ := by
  have : DiscreteTopology Γ := h.disc.to_subtype
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have hfd : IsFundamentalDomain Γ ((fun g => g * k⁻¹) '' D) μ := by
    have h1 := h.fund.smul_of_comm (MulOpposite.op k⁻¹)
    exact h1
  have h2 : ∫ g in (fun g => g * k⁻¹) '' D, (PartH1_b L q (g * k) - PartH1_b L q g) ∂μ =
      ∫ g in D, (PartH1_b L q (g * k⁻¹ * k) - PartH1_b L q (g * k⁻¹)) ∂μ :=
    (measurePreserving_mul_right μ k⁻¹).setIntegral_image_emb
      (MeasurableEquiv.mulRight k⁻¹).measurableEmbedding _ _
  have h3 := hfd.setIntegral_eq h.fund (f := fun g => PartH1_b L q (g * k) - PartH1_b L q g) (by
    intro γ g
    have hγ : L.bd (γ : G)⁻¹ q = q := hq _ (Γ.inv_mem γ.2)
    simp only [Subgroup.smul_def, smul_eq_mul]
    rw [mul_assoc, PartH1_b_inv L hγ, PartH1_b_inv L hγ]
    ring)
  rw [← h3, h2, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp

omit [T2Space G] in
private theorem PartH1_ae [μ.IsMulRightInvariant] {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D)
    {q : Sph n} (hq : ∀ γ ∈ Γ, L.bd γ q = q) (i : Fin n) :
    ∀ᵐ g ∂(μ.restrict D), (L.ρ g⁻¹ (nul q)).2 i ^ 2 = (L.ρ g⁻¹ (nul q)).1 ^ 2 := by
  obtain ⟨k, hk1, hk2⟩ := PartH1_boost L i
  have : IsFiniteMeasure (μ.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]; exact h.fin.lt_top⟩
  have hc := PartH1_b_cont L q
  have hint : ∀ {k : G} {s : ℝ}, |s| ≤ 3 / 4 → (∀ z, L.ρ k⁻¹ z = PartH1_M i s z) →
      Integrable (fun g => PartH1_b L q (g * k) - PartH1_b L q g) (μ.restrict D) := by
    intro k s hs hk
    refine Integrable.of_bound (C := Real.log 2)
      ((hc.comp (continuous_mul_const k)).sub hc).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs]
    exact PartH1_bound L q i hs hk g
  have i1 := hint (k := k) (s := -(3 / 4)) (by rw [abs_neg, abs_of_pos]; norm_num) hk2
  have i2 := hint (k := k⁻¹) (s := 3 / 4) (by rw [abs_of_pos]; norm_num)
    (by intro z; rw [inv_inv]; exact hk1 z)
  have h0 : ∫ g in D, ((PartH1_b L q (g * k) - PartH1_b L q g) +
      (PartH1_b L q (g * k⁻¹) - PartH1_b L q g)) ∂μ = 0 := by
    rw [integral_add i1 i2, PartH1_int μ L h hq k]; ring
  have hform : ∀ g, (PartH1_b L q (g * k) - PartH1_b L q g) +
      (PartH1_b L q (g * k⁻¹) - PartH1_b L q g) =
      Real.log (1 + 9 / 16 * (1 - ((L.ρ g⁻¹ (nul q)).2 i / (L.ρ g⁻¹ (nul q)).1) ^ 2)) := by
    intro g
    have hp := L.rho_nul_pos g⁻¹ q
    have hco := PartH1_coord L q g⁻¹ i
    rw [PartH1_b_mul, PartH1_b_mul, inv_inv, hk1, hk2, PartH1_b]
    simp only [PartH1_M]
    set P := (L.ρ g⁻¹ (nul q)).1
    set Q := (L.ρ g⁻¹ (nul q)).2 i
    rw [abs_le] at hco
    have h1 : 0 < 5 / 4 * P + -(3 / 4) * Q := by linarith [hco.2]
    have h2 : 0 < 5 / 4 * P + 3 / 4 * Q := by linarith [hco.1]
    rw [← Real.log_div h1.ne' hp.ne', ← Real.log_div h2.ne' hp.ne',
      ← Real.log_mul (div_pos h1 hp).ne' (div_pos h2 hp).ne']
    congr 1
    field_simp
    ring
  have hle : ∀ g, ((L.ρ g⁻¹ (nul q)).2 i / (L.ρ g⁻¹ (nul q)).1) ^ 2 ≤ 1 := by
    intro g
    have hp := L.rho_nul_pos g⁻¹ q
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hp, div_le_one hp]
    exact PartH1_coord L q g⁻¹ i
  have h1 := (integral_eq_zero_iff_of_nonneg (fun g => by
    change 0 ≤ (PartH1_b L q (g * k) - PartH1_b L q g) +
      (PartH1_b L q (g * k⁻¹) - PartH1_b L q g)
    rw [hform g]
    exact Real.log_nonneg (by linarith [hle g])) (i1.add i2)).mp h0
  filter_upwards [h1] with g hg
  have hp := L.rho_nul_pos g⁻¹ q
  have hg' : Real.log (1 + 9 / 16 *
      (1 - ((L.ρ g⁻¹ (nul q)).2 i / (L.ρ g⁻¹ (nul q)).1) ^ 2)) = 0 := by
    rw [← hform g]; exact hg
  have h2 := Real.eq_one_of_pos_of_log_eq_zero (by linarith [hle g]) hg'
  have h3 : ((L.ρ g⁻¹ (nul q)).2 i / (L.ρ g⁻¹ (nul q)).1) ^ 2 = 1 := by linarith
  rw [div_pow, div_eq_one_iff_eq (pow_pos hp 2).ne'] at h3
  exact h3

omit [T2Space G] in
private theorem H1_nofix [μ.IsMulRightInvariant] (hn : 2 ≤ n) {Γ : Subgroup G} {D : Set G}
    (h : Lat μ Γ D) (q : Sph n) :
    ∃ γ ∈ Γ, L.bd γ q ≠ q := by
  by_contra hcon
  push Not at hcon
  have : DiscreteTopology Γ := h.disc.to_subtype
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have hD : μ D ≠ 0 := h.fund.measure_ne_zero (NeZero.ne μ)
  have hne : (ae (μ.restrict D)).NeBot := by
    rw [ae_neBot]; intro h0; exact hD (Measure.restrict_eq_zero.mp h0)
  obtain ⟨g, h0, h1⟩ := ((PartH1_ae μ L h hcon ⟨0, by omega⟩).and
    (PartH1_ae μ L h hcon ⟨1, by omega⟩)).exists
  have hp := L.rho_nul_pos g⁻¹ q
  have hN := L.norm_rho_nul g⁻¹ q
  have h2 : ‖(L.ρ g⁻¹ (nul q)).2‖ ^ 2 = ∑ i, (L.ρ g⁻¹ (nul q)).2 i ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have h3 : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)), (L.ρ g⁻¹ (nul q)).2 i ^ 2 ≤
      ∑ i, (L.ρ g⁻¹ (nul q)).2 i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_pair (by simp [Fin.ext_iff]), h0, h1, ← h2, hN] at h3
  nlinarith [pow_pos hp 2]

end Mostow

end PartH1

noncomputable section PartH2

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private abbrev partH2_E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem partH2_norm (ξ : Sph n) : ‖(ξ : partH2_E n)‖ = 1 := by simp

private theorem partH2_inner_le (v : partH2_E n) (ξ : Sph n) :
    inner ℝ v (ξ : partH2_E n) ≤ ‖v‖ := by
  have := real_inner_le_norm v (ξ : partH2_E n)
  rwa [partH2_norm, mul_one] at this

private theorem partH2_form (y : Minkowski n) (ξ : Sph n) :
    lorentzForm y (nul ξ) = inner ℝ y.2 (ξ : partH2_E n) - y.1 := by
  rw [lorentzForm_apply, nul_fst, nul_snd, mul_one]

private theorem partH2_lt (y : Hyperboloid n) : ‖(y : Minkowski n).2‖ < (y : Minkowski n).1 := by
  have h := Hyperboloid.lorentzForm_self_eq_neg_one y
  rw [MathlibExt.Hyperbolic.lorentzForm_self] at h
  have := Hyperboloid.fst_pos y
  nlinarith [norm_nonneg (y : Minkowski n).2]

private theorem partH2_neg (y : Hyperboloid n) (ξ : Sph n) :
    lorentzForm (y : Minkowski n) (nul ξ) < 0 := by
  rw [partH2_form]
  linarith [partH2_lt y, partH2_inner_le (y : Minkowski n).2 ξ]

private theorem partH2_cont (y : Minkowski n) :
    Continuous fun ξ : Sph n => lorentzForm y (nul ξ) := by
  simp only [partH2_form]
  fun_prop

private theorem partH2_key {m : Measure (Sph n)} [IsProbabilityMeasure m] (y : Hyperboloid n)
    (hy : ∀ w : Minkowski n, lorentzForm (y : Minkowski n) w = 0 →
      ∫ ξ, (lorentzForm w (nul ξ) / lorentzForm (y : Minkowski n) (nul ξ)) ^ 2 ∂m
        ≤ 2 / 5 * lorentzForm w w) (ζ : Sph n) (ψ : C(Sph n, ℝ)) (_h0 : ∀ ξ, 0 ≤ ψ ξ)
    (h1 : ∀ ξ, ψ ξ ≤ 1)
    (hs : ∀ ξ, ψ ξ ≠ 0 → 1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n) ≤
      1 / 100 * (lorentzForm (y : Minkowski n) (nul ζ) * lorentzForm (y : Minkowski n) (nul ξ))) :
    ∫ ξ, ψ ξ ∂m ≤ 41 / 100 := by
  set A := lorentzForm (y : Minkowski n) (nul ζ) with hA
  have hA0 : A < 0 := partH2_neg y ζ
  have hA1 : A ≠ 0 := hA0.ne
  set w : Minkowski n := (-A⁻¹) • nul ζ - (y : Minkowski n) with hw
  have hyy := Hyperboloid.lorentzForm_self_eq_neg_one y
  have hyw : lorentzForm (y : Minkowski n) w = 0 := by
    rw [hw, map_sub, map_smul, smul_eq_mul, hyy, ← hA]
    field_simp
    ring
  have hww : lorentzForm w w = 1 := by
    have h2 : lorentzForm w (y : Minkowski n) = 0 := by rw [lorentzForm_comm]; exact hyw
    have h3 : lorentzForm w (nul ζ) = -A := by
      rw [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, nul_light, ← hA]
      simp
    conv_lhs =>
      rw [show lorentzForm w w = lorentzForm w ((-A⁻¹) • nul ζ - (y : Minkowski n)) from rfl]
    rw [map_sub, map_smul, smul_eq_mul, h2, h3]
    field_simp
    ring
  have hmain := hy w hyw
  rw [hww, mul_one] at hmain
  have hsq : ∀ ξ, 98 / 100 * ψ ξ ≤
      (lorentzForm w (nul ξ) / lorentzForm (y : Minkowski n) (nul ξ)) ^ 2 := by
    intro ξ
    by_cases hψ : ψ ξ = 0
    · rw [hψ, mul_zero]; positivity
    have h := hs ξ hψ
    set B := lorentzForm (y : Minkowski n) (nul ξ) with hB
    have hB0 : B < 0 := partH2_neg y ξ
    have hB1 : B ≠ 0 := hB0.ne
    set i := inner ℝ (ζ : partH2_E n) (ξ : partH2_E n) with hi
    have hi1 : i ≤ 1 := by
      have := partH2_inner_le (ζ : partH2_E n) ξ
      rwa [partH2_norm] at this
    have hAB : 0 < A * B := mul_pos_of_neg_of_neg hA0 hB0
    have e : lorentzForm w (nul ξ) / B = (1 - i) / (A * B) - 1 := by
      rw [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, partH2_form (nul ζ) ξ,
        nul_fst, nul_snd, ← hB, ← hi, smul_eq_mul]
      field_simp
      ring
    rw [e]
    have t0 : 0 ≤ (1 - i) / (A * B) := div_nonneg (by linarith) hAB.le
    have t1 : (1 - i) / (A * B) ≤ 1 / 100 := by rw [div_le_iff₀ hAB]; exact h
    nlinarith [h1 ξ]
  have hc : Continuous fun ξ : Sph n =>
      (lorentzForm w (nul ξ) / lorentzForm (y : Minkowski n) (nul ξ)) ^ 2 :=
    ((partH2_cont w).div (partH2_cont _) fun ξ => (partH2_neg y ξ).ne).pow 2
  have hint : ∫ ξ, 98 / 100 * ψ ξ ∂m ≤ _ := integral_mono (μ := m)
    ((continuous_const.mul ψ.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hsq
  rw [integral_const_mul] at hint
  linarith

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem partH2_harn {Γ Λ : Subgroup G} {f : Γ ≃* Λ} {s : ℝ}
    {σ : Hyperboloid n → Measure (Sph n)} (hσ : Adm L f s σ) (x x' : Hyperboloid n)
    (ψ : C(Sph n, ℝ)) (h0 : ∀ ξ, 0 ≤ ψ ξ) :
    ∫ ξ, ψ ξ ∂(σ x) ≤ Real.exp (s * dist x x') * ∫ ξ, ψ ξ ∂(σ x') := by
  have := hσ.prob x
  have := hσ.prob x'
  have hle : σ x ≤ ENNReal.ofReal (Real.exp (s * dist x x')) • σ x' := by
    refine Measure.le_iff.2 fun E _ => ?_
    have := hσ.harn x' x E
    rw [dist_comm] at this
    simpa using this
  have hi : Integrable (fun ξ => ψ ξ) (σ x') :=
    ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have := integral_mono_measure hle (ae_of_all _ h0) (hi.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at this

private def partH2_k (y : Hyperboloid n) : partH2_E n := (y : Minkowski n).1⁻¹ • (y : Minkowski n).2

private theorem partH2_k_lt (y : Hyperboloid n) : ‖partH2_k y‖ < 1 := by
  have h := Hyperboloid.fst_pos y
  rw [partH2_k, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h, inv_mul_lt_iff₀ h, mul_one]
  exact partH2_lt y

private theorem partH2_arith (y : Hyperboloid n) (ζ ξ : Sph n)
    (h : (1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n)) * (1 - ‖partH2_k y‖ ^ 2) ≤
      1 / 100 * ((1 - inner ℝ (partH2_k y) (ζ : partH2_E n)) *
        (1 - inner ℝ (partH2_k y) (ξ : partH2_E n)))) :
    1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n) ≤
      1 / 100 *
      (lorentzForm (y : Minkowski n) (nul ζ) * lorentzForm (y : Minkowski n) (nul ξ)) := by
  have hp := Hyperboloid.fst_pos y
  have hyy := Hyperboloid.lorentzForm_self_eq_neg_one y
  rw [MathlibExt.Hyperbolic.lorentzForm_self] at hyy
  have e2 : (y : Minkowski n).2 = (y : Minkowski n).1 • partH2_k y := by
    rw [partH2_k, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [partH2_form, partH2_form]
  rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hyy
  rw [e2, real_inner_smul_left, real_inner_smul_left]
  set t := (y : Minkowski n).1
  set N := ‖partH2_k y‖
  have hN : t ^ 2 * (1 - N ^ 2) = 1 := by linarith
  have := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  calc _ = t ^ 2 * ((1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n)) * (1 - N ^ 2)) := by
        rw [mul_left_comm, hN, mul_one]
    _ ≤ _ := this
    _ = _ := by ring

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem H2_dich (hn : 3 ≤ n) {Γ Λ : Subgroup G} (f : Γ ≃* Λ) {s : ℕ → ℝ}
    {τ : Hyperboloid n → Measure (Sph n)}
    {σ : ℕ → Hyperboloid n → Measure (Sph n)} (hs1 : ∀ k, 0 < s k ∧ s k ≤ n)
    (hσ : ∀ k, Adm L f (s k) (σ k))
    (hτ : Adm L f ((n : ℝ) - 1) τ)
    {F : ℕ → Hyperboloid n → Hyperboloid n} (_hF : ∀ k x, Bal (σ k x) (F k x)) (U : Ultrafilter ℕ)
    (hU : ∀ x (ψ : C(Sph n, ℝ)), Tendsto (fun k => ∫ ξ, ψ ξ ∂(σ k x)) U (𝓝 (∫ ξ, ψ ξ ∂(τ x))))
    (hgood : ∀ (x : Hyperboloid n) (r : ℝ), 0 < r → ∀ᶠ k in U, ∃ x', dist x x' < r ∧
      ∀ w : Minkowski n, lorentzForm (F k x' : Minkowski n) w = 0 →
      ∫ ξ, (lorentzForm w (nul ξ) / lorentzForm (F k x' : Minkowski n) (nul ξ)) ^ 2 ∂(σ k x')
        ≤ 2 / 5 * lorentzForm w w) (x : Hyperboloid n) :
    (∀ ξ, τ x {ξ} < 9 / 20) ∨ ∃ q, 11 / 20 < τ x {q} := by
  have := hτ.prob x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : (0 : ℝ) < 1 / 25 / n := by positivity
  obtain ⟨X, hX⟩ := (hgood x _ hr).choice
  -- the common estimate
  have hcom : ∀ (ζ : Sph n) (ψ : C(Sph n, ℝ)), (∀ ξ, 0 ≤ ψ ξ) → (∀ ξ, ψ ξ ≤ 1) →
      (∀ᶠ k in U, ∀ ξ, ψ ξ ≠ 0 →
        (1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n)) * (1 - ‖partH2_k (F k (X k))‖ ^ 2) ≤
        1 / 100 * ((1 - inner ℝ (partH2_k (F k (X k))) (ζ : partH2_E n)) *
        (1 - inner ℝ (partH2_k (F k (X k))) (ξ : partH2_E n)))) →
      ∫ ξ, ψ ξ ∂(τ x) ≤ 43 / 100 := by
    intro ζ ψ h0 h1 hev
    refine le_of_tendsto (hU x ψ) ?_
    filter_upwards [hX, hev] with k hk hk'
    have := (hσ k).prob (X k)
    have a1 := partH2_key (m := σ k (X k)) (F k (X k)) hk.2 ζ ψ h0 h1
      fun ξ hξ => partH2_arith _ ζ ξ (hk' ξ hξ)
    have a2 := partH2_harn L (hσ k) x (X k) ψ h0
    have a3 : s k * dist x (X k) ≤ 1 / 25 := by
      calc s k * dist x (X k) ≤ n * (1 / 25 / n) :=
            mul_le_mul (hs1 k).2 hk.1.le dist_nonneg hn0.le
        _ = 1 / 25 := by field_simp
    have a4 : Real.exp (s k * dist x (X k)) ≤ 1 / (1 - 1 / 25) :=
      (Real.exp_le_exp.2 a3).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    have a5 : 0 ≤ ∫ ξ, ψ ξ ∂(σ k (X k)) := integral_nonneg h0
    have a6 := mul_le_mul a4 a1 a5 (by norm_num)
    norm_num at a6
    linarith
  obtain ⟨κ, hκ1, hκ⟩ := (isCompact_closedBall (0 : partH2_E n) 1).ultrafilter_le_nhds
    (U.map fun k => partH2_k (F k (X k))) (by
      rw [le_principal_iff]
      refine Filter.mem_map.2 (Filter.univ_mem' fun k => ?_)
      simpa using (partH2_k_lt (F k (X k))).le)
  have hκt : Tendsto (fun k => partH2_k (F k (X k))) U (𝓝 κ) := hκ
  have hκ1' : ‖κ‖ ≤ 1 := by simpa using hκ1
  rcases hκ1'.lt_or_eq with hlt | heq
  · left
    intro ζ
    set c := (1 + ‖κ‖) / 2 with hc
    have hc1 : c < 1 := by linarith
    set η := (1 - c) ^ 2 / 100 with hη
    have hη0 : 0 < η := by have : 0 < 1 - c := by linarith
                           positivity
    let ψ : C(Sph n, ℝ) :=
      ⟨fun ξ => max 0 (1 - (1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n)) / η), by fun_prop⟩
    have hψ : ∀ ξ, ψ ξ = max 0 (1 - (1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n)) / η) :=
      fun _ => rfl
    have hle1 : ∀ ξ : Sph n, inner ℝ (ζ : partH2_E n) (ξ : partH2_E n) ≤ 1 := fun ξ => by
      have := partH2_inner_le (ζ : partH2_E n) ξ
      rwa [partH2_norm] at this
    have h0 : ∀ ξ, 0 ≤ ψ ξ := fun ξ => le_max_left _ _
    have h1 : ∀ ξ, ψ ξ ≤ 1 := fun ξ => by
      rw [hψ]
      refine max_le zero_le_one ?_
      have : 0 ≤ (1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n)) / η :=
        div_nonneg (by linarith [hle1 ξ]) hη0.le
      linarith
    have hb := hcom ζ ψ h0 h1 (by
      have hev : ∀ᶠ k in (U : Filter ℕ), ‖partH2_k (F k (X k))‖ < c :=
        hκt.norm.eventually_lt_const (by linarith)
      filter_upwards [hev] with k hk ξ hξ
      set v := partH2_k (F k (X k))
      have b1 : 1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n) < η := by
        by_contra hcon
        push Not at hcon
        apply hξ
        rw [hψ]
        refine max_eq_left ?_
        have := (one_le_div hη0).2 hcon
        linarith
      have b2 := partH2_inner_le v ζ
      have b3 := partH2_inner_le v ξ
      have b4 : (1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n)) * (1 - ‖v‖ ^ 2) ≤ η * 1 :=
        mul_le_mul b1.le (by nlinarith [norm_nonneg v]) (by nlinarith [norm_nonneg v]) hη0.le
      have b5 :
          (1 - c) * (1 - c) ≤ (1 - inner ℝ v (ζ : partH2_E n)) * (1 - inner ℝ v (ξ : partH2_E n)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hη] at b4
      nlinarith)
    have hζ1 : ψ ζ = 1 := by
      rw [hψ, real_inner_self_eq_norm_sq, partH2_norm]; norm_num
    have hreal : (τ x).real {ζ} ≤ 43 / 100 := by
      refine le_trans ?_ hb
      rw [← integral_indicator_one (measurableSet_singleton ζ)]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton ζ))
        (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun ξ => ?_
      by_cases hξ : ξ = ζ
      · subst hξ; simp [hζ1]
      · simpa [hξ] using h0 ξ
    have hne : τ x {ζ} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne]
    have h9 : (9 / 20 : ENNReal) = ENNReal.ofReal (9 / 20) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h9]
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
    have : (τ x {ζ}).toReal ≤ 43 / 100 := hreal
    linarith
  · right
    let q : Sph n := ⟨κ, by simpa using heq⟩
    have hq : (q : partH2_E n) = κ := rfl
    refine ⟨q, ?_⟩
    let ζ : Sph n := ⟨-κ, by simpa using heq⟩
    have hζ : (ζ : partH2_E n) = -κ := rfl
    have hle1 : ∀ ξ : Sph n, inner ℝ κ (ξ : partH2_E n) ≤ 1 := fun ξ => by
      have := partH2_inner_le κ ξ
      rwa [heq] at this
    let ψ : ℕ → C(Sph n, ℝ) := fun m =>
      ⟨fun ξ => min 1 (max 0 ((1 - inner ℝ κ (ξ : partH2_E n)) * (m + 1) - 1)), by fun_prop⟩
    have hψ : ∀ m ξ, ψ m ξ = min 1 (max 0 ((1 - inner ℝ κ (ξ : partH2_E n)) * (m + 1) - 1)) :=
      fun _ _ => rfl
    have h0 : ∀ m ξ, 0 ≤ ψ m ξ := fun m ξ => le_min zero_le_one (le_max_left _ _)
    have h1 : ∀ m ξ, ψ m ξ ≤ 1 := fun m ξ => min_le_left _ _
    have hb : ∀ m, ∫ ξ, ψ m ξ ∂(τ x) ≤ 43 / 100 := by
      intro m
      refine hcom ζ (ψ m) (h0 m) (h1 m) ?_
      set η : ℝ := 1 / (m + 1) with hη
      have hm : (0 : ℝ) < m + 1 := by positivity
      have hη0 : 0 < η := by positivity
      have hη1 : η ≤ 1 := by
        rw [hη, div_le_one hm]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have e1 : ∀ᶠ k in (U : Filter ℕ), ‖partH2_k (F k (X k)) - κ‖ < η / 2 := by
        have := (tendsto_iff_norm_sub_tendsto_zero.1 hκt)
        exact this.eventually_lt_const (by positivity)
      have e2 : ∀ᶠ k in (U : Filter ℕ), 1 - ‖partH2_k (F k (X k))‖ ^ 2 < η / 400 := by
        have : Tendsto (fun k => 1 - ‖partH2_k (F k (X k))‖ ^ 2) U (𝓝 (1 - ‖κ‖ ^ 2)) :=
          (hκt.norm.pow 2).const_sub 1
        refine this.eventually_lt_const ?_
        rw [heq]; norm_num; positivity
      filter_upwards [e1, e2] with k k1 k2 ξ hξ
      have k3 := partH2_k_lt (F k (X k))
      set v := partH2_k (F k (X k))
      have b1 : η ≤ 1 - inner ℝ κ (ξ : partH2_E n) := by
        by_contra hcon
        push Not at hcon
        apply hξ
        have : (1 - inner ℝ κ (ξ : partH2_E n)) * (m + 1) - 1 ≤ 0 := by
          rw [hη, lt_div_iff₀ hm] at hcon
          linarith
        rw [hψ, max_eq_left this]; norm_num
      have b2 := partH2_inner_le (v - κ) ξ
      have b3 := partH2_inner_le (v - κ) ζ
      have b4 := partH2_inner_le (-(κ : partH2_E n)) (⟨-(ξ : partH2_E n), by simp⟩ : Sph n)
      rw [inner_sub_left] at b2 b3
      have b5 : inner ℝ κ (ζ : partH2_E n) = -1 := by
        rw [hζ, inner_neg_right, real_inner_self_eq_norm_sq, heq]; norm_num
      have b6 : -1 ≤ inner ℝ (ζ : partH2_E n) (ξ : partH2_E n) := by
        rw [hζ, inner_neg_left]; linarith [hle1 ξ]
      rw [b5] at b3
      have c1 : (1 - inner ℝ (ζ : partH2_E n) (ξ : partH2_E n)) * (1 - ‖v‖ ^ 2) ≤ 2 * (η / 400) :=
        mul_le_mul (by linarith) k2.le (by nlinarith [norm_nonneg v]) (by norm_num)
      have c2 : (3 / 2 : ℝ) * (η / 2) ≤
          (1 - inner ℝ v (ζ : partH2_E n)) * (1 - inner ℝ v (ξ : partH2_E n)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith
    have hlim : Tendsto (fun m => ∫ ξ, ψ m ξ ∂(τ x)) atTop
        (𝓝 (∫ ξ, ({q}ᶜ : Set (Sph n)).indicator 1 ξ ∂(τ x))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun m => (ψ m).continuous.aestronglyMeasurable) (integrable_const _)
        (fun m => ae_of_all _ fun ξ => ?_) (ae_of_all _ fun ξ => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (h0 m ξ)]; exact h1 m ξ
      by_cases hξ : ξ = q
      · subst hξ
        have : ∀ m, ψ m q = 0 := fun m => by
          rw [hψ, hq, real_inner_self_eq_norm_sq, heq]; norm_num
        simp [this]
      · have hpos : 0 < 1 - inner ℝ κ (ξ : partH2_E n) := by
          have hne : inner ℝ κ (ξ : partH2_E n) ≠ 1 := fun h => hξ (Subtype.ext
            ((inner_eq_one_iff_of_norm_eq_one heq (partH2_norm ξ)).1 h).symm)
          have := lt_of_le_of_ne (hle1 ξ) hne
          linarith
        have hind : ({q}ᶜ : Set (Sph n)).indicator (1 : Sph n → ℝ) ξ = 1 := by simp [hξ]
        rw [hind]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (2 / (1 - inner ℝ κ (ξ : partH2_E n)))
        filter_upwards [eventually_ge_atTop M] with m hm
        rw [hψ, eq_comm]
        refine min_eq_left (le_max_of_le_right ?_)
        rw [div_lt_iff₀ hpos] at hM
        have : (M : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
    have hcompl : (τ x).real ({q}ᶜ) ≤ 43 / 100 := by
      rw [← integral_indicator_one (measurableSet_singleton q).compl]
      exact le_of_tendsto hlim (Eventually.of_forall hb)
    rw [probReal_compl_eq_one_sub (measurableSet_singleton q)] at hcompl
    have hne : τ x {q} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne]
    have h9 : (11 / 20 : ENNReal) = ENNReal.ofReal (11 / 20) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h9]
    refine ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.2 ?_
    have : (τ x {q}).toReal = (τ x).real {q} := rfl
    linarith

end Mostow

end PartH2

noncomputable section PartH3

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH3_bd_cont (g : G) : Continuous (L.bd g) := by
  have h1 : Continuous fun ξ : Sph n => L.ρ g (nul ξ) :=
    (L.ρ g).continuous.comp (continuous_const.prodMk continuous_subtype_val)
  refine Continuous.subtype_mk ?_ _
  exact (h1.fst.inv₀ fun ξ => (L.rho_nul_pos g ξ).ne').smul h1.snd

private theorem PartH3_two {m : Measure (Sph n)} [IsProbabilityMeasure m] {a b : ENNReal}
    (hab : 1 < a + b) {p q : Sph n} (hp : a ≤ m {p}) (hq : b ≤ m {q}) : p = q := by
  by_contra hne
  have h1 : m ({p} ∪ {q}) = m {p} + m {q} :=
    measure_union (by simpa using hne) (measurableSet_singleton q)
  have h2 : m ({p} ∪ {q}) ≤ 1 := prob_le_one
  rw [h1] at h2
  exact absurd (hab.trans_le (add_le_add hp hq)) (not_lt.mpr h2)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem H3_noatom {Γ Λ : Subgroup G} (f : Γ ≃* Λ) {s : ℝ} (hs : 0 < s)
    {τ : Hyperboloid n → Measure (Sph n)} (hτ : Adm L f s τ)
    (hd : ∀ x, (∀ ξ, τ x {ξ} < 9 / 20) ∨ ∃ q, 11 / 20 < τ x {q})
    (hΛ : ∀ q : Sph n, ∃ γ ∈ Λ, L.bd γ q ≠ q) : ∀ x ξ, τ x {ξ} < 1 / 2 := by
  have e1 : (9 / 20 : ENNReal) = ENNReal.ofReal (9 / 20) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have e2 : (11 / 20 : ENNReal) = ENNReal.ofReal (11 / 20) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have e3 : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h912 : (9 / 20 : ENNReal) ≤ 1 / 2 := by
    rw [e1, e3]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hstep : ∀ q x x', dist x' x < Real.log (11 / 9) / s → 11 / 20 < τ x {q} →
      11 / 20 < τ x' {q} := by
    intro q x x' hdist hx
    have := hτ.prob x'
    have hexp : Real.exp (s * dist x' x) ≤ 11 / 9 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      rw [lt_div_iff₀ hs] at hdist
      linarith
    have h9 : 9 / 20 ≤ τ x' {q} := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := hτ.harn x' x {q}
      have h2 : ENNReal.ofReal (Real.exp (s * dist x' x)) * τ x' {q} ≤
          ENNReal.ofReal (11 / 9) * ENNReal.ofReal (9 / 20) := by
        rw [← e1]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) hlt.le
      rw [← ENNReal.ofReal_mul (by norm_num), show (11 / 9 * (9 / 20) : ℝ) = 11 / 20 by norm_num,
        ← e2] at h2
      exact absurd (hx.trans_le (h1.trans h2)) (lt_irrefl _)
    rcases hd x' with h | ⟨q', hq'⟩
    · exact absurd (h q) (not_lt.mpr h9)
    · have hqq : q' = q := by
        by_contra hne
        have h1 : τ x' ({q'} ∪ {q}) = τ x' {q'} + τ x' {q} :=
          measure_union (by simpa using hne) (measurableSet_singleton q)
        have h2 : τ x' ({q'} ∪ {q}) ≤ 1 := prob_le_one
        rw [h1] at h2
        have h3 : (11 / 20 : ENNReal) + 9 / 20 < τ x' {q'} + τ x' {q} :=
          ENNReal.add_lt_add_of_lt_of_le (by rw [e1]; exact ENNReal.ofReal_ne_top) hq' h9
        rw [e1, e2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h3
        norm_num at h3
        exact absurd (h3.trans_le h2) (lt_irrefl _)
      exact hqq ▸ hq'
  have hδ : 0 < Real.log (11 / 9) / s := div_pos (Real.log_pos (by norm_num)) hs
  have : PreconnectedSpace (Hyperboloid n) :=
    (Hyperboloid.spaceHomeomorph n).symm.surjective.denseRange.preconnectedSpace
      (Hyperboloid.spaceHomeomorph n).symm.continuous
  intro x0 ξ0
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨q, hq⟩ : ∃ q, 11 / 20 < τ x0 {q} := by
    rcases hd x0 with h | h
    · exact absurd ((h ξ0).trans_le (h912.trans hcon)) (lt_irrefl _)
    · exact h
  have hclopen : IsClopen {x | 11 / 20 < τ x {q}} := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro x hx
      refine ⟨_, hδ, fun x' hx' h => hx ?_⟩
      refine hstep q x' x ?_ h
      rw [dist_comm]; exact hx'
    · rw [Metric.isOpen_iff]
      intro x hx
      exact ⟨_, hδ, fun x' hx' => hstep q x x' hx' hx⟩
  have huniv := hclopen.eq_univ ⟨x0, hq⟩
  obtain ⟨γ, hγ, hne⟩ := hΛ q
  apply hne
  have hall : ∀ x, 11 / 20 < τ x {q} := fun x => by
    have : x ∈ {x | 11 / 20 < τ x {q}} := huniv ▸ mem_univ x
    exact this
  set γ' : Γ := f.symm ⟨γ, hγ⟩ with hγ'
  have hfγ : (f γ' : G) = γ := by simp [hγ']
  have := hτ.prob (L.act γ' x0)
  have h1 : 11 / 20 ≤ τ (L.act γ' x0) {L.bd γ q} := by
    rw [hτ.equi γ' x0, hfγ, Measure.map_apply (PartH3_bd_cont L γ).measurable
      (measurableSet_singleton _)]
    exact (hall x0).le.trans
      (measure_mono (by intro z hz; simp only [mem_singleton_iff] at hz; simp [hz]))
  refine PartH3_two (a := 11 / 20) (b := 11 / 20) ?_ h1 (hall _).le
  rw [e2, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Mostow

end PartH3

noncomputable section PartH4

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
open scoped Pointwise
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH4_trans (x : Hyperboloid n) : ∃ g, L.act g (Hyperboloid.origin n) = x := by
  by_cases hx : Hyperboloid.origin n = x
  · exact ⟨1, by rw [L.act_one, hx]⟩
  set o := Hyperboloid.origin n with ho
  have ha : lorentzForm (o : Minkowski n) x ≠ -1 := fun h =>
    hx ((Hyperboloid.lorentzForm_eq_neg_one_iff o x).mp h)
  set u : Minkowski n := (x : Minkowski n) - o with hu
  have h1 : lorentzForm (o : Minkowski n) u = lorentzForm (o : Minkowski n) x + 1 := by
    rw [hu, map_sub, Hyperboloid.lorentzForm_self_eq_neg_one]; ring
  have h2 : lorentzForm u u = -2 * (lorentzForm (o : Minkowski n) x + 1) := by
    rw [hu, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      Hyperboloid.lorentzForm_self_eq_neg_one, Hyperboloid.lorentzForm_self_eq_neg_one,
      lorentzForm_comm (x : Minkowski n) o]
    ring
  have h3 : lorentzForm (o : Minkowski n) x + 1 ≠ 0 := fun h => ha (by linarith)
  have hu0 : lorentzForm u u ≠ 0 := by
    rw [h2]; exact mul_ne_zero (by norm_num) h3
  have h4 : lorentzReflection hu0 (o : Minkowski n) = x := by
    rw [lorentzReflection_apply, h1, h2,
      show 2 * (lorentzForm (o : Minkowski n) x + 1) /
        (-2 * (lorentzForm (o : Minkowski n) x + 1)) = -1
        by field_simp]
    rw [hu]; module
  have hpos : IsPositiveLorentzMap (lorentzReflection hu0) := by
    rw [isPositiveLorentzMap_iff (isLorentzMap_lorentzReflection hu0)]
    have h5 : ((1, 0) : Minkowski n) = (o : Minkowski n) := Hyperboloid.coe_origin.symm
    rw [h5, h4]
    exact x.fst_pos
  obtain ⟨g, hg⟩ := L.surj _ hpos
  refine ⟨g, Hyperboloid.ext ?_⟩
  rw [L.coe_act, hg, h4]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem PartH4_cont (x : Hyperboloid n) : Continuous fun g => L.act g x := by
  rw [Hyperboloid.isEmbedding_coe.continuous_iff]
  exact L.cont.clm_apply continuous_const

omit [T2Space G] in
private theorem H4_good {Γ : Subgroup G} {D : Set G} (h : Lat μ Γ D) (x : Hyperboloid n)
    {r : ℝ} (hr : 0 < r) : ∃ κ : ENNReal, 0 < κ ∧ ∀ J : Hyperboloid n → ℝ, Continuous J →
    (∀ (γ : Γ) x, J (L.act γ x) = J x) →
    μ ({g | J (L.act g (Hyperboloid.origin n)) ≤ 0} ∩ D) < κ → ∃ x', dist x x' < r ∧ 0 < J x' := by
  set o := Hyperboloid.origin n with ho
  have : DiscreteTopology Γ := h.disc.to_subtype
  have : Countable Γ := countable_of_Lindelof_of_discrete
  set B : Set G := {g | dist x (L.act g o) < r} with hB
  have hBo : IsOpen B := isOpen_lt (continuous_const.dist (PartH4_cont L o)) continuous_const
  have hBn : B.Nonempty := by
    obtain ⟨g, hg⟩ := PartH4_trans L x
    exact ⟨g, by simp [hB, ho, hg, hr]⟩
  have hBpos : 0 < μ B := hBo.measure_pos μ hBn
  set T : Set G := {g | ∃ γ : Γ, (γ : G) * g ∈ B} with hT
  have hTinv : ∀ γ : Γ, γ • T = T := by
    intro γ
    ext g
    rw [mem_smul_set_iff_inv_smul_mem]
    constructor
    · rintro ⟨δ, hδ⟩
      refine ⟨δ * γ⁻¹, ?_⟩
      simpa [Subgroup.smul_def, mul_assoc] using hδ
    · rintro ⟨δ, hδ⟩
      refine ⟨δ * γ, ?_⟩
      simpa [Subgroup.smul_def, mul_assoc] using hδ
  refine ⟨μ (T ∩ D), ?_, ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    have h1 : μ T = 0 := h.fund.measure_zero_of_invariant T hTinv h0
    have h2 : μ B ≤ μ T := measure_mono fun g hg => ⟨1, by simpa using hg⟩
    exact absurd (hBpos.trans_le h2) (by simp [h1])
  · intro J hJc hJ hlt
    by_contra hcon
    push Not at hcon
    refine absurd (hlt.trans_le (measure_mono ?_)) (lt_irrefl _)
    rintro g ⟨⟨γ, hγ⟩, hgD⟩
    refine ⟨?_, hgD⟩
    have h1 := hcon _ hγ
    rw [L.act_mul, hJ] at h1
    exact h1

end Mostow

end PartH4

noncomputable section PartI

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private def partI_lf (u : Minkowski n) : Minkowski n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (lorentzForm u)

private theorem partI_lf_apply (u v : Minkowski n) : partI_lf u v = lorentzForm u v := rfl

private theorem partI_dual {D : Minkowski n} {c : ℝ} (hc : 0 < c)
    (h : ∀ u : Minkowski n, IsFutureTimelike u →
      lorentzForm u D < 0 ∧ (-lorentzForm u u) * c ≤ lorentzForm u D ^ 2) :
    IsFutureTimelike D ∧ c ≤ -lorentzForm D D := by
  have h0 : 0 < D.1 := by
    have := (h ((1, 0) : Minkowski n) (by simp [isFutureTimelike_iff])).1
    simpa [lorentzForm_apply] using this
  have hD : IsFutureTimelike D := by
    rw [isFutureTimelike_iff]
    by_contra hle
    push Not at hle
    have hr : 0 < ‖D.2‖ := lt_of_lt_of_le h0 hle
    set r := ‖D.2‖ with hrdef
    have he : 0 < c / r := div_pos hc hr
    have her : c / r * r = c := div_mul_cancel₀ c hr.ne'
    set ε := c / r with hε
    have hu := h ((r + ε, D.2) : Minkowski n) (by
      rw [isFutureTimelike_iff]; change ‖D.2‖ < r + ε; linarith)
    have e1 : lorentzForm ((r + ε, D.2) : Minkowski n) D = r ^ 2 - (r + ε) * D.1 := by
      rw [lorentzForm_apply]; simp [hrdef]
    have e2 : lorentzForm ((r + ε, D.2) : Minkowski n) ((r + ε, D.2) : Minkowski n)
        = r ^ 2 - (r + ε) ^ 2 := by
      rw [lorentzForm_self]
    rw [e1, e2] at hu
    obtain ⟨h1, h2⟩ := hu
    have h3 : (r + ε) * D.1 - r ^ 2 ≤ c := by nlinarith
    have h4 : (r ^ 2 - (r + ε) * D.1) ^ 2 ≤ c ^ 2 := by
      have : (r ^ 2 - (r + ε) * D.1) ^ 2 = ((r + ε) * D.1 - r ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (by linarith) h3 2
    have h5 : -(r ^ 2 - (r + ε) ^ 2) * c = 2 * (ε * r) * c + ε ^ 2 * c := by ring
    rw [h5, her] at h2
    nlinarith [mul_pos (pow_pos he 2) hc, mul_pos hc hc]
  refine ⟨hD, ?_⟩
  have h2 := (h D hD).2
  have h3 : 0 < -lorentzForm D D := neg_pos.mpr hD.1
  nlinarith

private theorem partI_mono {S : Set (Minkowski n)} (hS : Convex ℝ S)
    {f : Minkowski n → Minkowski n} {f' : Minkowski n → (Minkowski n →L[ℝ] Minkowski n)}
    (hf : ∀ z ∈ S, HasFDerivAt f (f' z) z) (hf' : ∀ z ∈ S, IsPositiveLorentzMap (f' z))
    {p q : Minkowski n} (hp : p ∈ S) (hq : q ∈ S) (hpq : IsFutureTimelike (q - p)) :
    IsFutureTimelike (f q - f p) ∧
      -lorentzForm (q - p) (q - p) ≤ -lorentzForm (f q - f p) (f q - f p) := by
  have hc : 0 < -lorentzForm (q - p) (q - p) := neg_pos.mpr hpq.1
  refine partI_dual hc fun u hu => ?_
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ S := fun t ht =>
    hS.add_smul_sub_mem hp hq ht
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => lorentzForm u (f (p + t • (q - p))))
        (lorentzForm u (f' (p + t • (q - p)) (q - p))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    have h2 := (hf _ (hmem t ht)).comp_hasDerivAt t h1
    exact (partI_lf u).hasFDerivAt.comp_hasDerivAt t h2
  obtain ⟨t, ht, hteq⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => lorentzForm u (f (p + t • (q - p))))
    (fun t => lorentzForm u (f' (p + t • (q - p)) (q - p))) one_pos
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have h3 : lorentzForm u (f' (p + t • (q - p)) (q - p)) = lorentzForm u (f q - f p) := by
    rw [hteq]; simp
  have hpos := hf' _ (hmem t (Ioo_subset_Icc_self ht))
  rw [← h3]
  refine ⟨hu.lorentzForm_neg (hpos.2 _ hpq), ?_⟩
  have h4 := hu.1.lorentzForm_sq_le (f' (p + t • (q - p)) (q - p))
  have h5 : lorentzForm (f' (p + t • (q - p)) (q - p)) (f' (p + t • (q - p)) (q - p)) =
    lorentzForm (q - p) (q - p) := hpos.1 _ _
  rw [h5] at h4
  linarith

private def partI_equiv (A : Minkowski n →L[ℝ] Minkowski n) (hA : IsPositiveLorentzMap A) :
    Minkowski n ≃L[ℝ] Minkowski n :=
  (LinearEquiv.ofBijective (A : Minkowski n →ₗ[ℝ] Minkowski n)
  hA.1.bijective).toContinuousLinearEquiv

private theorem partI_equiv_coe (A : Minkowski n →L[ℝ] Minkowski n) (hA : IsPositiveLorentzMap A) :
    (partI_equiv A hA : Minkowski n →L[ℝ] Minkowski n) = A := by
  refine ContinuousLinearMap.ext fun x => ?_
  rfl

private theorem partI_symm_pos (A : Minkowski n →L[ℝ] Minkowski n) (hA : IsPositiveLorentzMap A) :
    IsPositiveLorentzMap ((partI_equiv A hA).symm : Minkowski n →L[ℝ] Minkowski n) := by
  have key : ∀ x, A ((partI_equiv A hA).symm x) = x := fun x =>
    (partI_equiv A hA).apply_symm_apply x
  constructor
  · intro x y
    have := hA.1 ((partI_equiv A hA).symm x) ((partI_equiv A hA).symm y)
    rw [key, key] at this
    exact this.symm
  · intro x hx
    refine (hA.isFutureTimelike_iff _).mp ?_
    have := key x
    change IsFutureTimelike (A ((partI_equiv A hA).symm x))
    rwa [this]

open Classical in
private theorem partI_local {Φ : Minkowski n → Minkowski n} (hsm : ContDiffOn ℝ 1 Φ (Cone n))
    (hpos : ∀ y ∈ Cone n, IsPositiveLorentzMap (fderiv ℝ Φ y))
    (hQ : ∀ y ∈ Cone n, lorentzForm (Φ y) (Φ y) = lorentzForm y y)
    {x₀ : Minkowski n} (hx₀ : x₀ ∈ Cone n) :
    ∃ A : Minkowski n →L[ℝ] Minkowski n, ∀ᶠ x in 𝓝 x₀, Φ x = A x := by
  have hO : IsOpen (Cone n) := isOpen_setOf_isFutureTimelike n
  have hconv : Convex ℝ (Cone n) := convex_setOf_isFutureTimelike n
  have hfd : ∀ y ∈ Cone n, HasFDerivAt Φ (fderiv ℝ Φ y) y := fun y hy =>
    ((hsm.contDiffAt (hO.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have hcd : ContDiffAt ℝ 1 Φ x₀ := hsm.contDiffAt (hO.mem_nhds hx₀)
  have hE : HasFDerivAt Φ (partI_equiv _ (hpos x₀ hx₀) : Minkowski n →L[ℝ] Minkowski n) x₀ := by
    rw [partI_equiv_coe]; exact hfd x₀ hx₀
  set e := hcd.toOpenPartialHomeomorph Φ hE one_ne_zero with he
  have hecoe : ∀ x, e x = Φ x := fun x => rfl
  have hx₀s : x₀ ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hE one_ne_zero
  have hN : IsOpen (e.target ∩ e.symm ⁻¹' (Cone n)) := e.isOpen_inter_preimage_symm hO
  have hmN : Φ x₀ ∈ e.target ∩ e.symm ⁻¹' (Cone n) := by
    refine ⟨e.map_source hx₀s, ?_⟩
    change e.symm (e x₀) ∈ Cone n
    rw [e.left_inv hx₀s]; exact hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hN _ hmN
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ Cone n ∧ x ∈ e.source ∧ Φ x ∈ Metric.ball (Φ x₀) ρ :=
    Filter.Eventually.and (hO.mem_nhds hx₀) (Filter.Eventually.and (e.open_source.mem_nhds hx₀s)
      (hcd.continuousAt (Metric.ball_mem_nhds _ hρ)))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have key : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball x₀ δ, IsFutureTimelike (y - x) →
      lorentzForm (Φ x) (Φ y) = lorentzForm x y := by
    intro x hx y hy hxy
    obtain ⟨hxC, hxs, hxb⟩ := hδb x hx
    obtain ⟨hyC, hys, hyb⟩ := hδb y hy
    obtain ⟨h1, h2⟩ := partI_mono hconv hfd hpos hxC hyC hxy
    have hinv := partI_mono (S := Metric.ball (Φ x₀) ρ) (convex_ball _ _) (f := e.symm)
      (f' := fun z => if h : e.symm z ∈ Cone n then
        ((partI_equiv _ (hpos _ h)).symm : Minkowski n →L[ℝ] Minkowski n) else 0)
      (fun z hz => by
        have hz' := hball hz
        have hzC : e.symm z ∈ Cone n := hz'.2
        simp only [dite_eq_left hzC]
        refine e.hasFDerivAt_symm hz'.1 ?_
        rw [partI_equiv_coe]; exact hfd _ hzC)
      (fun z hz => by
        have hzC : e.symm z ∈ Cone n := (hball hz).2
        simp only [dite_eq_left hzC]
        exact partI_symm_pos _ _) hxb hyb h1
    have ex : e.symm (Φ x) = x := e.left_inv hxs
    have ey : e.symm (Φ y) = y := e.left_inv hys
    rw [ex, ey] at hinv
    have h3 : lorentzForm (Φ y - Φ x) (Φ y - Φ x) = lorentzForm (y - x) (y - x) := by
      linarith [hinv.2]
    simp only [map_sub, LinearMap.sub_apply, hQ x hxC, hQ y hyC, lorentzForm_comm (Φ y) (Φ x),
      lorentzForm_comm y x] at h3
    linarith
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧ x₀ + c • x₀ ∈ Metric.ball x₀ δ := by
    have hcont : Tendsto (fun c : ℝ => x₀ + c • x₀) (𝓝[>] 0) (𝓝 x₀) := by
      have : Continuous (fun c : ℝ => x₀ + c • x₀) := by fun_prop
      have h := this.tendsto 0
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨c, h1, h2⟩ := ((hcont.eventually (Metric.ball_mem_nhds x₀ hδ)).and
      self_mem_nhdsWithin).exists
    exact ⟨c, h2, h1⟩
  set y₁ := x₀ + c • x₀ with hy₁
  have hy₁C : y₁ ∈ Cone n := (hδb _ hcb).1
  have hd : y₁ - x₀ ∈ Cone n := by
    rw [hy₁, add_sub_cancel_left]; exact IsFutureTimelike.smul hx₀ hc
  refine ⟨fderiv ℝ Φ y₁, ?_⟩
  have hev2 : ∀ᶠ x in 𝓝 x₀, y₁ - x ∈ Cone n :=
    (continuous_const.sub continuous_id).continuousAt.eventually (hO.mem_nhds hd)
  filter_upwards [hev2, Metric.ball_mem_nhds x₀ hδ] with x hx hxb
  have hev3 : ∀ᶠ y in 𝓝 y₁, y - x ∈ Cone n :=
    (continuous_id.sub continuous_const).continuousAt.eventually (hO.mem_nhds hx)
  have hev4 : (fun y => partI_lf (Φ x) (Φ y)) =ᶠ[𝓝 y₁] fun y => partI_lf x y := by
    filter_upwards [hev3, Metric.isOpen_ball.mem_nhds hcb] with y hy hyb
    exact key x hxb y hyb hy
  have hD1 := (partI_lf (Φ x)).hasFDerivAt.comp y₁ (hfd y₁ hy₁C)
  have hD2 : HasFDerivAt (fun y => partI_lf (Φ x) (Φ y)) (partI_lf x) y₁ :=
    (partI_lf x).hasFDerivAt.congr_of_eventuallyEq hev4
  have hD := hD1.unique hD2
  refine eq_of_forall_lorentzForm_eq fun z => ?_
  obtain ⟨b, rfl⟩ := (hpos y₁ hy₁C).1.bijective.2 z
  have h5 := congrArg (fun A : Minkowski n →L[ℝ] ℝ => A b) hD
  have h6 : lorentzForm (Φ x) (fderiv ℝ Φ y₁ b) = lorentzForm x b := h5
  rw [h6]
  exact ((hpos y₁ hy₁C).1 x b).symm

private theorem partI_const {Φ : Minkowski n → Minkowski n} (hsm : ContDiffOn ℝ 1 Φ (Cone n))
    (hpos : ∀ y ∈ Cone n, IsPositiveLorentzMap (fderiv ℝ Φ y))
    (hQ : ∀ y ∈ Cone n, lorentzForm (Φ y) (Φ y) = lorentzForm y y)
    {x y : Minkowski n} (hx : x ∈ Cone n) (hy : y ∈ Cone n) : fderiv ℝ Φ x = fderiv ℝ Φ y := by
  have hO : IsOpen (Cone n) := isOpen_setOf_isFutureTimelike n
  have h0 : ∀ z ∈ Cone n, HasFDerivAt (fderiv ℝ Φ)
      (0 : Minkowski n →L[ℝ] (Minkowski n →L[ℝ] Minkowski n)) z := by
    intro z hz
    obtain ⟨A, hA⟩ := partI_local hsm hpos hQ hz
    have h1 : fderiv ℝ Φ =ᶠ[𝓝 z] fun _ => A := by
      filter_upwards [hA.eventually_nhds] with w hw
      have : Φ =ᶠ[𝓝 w] A := hw
      rw [this.fderiv_eq]; exact A.fderiv
    exact (hasFDerivAt_const A z).congr_of_eventuallyEq h1
  exact hO.is_const_of_fderiv_eq_zero (isConnected_setOf_isFutureTimelike n).isPreconnected
    (fun z hz => (h0 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h0 z hz).fderiv) hx hy

private theorem partI_hat_coe (F : Hyperboloid n → Hyperboloid n) (x : Hyperboloid n) :
    hat F x = F x := by
  have hx : IsFutureTimelike (x : Minkowski n) := Hyperboloid.isFutureTimelike x
  have h1 : timeNorm (x : Minkowski n) = 1 := by
    rw [timeNorm, Hyperboloid.lorentzForm_self_eq_neg_one, neg_neg, Real.sqrt_one]
  have h2 : nrm (x : Minkowski n) hx = x := by
    apply Hyperboloid.ext; change (timeNorm (x : Minkowski n))⁻¹ • (x : Minkowski n) = x
    rw [h1]; simp
  rw [hat, dite_eq_left hx, h2, h1, one_smul]

private theorem partI_timeNorm_smul (y : Minkowski n) {t : ℝ} (ht : 0 < t) :
    timeNorm (t • y) = t * timeNorm y := by
  rw [timeNorm, timeNorm]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show -(t * (t * lorentzForm y y)) = t ^ 2 * (-lorentzForm y y) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

private theorem partI_hat_smul (F : Hyperboloid n → Hyperboloid n) {y : Minkowski n}
    (hy : y ∈ Cone n) {t : ℝ} (ht : 0 < t) : hat F (t • y) = t • hat F y := by
  have hy' : IsFutureTimelike y := hy
  have h2 : nrm (t • y) (hy'.smul ht) = nrm y hy' := by
    apply Hyperboloid.ext
    change (timeNorm (t • y))⁻¹ • (t • y) = (timeNorm y)⁻¹ • y
    rw [partI_timeNorm_smul y ht, smul_smul]
    congr 1
    have := hy'.1.timeNorm_pos.ne'
    field_simp
  rw [hat, hat, dite_eq_left hy', dite_eq_left (hy'.smul ht), h2,
    partI_timeNorm_smul y ht, smul_smul]

private theorem partI_hat_sq (F : Hyperboloid n → Hyperboloid n) {y : Minkowski n}
    (hy : y ∈ Cone n) : lorentzForm (hat F y) (hat F y) = lorentzForm y y := by
  have hy' : IsFutureTimelike y := hy
  rw [hat, dite_eq_left hy']
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Hyperboloid.lorentzForm_self_eq_neg_one]
  have := hy'.1.timeNorm_sq
  nlinarith

private theorem partI_hat_mem (F : Hyperboloid n → Hyperboloid n) {y : Minkowski n}
    (hy : y ∈ Cone n) : IsFutureTimelike (hat F y) := by
  have hy' : IsFutureTimelike y := hy
  rw [hat, dite_eq_left hy']
  exact (Hyperboloid.isFutureTimelike _).smul hy'.1.timeNorm_pos

private theorem partI_euler {F : Hyperboloid n → Hyperboloid n}
    (hsm : ContDiffOn ℝ 1 (hat F) (Cone n)) {y : Minkowski n} (hy : y ∈ Cone n) :
    fderiv ℝ (hat F) y y = hat F y := by
  have hO : IsOpen (Cone n) := isOpen_setOf_isFutureTimelike n
  have hfd : HasFDerivAt (hat F) (fderiv ℝ (hat F) y) y :=
    ((hsm.contDiffAt (hO.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have h2 : HasDerivAt (fun t : ℝ => hat F (t • y)) (fderiv ℝ (hat F) y y) 1 := by
    have hfd' : HasFDerivAt (hat F) (fderiv ℝ (hat F) y) ((1 : ℝ) • y) := by rwa [one_smul]
    exact hfd'.comp_hasDerivAt (1 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => t • hat F y) (hat F y) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (hat F y)
  have h4 : (fun t : ℝ => hat F (t • y)) =ᶠ[𝓝 1] fun t => t • hat F y := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact partI_hat_smul F hy ht
  exact h2.unique (h3.congr_of_eventuallyEq h4)

private theorem partI_fderiv_smul {F : Hyperboloid n → Hyperboloid n}
    (hsm : ContDiffOn ℝ 1 (hat F) (Cone n)) {y : Minkowski n} (hy : y ∈ Cone n) {t : ℝ}
    (ht : 0 < t) : fderiv ℝ (hat F) (t • y) = fderiv ℝ (hat F) y := by
  have hO : IsOpen (Cone n) := isOpen_setOf_isFutureTimelike n
  have hfd : ∀ z ∈ Cone n, HasFDerivAt (hat F) (fderiv ℝ (hat F) z) z := fun z hz =>
    ((hsm.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hty : t • y ∈ Cone n := IsFutureTimelike.smul hy ht
  have h1 : HasFDerivAt (fun z : Minkowski n => t • z)
      (t • ContinuousLinearMap.id ℝ (Minkowski n)) y := (hasFDerivAt_id y).const_smul t
  have h2 := (hfd _ hty).comp y h1
  have h3 := (hfd y hy).const_smul t
  have h4 : (hat F ∘ fun z : Minkowski n => t • z) =ᶠ[𝓝 y] fun z => t • hat F z := by
    filter_upwards [hO.mem_nhds hy] with z hz
    exact partI_hat_smul F hz ht
  have h5 := h2.unique (h3.congr_of_eventuallyEq h4)
  refine ContinuousLinearMap.ext fun v => ?_
  have h6 := congrArg (fun A : Minkowski n →L[ℝ] Minkowski n => A v) h5
  have h7 : fderiv ℝ (hat F) (t • y) (t • v) = t • fderiv ℝ (hat F) y v := h6
  rw [map_smul] at h7
  exact smul_right_injective _ ht.ne' h7

private theorem partI_pos {F : Hyperboloid n → Hyperboloid n}
    (hsm : ContDiffOn ℝ 1 (hat F) (Cone n))
    (hiso : ∀ (x : Hyperboloid n) (u v : Minkowski n),
      lorentzForm (fderiv ℝ (hat F) x u) (fderiv ℝ (hat F) x v) = lorentzForm u v)
    {y : Minkowski n} (hy : y ∈ Cone n) : IsPositiveLorentzMap (fderiv ℝ (hat F) y) := by
  have hy' : IsFutureTimelike y := hy
  have h1 : fderiv ℝ (hat F) (nrm y hy' : Minkowski n) = fderiv ℝ (hat F) y :=
    partI_fderiv_smul hsm hy (inv_pos.mpr hy'.1.timeNorm_pos)
  have hL : IsLorentzMap (fderiv ℝ (hat F) y) := fun u v => by
    have := hiso (nrm y hy') u v
    rwa [h1] at this
  refine ⟨hL, fun v hv => ?_⟩
  refine (partI_hat_mem F hy).isFutureTimelike_of_lorentzForm_neg ?_ ?_
  · rw [IsTimelike, hL]; exact hv.1
  · rw [← partI_euler hsm hy, hL]; exact hy'.lorentzForm_neg hv

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem I1_end {F : Hyperboloid n → Hyperboloid n} (hsm : ContDiffOn ℝ 1 (hat F) (Cone n))
    (hiso : ∀ (x : Hyperboloid n) (u v : Minkowski n),
      lorentzForm (fderiv ℝ (hat F) x u) (fderiv ℝ (hat F) x v) = lorentzForm u v) :
    ∃ g : G, ∀ x, F x = L.act g x := by
  have hpos : ∀ y ∈ Cone n, IsPositiveLorentzMap (fderiv ℝ (hat F) y) := fun y hy =>
    partI_pos hsm hiso hy
  have ho : (Hyperboloid.origin n : Minkowski n) ∈ Cone n := Hyperboloid.isFutureTimelike _
  obtain ⟨g, hg⟩ := L.surj _ (hpos _ ho)
  refine ⟨g, fun x => ?_⟩
  have hx : (x : Minkowski n) ∈ Cone n := Hyperboloid.isFutureTimelike _
  apply Hyperboloid.ext
  rw [LM.coe_act, hg, partI_const hsm hpos (fun y hy => partI_hat_sq F hy) ho hx,
    partI_euler hsm hx, partI_hat_coe]

end Mostow

end PartI

noncomputable section MainAsm

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
set_option maxSynthPendingDepth 3
namespace Mostow
variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure] (L : LM G n)

private theorem mTimeNorm (x : Hyperboloid n) : timeNorm (x : Minkowski n) = 1 := by
  rw [timeNorm, Hyperboloid.lorentzForm_self_eq_neg_one, neg_neg, Real.sqrt_one]

private theorem mHat_coe (F : Hyperboloid n → Hyperboloid n) (x : Hyperboloid n) :
    hat F (x : Minkowski n) = F x := by
  have hx := Hyperboloid.isFutureTimelike x
  have h1 : nrm (x : Minkowski n) hx = x := by
    apply Hyperboloid.ext
    change (timeNorm (x : Minkowski n))⁻¹ • (x : Minkowski n) = x
    rw [mTimeNorm]; simp
  rw [hat, dite_eq_left hx, h1, mTimeNorm, one_smul]

private theorem mCont {F : Hyperboloid n → Hyperboloid n} (h : ContDiffOn ℝ 1 (hat F) (Cone n)) :
    Continuous F := by
  rw [Hyperboloid.isEmbedding_coe.continuous_iff]
  have : ((↑) : Hyperboloid n → Minkowski n) ∘ F =
      fun x : Hyperboloid n => hat F (x : Minkowski n) := by
    funext x; simp [mHat_coe]
  rw [this]
  exact h.continuousOn.comp_continuous Hyperboloid.continuous_coe
    fun x => Hyperboloid.isFutureTimelike x

private theorem mCone_open : IsOpen (Cone n) := isOpen_setOf_isFutureTimelike n

private theorem mDetCont {F : Hyperboloid n → Hyperboloid n} (h : ContDiffOn ℝ 1 (hat F) (Cone n)) :
    Continuous fun x : Hyperboloid n => |(fderiv ℝ (hat F) (x : Minkowski n)).det| := by
  have h1 : ContinuousOn (fderiv ℝ (hat F)) (Cone n) :=
    h.continuousOn_fderiv_of_isOpen mCone_open le_rfl
  have h2 : Continuous fun x : Hyperboloid n => fderiv ℝ (hat F) (x : Minkowski n) :=
    h1.comp_continuous Hyperboloid.continuous_coe fun x => Hyperboloid.isFutureTimelike x
  exact (ContinuousLinearMap.continuous_det.comp h2).abs

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem mDetRho (g : G) : |(L.ρ g).det| = 1 := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    LinearMap.toMatrix (standardBasis n) (standardBasis n) (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n)
    with hA
  have hAl : matrixToLin A = (L.ρ g : Minkowski n →ₗ[ℝ] Minkowski n) := by
    rw [hA]; exact Matrix.toLin_toMatrix (standardBasis n) (standardBasis n) _
  have h1 : IsLorentzMap (matrixToLin A) := by rw [hAl]; exact (L.pos g).1
  have h2 : (L.ρ g).det = A.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (standardBasis n)]
  rw [h2]
  rcases det_eq_one_or_neg_one_of_isLorentzMap h1 with h | h <;> rw [h] <;> norm_num

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem mHat_equi {F : Hyperboloid n → Hyperboloid n} {a b : G}
    (h : ∀ x, F (L.act a x) = L.act b (F x)) {y : Minkowski n} (hy : y ∈ Cone n) :
    hat F (L.ρ a y) = L.ρ b (hat F y) := by
  have hy' : IsFutureTimelike y := hy
  have hay : IsFutureTimelike (L.ρ a y) := (L.pos a).2 y hy'
  have ht : timeNorm (L.ρ a y) = timeNorm y := by simp [timeNorm, L.form]
  have hn : nrm (L.ρ a y) hay = L.act a (nrm y hy') := by
    apply Hyperboloid.ext
    change (timeNorm (L.ρ a y))⁻¹ • L.ρ a y = L.ρ a ((timeNorm y)⁻¹ • y)
    rw [ht, map_smul]
  rw [hat, dite_eq_left hay, hat, dite_eq_left hy', hn, h, ht, map_smul]; rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem mDet_equi {F : Hyperboloid n → Hyperboloid n} {a b : G}
    (hs : ContDiffOn ℝ 1 (hat F) (Cone n))
    (h : ∀ x, F (L.act a x) = L.act b (F x)) (x : Hyperboloid n) :
    |(fderiv ℝ (hat F) (L.act a x : Minkowski n)).det| =
      |(fderiv ℝ (hat F) (x : Minkowski n)).det| := by
  have hx : (x : Minkowski n) ∈ Cone n := Hyperboloid.isFutureTimelike x
  have hax : L.ρ a (x : Minkowski n) ∈ Cone n := (L.pos a).2 _ hx
  have hd : ∀ y ∈ Cone n, DifferentiableAt ℝ (hat F) y := fun y hy =>
    (hs.differentiableOn one_ne_zero).differentiableAt (mCone_open.mem_nhds hy)
  have e1 : HasFDerivAt (fun y => hat F (L.ρ a y))
      ((fderiv ℝ (hat F) (L.ρ a (x : Minkowski n))).comp (L.ρ a)) (x : Minkowski n) :=
    (hd _ hax).hasFDerivAt.comp _ (L.ρ a).hasFDerivAt
  have e2 : HasFDerivAt (fun y => L.ρ b (hat F y))
      ((L.ρ b).comp (fderiv ℝ (hat F) (x : Minkowski n))) (x : Minkowski n) :=
    (L.ρ b).hasFDerivAt.comp _ (hd _ hx).hasFDerivAt
  have e3 : HasFDerivAt (fun y => hat F (L.ρ a y))
      ((L.ρ b).comp (fderiv ℝ (hat F) (x : Minkowski n))) (x : Minkowski n) :=
    e2.congr_of_eventuallyEq (by
      filter_upwards [mCone_open.mem_nhds hx] with y hy using mHat_equi L h hy)
  have e4 := congrArg (fun T : Minkowski n →L[ℝ] Minkowski n => |T.det|) (e1.unique e3)
  have hm : ∀ A B : Minkowski n →L[ℝ] Minkowski n, (A.comp B).det = A.det * B.det := fun A B => by
    simp only [ContinuousLinearMap.det]
    exact LinearMap.det_comp _ _
  simp only [hm, abs_mul, mDetRho, mul_one, one_mul] at e4
  exact e4

/-- output of the barycenter construction -/
private structure Pipe {Γ Λ : Subgroup G} (D D' : Set G) (f : Γ ≃* Λ) (s : ℝ)
    (σ : Hyperboloid n → Measure (Sph n)) (F : Hyperboloid n → Hyperboloid n) : Prop where
  bal : ∀ x, Bal (σ x) (F x)
  sm : ContDiffOn ℝ 1 (hat F) (Cone n)
  eq : ∀ (γ : Γ) x, F (L.act γ x) = L.act (f γ) (F x)
  jac : ∀ x : Hyperboloid n, |(fderiv ℝ (hat F) (x : Minkowski n)).det| ≤ (s / (n - 1)) ^ n

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem mPipe (hn : 3 ≤ n) {Γ Λ : Subgroup G} (D D' : Set G) (f : Γ ≃* Λ) {s : ℝ}
    (hs : 0 < s) {σ : Hyperboloid n → Measure (Sph n)} (hσ : Adm L f s σ)
    (ha : ∀ x ξ, σ x {ξ} < 1 / 2) : ∃ F, Pipe L D D' f s σ F := by
  have hu : ∀ x, ∃! y, Bal (σ x) y := fun x => by
    have := hσ.prob x
    exact E1_bary (by omega) (σ x) (ha x)
  choose F hF using hu
  have hb : ∀ x, Bal (σ x) (F x) := fun x => (hF x).1
  have hsm := E2_smooth L (by omega) f hσ ha hb
  refine ⟨F, hb, hsm, fun γ x => ?_, fun x =>
    E4_jac L hn f hs hσ ha hb hsm _ (Hyperboloid.isFutureTimelike x)⟩
  have := hσ.prob x
  refine ((hF (L.act γ x)).2 _ ?_).symm
  change Bal _ _
  rw [hσ.equi]
  exact E3_equi L (hb x) _

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure] in
private theorem mBad {D : Set G} (hD : μ D ≠ ⊤) (_hDm : NullMeasurableSet D μ) {J : G → ℝ}
    (hJ : Measurable J)
    {c δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hc1 : 1 ≤ c) (hc : ∀ g, J g ≤ c)
    (hint : μ D ≤ ∫⁻ g in D, ENNReal.ofReal (J g) ∂μ) :
    δ * (μ ({g | J g ≤ 1 - δ} ∩ D)).toReal ≤ (c - 1) * (μ D).toReal := by
  set A := {g | J g ≤ 1 - δ} with hA
  have hAm : MeasurableSet A := measurableSet_le hJ measurable_const
  have h1 : ∫⁻ g in D, ENNReal.ofReal (J g) ∂μ ≤
      ENNReal.ofReal (1 - δ) * μ (A ∩ D) + ENNReal.ofReal c * μ (Aᶜ ∩ D) := by
    rw [← lintegral_add_compl _ hAm]
    refine add_le_add ?_ ?_
    · rw [Measure.restrict_restrict hAm]
      calc _ ≤ ∫⁻ _ in A ∩ D, ENNReal.ofReal (1 - δ) ∂μ := by
            rw [← Measure.restrict_restrict hAm]
            exact setLIntegral_mono measurable_const fun g hg => ENNReal.ofReal_le_ofReal hg
        _ = _ := by rw [setLIntegral_const]
    · rw [Measure.restrict_restrict hAm.compl]
      calc _ ≤ ∫⁻ _ in Aᶜ ∩ D, ENNReal.ofReal c ∂μ :=
            lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hc g)
        _ = _ := by rw [setLIntegral_const]
  have h2 : μ (A ∩ D) + μ (Aᶜ ∩ D) = μ D := by
    have := measure_inter_add_sdiff (μ := μ) D hAm
    rwa [inter_comm D A, sdiff_eq, inter_comm D Aᶜ] at this
  have ha : μ (A ∩ D) ≠ ⊤ := ne_top_of_le_ne_top hD (measure_mono inter_subset_right)
  have hb : μ (Aᶜ ∩ D) ≠ ⊤ := ne_top_of_le_ne_top hD (measure_mono inter_subset_right)
  have h3 := ENNReal.toReal_mono (by finiteness) (hint.trans h1)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at h3
  have h4 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add ha hb] at h4
  have : 0 ≤ (μ (A ∩ D)).toReal := ENNReal.toReal_nonneg
  nlinarith

private theorem mLe (hn : 3 ≤ n) [μ.IsMulRightInvariant] {Γ Λ : Subgroup G} {D D' : Set G}
    (h : Lat μ Γ D) (h' : Lat μ Λ D') (f : Γ ≃* Λ) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    {σ σ' : Hyperboloid n → Measure (Sph n)} (hσ : Adm L f s σ) (hσ' : Adm L f.symm s' σ')
    {F F' : Hyperboloid n → Hyperboloid n} (P : Pipe L D D' f s σ F)
    (P' : Pipe L D' D f.symm s' σ' F') :
    μ D' ≤ ∫⁻ g in D, ENNReal.ofReal
      |(fderiv ℝ (hat F) (L.act g (Hyperboloid.origin n) : Minkowski n)).det| ∂μ := by
  have hsurj : Function.Surjective F :=
    F3_surj μ L hn h' h f.symm hs' hs hσ' hσ P'.bal P.bal (mCont P'.sm) (mCont P.sm) P'.eq P.eq
  exact G1_covol μ L hn h h' f P.sm hsurj P.eq

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] in
private theorem mActCont : Continuous fun g : G => L.act g (Hyperboloid.origin n) := by
  rw [Hyperboloid.isEmbedding_coe.continuous_iff]
  exact L.cont.clm_apply continuous_const

set_option maxHeartbeats 2000000 in
-- Final assembly: the whole limit argument is one long proof.
include L in
private theorem main (hn : 3 ≤ n) {Γ Λ : Subgroup G} {D D' : Set G} (h : Lat μ Γ D)
    (h' : Lat μ Λ D')
    (f : Γ ≃* Λ) : ∃ g : G, ∀ γ : Γ, (f γ : G) = g * γ * g⁻¹ := by
  have : μ.IsMulRightInvariant := B1_right_inv μ h
  have hn1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨B, hB⟩ := D1_exists μ L hn h f
  obtain ⟨B', hB'⟩ := D1_exists μ L hn h' f.symm
  set s : ℕ → ℝ := fun k => (n : ℝ) - 1 + 1 / ((k : ℝ) + 1) with hsdef
  have hs1 : ∀ k, (n : ℝ) - 1 < s k := fun k => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simp only [hsdef]; linarith
  have hs2 : ∀ k, s k ≤ n := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [hsdef]; linarith
  have hs0 : ∀ k, 0 < s k := fun k => by linarith [hs1 k]
  have hslim : Tendsto s atTop (𝓝 ((n : ℝ) - 1)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add ((n : ℝ) - 1)
    simpa [hsdef] using this
  choose σ hσ hσa hσr using fun k => hB (s k) (hs1 k) (hs2 k)
  choose σ' hσ' hσa' hσr' using fun k => hB' (s k) (hs1 k) (hs2 k)
  have hat1 : ∀ k x ξ, σ k x {ξ} < 1 / 2 := fun k x ξ => by rw [hσa]; simp
  have hat2 : ∀ k x ξ, σ' k x {ξ} < 1 / 2 := fun k x ξ => by rw [hσa']; simp
  choose F P using fun k => mPipe L hn D D' f (hs0 k) (hσ k) (hat1 k)
  choose F' P' using fun k => mPipe L hn D' D f.symm (hs0 k) (hσ' k) (hat2 k)
  set c : ℕ → ℝ := fun k => (s k / ((n : ℝ) - 1)) ^ n with hcdef
  have hpos : (0 : ℝ) < n - 1 := by linarith
  have hc1 : ∀ k, 1 ≤ c k := fun k =>
    one_le_pow₀ (by rw [one_le_div hpos]; exact (hs1 k).le)
  have hclim : Tendsto c atTop (𝓝 1) := by
    have h1 := (hslim.div_const ((n : ℝ) - 1)).pow n
    rwa [div_self hpos.ne', one_pow] at h1
  have key1 := fun k => mLe μ L hn h h' f (hs0 k) (hs0 k) (hσ k) (hσ' k) (P k) (P' k)
  have key2 := fun k => mLe μ L hn h' h f.symm (hs0 k) (hs0 k) (hσ' k) (hσ k) (P' k) (P k)
  have hle : ∀ (E E' : Set G) (J : ℕ → G → ℝ), μ E ≠ ⊤ → μ E' ≠ ⊤ → (∀ k g, J k g ≤ c k) →
      (∀ k, μ E' ≤ ∫⁻ g in E, ENNReal.ofReal (J k g) ∂μ) → μ E' ≤ μ E := by
    intro E E' J hE hE' hJ hint
    have h1 : ∀ k, (μ E').toReal ≤ c k * (μ E).toReal := fun k => by
      have h2 : μ E' ≤ ENNReal.ofReal (c k) * μ E := by
        refine (hint k).trans ?_
        calc _ ≤ ∫⁻ _ in E, ENNReal.ofReal (c k) ∂μ :=
              lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hJ k g)
          _ = _ := by rw [setLIntegral_const]
      have h3 := ENNReal.toReal_mono (by finiteness) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hc1 k])] at h3
    have h4 : (μ E').toReal ≤ 1 * (μ E).toReal :=
      ge_of_tendsto' (hclim.mul_const _) h1
    rw [one_mul] at h4
    exact (ENNReal.toReal_le_toReal hE' hE).1 h4
  have hvol : μ D ≤ μ D' := hle D' D _ h'.fin h.fin (fun k g => (P' k).jac _) key2
  have hJm : ∀ {F : Hyperboloid n → Hyperboloid n}, ContDiffOn ℝ 1 (hat F) (Cone n) →
      Measurable fun g : G =>
        |(fderiv ℝ (hat F) (L.act g (Hyperboloid.origin n) : Minkowski n)).det| := fun hF =>
    ((mDetCont hF).comp (mActCont L)).measurable
  -- the limit family
  obtain ⟨U, τ, hU, hτ, hlim⟩ := D2_limit L hn f hpos hslim hσ hσr
  obtain ⟨δ, hδ, s1, hs1', hstab⟩ := E6_stab (G := G) L hn
  have hgood : ∀ (x : Hyperboloid n) (r : ℝ), 0 < r → ∀ᶠ k in (U : Filter ℕ), ∃ x', dist x x' < r ∧
      ∀ w : Minkowski n, lorentzForm (F k x' : Minkowski n) w = 0 →
      ∫ ξ, (lorentzForm w (nul ξ) / lorentzForm (F k x' : Minkowski n) (nul ξ)) ^ 2 ∂(σ k x')
        ≤ 2 / 5 * lorentzForm w w := by
    intro x r hr
    obtain ⟨κ, hκ, hκ'⟩ := H4_good μ L h x hr
    set δ' := min δ (1 / 2) with hδ'
    have hδ0 : 0 < δ' := lt_min hδ (by norm_num)
    have hδ1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hsmall :
        Tendsto (fun k => ENNReal.ofReal ((c k - 1) * (μ D).toReal / δ')) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => (c k - 1) * (μ D).toReal / δ') atTop (𝓝 0) := by
        simpa using ((hclim.sub_const 1).mul_const (μ D).toReal).div_const δ'
      simpa using ENNReal.tendsto_ofReal h1
    have hev : ∀ᶠ k in atTop, ENNReal.ofReal ((c k - 1) * (μ D).toReal / δ') < κ ∧ s k < s1 :=
      (hsmall.eventually (gt_mem_nhds hκ)).and (hslim.eventually (gt_mem_nhds hs1'))
    filter_upwards [hU hev] with k hk
    set J : Hyperboloid n → ℝ := fun x => |(fderiv ℝ (hat (F k)) (x : Minkowski n)).det| - (1 - δ')
    have hbad := mBad μ h.fin h.fund.nullMeasurableSet (hJm (P k).sm) hδ0 hδ1 (hc1 k)
      (fun g => (P k).jac _) (hvol.trans (key1 k))
    have hbad' : μ ({g | J (L.act g (Hyperboloid.origin n)) ≤ 0} ∩ D) < κ := by
      refine lt_of_le_of_lt ?_ hk.1
      rw [ENNReal.le_ofReal_iff_toReal_le
        (ne_top_of_le_ne_top h.fin (measure_mono inter_subset_right))
        (div_nonneg (mul_nonneg (by linarith [hc1 k]) ENNReal.toReal_nonneg) hδ0.le),
        le_div_iff₀ hδ0, mul_comm]
      simpa only [J, sub_nonpos] using hbad
    obtain ⟨x', hx', hJ⟩ := hκ' J ((mDetCont (P k).sm).sub continuous_const)
      (fun γ x => by simp only [J, mDet_equi L (P k).sm ((P k).eq γ)]) hbad'
    refine ⟨x', hx', hstab f (hs1 k) hk.2 (hσ k) (hat1 k) (P k).bal (P k).sm x' ?_⟩
    have : δ' ≤ δ := min_le_left _ _
    simp only [J] at hJ
    linarith
  have hdich := H2_dich L hn f (fun k => ⟨hs0 k, hs2 k⟩) hσ hτ (fun k => (P k).bal) U hlim hgood
  have hτa : ∀ x ξ, τ x {ξ} < 1 / 2 := H3_noatom L f hpos hτ hdich
    (fun q => H1_nofix μ L (by omega) h' q)
  obtain ⟨F₀, P₀⟩ := mPipe L hn D D' f hpos hτ hτa
  have key := mLe μ L hn h h' f hpos (hs0 0) hτ (hσ' 0) P₀ (P' 0)
  have hjac : ∀ x : Hyperboloid n, |(fderiv ℝ (hat F₀) (x : Minkowski n)).det| ≤ 1 := fun x => by
    have := P₀.jac x
    rwa [div_self hpos.ne', one_pow] at this
  have hone : ∀ x : Hyperboloid n, |(fderiv ℝ (hat F₀) (x : Minkowski n)).det| = 1 := by
    intro x
    by_contra hne
    have hlt := lt_of_le_of_ne (hjac x) hne
    set d := |(fderiv ℝ (hat F₀) (x : Minkowski n)).det| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    set e := (1 - d) / 2 with he
    have he0 : 0 < e := by rw [he]; linarith
    have he1 : e < 1 := by rw [he]; linarith
    have hopen :
        ∀ᶠ x' : Hyperboloid n in 𝓝 x, |(fderiv ℝ (hat F₀) (x' : Minkowski n)).det| < 1 - e :=
      (mDetCont P₀.sm).continuousAt.eventually (gt_mem_nhds (by rw [he]; linarith))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hopen
    obtain ⟨κ, hκ, hκ'⟩ := H4_good μ L h x hr
    set J : Hyperboloid n → ℝ := fun x => |(fderiv ℝ (hat F₀) (x : Minkowski n)).det| - (1 - e)
    have hbad := mBad μ h.fin h.fund.nullMeasurableSet (hJm P₀.sm) he0 he1 le_rfl
      (fun g => hjac _) (hvol.trans key)
    have hbad' : μ ({g | J (L.act g (Hyperboloid.origin n)) ≤ 0} ∩ D) < κ := by
      refine lt_of_le_of_lt (le_of_eq ?_) hκ
      have hfin : μ ({g | J (L.act g (Hyperboloid.origin n)) ≤ 0} ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h.fin (measure_mono inter_subset_right)
      have h0 : (μ ({g | J (L.act g (Hyperboloid.origin n)) ≤ 0} ∩ D)).toReal ≤ 0 := by
        have h1 : e * (μ ({g | J (L.act g (Hyperboloid.origin n)) ≤ 0} ∩ D)).toReal ≤ 0 := by
          simpa only [J, sub_nonpos, sub_self, zero_mul] using hbad
        nlinarith [(ENNReal.toReal_nonneg :
          0 ≤ (μ ({g | J (L.act g (Hyperboloid.origin n)) ≤ 0} ∩ D)).toReal)]
      exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg)).resolve_right
        hfin
    obtain ⟨x', hx', hJ⟩ := hκ' J ((mDetCont P₀.sm).sub continuous_const)
      (fun γ x => by simp only [J, mDet_equi L P₀.sm (P₀.eq γ)]) hbad'
    have := hball (by rwa [dist_comm] at hx')
    simp only [J] at hJ
    linarith
  obtain ⟨g, hg⟩ := I1_end L P₀.sm fun x u v =>
    E5_rigid L hn f hτ hτa P₀.bal P₀.sm x (hone x) u v
  refine ⟨g, fun γ => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply L.inj
  have h1 := IsLorentzMap.eq_of_eqOn_hyperboloid (L.pos ((f γ : G) * g)).1 (L.pos (g * γ)).1
    fun x => by
      have h2 := P₀.eq γ x
      rw [hg, hg, ← L.act_mul, ← L.act_mul] at h2
      exact (congrArg Hyperboloid.toMinkowski h2).symm
  exact DFunLike.coe_injective h1

end Mostow

end MainAsm

noncomputable section PartA

open MathlibExt.Hyperbolic MeasureTheory Set Filter Topology
open MathlibExt.Geometry.MostowRigidityWanted.Geometry.MostowRigidity
set_option maxSynthPendingDepth 3
namespace Mostow

/-! ### matrices acting on Minkowski space -/

private abbrev AIx (n : ℕ) := Fin n ⊕ Fin 1
private abbrev AO (n : ℕ) := unitary (MatrixSum (Fin n) (Fin 1) ℝ)

private def Ae (n : ℕ) : (AIx n → ℝ) ≃ₗ[ℝ] Minkowski n where
  toFun x := (x (Sum.inr 0), WithLp.toLp 2 fun i => x (Sum.inl i))
  invFun y := Sum.elim (fun i => y.2 i) (fun _ => y.1)
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    funext i
    rcases i with i | i
    · rfl
    · have : i = 0 := Subsingleton.elim _ _
      subst this; rfl
  right_inv y := rfl

@[simp] private theorem Ae_fst {n : ℕ} (x : AIx n → ℝ) : (Ae n x).1 = x (Sum.inr 0) := rfl
@[simp] private theorem Ae_snd {n : ℕ} (x : AIx n → ℝ) (i : Fin n) :
    (Ae n x).2 i = x (Sum.inl i) := rfl

private theorem A_one_zero {n : ℕ} : IsFutureTimelike ((1, 0) : Minkowski n) := by
  refine ⟨?_, by simp⟩
  rw [IsTimelike, lorentzForm_self]; simp

private def AJ (n : ℕ) : Matrix (AIx n) (AIx n) ℝ := pmOneMat

private theorem AJ_mul (n : ℕ) : AJ n * AJ n = 1 := pmOneMat_mul_pmOneMat (Fin n) (Fin 1) ℝ

private theorem AJ_mulVec {n : ℕ} (y : AIx n → ℝ) :
    (AJ n).mulVec y = Sum.elim (fun i => y (Sum.inl i)) (fun i => - y (Sum.inr i)) := by
  rw [AJ, pmOneMat, Matrix.fromBlocks_mulVec]
  funext i
  rcases i with i | i <;> simp [Matrix.neg_mulVec]

private theorem Aform {n : ℕ} (x y : AIx n → ℝ) :
    lorentzForm (Ae n x) (Ae n y) = x ⬝ᵥ (AJ n).mulVec y := by
  rw [AJ_mulVec, lorentzForm_eq_sum]
  simp only [dotProduct, Fintype.sum_sum_type, Ae_fst, Ae_snd, Sum.elim_inl, Sum.elim_inr,
    Fin.isValue, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
  ring

private def APhi (n : ℕ) :
    Matrix (AIx n) (AIx n) ℝ →ₗ[ℝ] (Minkowski n →L[ℝ] Minkowski n) where
  toFun A := LinearMap.toContinuousLinearMap
    ((Ae n).toLinearMap ∘ₗ Matrix.toLin' A ∘ₗ (Ae n).symm.toLinearMap)
  map_add' A B := by apply ContinuousLinearMap.ext; intro x; simp
  map_smul' c A := by apply ContinuousLinearMap.ext; intro x; simp

private theorem APhi_apply {n : ℕ} (A : Matrix (AIx n) (AIx n) ℝ) (x : AIx n → ℝ) :
    APhi n A (Ae n x) = Ae n (A.mulVec x) := by
  simp [APhi]

private theorem APhi_ext {n : ℕ} {S T : Minkowski n →L[ℝ] Minkowski n}
    (h : ∀ x, S (Ae n x) = T (Ae n x)) : S = T := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (Ae n).surjective y
  exact h x

private theorem APhi_one (n : ℕ) : APhi n 1 = 1 := APhi_ext fun x => by
  rw [APhi_apply, Matrix.one_mulVec]; rfl

private theorem APhi_mul {n : ℕ} (A B : Matrix (AIx n) (AIx n) ℝ) :
    APhi n (A * B) = APhi n A * APhi n B := APhi_ext fun x => by
  rw [mul_apply_eq_comp, APhi_apply, APhi_apply, APhi_apply, Matrix.mulVec_mulVec]

private theorem APhi_inj (n : ℕ) : Function.Injective (APhi n) := by
  intro A B h
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have := congrArg (fun T => T (Ae n x)) h
  simp only [APhi_apply] at this
  simpa using (Ae n).injective this

private theorem APhi_closed (n : ℕ) : IsClosedEmbedding (APhi n) :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr (APhi_inj n))

/-- the underlying matrix -/
private def Am {n : ℕ} (A : AO n) : Matrix (AIx n) (AIx n) ℝ :=
  MatrixSum.ofMatrix.symm (A : MatrixSum (Fin n) (Fin 1) ℝ)

private theorem Am_mul {n : ℕ} (A B : AO n) : Am (A * B) = Am A * Am B := rfl
private theorem Am_one {n : ℕ} : Am (1 : AO n) = 1 := rfl
private theorem Am_inj {n : ℕ} : Function.Injective (Am (n := n)) := fun _ _ h => Subtype.ext h

private theorem mem_AO {n : ℕ} (M : Matrix (AIx n) (AIx n) ℝ)
    (h : M.transpose * AJ n * M = AJ n) :
    (MatrixSum.ofMatrix M : MatrixSum (Fin n) (Fin 1) ℝ) ∈
    unitary (MatrixSum (Fin n) (Fin 1) ℝ) := by
  have h1 : (AJ n * M.transpose * AJ n) * M = 1 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc M.transpose, h, AJ_mul]
  have h2 : M * (AJ n * M.transpose * AJ n) = 1 := mul_eq_one_comm.mp h1
  rw [Unitary.mem_iff]
  constructor
  · change AJ n * M.conjTranspose * AJ n * M = 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact h1
  · change M * (AJ n * M.conjTranspose * AJ n) = 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact h2

private theorem AO_eq {n : ℕ} (A : AO n) : (Am A).transpose * AJ n * Am A = AJ n := by
  have h1 : AJ n * (Am A).conjTranspose * AJ n * Am A = 1 := (Unitary.mem_iff.mp A.2).1
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have h2 := congrArg (fun X => AJ n * X) h1
  simp only [← mul_assoc, AJ_mul, one_mul, mul_one] at h2
  exact h2

private theorem A_lorentz {n : ℕ} (A : AO n) : IsLorentzMap (APhi n (Am A)) := by
  intro x y
  obtain ⟨x, rfl⟩ := (Ae n).surjective x
  obtain ⟨y, rfl⟩ := (Ae n).surjective y
  rw [APhi_apply, APhi_apply, Aform, Aform]
  conv_rhs => rw [← AO_eq A]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (Am A).transpose,
    Matrix.vecMul_transpose]

private theorem A_of_lorentz {n : ℕ} (M : Matrix (AIx n) (AIx n) ℝ) (h : IsLorentzMap (APhi n M)) :
    M.transpose * AJ n * M = AJ n := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro y
  refine dotProduct_eq _ _ fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, dotProduct_comm, dotProduct_comm _ x, ← Aform, ← h,
    APhi_apply, APhi_apply, Aform, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ M.transpose, Matrix.vecMul_transpose]

/-! ### sign -/

private def Al {n : ℕ} (A : AO n) : ℝ := Am A (Sum.inr 0) (Sum.inr 0)

private theorem Al_eq {n : ℕ} (A : AO n) : (APhi n (Am A) ((1, 0) : Minkowski n)).1 = Al A := by
  have : ((1, 0) : Minkowski n) = Ae n (Pi.single (Sum.inr 0) 1) := by
    refine Prod.ext ?_ ?_
    · rw [Ae_fst]; simp
    · ext i; rw [Ae_snd]; simp
  rw [this, APhi_apply, Matrix.mulVec_single_one]; rfl

private theorem Al_ne {n : ℕ} (A : AO n) : Al A ≠ 0 := by
  rw [← Al_eq]
  rcases (A_lorentz A).isPositive_or_isNegative with h | h
  · exact (h.2 _ A_one_zero).2.ne'
  · exact (h.2 _ A_one_zero).2.ne

private def Asg {n : ℕ} (A : AO n) : ℝ := Al A * |Al A|⁻¹

private theorem Asg_cases {n : ℕ} (A : AO n) : Asg A = 1 ∨ Asg A = -1 := by
  have h := Al_ne A
  rcases lt_or_gt_of_ne h with h' | h'
  · right; rw [Asg, abs_of_neg h']; field_simp
  · left; rw [Asg, abs_of_pos h']; field_simp

private theorem Asg_mul_self {n : ℕ} (A : AO n) : Asg A * Asg A = 1 := by
  rcases Asg_cases A with h | h <;> rw [h] <;> norm_num

private theorem Asg_mul_Al {n : ℕ} (A : AO n) : 0 < Asg A * Al A := by
  have h := abs_pos.mpr (Al_ne A)
  have : Asg A * Al A = |Al A| := by
    rw [Asg, mul_right_comm, ← abs_mul_abs_self]; field_simp
  rw [this]; exact h

private theorem lorentz_smul {n : ℕ} {T : Minkowski n →L[ℝ] Minkowski n}
    (h : IsLorentzMap T) {c : ℝ}
    (hc : c * c = 1) : IsLorentzMap (c • T) := by
  intro x y
  simp only [smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, hc, one_mul]; exact h x y

private def Aφ {n : ℕ} (A : AO n) : Minkowski n →L[ℝ] Minkowski n := Asg A • APhi n (Am A)

private theorem Aφ_pos {n : ℕ} (A : AO n) : IsPositiveLorentzMap (Aφ A) := by
  refine (isPositiveLorentzMap_iff (lorentz_smul (A_lorentz A) (Asg_mul_self A))).mpr ?_
  change 0 < Asg A * (APhi n (Am A) ((1, 0) : Minkowski n)).1
  rw [Al_eq]; exact Asg_mul_Al A

private theorem Asg_unique {n : ℕ} (A : AO n) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (h : IsPositiveLorentzMap (c • APhi n (Am A))) : c = Asg A := by
  have h1 : 0 < c * Al A := by
    have := (h.2 _ A_one_zero).2
    rw [← Al_eq]; exact this
  have h2 := Asg_mul_Al A
  rcases hc with rfl | rfl <;> rcases Asg_cases A with h' | h' <;> rw [h'] at h2 ⊢ <;> linarith

private theorem Aφ_mul {n : ℕ} (A B : AO n) : Aφ (A * B) = Aφ A * Aφ B := by
  have e : Aφ A * Aφ B = (Asg A * Asg B) • APhi n (Am (A * B)) := by
    rw [Aφ, Aφ, Am_mul, APhi_mul, smul_mul_smul_comm]
  have hp : IsPositiveLorentzMap ((Asg A * Asg B) • APhi n (Am (A * B))) := by
    rw [← e]
    exact ⟨fun x y => IsLorentzMap.comp (Aφ_pos A).1 (Aφ_pos B).1 x y, fun x hx =>
      (Aφ_pos A).2 _ ((Aφ_pos B).2 x hx)⟩
  have hc : Asg A * Asg B = 1 ∨ Asg A * Asg B = -1 := by
    rcases Asg_cases A with h | h <;> rcases Asg_cases B with h' | h' <;> rw [h, h'] <;> norm_num
  rw [e, Aφ, Asg_unique _ hc hp]

private theorem Aφ_one {n : ℕ} : Aφ (1 : AO n) = 1 := by
  have : Asg (1 : AO n) = 1 := by
    simp [Asg, Al, Am_one]
  rw [Aφ, this, Am_one, APhi_one, one_smul]

private def AφHom (n : ℕ) : AO n →* (Minkowski n →L[ℝ] Minkowski n) where
  toFun := Aφ
  map_one' := Aφ_one
  map_mul' := Aφ_mul

/-! ### centre -/

private theorem A_center_of {n : ℕ} (A : AO n) {c : ℝ} (h : Am A = c • 1) :
    A ∈ Subgroup.center (AO n) := by
  rw [Subgroup.mem_center_iff]
  intro B
  apply Am_inj
  rw [Am_mul, Am_mul, h]; simp

/-- Householder-type matrix with respect to `AJ n` (a Lorentz reflection when `vᵀ J v ≠ 0`) -/
private def AR {n : ℕ} (v : AIx n → ℝ) : Matrix (AIx n) (AIx n) ℝ :=
  1 - (2 / (v ⬝ᵥ (AJ n).mulVec v)) • Matrix.vecMulVec v ((AJ n).mulVec v)

private theorem AR_mulVec {n : ℕ} (v x : AIx n → ℝ) :
    (AR v).mulVec x = x - (2 / (v ⬝ᵥ (AJ n).mulVec v) * (((AJ n).mulVec v) ⬝ᵥ x)) • v := by
  rw [AR, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  funext i; simp; ring

private theorem AR_mem {n : ℕ} (v : AIx n → ℝ) (hv : v ⬝ᵥ (AJ n).mulVec v ≠ 0) :
    (AR v).transpose * AJ n * AR v = AJ n := by
  apply A_of_lorentz
  intro x y
  obtain ⟨x, rfl⟩ := (Ae n).surjective x
  obtain ⟨y, rfl⟩ := (Ae n).surjective y
  rw [APhi_apply, APhi_apply, AR_mulVec, AR_mulVec]
  have hx : ∀ z : AIx n → ℝ, (AJ n).mulVec v ⬝ᵥ z = lorentzForm (Ae n v) (Ae n z) := fun z => by
    rw [dotProduct_comm, ← Aform, lorentzForm_comm]
  rw [hx, hx, ← Aform] at *
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [lorentzForm_comm (Ae n x) (Ae n v)]
  field_simp
  ring

private theorem center_scalar {n : ℕ} (A : AO n) (hA : A ∈ Subgroup.center (AO n)) :
    Am A = (Al A) • 1 := by
  have key : ∀ v : AIx n → ℝ, v ⬝ᵥ (AJ n).mulVec v ≠ 0 → ∃ c : ℝ, (Am A).mulVec v = c • v := by
    intro v hv
    have h := (Subgroup.mem_center_iff.mp hA) ⟨MatrixSum.ofMatrix (AR v), mem_AO _ (AR_mem v hv)⟩
    have h' : AR v * Am A = Am A * AR v := congrArg Am h
    have h2 := congrArg (fun M => M.mulVec v) h'
    simp only [← Matrix.mulVec_mulVec] at h2
    rw [AR_mulVec, AR_mulVec, dotProduct_comm _ v, div_mul_cancel₀ _ hv, Matrix.mulVec_sub,
      Matrix.mulVec_smul] at h2
    refine ⟨(1 / (v ⬝ᵥ (AJ n).mulVec v) * (((AJ n).mulVec v) ⬝ᵥ (Am A).mulVec v)), ?_⟩
    funext i
    have := congrFun h2 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    have h3 : 2 / (v ⬝ᵥ (AJ n).mulVec v) = 2 * (1 / (v ⬝ᵥ (AJ n).mulVec v)) := by ring
    rw [h3] at this
    linarith
  have hl : ∀ j, Am A j (Sum.inr 0) = if j = Sum.inr 0 then Al A else 0 := by
    obtain ⟨c, hc⟩ := key (Pi.single (Sum.inr 0) 1) (by rw [AJ_mulVec]; simp)
    rw [Matrix.mulVec_single_one] at hc
    have h0 : ∀ j, Am A j (Sum.inr 0) = c * (Pi.single (Sum.inr 0) 1 : AIx n → ℝ) j :=
      fun j => congrFun hc j
    have hc' : Al A = c := by rw [Al, h0]; simp
    intro j
    rw [h0, hc', Pi.single_apply]; split_ifs <;> simp
  have hi : ∀ (i : Fin n) j, Am A j (Sum.inl i) = if j = Sum.inl i then Al A else 0 := by
    intro i
    obtain ⟨c, hc⟩ := key (Pi.single (Sum.inl i) 1) (by rw [AJ_mulVec]; simp)
    rw [Matrix.mulVec_single_one] at hc
    have h0 : ∀ j, Am A j (Sum.inl i) = c * (Pi.single (Sum.inl i) 1 : AIx n → ℝ) j :=
      fun j => congrFun hc j
    obtain ⟨d, hd⟩ := key (Pi.single (Sum.inl i) 2 + Pi.single (Sum.inr 0) 1) (by
      rw [AJ_mulVec]; simp [add_dotProduct]; norm_num)
    have h1 : ∀ j, Am A j (Sum.inl i) * 2 + Am A j (Sum.inr 0) =
        d * ((Pi.single (Sum.inl i) 2 + Pi.single (Sum.inr 0) 1 : AIx n → ℝ) j) := by
      intro j
      have := congrFun hd j
      rw [Matrix.mulVec_add, Matrix.mulVec_single, Matrix.mulVec_single] at this
      simpa using this
    have e1 := h1 (Sum.inr 0)
    have e2 := h1 (Sum.inl i)
    rw [h0, hl] at e1 e2
    simp at e1 e2
    have hc' : Al A = c := by linarith
    intro j
    rw [h0, hc', Pi.single_apply]; split_ifs <;> simp
  ext j k
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases k with k | k
  · rw [hi]; split_ifs <;> simp
  · have : k = 0 := Subsingleton.elim _ _
    subst this
    rw [hl]; split_ifs <;> simp

private theorem center_φ {n : ℕ} (A : AO n) (hA : A ∈ Subgroup.center (AO n)) : Aφ A = 1 := by
  have h := center_scalar A hA
  have hp := Aφ_pos A
  have h2 : Asg A * Al A = 1 := by
    have e : Aφ A = (Asg A * Al A) • 1 := by rw [Aφ, h, map_smul, APhi_one, smul_smul]
    rw [e] at hp
    have h3 := hp.1 (1, 0) (1, 0)
    have h4 := Asg_mul_Al A
    simp only [smul_apply, one_apply_eq_self, map_smul,
      LinearMap.smul_apply, smul_eq_mul, lorentzForm_self] at h3
    norm_num at h3
    nlinarith
  rw [Aφ, h, map_smul, APhi_one, smul_smul, h2, one_smul]

private theorem Aφ_cont (n : ℕ) : Continuous (Aφ (n := n)) := by
  have h1 : Continuous (Am (n := n)) :=
    (MatrixSum.continuous_ofMatrix_symm (Fin n) (Fin 1) ℝ).comp continuous_subtype_val
  have h2 : Continuous (Al (n := n)) := (continuous_apply_apply (Sum.inr 0) (Sum.inr 0)).comp h1
  have h3 : Continuous (Asg (n := n)) := h2.mul (h2.abs.inv₀ fun A => abs_ne_zero.mpr (Al_ne A))
  exact h3.smul ((APhi_closed n).continuous.comp h1)

private theorem A_center_iff {n : ℕ} (A : AO n) : A ∈ Subgroup.center (AO n) ↔ Aφ A = 1 := by
  refine ⟨center_φ A, fun h => A_center_of A (c := Asg A) ?_⟩
  apply APhi_inj n
  rw [map_smul, APhi_one, ← h, Aφ, smul_smul, Asg_mul_self, one_smul]

private theorem A2_center_closed (n : ℕ) : IsClosed (Subgroup.center (AO n) : Set (AO n)) := by
  have : (Subgroup.center (AO n) : Set (AO n)) = Aφ ⁻¹' {1} := by
    ext A; exact A_center_iff A
  rw [this]
  exact isClosed_singleton.preimage (Aφ_cont n)

private theorem A1_model (n : ℕ) : Nonempty (LM (PO n 1) n) := by
  let ρ : PO n 1 →* (Minkowski n →L[ℝ] Minkowski n) :=
    QuotientGroup.lift (Subgroup.center (AO n)) (AφHom n) (fun A hA => center_φ A hA)
  have hρ : ∀ A : AO n, ρ (QuotientGroup.mk A) = Aφ A := fun A => rfl
  have hnorm : ∀ A : AO n, ‖Aφ A‖ = ‖APhi n (Am A)‖ := fun A => by
    rw [Aφ, norm_smul]
    rcases Asg_cases A with h | h <;> rw [h] <;> simp
  refine ⟨⟨ρ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro g
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    exact Aφ_pos A
  · rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    exact (QuotientGroup.eq_one_iff A).mpr ((A_center_iff A).mpr hg)
  · intro f hf
    obtain ⟨T, rfl⟩ := hf.1.exists_linearMap
    let M : Matrix (AIx n) (AIx n) ℝ :=
      LinearMap.toMatrix' ((Ae n).symm.toLinearMap ∘ₗ T ∘ₗ (Ae n).toLinearMap)
    have hM : ∀ y, APhi n M y = T y := by
      intro y
      obtain ⟨x, rfl⟩ := (Ae n).surjective y
      rw [APhi_apply, LinearMap.toMatrix'_mulVec]; simp
    have hM' : ⇑(APhi n M) = ⇑T := funext hM
    have hMl : IsLorentzMap (APhi n M) := by rw [hM']; exact hf.1
    let A : AO n := ⟨MatrixSum.ofMatrix M, mem_AO M (A_of_lorentz M hMl)⟩
    have hA : Am A = M := rfl
    have hs : 1 = Asg A := Asg_unique A (Or.inl rfl) (by rw [hA, one_smul, hM']; exact hf)
    refine ⟨QuotientGroup.mk A, ?_⟩
    rw [hρ, Aφ, ← hs, one_smul, hA, hM']
  · exact continuous_quot_lift _ (Aφ_cont n)
  · intro R
    have h1 : IsClosedEmbedding (fun A : AO n => APhi n (Am A)) :=
      (APhi_closed n).comp
      (MatrixSum.isClosed_unitary (Fin n) (Fin 1) ℝ).isClosedEmbedding_subtypeVal
    have h2 : IsCompact {A : AO n | ‖Aφ A‖ ≤ R} := by
      have := h1.isCompact_preimage (isCompact_closedBall (0 : Minkowski n →L[ℝ] Minkowski n) R)
      convert this using 1
      ext A; simp [hnorm]
    have h3 : {g | ‖ρ g‖ ≤ R} = QuotientGroup.mk '' {A : AO n | ‖Aφ A‖ ≤ R} := by
      ext g
      constructor
      · intro hg
        obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
        exact ⟨A, hg, rfl⟩
      · rintro ⟨A, hA, rfl⟩; exact hA
    rw [h3]
    exact h2.image QuotientGroup.continuous_mk

/-! ### instances -/

private instance A2_topGroup (n : ℕ) : IsTopologicalGroup (PO n 1) := inferInstance
private instance A2_locComp (n : ℕ) : LocallyCompactSpace (PO n 1) := inferInstance
private instance A2_t2 (n : ℕ) : T2Space (PO n 1) := by
  have := A2_center_closed n
  have : T1Space (PO n 1) := QuotientGroup.instT1Space
  infer_instance
private instance A2_sc (n : ℕ) : SecondCountableTopology (PO n 1) := by
  have : SecondCountableTopology (MatrixSum (Fin n) (Fin 1) ℝ) :=
    (inferInstance : SecondCountableTopology (Fin n ⊕ Fin 1 → Fin n ⊕ Fin 1 → ℝ))
  have : SecondCountableTopology (AO n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact QuotientGroup.instSecondCountableTopology (G := AO n) (N := Subgroup.center (AO n))
private instance A2_haar (n : ℕ) : (volume : Measure (PO n 1)).IsHaarMeasure :=
  (inferInstance : (Measure.haar : Measure (PO n 1)).IsHaarMeasure)

/-! ### the frozen statement -/

/-- The frozen `mostow_rigidity`, from the abstract statement `hmain` for groups with an `LM`. -/
private theorem A3_final
    (hmain : ∀ {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
      [T2Space G] (μ : Measure G) [μ.IsHaarMeasure], LM G n → 3 ≤ n →
      ∀ {Γ Λ : Subgroup G} {D D' : Set G}, Lat μ Γ D → Lat μ Λ D' → ∀ f : Γ ≃* Λ,
        ∃ g : G, ∀ γ : Γ, (f γ : G) = g * γ * g⁻¹)
    (n : ℕ) (hn : 3 ≤ n) (Γ Λ : Subgroup (PO n 1))
    (disc_Γ : IsDiscrete (SetLike.coe Γ)) (disc_Λ : IsDiscrete (SetLike.coe Λ))
    [hΓ : HasFundamentalDomain Γ (PO n 1)] [hΛ : HasFundamentalDomain Λ (PO n 1)]
    (covol_Γ : covolume Γ (PO n 1) ≠ ⊤) (covol_Λ : covolume Λ (PO n 1) ≠ ⊤)
    (f : Γ ≃* Λ) : ∃ g : PO n 1, ∀ γ : Γ, f γ = g * γ * g⁻¹ := by
  obtain ⟨L⟩ := A1_model n
  rw [covolume, dite_eq_left hΓ] at covol_Γ
  rw [covolume, dite_eq_left hΛ] at covol_Λ
  exact hmain (volume : Measure (PO n 1)) L hn
    ⟨disc_Γ, hΓ.ExistsIsFundamentalDomain.choose_spec, covol_Γ⟩
    ⟨disc_Λ, hΛ.ExistsIsFundamentalDomain.choose_spec, covol_Λ⟩ f

end Mostow

end PartA

namespace MathlibExt.Geometry.MostowRigidityWanted

namespace Geometry.MostowRigidity

open MeasureTheory

set_option linter.dupNamespace false in
/-- **Mostow rigidity, algebraic form.** Let $n \ge 3$, and let $\Gamma$ and $\Lambda$ be lattices
in the projective orthogonal group $\mathrm{PO}(n,1)$: discrete subgroups that have a fundamental
domain for their action by left multiplication and finite covolume with respect to Haar measure.
Then every group isomorphism $f : \Gamma \to \Lambda$ is a conjugation: there is
$g \in \mathrm{PO}(n,1)$ such that $f(\gamma) = g \gamma g^{-1}$ for all $\gamma \in \Gamma$.

Source: https://en.wikipedia.org/wiki/Mostow_rigidity_theorem#Algebraic_form and Gopal
Prasad, *Strong rigidity of ℚ-rank 1 lattices*, Invent. Math. 21 (1973), 255–286. Via
leanprover/lean-eval@38361be, problem `mostow_rigidity`. -/
public theorem mostow_rigidity (n : ℕ) (hn : 3 ≤ n) (Γ Λ : Subgroup (PO n 1))
    (disc_Γ : IsDiscrete (SetLike.coe Γ)) (disc_Λ : IsDiscrete (SetLike.coe Λ))
    [HasFundamentalDomain Γ (PO n 1)] [HasFundamentalDomain Λ (PO n 1)]
    (covol_Γ : covolume Γ (PO n 1) ≠ ⊤) (covol_Λ : covolume Λ (PO n 1) ≠ ⊤)
    (f : Γ ≃* Λ) : ∃ g : PO n 1, ∀ γ : Γ, f γ = g * γ * g⁻¹ :=
  Mostow.A3_final (fun μ _ L hn _ _ _ _ h h' f ↦ Mostow.main μ L hn h h' f) n hn Γ Λ
    disc_Γ disc_Λ covol_Γ covol_Λ f

end Geometry.MostowRigidity

end MathlibExt.Geometry.MostowRigidityWanted
