/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveAdeles.EulerCharacteristic
public import MathlibExt.LinearAlgebra.FiniteRangeTrace
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic

/-!
# Residues on the adeles of a family of subalgebras of a field

Let `K` be a field containing a field `k`, and let `O x` be a family of `k`-subalgebras of `K` that
satisfies the finiteness conditions `CurveAdeles.IsAdelic`, such as the local rings of an integral
proper curve, possibly singular. This file defines the residue at `x` of a Kähler differential of
`K` over `k` and proves the residue theorem. The rings `O x` need not be valuation rings: the
residue of `f dg` at `x` is the trace of the commutator of the endomorphisms of `O x` given by the
multiplications by `f` and `g` followed by a linear projection of `K` onto `O x`.

The definition of residues by traces of commutators, and the residue theorem for curves in these
terms, are due to J. Tate; the residue theorem itself is classical. It is formalized here for the
families `O x`.

## Main definitions

* `CurveAdeles.regularForms`: the differentials regular with respect to a subalgebra.
* `CurveAdeles.IsAdelic.residue`: the residue of a differential at `x`.

## Main results

* `CurveAdeles.IsAdelic.residue_smul_D_eq_finiteRangeTrace`: the residue of `f dg` as the trace of a
  commutator, for any projection of `K` onto `O x`.
* `CurveAdeles.IsAdelic.exists_sum_residue_eq_zero`: the sum of the residues of a differential is
  zero.
* `CurveAdeles.IsAdelic.exists_sum_residue_dlog_eq`: the sum of the residues of the logarithmic
  differentials of the values of an idele is, in `k`, the opposite of its degree.
* `CurveAdeles.IsAdelic.sum_mul_degree_eq_zero`: a relation over `k` between the logarithmic
  differentials of ideles, modulo regular differentials and a constant one, holds in `k` between
  their degrees.

References: J. Tate, *Residues of differentials on curves*, Ann. Sci. École Norm. Sup. (4) 1 (1968),
149–159, for the definition of residues and the residue theorem; J.-P. Serre, *Algebraic Groups and
Class Fields*, Chapter II, for the residue theorem.
-/

open Module KaehlerDifferential

namespace CurveAdeles

section RegularForms

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}

/-- The differentials of `K` over `k` regular with respect to a subalgebra `A` of `K`: the
combinations, with coefficients in `A`, of the differentials of the elements of `A`. -/
@[expose] public noncomputable def regularForms (A : Subalgebra k K) : Submodule A Ω[K⁄k] :=
  Submodule.span A (Set.range fun a : A ↦ D k K a)

/-- The differential of an element of a subalgebra is regular. -/
public theorem D_mem_regularForms {a : K} (ha : a ∈ A) : D k K a ∈ regularForms A :=
  Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩

/-- The product of an element of a subalgebra with a regular differential is regular. -/
public theorem smul_mem_regularForms {a : K} (ha : a ∈ A) {ω : Ω[K⁄k]} (hω : ω ∈ regularForms A) :
    a • ω ∈ regularForms A :=
  (regularForms A).smul_mem ⟨a, ha⟩ hω

end RegularForms

namespace IsAdelic

section Pairing

variable {k R M : Type*} [Field k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]

/-- A linear map from a commutative algebra to the endomorphisms of a vector space that is
multiplicative up to endomorphisms with finite-dimensional range. -/
def IsAlmostMul (T : R →ₗ[k] M →ₗ[k] M) : Prop :=
  ∀ r s, (T (r * s) - T r ∘ₗ T s).HasFiniteRange

variable {T : R →ₗ[k] M →ₗ[k] M} (hT : IsAlmostMul T)

/-- The trace of the commutator of the endomorphisms attached to two elements. -/
noncomputable def pairing (T : R →ₗ[k] M →ₗ[k] M) (r s : R) : k :=
  (T r ∘ₗ T s - T s ∘ₗ T r).finiteRangeTrace

include hT in
theorem IsAlmostMul.commutator (r s : R) : (T r ∘ₗ T s - T s ∘ₗ T r).HasFiniteRange := by
  have h := (hT s r).sub (hT r s)
  rwa [mul_comm s r, sub_sub_sub_cancel_left] at h

include hT in
theorem pairing_add_left (r r' s : R) : pairing T (r + r') s = pairing T r s + pairing T r' s := by
  rw [pairing, pairing, pairing, ← LinearMap.finiteRangeTrace_add (hT.commutator r s)
    (hT.commutator r' s)]
  congr 1
  simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
  abel

include hT in
theorem pairing_smul_left (c : k) (r s : R) : pairing T (c • r) s = c * pairing T r s := by
  rw [pairing, pairing, ← LinearMap.finiteRangeTrace_smul c (hT.commutator r s)]
  congr 1
  simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

include hT in
theorem pairing_swap (r s : R) : pairing T r s = -pairing T s r := by
  rw [pairing, pairing, ← LinearMap.finiteRangeTrace_neg (hT.commutator s r), neg_sub]

include hT in
theorem pairing_add_right (r s s' : R) : pairing T r (s + s') = pairing T r s + pairing T r s' := by
  rw [pairing_swap hT, pairing_add_left hT, pairing_swap hT r s, pairing_swap hT r s']
  ring

include hT in
theorem pairing_smul_right (c : k) (r s : R) : pairing T r (c • s) = c * pairing T r s := by
  rw [pairing_swap hT, pairing_smul_left hT, pairing_swap hT r s]
  ring

include hT in
/-- The Leibniz rule for the trace of commutators. -/
theorem pairing_mul (r s t : R) :
    pairing T r (s * t) = pairing T (r * s) t + pairing T (t * r) s := by
  have e : ∀ r s : R, (T r ∘ₗ T s - T (r * s)).HasFiniteRange := fun r s ↦ by
    simpa using (hT r s).neg
  -- the commutators of products have finite-dimensional range
  have f1 : (T r ∘ₗ (T s ∘ₗ T t) - (T s ∘ₗ T t) ∘ₗ T r).HasFiniteRange :=
    (LinearMap.finiteRangeTrace_commutator_congr (a := T r) (a' := T r) (by simp) (e s t)
      (hT.commutator r (s * t))).1
  have f2 : ∀ r s t : R, ((T r ∘ₗ T s) ∘ₗ T t - T t ∘ₗ (T r ∘ₗ T s)).HasFiniteRange :=
    fun r s t ↦ (LinearMap.finiteRangeTrace_commutator_congr (b := T t) (b' := T t) (e r s)
      (by simp) (hT.commutator (r * s) t)).1
  have g1 : pairing T r (s * t) =
      (T r ∘ₗ (T s ∘ₗ T t) - (T s ∘ₗ T t) ∘ₗ T r).finiteRangeTrace :=
    (LinearMap.finiteRangeTrace_commutator_congr (a := T r) (a' := T r) (by simp) (hT s t) f1).2
  have g2 : ∀ r s t : R, pairing T (r * s) t =
      ((T r ∘ₗ T s) ∘ₗ T t - T t ∘ₗ (T r ∘ₗ T s)).finiteRangeTrace := fun r s t ↦
    (LinearMap.finiteRangeTrace_commutator_congr (b := T t) (b' := T t) (hT r s) (by simp)
      (f2 r s t)).2
  rw [g1, g2, g2, ← LinearMap.finiteRangeTrace_add (f2 r s t) (f2 t r s)]
  congr 1
  simp only [LinearMap.comp_assoc]
  abel

/-- The action of a commutative algebra on its dual space. -/
@[reducible] noncomputable def dualModule (k R : Type*) [Field k] [CommRing R] [Algebra k R] :
    Module R (R →ₗ[k] k) where
  smul r φ := φ ∘ₗ LinearMap.mulLeft k r
  one_smul φ := LinearMap.ext fun x ↦ congrArg φ (one_mul x)
  mul_smul r s φ := LinearMap.ext fun x ↦ congrArg φ (by
    change r * s * x = s * (r * x); ring)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul r s φ := LinearMap.ext fun x ↦ (congrArg φ (add_mul r s x)).trans (map_add φ _ _)
  zero_smul φ := LinearMap.ext fun x ↦ (congrArg φ (zero_mul x)).trans (map_zero φ)

/-- The residue attached to a linear map that is multiplicative up to endomorphisms with
finite-dimensional range: the linear map on differentials that sends `r ds` to the trace of the
commutator of the endomorphisms attached to `r` and `s`. -/
noncomputable def pairingResidue (hT : IsAlmostMul T) : Ω[R⁄k] →ₗ[k] k :=
  letI := dualModule k R
  haveI : IsScalarTower k R (R →ₗ[k] k) := ⟨fun c r φ ↦ LinearMap.ext fun x ↦ by
    change φ (c • r * x) = c • φ (r * x)
    rw [smul_mul_assoc, map_smul]⟩
  (LinearMap.applyₗ (1 : R)) ∘ₗ
    ((Derivation.mk' (R := k) (A := R) (M := R →ₗ[k] k)
      { toFun := fun s ↦
          { toFun := fun r ↦ pairing T r s
            map_add' := fun r r' ↦ pairing_add_left hT r r' s
            map_smul' := fun c r ↦ pairing_smul_left hT c r s }
        map_add' := fun s s' ↦ LinearMap.ext fun r ↦ pairing_add_right hT r s s'
        map_smul' := fun c s ↦ LinearMap.ext fun r ↦ pairing_smul_right hT c r s }
      fun s t ↦ LinearMap.ext fun r ↦ (pairing_mul hT r s t).trans (by
        change _ = pairing T (s * r) t + pairing T (t * r) s
        rw [mul_comm s r])).liftKaehlerDifferential.restrictScalars k)

theorem pairingResidue_smul_D (hT : IsAlmostMul T) (r s : R) :
    pairingResidue hT (r • D k R s) = pairing T r s := by
  let := dualModule k R
  have : IsScalarTower k R (R →ₗ[k] k) := ⟨fun c r φ ↦ LinearMap.ext fun x ↦ by
    change φ (c • r * x) = c • φ (r * x)
    rw [smul_mul_assoc, map_smul]⟩
  simp only [pairingResidue, LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, LinearMap.applyₗ_apply_apply]
  change pairing T (r * 1) s = _
  rw [mul_one]

end Pairing

section Diagonal

variable {k X : Type*} [Field k] {M : X → Type*} [∀ x, AddCommGroup (M x)] [∀ x, Module k (M x)]

/-- The endomorphism of a product that acts on each factor. -/
def diagonal (a : ∀ x, M x →ₗ[k] M x) : (∀ x, M x) →ₗ[k] ∀ x, M x :=
  LinearMap.pi fun x ↦ a x ∘ₗ LinearMap.proj x

@[simp]
theorem diagonal_apply (a : ∀ x, M x →ₗ[k] M x) (m : ∀ x, M x) (x : X) :
    diagonal a m x = a x (m x) := rfl

theorem diagonal_eq_sum [DecidableEq X] {a : ∀ x, M x →ₗ[k] M x} {S : Finset X}
    (h : ∀ x ∉ S, a x = 0) :
    diagonal a = ∑ x ∈ S, LinearMap.single k M x ∘ₗ a x ∘ₗ LinearMap.proj x := by
  ext m x
  simp only [diagonal_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply, Finset.sum_apply]
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single_of_mem x hx fun y _ hy ↦ Pi.single_eq_of_ne' hy _, Pi.single_eq_same]
  · rw [Finset.sum_eq_zero fun y hy ↦ Pi.single_eq_of_ne' (by rintro rfl; exact hx hy) _, h x hx,
      LinearMap.zero_apply]

theorem hasFiniteRange_diagonal {a : ∀ x, M x →ₗ[k] M x} {S : Finset X} (h : ∀ x ∉ S, a x = 0)
    (h' : ∀ x, (a x).HasFiniteRange) : (diagonal a).HasFiniteRange := by
  classical
  rw [diagonal_eq_sum h]
  exact LinearMap.HasFiniteRange.sum fun x _ ↦ ((h' x).comp_right _).comp_left _

theorem finiteRangeTrace_diagonal {a : ∀ x, M x →ₗ[k] M x} {S : Finset X} (h : ∀ x ∉ S, a x = 0)
    (h' : ∀ x, (a x).HasFiniteRange) :
    (diagonal a).finiteRangeTrace = ∑ x ∈ S, (a x).finiteRangeTrace := by
  classical
  rw [diagonal_eq_sum h, LinearMap.finiteRangeTrace_sum fun x _ ↦
    ((h' x).comp_right _).comp_left _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LinearMap.finiteRangeTrace_comp_comm ((h' x).comp_right _), LinearMap.comp_assoc,
    LinearMap.proj_comp_single_same, LinearMap.comp_id]

end Diagonal

section Compression

variable {k K X : Type*} [Field k] [Field K] [Algebra k K] {O : X → Subalgebra k K}

/-- A linear projection of `K` onto a subalgebra. -/
theorem exists_projection (A : Subalgebra k K) :
    ∃ π : K →ₗ[k] A, ∀ a : A, π a = a := by
  obtain ⟨π, hπ⟩ := A.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨π, fun a ↦ LinearMap.congr_fun hπ a⟩

/-- A chosen linear projection of `K` onto a subalgebra. -/
noncomputable def projection (A : Subalgebra k K) : K →ₗ[k] A := (exists_projection A).choose

@[simp]
theorem projection_coe (A : Subalgebra k K) (a : A) : projection A a = a :=
  (exists_projection A).choose_spec a

/-- Multiplication by `f` followed by the projection onto `A`, as an endomorphism of `A`. -/
noncomputable def compression (A : Subalgebra k K) : K →ₗ[k] A →ₗ[k] A where
  toFun f := projection A ∘ₗ LinearMap.mulLeft k f ∘ₗ A.val.toLinearMap
  map_add' f g := LinearMap.ext fun a ↦ by simp [add_mul]
  map_smul' c f := LinearMap.ext fun a ↦ by simp

theorem compression_apply (A : Subalgebra k K) (f : K) (a : A) :
    compression A f a = projection A (f * a) := rfl

theorem compression_of_mem {A : Subalgebra k K} {f : K} (hf : f ∈ A) (a : A) :
    compression A f a = (⟨f, hf⟩ : A) * a :=
  projection_coe A ((⟨f, hf⟩ : A) * a)

@[simp]
theorem compression_one (A : Subalgebra k K) : compression A 1 = .id :=
  LinearMap.ext fun a ↦ by
    rw [compression_apply, one_mul, projection_coe]; rfl

/-- The part of the multiplication by `f` on `A` that leaves `A`. -/
noncomputable def defect (A : Subalgebra k K) (f : K) : A →ₗ[k] K :=
  LinearMap.mulLeft k f ∘ₗ A.val.toLinearMap - A.val.toLinearMap ∘ₗ compression A f

theorem defect_apply (A : Subalgebra k K) (f : K) (a : A) :
    defect A f a = f * a - (compression A f a : K) := rfl

theorem defect_of_mem {A : Subalgebra k K} {f : K} (hf : f ∈ A) : defect A f = 0 :=
  LinearMap.ext fun a ↦ by rw [defect_apply, compression_of_mem hf]; exact sub_self _

theorem compression_mul_sub (A : Subalgebra k K) (f g : K) :
    compression A (f * g) - compression A f ∘ₗ compression A g =
      projection A ∘ₗ LinearMap.mulLeft k f ∘ₗ defect A g := by
  ext a
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, defect_apply,
    compression_apply, map_sub, mul_assoc]

end Compression

variable {k K X : Type*} [Field k] [Field K] [Algebra k K] {O : X → Subalgebra k K}
  (H : IsAdelic O)
include H

theorem hasFiniteRange_defect (x : X) (f : K) : (defect (O x) f).HasFiniteRange := by
  obtain ⟨a, b, hb, hab⟩ := H.exists_mul_eq x f
  have := H.finite_quotient x b hb
  refine LinearMap.ker_coFG_iff_hasFiniteRange.mp (Submodule.CoFG.of_le
    (S := LinearMap.range (LinearMap.mulLeft k b)) ?_ this)
  rintro _ ⟨c, rfl⟩
  have h : f * (b * c : O x) = ((a * c : O x) : K) := by
    push_cast; rw [← mul_assoc, hab]
  rw [LinearMap.mem_ker, defect_apply, compression_apply, LinearMap.mulLeft_apply, h,
    projection_coe, sub_self]

theorem isAlmostMul (x : X) : IsAlmostMul (compression (O x)) := fun f g ↦ by
  rw [compression_mul_sub]
  exact ((H.hasFiniteRange_defect x g).comp_left _).comp_left _

/-- The residue at `x` of a differential of `K` over `k`: the linear map that sends `f dg` to the
trace of the commutator of two endomorphisms of `O x`, given by the multiplications by `f` and by
`g`, each followed by a linear projection of `K` onto `O x`. The value does not depend on the
projection (`residue_smul_D_eq_finiteRangeTrace`). -/
public noncomputable def residue (x : X) : Ω[K⁄k] →ₗ[k] k := pairingResidue (H.isAlmostMul x)

theorem residue_smul_D (x : X) (f g : K) :
    H.residue x (f • D k K g) = (compression (O x) f ∘ₗ compression (O x) g -
      compression (O x) g ∘ₗ compression (O x) f).finiteRangeTrace :=
  pairingResidue_smul_D _ f g

/-- The residue at `x` of `f dg`, computed with any linear projection `π` of `K` onto `O x`: the
trace of the commutator of the endomorphisms `a ↦ π (f * a)` and `a ↦ π (g * a)` of `O x`. -/
public theorem residue_smul_D_eq_finiteRangeTrace (x : X) (π : K →ₗ[k] O x)
    (hπ : ∀ a : O x, π a = a) (f g : K) :
    H.residue x (f • D k K g) =
      ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ (O x).val.toLinearMap) ∘ₗ
          (π ∘ₗ LinearMap.mulLeft k g ∘ₗ (O x).val.toLinearMap) -
        (π ∘ₗ LinearMap.mulLeft k g ∘ₗ (O x).val.toLinearMap) ∘ₗ
          (π ∘ₗ LinearMap.mulLeft k f ∘ₗ (O x).val.toLinearMap)).finiteRangeTrace := by
  have h : ∀ f : K, (π ∘ₗ LinearMap.mulLeft k f ∘ₗ (O x).val.toLinearMap -
      compression (O x) f).HasFiniteRange := fun f ↦ by
    refine LinearMap.ker_coFG_iff_hasFiniteRange.mp (Submodule.CoFG.of_le
      (S := LinearMap.ker (defect (O x) f)) (fun a ha ↦ ?_) (H.hasFiniteRange_defect x f).cofg_ker)
    have h1 : f * a = (compression (O x) f a : K) := sub_eq_zero.mp ha
    have h2 : π (f * a) = compression (O x) f a := by rw [h1, hπ]
    exact sub_eq_zero.mpr h2
  rw [residue_smul_D]
  exact (LinearMap.finiteRangeTrace_commutator_congr (h f) (h g)
    ((H.isAlmostMul x).commutator f g)).2.symm

omit H in
theorem commutator_eq_zero_of_mem {x : X} {f g : K} (hf : f ∈ O x) (hg : g ∈ O x) :
    compression (O x) f ∘ₗ compression (O x) g -
      compression (O x) g ∘ₗ compression (O x) f = 0 := by
  ext a
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, compression_of_mem hf,
    compression_of_mem hg, mul_left_comm, sub_self, LinearMap.zero_apply]

theorem residue_smul_D_of_mem {x : X} {f g : K} (hf : f ∈ O x) (hg : g ∈ O x) :
    H.residue x (f • D k K g) = 0 := by
  rw [residue_smul_D, commutator_eq_zero_of_mem hf hg, LinearMap.finiteRangeTrace_zero]

/-- Regular differentials have no residue. -/
public theorem residue_of_mem_regularForms {x : X} {ω : Ω[K⁄k]} (hω : ω ∈ regularForms (O x)) :
    H.residue x ω = 0 := by
  have h : ∀ a : O x, H.residue x (a • ω) = 0 := by
    induction hω using Submodule.span_induction with
    | mem η h => obtain ⟨g, rfl⟩ := h; exact fun a ↦ H.residue_smul_D_of_mem a.2 g.2
    | zero => intro a; rw [smul_zero, map_zero]
    | add η η' _ _ h h' => intro a; rw [smul_add, map_add, h, h', add_zero]
    | smul b η _ h => intro a; rw [smul_smul]; exact h (a * b)
  simpa using h 1

section Global

omit H in
/-- The adele whose only nonzero value is `g` at `x`. -/
noncomputable def singleAdele [DecidableEq X] (O : X → Subalgebra k K) (x : X) :
    K →ₗ[k] adeles O where
  toFun g := ⟨LinearMap.single k (fun _ : X ↦ K) x g,
    (Set.finite_singleton x).subset fun y hy ↦ by
      by_contra h
      exact hy (by rw [LinearMap.single_apply, Pi.single_eq_of_ne h]; exact zero_mem _)⟩
  map_add' g g' := Subtype.ext ((LinearMap.single k (fun _ : X ↦ K) x).map_add g g')
  map_smul' c g := Subtype.ext ((LinearMap.single k (fun _ : X ↦ K) x).map_smul c g)

/-- Multiplication by a constant on the adeles modulo the constant adeles. -/
noncomputable def constantMul (f : K) :
    (adeles O ⧸ LinearMap.range (constants H.finite_notMem).toLinearMap) →ₗ[k]
      (adeles O ⧸ LinearMap.range (constants H.finite_notMem).toLinearMap) :=
  Submodule.mapQ _ _ (LinearMap.mulLeft k (constants H.finite_notMem f)) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨f * g, map_mul (constants H.finite_notMem) f g⟩)

theorem constantMul_comm (f g : K) :
    H.constantMul f ∘ₗ H.constantMul g = H.constantMul g ∘ₗ H.constantMul f := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun a ↦ ?_)
  simp only [constantMul, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
    LinearMap.mulLeft_apply]
  rw [mul_left_comm]

/-- The map attached to an adele is, up to a map of finite-dimensional range, the map attached to
`1` after the compressions of the multiplications by the values of the adele. -/
theorem hasFiniteRange_adelicMap_sub (α : adeles O) :
    (adelicMap H.finite_notMem α - adelicMap H.finite_notMem 1 ∘ₗ
      diagonal fun x ↦ compression (O x) (α.1 x)).HasFiniteRange := by
  classical
  have hα : {x | α.1 x ∉ O x}.Finite := α.2
  let S := hα.toFinset
  have h : adelicMap H.finite_notMem α - adelicMap H.finite_notMem 1 ∘ₗ
      diagonal (fun x ↦ compression (O x) (α.1 x)) =
        Submodule.mkQ _ ∘ₗ ∑ x ∈ S, singleAdele O x ∘ₗ defect (O x) (α.1 x) ∘ₗ
          LinearMap.proj x := by
    refine LinearMap.ext fun o ↦ ?_
    simp only [adelicMap, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      LinearMap.mulLeft_apply, one_mul, ← Submodule.Quotient.mk_sub]
    refine congrArg _ (Subtype.ext (funext fun x ↦ ?_))
    have h2 : ((∑ y ∈ S, (singleAdele O y ∘ₗ defect (O y) (α.1 y) ∘ₗ LinearMap.proj y) o :
        adeles O) : X → K) = ∑ y ∈ S, Pi.single y (defect (O y) (α.1 y) (o y)) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun y _ ↦ rfl
    have h1 : ((∑ y ∈ S, singleAdele O y ∘ₗ defect (O y) (α.1 y) ∘ₗ LinearMap.proj y) o :
        adeles O).1 x = defect (O x) (α.1 x) (o x) := by
      rw [LinearMap.sum_apply, h2, Finset.sum_apply]
      by_cases hx : x ∈ S
      · rw [Finset.sum_eq_single_of_mem x hx fun y _ hy ↦ Pi.single_eq_of_ne' hy _,
          Pi.single_eq_same]
      · rw [Finset.sum_eq_zero fun y hy ↦ Pi.single_eq_of_ne' (by rintro rfl; exact hx hy) _,
          defect_of_mem (by simpa [S] using hx), LinearMap.zero_apply]
    exact h1.symm
  rw [h]
  exact (LinearMap.HasFiniteRange.sum fun x _ ↦
    ((H.hasFiniteRange_defect x (α.1 x)).comp_right _).comp_left _).comp_left _

theorem adelicMap_constants (f : K) : adelicMap H.finite_notMem
    (constants H.finite_notMem f) = H.constantMul f ∘ₗ adelicMap H.finite_notMem 1 := by
  refine LinearMap.ext fun o ↦ ?_
  simp only [adelicMap, constantMul, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.mapQ_apply, LinearMap.mulLeft_apply, one_mul]

/-- The residue theorem for the differentials `f dg`. -/
theorem sum_residue_smul_D {f g : K} {S : Finset X} (hS : ∀ x ∉ S, f ∈ O x ∧ g ∈ O x) :
    ∑ x ∈ S, H.residue x (f • D k K g) = 0 := by
  have := H.finite_ker
  have := H.finite_coker
  have hu : ∀ f : K, (adelicMap H.finite_notMem 1 ∘ₗ diagonal (fun x ↦ compression (O x) f) -
      H.constantMul f ∘ₗ adelicMap H.finite_notMem 1).HasFiniteRange := fun f ↦ by
    rw [← H.adelicMap_constants f, ← neg_sub]
    exact (H.hasFiniteRange_adelicMap_sub (constants H.finite_notMem f)).neg
  have h := LinearMap.finiteRangeTrace_commutator_eq_zero (adelicMap H.finite_notMem 1)
    (hu f) (hu g) (H.constantMul_comm f g)
  have h1 : diagonal (fun x ↦ compression (O x) f) ∘ₗ diagonal (fun x ↦ compression (O x) g) -
      diagonal (fun x ↦ compression (O x) g) ∘ₗ diagonal (fun x ↦ compression (O x) f) =
        diagonal fun x ↦ compression (O x) f ∘ₗ compression (O x) g -
          compression (O x) g ∘ₗ compression (O x) f := rfl
  rw [h1, finiteRangeTrace_diagonal (S := S)
    (fun x hx ↦ commutator_eq_zero_of_mem (hS x hx).1 (hS x hx).2)
    fun x ↦ (H.isAlmostMul x).commutator f g] at h
  rw [← h]
  exact Finset.sum_congr rfl fun x _ ↦ H.residue_smul_D x f g

/-- The residue theorem: the sum of the residues of a differential is zero. For curves this is a
classical theorem; see J. Tate, *Residues of differentials on curves*, and J.-P. Serre, *Algebraic
Groups and Class Fields*. -/
public theorem exists_sum_residue_eq_zero (ω : Ω[K⁄k]) :
    ∃ S : Finset X, ∀ S', S ⊆ S' → ∑ x ∈ S', H.residue x ω = 0 := by
  classical
  have hω : ω ∈ Submodule.span K (Set.range (D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  suffices h : ∀ f : K, ∃ S : Finset X, ∀ S', S ⊆ S' → ∑ x ∈ S', H.residue x (f • ω) = 0 by
    simpa using h 1
  induction hω using Submodule.span_induction with
  | mem η h =>
    obtain ⟨g, rfl⟩ := h
    refine fun f ↦ ⟨(H.finite_notMem f).toFinset ∪ (H.finite_notMem g).toFinset, fun S' hS' ↦
      H.sum_residue_smul_D fun x hx ↦ ?_⟩
    have := fun h ↦ hx (hS' h)
    simpa using this
  | zero => exact fun f ↦ ⟨∅, fun S' _ ↦ by simp⟩
  | add η η' _ _ h h' =>
    intro f
    obtain ⟨S, hS⟩ := h f
    obtain ⟨T, hT⟩ := h' f
    refine ⟨S ∪ T, fun S' hS' ↦ ?_⟩
    simp only [smul_add, map_add, Finset.sum_add_distrib]
    rw [hS S' (Finset.union_subset_left hS'), hT S' (Finset.union_subset_right hS'), add_zero]
  | smul g η _ h => intro f; rw [smul_smul]; exact h (f * g)

/-- The compressions of the multiplications by an invertible element and its inverse are inverse to
each other up to maps of finite-dimensional range, and are inverse to each other if both elements
lie in the subalgebra. -/
theorem compression_comp_sub_id {x : X} {f g : K} (h : f * g = 1) :
    (compression (O x) f ∘ₗ compression (O x) g - .id).HasFiniteRange ∧
      (f ∈ O x → g ∈ O x → compression (O x) f ∘ₗ compression (O x) g - .id = 0) := by
  have h1 := H.isAlmostMul x f g
  rw [h, compression_one] at h1
  refine ⟨by simpa using h1.neg, fun hf hg ↦ LinearMap.ext fun a ↦ ?_⟩
  have h2 : (⟨f, hf⟩ : O x) * ⟨g, hg⟩ = 1 := Subtype.ext h
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, compression_of_mem hf,
    compression_of_mem hg, ← mul_assoc, h2, one_mul, LinearMap.id_apply, sub_self,
    LinearMap.zero_apply]

/-- Two families of elements of `K` that are inverse to each other, and lie in the subalgebras
outside a finite set of indices, give endomorphisms of the product of the subalgebras that are
inverse to each other up to maps of finite-dimensional range. -/
theorem hasFiniteRange_diagonal_comp_sub_id {γ δ : X → K} (h : ∀ x, γ x * δ x = 1)
    {S : Finset X} (hS : ∀ x ∉ S, γ x ∈ O x ∧ δ x ∈ O x) :
    (diagonal (fun x ↦ compression (O x) (γ x)) ∘ₗ diagonal (fun x ↦ compression (O x) (δ x)) -
      .id).HasFiniteRange :=
  hasFiniteRange_diagonal
    (a := fun x ↦ compression (O x) (γ x) ∘ₗ compression (O x) (δ x) - .id) (S := S)
    (fun x hx ↦ (H.compression_comp_sub_id (h x)).2 (hS x hx).1 (hS x hx).2)
    fun x ↦ (H.compression_comp_sub_id (h x)).1

/-- The trace of the commutator of the endomorphisms of the product of the subalgebras given by two
families of elements of `K` is a sum of residues. -/
theorem finiteRangeTrace_diagonal_commutator {γ δ : X → K} {S : Finset X}
    (hS : ∀ x ∉ S, γ x ∈ O x ∧ δ x ∈ O x) :
    (diagonal (fun x ↦ compression (O x) (γ x)) ∘ₗ diagonal (fun x ↦ compression (O x) (δ x)) -
      diagonal (fun x ↦ compression (O x) (δ x)) ∘ₗ
        diagonal (fun x ↦ compression (O x) (γ x))).finiteRangeTrace =
      ∑ x ∈ S, H.residue x (γ x • D k K (δ x)) := by
  have h : diagonal (fun x ↦ compression (O x) (γ x)) ∘ₗ
      diagonal (fun x ↦ compression (O x) (δ x)) - diagonal (fun x ↦ compression (O x) (δ x)) ∘ₗ
        diagonal (fun x ↦ compression (O x) (γ x)) =
      diagonal fun x ↦ compression (O x) (γ x) ∘ₗ compression (O x) (δ x) -
        compression (O x) (δ x) ∘ₗ compression (O x) (γ x) := rfl
  rw [h, finiteRangeTrace_diagonal (S := S)
    (fun x hx ↦ commutator_eq_zero_of_mem (hS x hx).1 (hS x hx).2)
    fun x ↦ (H.isAlmostMul x).commutator (γ x) (δ x)]
  exact Finset.sum_congr rfl fun x _ ↦ (H.residue_smul_D x (γ x) (δ x)).symm

theorem residue_smul_D_swap (x : X) (f g : K) :
    H.residue x (f • D k K g) = -H.residue x (g • D k K f) := by
  rw [residue_smul_D, residue_smul_D, ← LinearMap.finiteRangeTrace_neg
    ((H.isAlmostMul x).commutator g f), neg_sub]

/-- The sum of the residues of the logarithmic differentials of the values of an idele, over any
finite set of indices that is large enough, is the opposite of the image in `k` of the degree of the
idele. The equality holds in `k`, so in characteristic `p` it determines the degree only modulo
`p`. -/
public theorem exists_sum_residue_dlog_eq (a : (adeles O)ˣ) :
    ∃ S : Finset X, ∀ S', S ⊆ S' → ∑ x ∈ S', H.residue x
      (((a : adeles O).1 x)⁻¹ • D k K ((a : adeles O).1 x)) = -((H.degree a).toAdd : k) := by
  classical
  obtain ⟨α, hα⟩ : ∃ α : X → K, α = (a : adeles O).1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : X → K, β = ((a⁻¹ : (adeles O)ˣ) : adeles O).1 := ⟨_, rfl⟩
  have hαβ : ∀ x, α x * β x = 1 := fun x ↦ by
    rw [hα, hβ]; exact congrFun (congrArg Subtype.val a.mul_inv) x
  have hβα : ∀ x, β x * α x = 1 := fun x ↦ (mul_comm _ _).trans (hαβ x)
  have hfα : {x | α x ∉ O x}.Finite := hα ▸ (a : adeles O).2
  have hfβ : {x | β x ∉ O x}.Finite := hβ ▸ ((a⁻¹ : (adeles O)ˣ) : adeles O).2
  refine ⟨hfα.toFinset ∪ hfβ.toFinset, fun S hS ↦ ?_⟩
  have hmem : ∀ x ∉ S, α x ∈ O x ∧ β x ∈ O x := fun x hx ↦ by
    have := fun h ↦ hx (hS h)
    simpa using this
  have := H.finite_ker
  have := H.finite_coker
  have h := LinearMap.index_sub_index_eq_finiteRangeTrace (H.hasFiniteRange_adelicMap_sub a)
    (hα ▸ H.hasFiniteRange_diagonal_comp_sub_id hβα fun x hx ↦ (hmem x hx).symm)
    (hα ▸ H.hasFiniteRange_diagonal_comp_sub_id hαβ hmem)
  rw [← hα, H.finiteRangeTrace_diagonal_commutator hmem] at h
  rw [IsAdelic.toAdd_degree, h, ← Finset.sum_neg_distrib, ← hα]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inv_eq_of_mul_eq_one_right (hαβ x), residue_smul_D_swap]

/-- If a combination, with coefficients in `k`, of the logarithmic differentials of ideles agrees,
up to regular differentials at each index, with a fixed differential of the field, then the same
combination of the images in `k` of the degrees of the ideles is zero in `k`. -/
public theorem sum_mul_degree_eq_zero {J : Type*} (s : Finset J) (c : J → k) (a : J → (adeles O)ˣ)
    (ω : Ω[K⁄k]) (h : ∀ x, ∑ j ∈ s, c j • ((a j : adeles O).1 x)⁻¹ • D k K ((a j : adeles O).1 x) -
      ω ∈ regularForms (O x)) :
    ∑ j ∈ s, c j * ((H.degree (a j)).toAdd : k) = 0 := by
  classical
  choose S hS using fun j ↦ H.exists_sum_residue_dlog_eq (a j)
  obtain ⟨T, hT⟩ := H.exists_sum_residue_eq_zero ω
  have h1 := hT (T ∪ s.biUnion S) Finset.subset_union_left
  have h2 : ∀ j ∈ s, _ := fun j hj ↦ hS j (T ∪ s.biUnion S)
    ((Finset.subset_biUnion_of_mem S hj).trans Finset.subset_union_right)
  have h3 : ∀ x, H.residue x ω = ∑ j ∈ s, c j *
      H.residue x (((a j : adeles O).1 x)⁻¹ • D k K ((a j : adeles O).1 x)) := by
    intro x
    have := H.residue_of_mem_regularForms (h x)
    rw [map_sub, sub_eq_zero] at this
    rw [← this, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun x _ ↦ h3 x, Finset.sum_comm] at h1
  simp only [← Finset.mul_sum] at h1
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [h2 j hj]] at h1
  simpa using h1

end Global

end IsAdelic

end CurveAdeles
