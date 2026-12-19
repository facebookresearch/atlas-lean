/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.Basic
import Mathlib.Tactic.Module

/-!
# Native grade involutions and parity eigenspace splittings

Arbitrary native `ZMod 2` gradings have a grade involution given by their two
projections, in every characteristic. The trivial scalar grading and native
graded maps retain actual degree information even when the involution is the
identity in characteristic two.

Parity eigenspaces are a separate specialization: if they form a native
algebra grading, the carrier is necessarily two-torsion-free. Inverse-two
averaging constructs such a grading for an involutive endomorphism. It is not
used to construct the arbitrary native grade involution.
-/

@[expose] public section

noncomputable section

open scoped DirectSum

universe u v w

namespace Module.End

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable [Invertible (2 : R)]

/-- The averaging operator `x ↦ ⅟2 • (x + p x)` for an endomorphism of an
`R`-module, where `R` is commutative and two is invertible. -/
def evenAverage (p : Module.End R M) : Module.End R M :=
  (⅟ (2 : R)) • (LinearMap.id + p)

/-- The complementary averaging operator `x ↦ ⅟2 • (x - p x)` for an
endomorphism of an `R`-module with two invertible. -/
def oddAverage (p : Module.End R M) : Module.End R M :=
  (⅟ (2 : R)) • (LinearMap.id - p)

/-- The even averaging operator has its stated pointwise formula. -/
@[simp]
theorem evenAverage_apply (p : Module.End R M) (x : M) :
    p.evenAverage x = (⅟ (2 : R)) • (x + p x) := rfl

/-- The odd averaging operator has its stated pointwise formula. -/
@[simp]
theorem oddAverage_apply (p : Module.End R M) (x : M) :
    p.oddAverage x = (⅟ (2 : R)) • (x - p x) := rfl

/-- Even and odd averaging sum to the identity, with no involutivity assumption. -/
theorem evenAverage_add_oddAverage (p : Module.End R M) (x : M) :
    p.evenAverage x + p.oddAverage x = x := by
  rw [evenAverage_apply, oddAverage_apply, ← smul_add]
  have h : (x + p x) + (x - p x) = (2 : R) • x := by
    rw [two_smul R]
    abel
  rw [h, smul_smul, invOf_mul_self, one_smul]

/-- For an involutive endomorphism, even averaging lands in its `+1` eigenspace. -/
theorem evenAverage_mem (p : Module.End R M) (hp : Function.Involutive p) (x : M) :
    p.evenAverage x ∈ p.eigenspace 1 := by
  rw [mem_eigenspace_iff, one_smul, evenAverage_apply]
  simp only [map_smul, map_add]
  rw [hp x, add_comm]

/-- For an involutive endomorphism, odd averaging lands in its `-1` eigenspace. -/
theorem oddAverage_mem (p : Module.End R M) (hp : Function.Involutive p) (x : M) :
    p.oddAverage x ∈ p.eigenspace (-1) := by
  rw [mem_eigenspace_iff, neg_one_smul, oddAverage_apply]
  simp only [map_smul, map_sub]
  rw [hp x]
  module

/-- Even averaging fixes an element fixed by the endomorphism. -/
theorem evenAverage_of_fixed (p : Module.End R M) {x : M} (hx : p x = x) :
    p.evenAverage x = x := by
  rw [evenAverage_apply, hx, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- Odd averaging kills an element fixed by the endomorphism. -/
theorem oddAverage_of_fixed (p : Module.End R M) {x : M} (hx : p x = x) :
    p.oddAverage x = 0 := by simp [hx]

/-- Even averaging kills an element negated by the endomorphism. -/
theorem evenAverage_of_negated (p : Module.End R M) {x : M} (hx : p x = -x) :
    p.evenAverage x = 0 := by simp [hx]

/-- Odd averaging fixes an element negated by the endomorphism. -/
theorem oddAverage_of_negated (p : Module.End R M) {x : M} (hx : p x = -x) :
    p.oddAverage x = x := by
  rw [oddAverage_apply, hx, sub_neg_eq_add, ← two_smul R,
    smul_smul, invOf_mul_self, one_smul]

end Module.End

namespace AlgHom

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]

/-- An involutive algebra endomorphism over a commutative ring with two invertible
has the native direct-sum grading by its two eigenspaces. The decomposition is
`x ↦ of₀(⅟2 • (x+p x)) + of₁(⅟2 • (x-p x))`; recomposition adds the two pieces. -/
@[instance_reducible]
def parityPieceGrading (p : A →ₐ[R] A) (hp : Function.Involutive p)
    [Invertible (2 : R)] : GradedAlgebra p.parityPiece := by
  let e : A →ₗ[R] p.parityPiece 0 :=
    (Module.End.evenAverage p.toLinearMap).codRestrict _ fun x ↦ by
      simpa [parityPiece] using Module.End.evenAverage_mem p.toLinearMap hp x
  let o : A →ₗ[R] p.parityPiece 1 :=
    (Module.End.oddAverage p.toLinearMap).codRestrict _ fun x ↦ by
      simpa [parityPiece] using Module.End.oddAverage_mem p.toLinearMap hp x
  let d : A →ₗ[R] (⨁ i : ZMod 2, p.parityPiece i) :=
    (DirectSum.lof R (ZMod 2) (fun i ↦ p.parityPiece i) 0).comp e +
      (DirectSum.lof R (ZMod 2) (fun i ↦ p.parityPiece i) 1).comp o
  letI : DirectSum.Decomposition p.parityPiece :=
    DirectSum.Decomposition.ofLinearMap p.parityPiece d (by
      ext x
      simpa [d, e, o] using Module.End.evenAverage_add_oddAverage p.toLinearMap x) (by
      apply DirectSum.linearMap_ext
      intro i
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · ext x
        have hx := (p.mem_parityPiece_zero x).mp x.property
        have he : e (x : A) = x :=
          Subtype.ext (Module.End.evenAverage_of_fixed p.toLinearMap hx)
        have ho : o (x : A) = 0 :=
          Subtype.ext (Module.End.oddAverage_of_fixed p.toLinearMap hx)
        simp [d, he, ho]
      · ext x
        have hx := (p.mem_parityPiece_one x).mp x.property
        have he : e (x : A) = 0 :=
          Subtype.ext (Module.End.evenAverage_of_negated p.toLinearMap hx)
        have ho : o (x : A) = x :=
          Subtype.ext (Module.End.oddAverage_of_negated p.toLinearMap hx)
        simp [d, he, ho])
  exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }

end AlgHom

namespace GradedAlgebra

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A] [Algebra R A]

/-- In any algebra with a supplied `ZMod 2` grading, its two native homogeneous
projections sum to the original element. No parity endomorphism is required. -/
theorem proj_zero_add_proj_one (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] (x : A) :
    GradedAlgebra.proj 𝒜 0 x + GradedAlgebra.proj 𝒜 1 x = x := by
  have h : GradedAlgebra.proj 𝒜 0 + GradedAlgebra.proj 𝒜 1 =
      (LinearMap.id : A →ₗ[R] A) := by
    apply DirectSum.decompose_lhom_ext 𝒜
    intro i
    rcases ZMod.eq_zero_or_one i with rfl | rfl <;> ext x <;>
      simp [GradedAlgebra.proj_apply, DirectSum.decompose_coe, DirectSum.of_eq_of_ne]
  exact LinearMap.congr_fun h x

end GradedAlgebra

namespace GradedAlgebra

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

private theorem signProjection_of_mem {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) :
    (GradedAlgebra.proj 𝒜 0 - GradedAlgebra.proj 𝒜 1) x = (-1 : ℤˣ) ^ i • x := by
  rcases ZMod.eq_zero_or_one i with rfl | rfl
  · simp only [LinearMap.sub_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same 𝒜 hx,
      DirectSum.decompose_of_mem_ne 𝒜 hx zero_ne_one, sub_zero, uzpow_zero, one_smul]
  · simp only [LinearMap.sub_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same 𝒜 hx,
      DirectSum.decompose_of_mem_ne 𝒜 hx one_ne_zero, zero_sub, uzpow_one,
      Units.neg_smul, one_smul]

/-- For an associative unital algebra over a commutative ring `R` with an arbitrary
native `ZMod 2` grading `𝒜`, the grade involution is `x ↦ proj 𝒜 0 x - proj 𝒜 1 x`.
It is an `R`-algebra endomorphism. No eigenspace identification, cancellation of
two or inverse of two is required; the native grading is retained in characteristic two. -/
def gradeInvolution : A →ₐ[R] A := by
  have hs {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) :
      (GradedAlgebra.proj 𝒜 0 - GradedAlgebra.proj 𝒜 1) x = (-1 : ℤˣ) ^ i • x := by
    rcases ZMod.eq_zero_or_one i with rfl | rfl
    · simp only [LinearMap.sub_apply, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same 𝒜 hx,
        DirectSum.decompose_of_mem_ne 𝒜 hx zero_ne_one, sub_zero, uzpow_zero, one_smul]
    · simp only [LinearMap.sub_apply, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same 𝒜 hx,
        DirectSum.decompose_of_mem_ne 𝒜 hx one_ne_zero, zero_sub, uzpow_one,
        Units.neg_smul, one_smul]
  refine AlgHom.ofLinearMap (GradedAlgebra.proj 𝒜 0 - GradedAlgebra.proj 𝒜 1) ?_ ?_
  · simpa only [uzpow_zero, one_smul] using hs (SetLike.one_mem_graded 𝒜)
  · intro x y
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous a =>
        rename_i i
        induction y using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | homogeneous b =>
            rename_i j
            rw [hs (SetLike.mul_mem_graded a.property b.property),
              hs a.property, hs b.property]
            have h11 : (1 + 1 : ZMod 2) = 0 := rfl
            rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
              rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
              simp [h11, neg_mul, mul_neg]
        | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- The native grade involution has the projection-difference formula over every
commutative scalar ring, with no assumption on characteristic. -/
theorem gradeInvolution_apply (x : A) :
    gradeInvolution 𝒜 x = GradedAlgebra.proj 𝒜 0 x - GradedAlgebra.proj 𝒜 1 x := rfl

/-- On an element of native degree `i`, the grade involution acts by Mathlib's
sign `(-1 : ℤˣ)^i`; this does not identify the degree piece with an eigenspace. -/
theorem gradeInvolution_of_mem {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) :
    gradeInvolution 𝒜 x = (-1 : ℤˣ) ^ i • x :=
  signProjection_of_mem 𝒜 hx

/-- The grade involution multiplies the native degree-`i` projection by its
sign `(-1 : ℤˣ)^i`, without any restriction on the scalar characteristic. -/
theorem gradeInvolution_proj (i : ZMod 2) (x : A) :
    gradeInvolution 𝒜 (GradedAlgebra.proj 𝒜 i x) =
      (-1 : ℤˣ) ^ i • GradedAlgebra.proj 𝒜 i x :=
  gradeInvolution_of_mem 𝒜 (DirectSum.decompose 𝒜 x i).property

/-- The grade involution of an arbitrary native `ZMod 2` grading is involutive,
including in characteristic two. -/
theorem gradeInvolution_involutive : Function.Involutive (gradeInvolution 𝒜) := by
  intro x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
      rename_i i
      have h := gradeInvolution_of_mem 𝒜 a.property
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · simp only [uzpow_zero, one_smul] at h
        rw [h, h]
      · simp only [uzpow_one, Units.neg_smul, one_smul] at h
        rw [h, map_neg, h, neg_neg]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The grade involution as a native graded algebra endomorphism of the supplied
family `𝒜`; it preserves each actual degree piece even in characteristic two. -/
def gradeInvolutionHom : 𝒜 →ₐᵍ[R] 𝒜 where
  __ := gradeInvolution 𝒜
  map_mem := by
    intro i x hx
    change gradeInvolution 𝒜 x ∈ 𝒜 i
    rw [gradeInvolution_of_mem 𝒜 hx]
    rcases ZMod.eq_zero_or_one i with rfl | rfl
    · simpa only [uzpow_zero, one_smul] using hx
    · simpa only [uzpow_one, Units.neg_smul, one_smul] using (𝒜 1).neg_mem hx

/-- The underlying algebra map of the native graded grade involution is exactly
`GradedAlgebra.gradeInvolution 𝒜`. -/
theorem gradeInvolutionHom_toAlgHom :
    (gradeInvolutionHom 𝒜).toAlgHom = gradeInvolution 𝒜 := rfl

end GradedAlgebra

namespace GradedAlgHom

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A] {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- A native graded algebra map between arbitrary `ZMod 2` gradings intertwines
their grade involutions. No eigenspace splitting or two-cancellation is assumed. -/
theorem map_gradeInvolution (f : 𝒜 →ₐᵍ[R] ℬ) (x : A) :
    f (GradedAlgebra.gradeInvolution 𝒜 x) = GradedAlgebra.gradeInvolution ℬ (f x) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
      rename_i i
      have hfa : f (a : A) ∈ ℬ i := f.map_mem a.property
      rw [GradedAlgebra.gradeInvolution_of_mem 𝒜 a.property,
        GradedAlgebra.gradeInvolution_of_mem ℬ hfa]
      rcases ZMod.eq_zero_or_one i with rfl | rfl <;> simp
  | add x y hx hy => simp only [map_add, hx, hy]

end GradedAlgHom

namespace AlgHom

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]
variable (p : A →ₐ[R] A) [GradedAlgebra p.parityPiece]

/-- A native direct-sum grading by an algebra endomorphism's `+1`/`-1`
eigenspaces forces multiplication by two to be injective on the carrier.
No inverse of two, involutivity or supercommutativity is assumed. Consequently,
in scalar characteristic two such an eigenspace-graded carrier is the zero algebra. -/
theorem cancel_two_of_gradedAlgebra (p : A →ₐ[R] A) [GradedAlgebra p.parityPiece]
    (z : A) (hz : (2 : R) • z = 0) : z = 0 := by
  have hzero {x : A} (he : p x = x) (ho : p x = -x) : x = 0 := by
    by_contra hne
    have hd : (0 : ZMod 2) = 1 := DirectSum.degree_eq_of_mem_mem p.parityPiece
      ((p.mem_parityPiece_zero x).mpr he) ((p.mem_parityPiece_one x).mpr ho) hne
    exact zero_ne_one hd
  let e := GradedAlgebra.proj p.parityPiece 0 z
  let o := GradedAlgebra.proj p.parityPiece 1 z
  have he_mem : e ∈ p.parityPiece 0 := (DirectSum.decompose p.parityPiece z 0).property
  have ho_mem : o ∈ p.parityPiece 1 := (DirectSum.decompose p.parityPiece z 1).property
  have he2 : (2 : R) • e = 0 := by
    have h := congrArg (GradedAlgebra.proj p.parityPiece 0) hz
    simpa only [map_smul, map_zero] using h
  have ho2 : (2 : R) • o = 0 := by
    have h := congrArg (GradedAlgebra.proj p.parityPiece 1) hz
    simpa only [map_smul, map_zero] using h
  have hne : e = -e := eq_neg_iff_add_eq_zero.mpr (by
    simpa only [two_smul R] using he2)
  have hno : o = -o := eq_neg_iff_add_eq_zero.mpr (by
    simpa only [two_smul R] using ho2)
  have he : p e = e := (p.mem_parityPiece_zero e).mp he_mem
  have ho : p o = -o := (p.mem_parityPiece_one o).mp ho_mem
  have he0 := hzero he (he.trans hne)
  have ho0 := hzero (ho.trans hno.symm) ho
  have hd : e + o = z := GradedAlgebra.proj_zero_add_proj_one p.parityPiece z
  rw [he0, ho0, zero_add] at hd
  exact hd.symm

/-- Under a supplied eigenspace grading, parity on a native projection is the
sign of its degree times that projection. The supplied grading already forces
the carrier to be two-torsion-free. -/
theorem parity_apply_proj (i : ZMod 2) (x : A) :
    p (GradedAlgebra.proj p.parityPiece i x) =
      (-1 : ℤˣ) ^ i • GradedAlgebra.proj p.parityPiece i x :=
  p.apply_of_mem_parityPiece (DirectSum.decompose p.parityPiece x i).property

/-- Under a supplied eigenspace grading, the parity map is the even projection
minus the odd projection. Such a grading forces two-torsion-freeness of the carrier. -/
theorem parity_eq_proj_sub (x : A) :
    p x = GradedAlgebra.proj p.parityPiece 0 x - GradedAlgebra.proj p.parityPiece 1 x := by
  calc
    p x = p (GradedAlgebra.proj p.parityPiece 0 x +
        GradedAlgebra.proj p.parityPiece 1 x) :=
      congrArg p (GradedAlgebra.proj_zero_add_proj_one p.parityPiece x).symm
    _ = _ := by
      rw [map_add, p.parity_apply_proj 0 x, p.parity_apply_proj 1 x]
      simp [sub_eq_add_neg]

/-- The grade involution of the eigenspace family is the original algebra
endomorphism when that family has a native direct-sum grading. This is the
eigenspace specialization of the arbitrary-grading API; the grading forces
two-torsion-freeness of the carrier but need not supply an inverse of two in `R`. -/
theorem gradeInvolution_parityPiece :
    GradedAlgebra.gradeInvolution p.parityPiece = p := by
  apply AlgHom.ext
  intro x
  rw [GradedAlgebra.gradeInvolution_apply, p.parity_eq_proj_sub]

/-- With two invertible, any supplied eigenspace grading has even projection
`⅟2 • (x+p x)`. The statement retains the caller's native grading. -/
theorem parity_proj_zero_formula [Invertible (2 : R)] (x : A) :
    GradedAlgebra.proj p.parityPiece 0 x = (⅟ (2 : R)) • (x + p x) := by
  calc
    _ = (⅟ (2 : R)) • ((2 : R) • GradedAlgebra.proj p.parityPiece 0 x) := by
      rw [smul_smul, invOf_mul_self, one_smul]
    _ = (⅟ (2 : R)) •
        ((GradedAlgebra.proj p.parityPiece 0 x + GradedAlgebra.proj p.parityPiece 1 x) +
          (GradedAlgebra.proj p.parityPiece 0 x - GradedAlgebra.proj p.parityPiece 1 x)) := by
      congr 1
      rw [two_smul R]
      abel
    _ = _ := by rw [GradedAlgebra.proj_zero_add_proj_one p.parityPiece, p.parity_eq_proj_sub]

/-- With two invertible, any supplied eigenspace grading has odd projection
`⅟2 • (x-p x)`. The statement retains the caller's native grading. -/
theorem parity_proj_one_formula [Invertible (2 : R)] (x : A) :
    GradedAlgebra.proj p.parityPiece 1 x = (⅟ (2 : R)) • (x - p x) := by
  calc
    _ = (⅟ (2 : R)) • ((2 : R) • GradedAlgebra.proj p.parityPiece 1 x) := by
      rw [smul_smul, invOf_mul_self, one_smul]
    _ = (⅟ (2 : R)) •
        ((GradedAlgebra.proj p.parityPiece 0 x + GradedAlgebra.proj p.parityPiece 1 x) -
          (GradedAlgebra.proj p.parityPiece 0 x - GradedAlgebra.proj p.parityPiece 1 x)) := by
      congr 1
      rw [two_smul R]
      abel
    _ = _ := by rw [GradedAlgebra.proj_zero_add_proj_one p.parityPiece, p.parity_eq_proj_sub]

end AlgHom

namespace SuperCommAlgebra

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- The eigenspace grading of a supercommutative algebra when two is invertible
in its scalar ring. -/
instance parityGrading (S : SuperCommAlgebra R A) [Invertible (2 : R)] :
    GradedAlgebra S.parity.parityPiece := S.parity.parityPieceGrading S.involutive

end SuperCommAlgebra

namespace AlgHom

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- With two invertible, the identity parity endomorphism has its native
`+1`/`-1` eigenspace grading, constructed by averaging. -/
instance idParityGrading [Invertible (2 : R)] :
    GradedAlgebra (AlgHom.id R A).parityPiece :=
  (AlgHom.id R A).parityPieceGrading (fun _ ↦ rfl)

end AlgHom

namespace GradedAlgHom

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {p : A →ₐ[R] A} {q : B →ₐ[R] B}
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]

/-- A native map between supplied parity eigenspace gradings commutes with parity,
for independent carrier universes. The two supplied gradings already force
both carriers to be two-torsion-free. For arbitrary gradings, use `map_gradeInvolution`. -/
theorem map_parity (f : p.parityPiece →ₐᵍ[R] q.parityPiece) (x : A) :
    f (p x) = q (f x) := by
  induction x using DirectSum.Decomposition.inductionOn p.parityPiece with
  | zero => simp
  | homogeneous a =>
      rename_i i
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · have ha := (p.mem_parityPiece_zero a).mp a.property
        have hfa : q (f a) = f a :=
          (q.mem_parityPiece_zero (f a)).mp (f.map_mem a.property)
        rw [ha, hfa]
      · have ha := (p.mem_parityPiece_one a).mp a.property
        have hfa : q (f a) = -(f a) :=
          (q.mem_parityPiece_one (f a)).mp (f.map_mem a.property)
        rw [ha, hfa, map_neg]
  | add x y hx hy => simp only [map_add, hx, hy]

end GradedAlgHom

namespace GradedAlgebra

variable {R : Type u} [CommSemiring R] {A : Type v} [Ring A] [Algebra R A]

/-- The Koszul signed commutation law for a `ZMod 2` submodule family `𝒜`:
`x*y = (-1 : ℤˣ)^(i*j) • (y*x)` for `x ∈ 𝒜 i` and `y ∈ 𝒜 j`.
For a native graded algebra this is graded commutativity. It does not assert
odd-square-zero in characteristic two. -/
def IsSupercommutative (𝒜 : ZMod 2 → Submodule R A) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    x * y = (-1 : ℤˣ) ^ (i * j) • (y * x)

end GradedAlgebra

namespace GradedAlgebra

variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The trivial native `ZMod 2` grading of an associative unital `R`-algebra:
all elements have degree zero and the degree-one submodule is zero. This
construction needs only a commutative scalar semiring and works in every characteristic. -/
def trivialGrading (i : ZMod 2) : Submodule R A := if i = 0 then ⊤ else ⊥

/-- The trivial family is a native direct-sum algebra grading, using the degree-zero
inclusion as the decomposition and no inverse of two. -/
instance trivialGradingGradedAlgebra : GradedAlgebra (trivialGrading R A) := by
  letI : SetLike.GradedMonoid (trivialGrading R A) :=
    { one_mem := by simp [trivialGrading]
      mul_mem := fun i j x y hx hy ↦ by
        by_cases hi : i = 0
        · by_cases hj : j = 0
          · subst i
            subst j
            simp [trivialGrading]
          · have hy0 : y = 0 := by simpa [trivialGrading, hj] using hy
            simpa only [hy0, mul_zero] using (trivialGrading R A (i + j)).zero_mem
        · have hx0 : x = 0 := by simpa [trivialGrading, hi] using hx
          simpa only [hx0, zero_mul] using (trivialGrading R A (i + j)).zero_mem }
  let e : A →ₗ[R] trivialGrading R A 0 :=
    (LinearMap.id : A →ₗ[R] A).codRestrict _ (fun x ↦ by simp [trivialGrading])
  let d := (DirectSum.lof R (ZMod 2) (fun i ↦ trivialGrading R A i) 0).comp e
  letI : DirectSum.Decomposition (trivialGrading R A) :=
    DirectSum.Decomposition.ofLinearMap _ d (by
      apply LinearMap.ext
      intro x
      simp [d, e]) (by
      apply DirectSum.linearMap_ext
      intro i
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · apply LinearMap.ext
        intro x
        have he : e (x : A) = x := Subtype.ext rfl
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        change (DirectSum.lof R (ZMod 2) (fun i ↦ trivialGrading R A i) 0) (e (x : A)) =
          (DirectSum.lof R (ZMod 2) (fun i ↦ trivialGrading R A i) 0) x
        rw [he]
      · apply LinearMap.ext
        intro x
        have hx : (x : A) = 0 := by simpa [trivialGrading] using x.property
        have hs : x = 0 := Subtype.ext hx
        rw [hs]
        simp [d, e])
  exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }

end GradedAlgebra

namespace GradedAlgebra

variable {R : Type u} [CommSemiring R] {A : Type v} [CommRing A] [Algebra R A]

/-- The trivial grading of a commutative `R`-algebra satisfies the Koszul sign law:
its odd piece is zero, so only the ordinary even-even commutativity case remains.
No two-cancellation or inverse of two is needed. -/
theorem trivialGrading_sign {i j : ZMod 2} {x y : A}
    (hx : x ∈ trivialGrading R A i) (hy : y ∈ trivialGrading R A j) :
    x * y = (-1 : ℤˣ) ^ (i * j) • (y * x) := by
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one j with rfl | rfl
  · simpa using mul_comm x y
  · have hy0 : y = 0 := by simpa [trivialGrading] using hy
    simp [hy0]
  · have hx0 : x = 0 := by simpa [trivialGrading] using hx
    simp [hx0]
  · have hx0 : x = 0 := by simpa [trivialGrading] using hx
    simp [hx0]

end GradedAlgebra

namespace AlgHom

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- An `R`-algebra augmentation that vanishes on the actual native odd piece
is a graded map to the trivial scalar grading. The source grading is arbitrary;
parity-invariance alone is not substituted for odd-piece vanishing in characteristic two. -/
def toTriviallyGradedHom (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ε : A →ₐ[R] R) (hodd : ∀ x ∈ 𝒜 1, ε x = 0) :
    𝒜 →ₐᵍ[R] GradedAlgebra.trivialGrading R R where
  __ := ε
  map_mem := by
    intro i x hx
    change ε x ∈ GradedAlgebra.trivialGrading R R i
    rcases ZMod.eq_zero_or_one i with rfl | rfl
    · simp [GradedAlgebra.trivialGrading]
    · simpa [GradedAlgebra.trivialGrading] using hodd x hx

/-- The trivially graded adaptation keeps the literal augmentation as its
underlying `R`-algebra map. -/
theorem toTriviallyGradedHom_toAlgHom (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ε : A →ₐ[R] R) (hodd : ∀ x ∈ 𝒜 1, ε x = 0) :
    (toTriviallyGradedHom 𝒜 ε hodd).toAlgHom = ε := rfl

end AlgHom
