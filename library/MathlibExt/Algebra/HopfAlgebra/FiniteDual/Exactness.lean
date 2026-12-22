/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.HopfAlgebra.FiniteDual.Functoriality
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.Flat
import MathlibExt.Algebra.AlgebraicGroup.Hopf.Map
import MathlibExt.Algebra.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Exactness of finite Hopf duals

For a fiber sequence of finite locally free commutative affine group schemes, the dual
sequence is again a fiber sequence, and the dual of the subgroup inclusion is flat.
The proof below works on the coordinate algebras. Translation identifies the two copies
of the middle algebra on its overlap over the quotient algebra. A linear retraction of
the quotient algebra inclusion then splits the subgroup coaction equivariantly. After
dualizing, this gives the augmentation ideal of the dual fiber and an explicit projective
module over the dual subgroup algebra.
-/

noncomputable section

namespace MathlibExt.FiniteCartierDuality

open _root_.CategoryTheory
open MathlibExt

section Points

open Opposite WithConv
open scoped TensorProduct _root_.Coalgebra

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [HopfAlgebra R A] [HopfAlgebra R B] [HopfAlgebra R C]
  [Coalgebra.IsCocomm R A] [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C]

private abbrev asRing {V W : Type} [CommRing V] [CommRing W] [Algebra R V] [Algebra R W]
    (u : V →ₐ[R] W) := CommRingCat.ofHom u.toRingHom

private abbrev Fib (j : A →ₐc[R] B) (π : B →ₐc[R] C) :=
  IsPushout (asRing j.toAlgHom) (asRing (Bialgebra.counitAlgHom R A))
    (asRing π.toAlgHom) (CommRingCat.ofHom (algebraMap R C))

private abbrev pre {T : Type} [CommRing T] [Algebra R T] (j : A →ₐc[R] B) :
    WithConv (B →ₐ[R] T) →* WithConv (A →ₐ[R] T) :=
  (BialgHom.mapDomain j).copy (fun x => toConv (x.ofConv.comp j.toAlgHom))
    (by funext x; rw [BialgHom.mapDomain_apply])

private abbrev post {T U : Type} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
    (f : T →ₐ[R] U) : WithConv (B →ₐ[R] T) →* WithConv (B →ₐ[R] U) :=
  (_root_.AlgHom.mapValue f).copy (fun x => toConv (f.comp x.ofConv))
    (by funext x; rw [_root_.AlgHom.mapValue_apply])

omit [Coalgebra.IsCocomm R A] [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C] in
private theorem factorPoint {T : Type} [CommRing T] [Algebra R T]
    (j : A →ₐc[R] B) (π : B →ₐc[R] C) (h : Fib j π) (x : WithConv (B →ₐ[R] T))
    (hx : pre j x = 1) : ∃ d : C →ₐ[R] T, d.comp π.toAlgHom = x.ofConv := by
  have hw : asRing j.toAlgHom ≫ asRing x.ofConv =
      asRing (Bialgebra.counitAlgHom R A) ≫ CommRingCat.ofHom (algebraMap R T) := by
    ext a
    exact congrArg (fun z : WithConv (A →ₐ[R] T) => z.ofConv a) hx
  obtain ⟨u, hu, hr⟩ := h.exists_desc (asRing x.ofConv) (CommRingCat.ofHom (algebraMap R T)) hw
  let d : C →ₐ[R] T := { u.hom with commutes' := fun r => congrArg (fun f :
      CommRingCat.of R ⟶ CommRingCat.of T => f r) hr }
  exact ⟨d, AlgHom.ext fun b => congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of T => f b) hu⟩

private abbrev coact (π : B →ₐc[R] C) : B →ₐ[R] B ⊗[R] C :=
  (toConv (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C) *
    toConv (Algebra.TensorProduct.includeRight.comp π.toAlgHom)).ofConv

private abbrev leftMap (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    B →ₐ[R] B ⊗[A] B := (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars R

private abbrev rightMap (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    B →ₐ[R] B ⊗[A] B := (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R

end Points

section AugmentationIdeal

open WithConv
open scoped TensorProduct _root_.Coalgebra
variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [HopfAlgebra R A] [HopfAlgebra R B] [HopfAlgebra R C]
  [Coalgebra.IsCocomm R A] [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C]
  [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]
  [Module.Projective R A] [Module.Projective R B] [Module.Projective R C]

private abbrev dRing {E F : Type} [CommRing E] [CommRing F] [Bialgebra R E] [Bialgebra R F]
    [Module.Finite R E] [Module.Finite R F]
    [Module.Projective R E] [Module.Projective R F] (u : E →ₐc[R] F) :=
        (ConvolutionDual.map R u).toAlgHom.toRingHom

private def evalMap {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module.Finite R V] [Module.Finite R W] [Module.Projective R V] [Module.Projective R W]
    (g : V →ₗ[R] V ⊗[R] W) : (Module.Dual R V ⊗[R] Module.Dual R W) →ₗ[R] ConvolutionDual R V :=
  (WithConv.linearEquiv R _).symm.toLinearMap ∘ₗ g.dualMap ∘ₗ
      (TensorProduct.dualDistribEquiv R V W).toLinearMap

omit [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C] [Module.Finite R B] [Module.Finite R C]
  [Module.Projective R B] [Module.Projective R C] in
private theorem coactRepr (π : B →ₐc[R] C) (b : B) : coact π b =
    ∑ i ∈ (ℛ R b).index, (ℛ R b).left i ⊗ₜ[R] π ((ℛ R b).right i) := by
  let l := toConv (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C)
  let r := toConv (Algebra.TensorProduct.includeRight.comp π.toAlgHom : B →ₐ[R] B ⊗[R] C)
  have h := (ℛ R b).convMul_apply (toConv l.ofConv.toLinearMap) (toConv r.ofConv.toLinearMap)
  calc
    _ = (toConv l.ofConv.toLinearMap * toConv r.ofConv.toLinearMap) b := rfl
    _ = _ := h.trans (Finset.sum_congr rfl (fun i _ => by
      change (_ ⊗ₜ[R] (1 : C)) * ((1 : B) ⊗ₜ[R] _) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl))

omit [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C] in
private theorem evalCoact (π : B →ₐc[R] C) (u : Module.Dual R B) (v : Module.Dual R C) :
    evalMap (coact π).toLinearMap (u ⊗ₜ[R] v) = toConv u * dRing π (toConv v) := by
  apply WithConv.ofConv_injective
  ext b
  change TensorProduct.dualDistribEquiv R B C (u ⊗ₜ[R] v) (coact π b) = _
  rw [coactRepr, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((ℛ R b).convMul_apply (toConv u) (dRing π
      (toConv v))).symm
  rw [TensorProduct.dualDistribEquiv_tmul_tmul, mul_comm]
  exact congrArg (u _ * ·) (ConvolutionDual.map_apply_apply R π (toConv v) _).symm

omit [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C] in
private theorem evalUnit (u : Module.Dual R B) (v : Module.Dual R C) :
    evalMap (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C).toLinearMap (u ⊗ₜ[R] v) =
      v 1 • (toConv u : ConvolutionDual R B) := by
  apply WithConv.ofConv_injective
  ext b
  exact TensorProduct.dualDistribEquiv_tmul_tmul _ _ _ _

private abbrev aug (R C : Type) [CommRing R] [CommRing C] [HopfAlgebra R C]
    [Module.Finite R C] [Module.Projective R C] := (Bialgebra.counitAlgHom R (ConvolutionDual R
        C)).toRingHom

omit [Coalgebra.IsCocomm R C] in
private theorem overlapIdeal (π : B →ₐc[R] C) (w : Module.Dual R B ⊗[R] Module.Dual R C) :
    evalMap (coact π).toLinearMap w -
        evalMap (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C).toLinearMap w ∈
      (RingHom.ker (aug R C)).map (dRing π) := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  | tmul u v =>
    rw [evalCoact, evalUnit]
    let a := toConv v - algebraMap R (ConvolutionDual R C) (v 1)
    have ha : a ∈ RingHom.ker (aug R C) := by
      change (Bialgebra.counitAlgHom R (ConvolutionDual R C)) _ = 0
      dsimp only [a]
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
      exact sub_self _
    have hc : dRing π (algebraMap R (ConvolutionDual R C) (v 1)) =
        algebraMap R (ConvolutionDual R B) (v 1) := (ConvolutionDual.map R π).toAlgHom.commutes _
    have hmul := Ideal.mul_mem_left ((RingHom.ker (aug R C)).map (dRing π)) (toConv u)
        (Ideal.mem_map_of_mem _ ha)
    dsimp only [a] at hmul
    rw [map_sub, hc, mul_sub, mul_comm (toConv u) (algebraMap _ _ _), ← Algebra.smul_def] at hmul
    exact hmul

omit [Coalgebra.IsCocomm R C] [Coalgebra.IsCocomm R A] in
private theorem dualKerLE (j : A →ₐc[R] B) (π : B →ₐc[R] C) (s : B →ₗ[R] A)
    (t : B ⊗[R] C →ₗ[R] B) (ht : ∀ b, t (coact π b) = b) (h1 : ∀ b, t (b ⊗ₜ 1) = j (s b)) :
        RingHom.ker (dRing j) ≤ (RingHom.ker (aug R C)).map (dRing π) := by
  intro φ hφ
  -- The original functional vanishes on the quotient algebra. After splitting the coaction,
  -- evaluation on the unit tensor therefore vanishes, leaving an augmentation-ideal term.
  let F := φ.ofConv.comp t
  let w := (TensorProduct.dualDistribEquiv R B C).symm F
  have same (b : B ⊗[R] C) : TensorProduct.dualDistribEquiv R B C w b = φ.ofConv (t b) :=
    DFunLike.congr_fun ((TensorProduct.dualDistribEquiv R B C).apply_symm_apply F) b
  have hv : evalMap (coact π).toLinearMap w = φ := by
    apply WithConv.ofConv_injective
    ext b
    exact (same _).trans (congrArg φ.ofConv (ht b))
  have hz : evalMap (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C).toLinearMap w = 0 := by
    apply WithConv.ofConv_injective
    ext b
    have hzero := DFunLike.congr_fun (congrArg WithConv.ofConv (RingHom.mem_ker.mp hφ)) (s b)
    exact (same _).trans ((congrArg φ.ofConv (h1 b)).trans ((ConvolutionDual.map_apply_apply R j φ
        (s b)).symm.trans hzero))
  simpa only [hv, hz, sub_zero] using overlapIdeal π w

end AugmentationIdeal

section Fiber

open CategoryTheory.Limits WithConv
open scoped TensorProduct

private theorem pushoutSurjKer {A B C D : CommRingCat.{0}} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D) (w : f ≫ i = g ≫ j) (hg : Function.Surjective g)
    (hi : Function.Surjective i) (hk : RingHom.ker i.hom ≤ (RingHom.ker g.hom).map f.hom) :
    IsPushout f g i j := by
  refine IsPushout.of_isColimit (c := PushoutCocone.mk i j w) ?_
  apply PushoutCocone.isColimitAux'
  intro s
  have hs : RingHom.ker i.hom ≤ RingHom.ker s.inl.hom := by
    apply hk.trans
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change s.inl (f a) = 0
    have hw := congrArg (fun u : A ⟶ s.pt => u a) s.condition
    change s.inl (f a) = s.inr (g a) at hw
    rw [hw, show g a = 0 from ha, map_zero]
  let k := (Ideal.Quotient.lift (RingHom.ker i.hom) s.inl.hom fun x hx => hs hx).comp
    (RingHom.quotientKerEquivOfSurjective hi).symm.toRingHom
  have hl : i ≫ CommRingCat.ofHom k = s.inl := by
    ext b
    exact (congrArg (Ideal.Quotient.lift (RingHom.ker i.hom) s.inl.hom (fun _ hx => hs hx))
      (RingHom.quotientKerEquivOfSurjective_symm_apply (f := i.hom) hi b)).trans rfl
  refine ⟨CommRingCat.ofHom k, hl, ?_, ?_⟩
  · ext c
    obtain ⟨a, rfl⟩ := hg c
    have ew := congrArg (fun u : A ⟶ D => u a) w
    have el := congrArg (fun u : B ⟶ s.pt => u (f a)) hl
    have ec := congrArg (fun u : A ⟶ s.pt => u a) s.condition
    exact (congrArg k ew.symm).trans (el.trans ec)
  · intro m h₁ _
    ext z
    obtain ⟨b, rfl⟩ := hi z
    exact congrArg (fun u : B ⟶ s.pt => u b) (h₁.trans hl.symm)

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [HopfAlgebra R A] [HopfAlgebra R B] [HopfAlgebra R C]
  [Coalgebra.IsCocomm R A] [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C]
  [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]
  [Module.Projective R A] [Module.Projective R B] [Module.Projective R C]

private theorem dualFib (j : A →ₐc[R] B) (π : B →ₐc[R] C) (h : Fib j π)
    [Algebra A B] [IsScalarTower R A B] (hj : ∀ a, j a = algebraMap A B a)
    (s : B →ₗ[A] A) (hs : s 1 = 1)
    (t : B ⊗[R] C →ₗ[R] B) (ht : ∀ b, t (coact π b) = b)
    (h1 : ∀ b, t (b ⊗ₜ 1) = j (s b)) : Fib (ConvolutionDual.map R π) (ConvolutionDual.map R j) := by
  apply pushoutSurjKer
  · ext φ a
    change (ConvolutionDual.map R j (ConvolutionDual.map R π φ)).ofConv a =
      (algebraMap R (ConvolutionDual R A) (aug R C φ)).ofConv a
    rw [ConvolutionDual.map_apply_apply, ConvolutionDual.map_apply_apply]
    have w := congrArg (fun u : CommRingCat.of A ⟶ CommRingCat.of C => u a) h.w
    change π (j a) = algebraMap R C (Coalgebra.counit a) at w
    rw [w, Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
    change Coalgebra.counit a * φ.ofConv 1 = aug R C φ * (1 : ConvolutionDual R A).ofConv a
    rw [LinearMap.ofConv_one_eq_counit, mul_comm]
    exact congrArg (· * _) (ConvolutionDual.counit_apply R C φ).symm
  · intro r
    exact ⟨algebraMap R (ConvolutionDual R C) r, (Bialgebra.counitAlgHom R (ConvolutionDual R
        C)).commutes r⟩
  · intro φ
    refine ⟨toConv (φ.ofConv.comp (s.restrictScalars R)), WithConv.ofConv_injective ?_⟩
    ext a
    rw [show (CommRingCat.ofHom (dRing j) _) = (ConvolutionDual.map R j _) from rfl,
        ConvolutionDual.map_apply_apply]
    change φ.ofConv (s (j a)) = φ.ofConv a
    rw [hj, Algebra.algebraMap_eq_smul_one, map_smul, hs, smul_eq_mul, mul_one]
  · exact dualKerLE j π (s.restrictScalars R) t ht h1

end Fiber

section Translation

open CategoryTheory.Limits WithConv
open scoped TensorProduct _root_.Coalgebra

private abbrev inclL (R X Y : Type) [CommRing R] [CommRing X] [CommRing Y] [Algebra R X]
    [Algebra R Y] :=
  (Algebra.TensorProduct.includeLeft : X →ₐ[R] X ⊗[R] Y)
private abbrev inclR (R X Y : Type) [CommRing R] [CommRing X] [CommRing Y] [Algebra R X]
    [Algebra R Y] :=
  (Algebra.TensorProduct.includeRight : Y →ₐ[R] X ⊗[R] Y)

private theorem joinR {R A B T : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra R T]
    (f g : B →ₐ[R] T) (h : ∀ a : A, f (algebraMap A B a) = g (algebraMap A B a)) :
    ∃ tr : B ⊗[A] B →ₐ[R] T, tr.comp (leftMap R A B) = f ∧ tr.comp (rightMap R A B) = g := by
  have hw : CommRingCat.ofHom (algebraMap A B) ≫ asRing f = CommRingCat.ofHom (algebraMap A B) ≫
      asRing g := by
    ext a
    exact h a
  obtain ⟨m, hm, hn⟩ := (CommRingCat.isPushout_tensorProduct A B B).exists_desc (asRing f)
      (asRing g) hw
  have hl (x : B) : m (leftMap R A B x) = f x := congrArg (fun u : CommRingCat.of B ⟶ CommRingCat.of
      T => u x) hm
  have hr (x : B) : m (rightMap R A B x) = g x := congrArg (fun u :
      CommRingCat.of B ⟶ CommRingCat.of T => u x) hn
  have hbase (r : R) : m (algebraMap R (B ⊗[A] B) r) = algebraMap R T r :=
    (congrArg (fun z => m z) ((leftMap R A B).commutes r).symm).trans ((hl _).trans (f.commutes _))
  let tr : B ⊗[A] B →ₐ[R] T := { m.hom with commutes' := hbase }
  exact ⟨tr, AlgHom.ext hl, AlgHom.ext hr⟩

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [HopfAlgebra R A] [HopfAlgebra R B] [HopfAlgebra R C]

private theorem mixedRepr {X Y : Type} [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y]
    (f : B →ₐ[R] X) (g : B →ₐ[R] Y) (b : B) :
    (toConv ((inclL R X Y).comp f) * toConv ((inclR R X Y).comp g)).ofConv b =
      ∑ i ∈ (ℛ R b).index, f ((ℛ R b).left i) ⊗ₜ[R] g ((ℛ R b).right i) := by
  let l := toConv ((inclL R X Y).comp f).toLinearMap
  let r := toConv ((inclR R X Y).comp g).toLinearMap
  change (l * r).ofConv b = _
  refine ((ℛ R b).convMul_apply l r).trans (Finset.sum_congr rfl (fun i _ => ?_))
  change (_ ⊗ₜ[R] (1 : Y)) * ((1 : X) ⊗ₜ[R] _) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

private theorem preZero {T : Type} [CommRing T] [Algebra R T] (j : A →ₐc[R] B) (π : B →ₐc[R] C)
    (h : Fib j π) (x : WithConv (C →ₐ[R] T)) : pre j (pre π x) = 1 := by
  apply WithConv.ofConv_injective
  ext a
  change x.ofConv (π (j a)) = algebraMap R T (Coalgebra.counit a)
  have w := congrArg (fun u : CommRingCat.of A ⟶ CommRingCat.of C => u a) h.w
  exact (congrArg x.ofConv w).trans (x.ofConv.commutes _)

private theorem equivariantSplit (j : A →ₐc[R] B) (π : B →ₐc[R] C) (h : Fib j π)
    (hπ : Function.Surjective π) [Algebra A B] [IsScalarTower R A B] (hj : ∀ a, j a =
        algebraMap A B a)
    (s : B →ₗ[A] A) (hs : s 1 = 1) :
    ∃ t : B ⊗[R] C →ₗ[R] B, (∀ b, t (coact π b) = b) ∧ (∀ b, t (b ⊗ₜ 1) = j (s b)) ∧
      ∀ b c, coact π (t (b ⊗ₜ c)) = ∑ i ∈ (ℛ R c).index, t (b ⊗ₜ (ℛ R c).left i) ⊗ₜ[R] (ℛ R c).right
          i := by
  -- These two universal points agree on A, so their difference comes from the subgroup.
  let Q := B ⊗[A] B
  let l := leftMap R A B
  let r := rightMap R A B
  let L := inclL R Q C
  let K := inclR R Q C
  have eq : pre j (toConv l) = pre j (toConv r) := by
    apply WithConv.ofConv_injective
    ext a
    change j a ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] j a
    rw [hj, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hx : pre j ((toConv l)⁻¹ * toConv r) = 1 := by rw [map_mul, map_inv, eq, inv_mul_cancel]
  obtain ⟨d, hd⟩ := factorPoint j π h _ hx
  let u := Algebra.TensorProduct.lift l d (fun _ _ => Commute.all _ _)
  have huL : u.comp Algebra.TensorProduct.includeLeft = l := by ext b; simp [u]
  have huR : u.comp Algebra.TensorProduct.includeRight = d := by ext c; simp [u]
  have hc : u.comp (coact π) = r := by
    apply WithConv.toConv_injective
    change post u (toConv _ * toConv _) = toConv r
    rw [map_mul]
    change toConv (u.comp Algebra.TensorProduct.includeLeft) * toConv (u.comp
        (Algebra.TensorProduct.includeRight.comp π.toAlgHom)) = toConv r
    rw [huL, ← AlgHom.comp_assoc, huR, hd]; exact mul_inv_cancel_left _ _
  -- Translate only the second point. The difference then translates by the same subgroup point.
  let l' := post L (toConv l)
  let r' := post L (toConv r) * pre π (toConv K)
  have w : pre j l' = pre j r' := by
    change post L (pre j (toConv l)) = pre j (post L (toConv r) * pre π (toConv K))
    rw [map_mul, preZero j π h, mul_one, eq]; rfl
  have w' (a : A) : l'.ofConv (algebraMap A B a) = r'.ofConv (algebraMap A B a) := by
    rw [← hj]; exact congrArg (fun x : WithConv (A →ₐ[R] Q ⊗[R] C) => x.ofConv a) w
  obtain ⟨tr, hL, hR⟩ := joinR l'.ofConv r'.ofConv w'
  have trLeft (b : B) : tr (l b) = l b ⊗ₜ[R] (1 : C) := DFunLike.congr_fun hL b
  have htrL : post tr (toConv l) = post L (toConv l) := congrArg toConv hL
  have htrR : post tr (toConv r) = post L (toConv r) * pre π (toConv K) := congrArg toConv hR
  have hd' : pre π (toConv d) = (toConv l)⁻¹ * toConv r := congrArg toConv hd
  have htrd : post tr (toConv d) = post L (toConv d) * toConv K := by
    have hinj : Function.Injective (pre (T := Q ⊗[R] C) π) := by
      intro x y he; apply WithConv.ofConv_injective; ext c; obtain ⟨z, rfl⟩ := hπ c
      exact congrArg (fun z : WithConv (B →ₐ[R] Q ⊗[R] C) => z.ofConv _) he
    apply hinj
    rw [map_mul]
    change post tr (pre π (toConv d)) = post L (pre π (toConv d)) * pre π (toConv K)
    rw [hd', map_mul, map_inv, htrL, htrR, map_mul, map_inv, mul_assoc]
  have trRight (b : B) : tr (r b) = ∑ i ∈ (ℛ R b).index, r ((ℛ R b).left i) ⊗ₜ[R] π ((ℛ R b).right
      i) :=
    (congrArg (fun z : WithConv (B →ₐ[R] Q ⊗[R] C) => z.ofConv b) htrR).trans (mixedRepr r
        π.toAlgHom b)
  have trDiff (c : C) : tr (d c) = ∑ i ∈ (ℛ R c).index, d ((ℛ R c).left i) ⊗ₜ[R] (ℛ R c).right i :=
    (congrArg (fun z : WithConv (C →ₐ[R] Q ⊗[R] C) => z.ofConv c) htrd).trans (mixedRepr d
        (AlgHom.id R C) c)
  have cj : pre j (toConv (coact π)) = pre j (toConv (inclL R B C)) := by
    change pre j (toConv (inclL R B C) * pre π (toConv (inclR R B C))) = _
    rw [map_mul, preZero j π h, mul_one]
  have cj' (a : A) : coact π (j a) = j a ⊗ₜ[R] (1 : C) :=
    congrArg (fun z : WithConv (A →ₐ[R] B ⊗[R] C) => z.ofConv a) cj
  -- Contract the first tensor factor with the A-linear retraction. Since translation
  -- acts on the second point, the contraction intertwines the coactions.
  let v := ((TensorProduct.lid A B).toLinearMap.comp (s.rTensor B)).restrictScalars R
  have vt (b z : B) : v (b ⊗ₜ[A] z) = j (s b) * z := by simp [v, hj, Algebra.smul_def]
  let V := TensorProduct.map v (LinearMap.id : C →ₗ[R] C)
  have hv (x : Q) : coact π (v x) = V (tr x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b z =>
      have hp : b ⊗ₜ[A] z = l b * r z := by
        change _ = (b ⊗ₜ[A] (1 : B)) * ((1 : B) ⊗ₜ[A] z)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [vt, map_mul, cj', coactRepr, Finset.mul_sum, hp, map_mul, trLeft, trRight, Finset.mul_sum,
          map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (_ ⊗ₜ[R] (1 : C)) * (_ ⊗ₜ[R] _) = V ((l b ⊗ₜ[R] (1 : C)) * (_ ⊗ₜ[R] _))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          TensorProduct.map_tmul]
      change _ = v ((b ⊗ₜ[A] (1 : B)) * ((1 : B) ⊗ₜ[A] _)) ⊗ₜ[R] _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, vt, LinearMap.id_apply]
  refine ⟨v.comp u.toLinearMap, ?_, ?_, ?_⟩
  · intro b
    change v (u (coact π b)) = b
    have hh := DFunLike.congr_fun hc b
    change u (coact π b) = (1 : B) ⊗ₜ[A] b at hh
    rw [hh, vt, hs, map_one, one_mul]
  · intro b
    change v (u (b ⊗ₜ[R] 1)) = _
    simp [v, u, l, leftMap, hj, Algebra.algebraMap_eq_smul_one]
  · intro b c
    change coact π (v (u (b ⊗ₜ[R] c))) = _
    rw [hv]
    change V (tr (l b * d c)) = _
    rw [map_mul, trLeft, trDiff, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change V ((l b ⊗ₜ[R] (1 : C)) * (_ ⊗ₜ[R] _)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.map_tmul]
    rfl

end Translation

section Projectivity

open WithConv
open scoped TensorProduct _root_.Coalgebra

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [HopfAlgebra R A] [HopfAlgebra R B] [HopfAlgebra R C]
  [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C]
  [Module.Finite R B] [Module.Finite R C] [Module.Projective R B] [Module.Projective R C]

private theorem sumEval {R A Idx : Type} [CommRing R] [CommRing A] [Algebra R A]
    (s : Finset Idx) (f : Idx → ConvolutionDual R A) (a : A) :
    (∑ j ∈ s, f j).ofConv a = ∑ j ∈ s, (f j).ofConv a :=
  map_sum ((LinearMap.applyₗ a : Module.Dual R A →ₗ[R] R).comp (WithConv.linearEquiv R
      _).toLinearMap) f s

private abbrev coef (t : B ⊗[R] C →ₗ[R] B) (b : B) (φ : ConvolutionDual R B) :
    ConvolutionDual R C :=
  toConv ((φ.ofConv.comp t).comp (TensorProduct.mk R B C b))

private theorem coefMul (π : B →ₐc[R] C) (t : B ⊗[R] C →ₗ[R] B)
    (ht : ∀ b c, coact π (t (b ⊗ₜ c)) = ∑ i ∈ (ℛ R c).index, t (b ⊗ₜ (ℛ R c).left i) ⊗ₜ[R]
        (ℛ R c).right i)
    (b : B) (χ : ConvolutionDual R C) (φ : ConvolutionDual R B) :
    coef t b (dRing π χ * φ) = χ * coef t b φ := by
  apply WithConv.ofConv_injective
  ext c
  change (dRing π χ * φ).ofConv (t (b ⊗ₜ c)) = (χ * coef t b φ).ofConv c
  rw [mul_comm (dRing π χ) φ, mul_comm χ (coef t b φ)]
  have he := DFunLike.congr_fun (congrArg WithConv.ofConv (evalCoact π φ.ofConv χ.ofConv)) (t
      (b ⊗ₜ c))
  change TensorProduct.dualDistribEquiv R B C (φ.ofConv ⊗ₜ[R] χ.ofConv) (coact π (t (b ⊗ₜ c))) =
      (φ * dRing π χ).ofConv (t (b ⊗ₜ c)) at he
  rw [← he, ht, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((ℛ R c).convMul_apply (coef t b φ) χ).symm
  rw [TensorProduct.dualDistribEquiv_tmul_tmul, mul_comm]
  rfl

private theorem flatOfSplit (π : B →ₐc[R] C) (t : B ⊗[R] C →ₗ[R] B)
    (hid : ∀ b, t (coact π b) = b)
    (ht : ∀ b c, coact π (t (b ⊗ₜ c)) = ∑ i ∈ (ℛ R c).index, t (b ⊗ₜ (ℛ R c).left i) ⊗ₜ[R]
        (ℛ R c).right i) :
    (dRing π).Flat := by
  classical
  let S := ConvolutionDual R C
  let M := ConvolutionDual R B
  let : Algebra S M := (dRing π).toAlgebra
  -- A finite projective frame on B gives a finite free module over the dual of C.
  -- The equivariant splitting gives its coefficient map and reconstruction map.
  obtain ⟨n, q, j, _, _, hqj⟩ := Module.Finite.exists_comp_eq_id_of_projective R B
  let e := Pi.basisFun R (Fin n)
  let b (i : Fin n) := q (e i)
  let v (i : Fin n) := (e.coord i).comp j
  have rep (x : B) : ∑ i, v i x • b i = x := by
    have h := congrArg q (e.sum_repr (j x))
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.trans (DFunLike.congr_fun hqj x)
  let a (i : Fin n) : M →ₗ[S] S := {
    toFun := coef t (b i)
    map_add' := fun _ _ => rfl
    map_smul' := fun χ φ => coefMul π t ht (b i) χ φ }
  let ι' : M →ₗ[S] Fin n → S := LinearMap.pi a
  let r : (Fin n → S) →ₗ[S] M := ∑ i, (LinearMap.proj i).smulRight (toConv (v i) : M)
  have inv : r.comp ι' = LinearMap.id := by
    apply LinearMap.ext
    intro φ
    apply WithConv.ofConv_injective
    ext x
    have term (i : Fin n) : (a i φ • (toConv (v i) : M)).ofConv x =
        ∑ k ∈ (ℛ R x).index, v i ((ℛ R x).left k) * φ.ofConv (t (b i ⊗ₜ π ((ℛ R x).right k))) := by
      change (dRing π (coef t (b i) φ) * toConv (v i)).ofConv x = _
      rw [mul_comm]
      exact ((ℛ R x).convMul_apply (toConv (v i)) (dRing π (coef t (b i) φ))).trans
        (Finset.sum_congr rfl fun k _ => congrArg (v i ((ℛ R x).left k) * ·)
          (ConvolutionDual.map_apply_apply R π _ _))
    have l (y : B) (c : C) : ∑ i, v i y * φ.ofConv (t (b i ⊗ₜ c)) = φ.ofConv (t (y ⊗ₜ c)) := by
      let f := (φ.ofConv.comp t).comp ((TensorProduct.mk R B C).flip c)
      have h := congrArg f (rep y)
      rw [map_sum] at h
      simp only [map_smul, smul_eq_mul] at h
      exact h
    have hsum : r (ι' φ) = ∑ i, a i φ • (toConv (v i) : M) := by
      simp only [r, ι', LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
          LinearMap.pi_apply]
    change (r (ι' φ)).ofConv x = φ.ofConv x
    rw [hsum, sumEval]
    calc
      _ = _ := Finset.sum_congr rfl (fun i _ => term i)
      _ = _ := Finset.sum_comm
      _ = ∑ k ∈ (ℛ R x).index, φ.ofConv (t ((ℛ R x).left k ⊗ₜ π ((ℛ R x).right k))) :=
        Finset.sum_congr rfl (fun k _ => l _ _)
      _ = φ.ofConv (t (coact π x)) := by rw [coactRepr, map_sum, map_sum]
      _ = _ := congrArg φ.ofConv (hid x)
  have : Module.Projective S M := Module.Projective.of_split ι' r inv
  exact inferInstanceAs (Module.Flat S M)

end Projectivity

section Exactness

/-- For finite projective bicommutative Hopf algebras over a commutative ring `R`, suppose
`j : A → B` and the surjection `π : B → C` present `C` as the fiber over the augmentation
of `A`. If `j` is the algebra structure map and has an `A`-linear retraction, the transposed
maps present `Aᵛ` as the fiber over the augmentation of `Cᵛ`, and `Bᵛ` is flat over `Cᵛ`.
Here a fiber on affine schemes is expressed by the corresponding pushout of rings.

Sources: Tate, *p-Divisible Groups* (1967), finite Cartier duality; the coordinate-algebra
formulation and the projective-module splitting are proved here. -/
public theorem dualFiberAndFlat {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra R A] [HopfAlgebra R B] [HopfAlgebra R C]
    [Coalgebra.IsCocomm R A] [Coalgebra.IsCocomm R B] [Coalgebra.IsCocomm R C]
    [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]
    [Module.Projective R A] [Module.Projective R B] [Module.Projective R C]
    (j : A →ₐc[R] B) (π : B →ₐc[R] C)
    (fiber : IsPushout (CommRingCat.ofHom j.toAlgHom.toRingHom)
      (CommRingCat.ofHom (Bialgebra.counitAlgHom R A).toRingHom)
      (CommRingCat.ofHom π.toAlgHom.toRingHom) (CommRingCat.ofHom (algebraMap R C)))
    (surj : Function.Surjective π) [Algebra A B] [IsScalarTower R A B]
    (hj : ∀ a, j a = algebraMap A B a) (s : B →ₗ[A] A) (hs : s 1 = 1) :
    IsPushout (CommRingCat.ofHom (ConvolutionDual.map R π).toAlgHom.toRingHom)
      (CommRingCat.ofHom (Bialgebra.counitAlgHom R (ConvolutionDual R C)).toRingHom)
      (CommRingCat.ofHom (ConvolutionDual.map R j).toAlgHom.toRingHom)
      (CommRingCat.ofHom (algebraMap R (ConvolutionDual R A))) ∧
      (ConvolutionDual.map R π).toAlgHom.toRingHom.Flat := by
  obtain ⟨t, hid, h1, ht⟩ := equivariantSplit j π fiber surj hj s hs
  exact ⟨dualFib j π fiber hj s hs t hid h1, flatOfSplit π t hid ht⟩

end Exactness

end MathlibExt.FiniteCartierDuality
