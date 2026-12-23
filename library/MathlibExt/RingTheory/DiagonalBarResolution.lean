/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorPower.Cons
public import MathlibExt.RingTheory.ConnesOperator
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import MathlibExt.Algebra.Homology.ChainComplexAugmentation
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import MathlibExt.Data.Fin.CyclicTupleCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The two-sided bar resolution of the diagonal

Let `A` be a commutative algebra over a field `k`. The augmented two-sided bar complex is a free
resolution of `A` over `A ⊗[k] A`, acting on `A` by multiplication. Prepending the unit gives a
contraction over `k`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace MathlibExt.RingTheory.DiagonalBar

universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- The noncyclic bar boundary from tensors with `n + 2` slots to tensors with `n + 1` slots. -/
def rawBoundary (n : ℕ) : TensorPower k (n + 2) A →ₗ[k] TensorPower k (n + 1) A :=
  PiTensorProduct.lift (TauCeti.barCoboundary k A _ n (PiTensorProduct.tprod k))

/-- Prepending the unit raises the tensor length by one. -/
def prependUnit (n : ℕ) : TensorPower k n A →ₗ[k] TensorPower k (n + 1) A :=
  (TensorPower.consEquiv k A n).toLinearMap ∘ₗ TensorProduct.mk k A _ 1

private theorem rawDual {n : ℕ} (f : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ A) k) :
    (PiTensorProduct.lift f).comp (rawBoundary k A n) =
      PiTensorProduct.lift (TauCeti.barCoboundary k A k n f) := by
  apply PiTensorProduct.lift.unique
  intro x
  simp [rawBoundary, TauCeti.barCoboundary_apply]

private theorem prependDual {n : ℕ}
    (f : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 2) ↦ A) k) :
    (PiTensorProduct.lift f).comp (prependUnit k A (n + 1)) =
      PiTensorProduct.lift (TauCeti.barContraction k A k n f) := by
  apply PiTensorProduct.lift.unique
  intro x
  simp [prependUnit]

/-- Two successive noncyclic tensor boundaries have zero composite. -/
theorem rawBoundary_boundary (n : ℕ) (x) : rawBoundary k A n (rawBoundary k A (n + 1) x) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ψ
  obtain ⟨g, rfl⟩ := PiTensorProduct.lift.surjective ψ
  rw [← LinearMap.comp_apply, rawDual, ← LinearMap.comp_apply, rawDual,
    TauCeti.barCoboundary_barCoboundary, map_zero, LinearMap.zero_apply]

/-- Prepending the unit contracts the augmented tensor bar. -/
theorem rawBoundary_prepend_add_prepend_boundary (n : ℕ) (x : TensorPower k (n + 2) A) :
    rawBoundary k A (n + 1) (prependUnit k A (n + 2) x) +
      prependUnit k A (n + 1) (rawBoundary k A n x) = x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ψ
  obtain ⟨g, rfl⟩ := PiTensorProduct.lift.surjective ψ
  rw [map_sub, sub_eq_zero, map_add, ← LinearMap.comp_apply, rawDual, ← LinearMap.comp_apply,
    prependDual, ← LinearMap.comp_apply (f := PiTensorProduct.lift g), prependDual,
    ← LinearMap.comp_apply (g := rawBoundary k A n), rawDual]
  have h := congrArg (fun c ↦ PiTensorProduct.lift c x)
    (TauCeti.barCoboundary_barContraction_add_barContraction_barCoboundary g)
  simpa [add_comm] using h

private abbrev word {n : ℕ} (u v : A) (x : Fin n → A) : Fin (n + 2) → A :=
  Fin.cons u (Fin.snoc x v)

/-- The free enveloping-module coordinates of a two-sided bar term: the outer tensor factors
are the coefficient, and the inner factors are the word. -/
def unpack (n : ℕ) : (A ⊗[k] A) ⊗[k] TensorPower k n A ≃ₗ[k] TensorPower k (n + 2) A :=
  (TensorProduct.assoc k A A _).trans
    (((TensorPower.consEquiv k A n).trans
      (PiTensorProduct.reindex k (fun _ : Fin (n + 1) ↦ A) (finRotate _).symm)).lTensor A |>.trans
        (TensorPower.consEquiv k A (n + 1)))

private theorem unpack_word {n : ℕ} (a b : A) (x : Fin n → A) :
    unpack k A n ((a ⊗ₜ[k] b) ⊗ₜ[k] PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (word A a b x) := by
  simp only [unpack, LinearEquiv.trans_apply, TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul,
    TensorPower.consEquiv_tmul, PiTensorProduct.reindex_tprod, Equiv.symm_symm, word,
    Fin.snoc_eq_cons_rotate]

private theorem rawBoundary_word {n : ℕ} (a b : A) (x : Fin (n + 1) → A) :
    rawBoundary k A (n + 1) (PiTensorProduct.tprod k (word A a b x)) =
      PiTensorProduct.tprod k (word A (a * x 0) b (Fin.tail x)) +
      (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • PiTensorProduct.tprod k
        (word A a b (Fin.contractNth i.castSucc (· * ·) x))) +
      (-1 : ℤ) ^ (n + 1) • PiTensorProduct.tprod k
        (word A a (x (Fin.last n) * b) (Fin.init x)) := by
  rw [rawBoundary, PiTensorProduct.lift.tprod, TauCeti.barCoboundary_apply, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ]
  simp only [word, Fin.castSucc_zero, Fin.contractNth_zero_cons, Fin.tail_snoc, Fin.val_zero,
    Fin.snoc_apply_zero, pow_zero, one_smul, Fin.val_castSucc, Fin.val_succ, ← Fin.succ_castSucc,
    Fin.contractNth_succ_cons, Fin.contractNth_castSucc_castSucc_snoc, Fin.val_last,
    ← Fin.succ_last, Fin.contractNth_castSucc_last_snoc]

local notation "E" => A ⊗[k] A

private theorem pack_word {n : ℕ} (a b : A) (x : Fin n → A) :
    (unpack k A n).symm (PiTensorProduct.tprod k (word A a b x)) =
      (a ⊗ₜ[k] b) ⊗ₜ[k] PiTensorProduct.tprod k x :=
  (unpack k A n).symm_apply_eq.mpr (unpack_word k A a b x).symm

/-- The free two-sided bar differential over the enveloping ring. -/
def differential (n : ℕ) : (E ⊗[k] TensorPower k (n + 1) A) →ₗ[E] E ⊗[k] TensorPower k n A :=
  ((unpack k A n).symm.toLinearMap ∘ₗ rawBoundary k A (n + 1) ∘ₗ
    (unpack k A (n + 1)).toLinearMap ∘ₗ TensorProduct.mk k E _ 1).liftBaseChange E

/-- The two endpoint faces act through different copies of the algebra. -/
theorem differential_tmul {n : ℕ} (r : E) (x : Fin (n + 1) → A) :
    differential k A n (r ⊗ₜ[k] PiTensorProduct.tprod k x) =
      (r * (x 0 ⊗ₜ[k] 1)) ⊗ₜ[k] PiTensorProduct.tprod k (Fin.tail x) +
      (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • (r ⊗ₜ[k]
        PiTensorProduct.tprod k (Fin.contractNth i.castSucc (· * ·) x))) +
      (-1 : ℤ) ^ (n + 1) • ((r * (1 ⊗ₜ[k] x (Fin.last n))) ⊗ₜ[k]
        PiTensorProduct.tprod k (Fin.init x)) := by
  simp only [differential, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.mk_apply, Algebra.TensorProduct.one_def, unpack_word, rawBoundary_word,
    map_add, map_sum, map_zsmul, pack_word, one_mul, mul_one, smul_add, Finset.smul_sum]
  simp only [smul_comm r (_ : ℤ), TensorProduct.smul_tmul' r, smul_eq_mul,
    ← Algebra.TensorProduct.one_def, mul_one]

private theorem ext_word {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : E ⊗[k] TensorPower k n A →ₗ[k] M}
    (h : ∀ a b x, f ((a ⊗ₜ[k] b) ⊗ₜ[k] PiTensorProduct.tprod k x) =
      g ((a ⊗ₜ[k] b) ⊗ₜ[k] PiTensorProduct.tprod k x)) : f = g := by
  apply TensorProduct.ext'
  intro r v
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    let ins := TensorProduct.mk k E (TensorPower k n A) (a ⊗ₜ[k] b)
    have he : f.comp ins = g.comp ins := PiTensorProduct.ext (MultilinearMap.ext (h a b))
    exact LinearMap.congr_fun he v
  | add r s hr hs => simp only [TensorProduct.add_tmul, map_add, hr, hs]

private theorem differential_unpack (n : ℕ) (v : E ⊗[k] TensorPower k (n + 1) A) :
    unpack k A n (differential k A n v) = rawBoundary k A (n + 1) (unpack k A (n + 1) v) := by
  suffices h : (unpack k A n).toLinearMap ∘ₗ (differential k A n).restrictScalars k =
      rawBoundary k A (n + 1) ∘ₗ (unpack k A (n + 1)).toLinearMap from LinearMap.congr_fun h v
  apply ext_word
  intro a b x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
    differential_tmul, map_add, map_sum, map_zsmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, unpack_word, rawBoundary_word, mul_comm b (x (Fin.last n))]

private theorem rawExact (n : ℕ) :
    Function.Exact (rawBoundary k A (n + 1)) (rawBoundary k A n) := by
  intro v
  constructor
  · intro hv
    exact ⟨prependUnit k A (n + 2) v, by
      simpa only [hv, map_zero, add_zero] using rawBoundary_prepend_add_prepend_boundary k A n v⟩
  · rintro ⟨v, rfl⟩
    exact rawBoundary_boundary k A n v

/-- Consecutive enveloping-linear bar differentials have zero composite. -/
theorem differential_sq (n : ℕ) (v) : differential k A n (differential k A (n + 1) v) = 0 := by
  apply (unpack k A n).injective
  rw [map_zero, differential_unpack, differential_unpack, rawBoundary_boundary]

/-- Multiplication gives the enveloping algebra action on the diagonal module. -/
local instance diagonalAlgebra : Algebra E A :=
  (Algebra.TensorProduct.lmul' (S := A) k : E →ₐ[k] A).toRingHom.toAlgebra

/-- The enveloping algebra acts on the diagonal by its usual ground-field action. -/
local instance diagonalTower : IsScalarTower k E A :=
  IsScalarTower.of_algebraMap_eq fun x ↦ ((Algebra.TensorProduct.lmul' (S := A) k).commutes x).symm

/-- Multiplication augments the bar term of degree zero to the diagonal module. -/
def augmentationLinear : (E ⊗[k] TensorPower k 0 A) →ₗ[E] A :=
  ((Algebra.linearMap k A).comp (TensorPower.zeroEquiv k A).toLinearMap).liftBaseChange E

private abbrev oneCoord : TensorPower k 1 A ≃ₗ[k] A :=
  PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 ↦ A) 0

private theorem augmentation_unpack (v : E ⊗[k] TensorPower k 0 A) :
    augmentationLinear k A v = oneCoord k A (rawBoundary k A 0 (unpack k A 0 v)) := by
  suffices h : (augmentationLinear k A).restrictScalars k = (oneCoord k A).toLinearMap ∘ₗ
      rawBoundary k A 0 ∘ₗ (unpack k A 0).toLinearMap from LinearMap.congr_fun h v
  apply ext_word
  intro a b x
  have hm : (algebraMap E A) (a ⊗ₜ[k] b) = a * b :=
    Algebra.TensorProduct.lmul'_apply_tmul _ _
  simpa [unpack_word, rawBoundary, word, oneCoord, augmentationLinear, TensorPower.zeroEquiv,
    Algebra.smul_def] using! hm

private theorem differential_exact (n : ℕ) :
    Function.Exact (differential k A (n + 1)) (differential k A n) := by
  intro v
  constructor
  · intro hv
    have hz : rawBoundary k A (n + 1) (unpack k A (n + 1) v) = 0 := by
      rw [← differential_unpack, hv, map_zero]
    obtain ⟨w, hw⟩ := (rawExact k A (n + 1) _).mp hz
    refine ⟨(unpack k A (n + 2)).symm w, (unpack k A (n + 1)).injective ?_⟩
    rwa [differential_unpack, LinearEquiv.apply_symm_apply]
  · rintro ⟨w, rfl⟩
    exact differential_sq k A n w

private theorem augmentation_exact :
    Function.Exact (differential k A 0) (augmentationLinear k A) := by
  intro v
  rw [augmentation_unpack, EmbeddingLike.map_eq_zero_iff (f := oneCoord k A)]
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := (rawExact k A 0 _).mp hv
    refine ⟨(unpack k A 1).symm w, (unpack k A 0).injective ?_⟩
    rwa [differential_unpack, LinearEquiv.apply_symm_apply]
  · rintro ⟨w, rfl⟩
    rw [differential_unpack, rawBoundary_boundary]

private theorem augmentation_surjective : Function.Surjective (augmentationLinear k A) := by
  intro a
  refine ⟨((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 ↦ i.elim0)), ?_⟩
  simp only [augmentationLinear, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorPower.zeroEquiv, PiTensorProduct.isEmptyEquiv_apply_tprod,
    Algebra.linearMap_apply, map_one, Algebra.smul_def, mul_one]
  change (Algebra.TensorProduct.lmul' (S := A) k) _ = _
  rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

open CategoryTheory

/-- The two-sided bar chain complex before applying the coefficient tensor functor. -/
def complex : ChainComplex (ModuleCat E) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of E (E ⊗[k] TensorPower k n A))
    (fun n ↦ ModuleCat.ofHom (differential k A n))
    (fun n ↦ ModuleCat.hom_ext (LinearMap.ext (differential_sq k A n)))

/-- The differential in the free bar complex is the alternating multiplication of adjacent slots. -/
theorem complex_d (n : ℕ) : (complex k A).d (n + 1) n = ModuleCat.ofHom (differential k A n) :=
  ChainComplex.of_d (fun j ↦ ModuleCat.of E (E ⊗[k] TensorPower k j A))
    (fun j ↦ ModuleCat.ofHom (differential k A j)) n

/-- The augmentation to the diagonal module in degree zero. -/
def augmentation : complex k A ⟶ (ChainComplex.single₀ (ModuleCat E)).obj (ModuleCat.of E A) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (augmentationLinear k A), by
    rw [complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun v ↦ (augmentation_exact k A _).mpr ⟨v, rfl⟩⟩

private theorem augmentation_zero :
    (augmentation k A).f 0 = ModuleCat.ofHom (augmentationLinear k A) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The augmented two-sided tensor bar is a free resolution of the diagonal. -/
def resolution : ProjectiveResolution (ModuleCat.of E A) where
  complex := complex k A
  projective n :=
    ModuleCat.projective_of_free ((Module.Free.chooseBasis k (TensorPower k n A)).baseChange E)
  π := augmentation k A
  quasiIso := by
    constructor
    intro n
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt_zero_iff_exact_and_epi_augmentation,
        ShortComplex.ShortExact.moduleCat_exact_iff_function_exact, ModuleCat.epi_iff_surjective]
      change Function.Exact ((complex k A).d 1 0).hom ((augmentation k A).f 0).hom ∧ _
      rw [augmentation_zero, complex_d]
      exact ⟨augmentation_exact k A, augmentation_surjective k A⟩
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
        ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      change Function.Exact ((complex k A).d (n + 2) (n + 1)).hom ((complex k A).d (n + 1) n).hom
      rw [complex_d, complex_d]
      exact differential_exact k A n

end MathlibExt.RingTheory.DiagonalBar
