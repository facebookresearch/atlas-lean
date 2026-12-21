/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PrismaticCosimplicialAlgebras
import Mathlib.Algebra.Homology.BifunctorFlip
import MathlibExt.CategoryTheory.DGSourceMore.SimplexSubinterval

/-!
# The cochain algebra of a cosimplicial algebra

The multiplication uses the first and last faces of each simplex. The switch on the
integer-indexed tensor total interchanges its two module factors with the Koszul sign.

The cup-one homotopy sums over the position of a block of consecutive vertices. One input
uses the block, and the other uses its two endpoints and the vertices outside it. In the
boundary, all faces but the first and last cuts cancel, leaving the two ordered products.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open MathlibExt.RingTheory.DerivedModuleScalarOperations
open MathlibExt.AlgebraicGeometry.PrismaticCosimplicialAlgebras
open scoped Simplicial TensorProduct

namespace WantedExt.AlgebraicGeometry.PrismaticAlgebraModels

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (F : AlgebraDiagram A)

private abbrev natComplex :=
  (alternatingCofaceMapComplex (ModuleCat.{1} A)).obj (moduleDiagram F)

private theorem diff_nat (i j : ℕ) :
    (complex F).d (i : ℤ) (j : ℤ) =
      (degreeIso F i).hom ≫ (natComplex F).d i j ≫ (degreeIso F j).inv :=
  (natComplex F).extend_d_eq ComplexShape.embeddingUpNat (by simp) (by simp)

private def scalarAtZero : ModuleCat.of A (ULift.{1} A) ⟶ ModuleCat.of A (F.obj ⦋0⦌) :=
  ModuleCat.ofHom ((Algebra.linearMap A (F.obj ⦋0⦌)).comp ULift.moduleEquiv.toLinearMap)

private theorem scalar_closed : scalarAtZero F ≫ (natComplex F).d 0 1 = 0 := by
  have e : scalarAtZero F ≫ (moduleDiagram F).δ (0 : Fin 2) =
      scalarAtZero F ≫ (moduleDiagram F).δ (1 : Fin 2) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((F.map (SimplexCategory.δ 0)).hom.commutes x.down).trans
      ((F.map (SimplexCategory.δ 1)).hom.commutes x.down).symm
  change scalarAtZero F ≫ AlternatingCofaceMapComplex.objD (moduleDiagram F) 0 = 0
  simp [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two, e, Preadditive.comp_add]

private def scalarUnit : scalarComplex (A := A) ⟶ complex F :=
  HomologicalComplex.mkHomFromSingle (scalarAtZero F ≫ (degreeIso F 0).inv) (by
    intro k hk
    obtain rfl : k = 1 := by change 0 + 1 = k at hk; omega
    rw [show (complex F).d 0 1 = _ from diff_nat F 0 1, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, scalar_closed, zero_comp])

private theorem scalarUnit_generator (a : A) :
    (degreeIso F 0).hom ((scalarUnit F).f 0 (scalarGenerator a)) = algebraMap A (F.obj ⦋0⦌) a := by
  rw [scalarUnit, HomologicalComplex.mkHomFromSingle_f]
  let s := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of A (ULift.{1} A))
  change (degreeIso F 0).hom ((degreeIso F 0).inv (scalarAtZero F (s.hom (s.inv (ULift.up a))))) = _
  rw [ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply]
  rfl

private abbrev tensorBicomplex (C : Cochains A) :=
  (((tensorBifunctor A).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj C).obj C

private def cellSwap (C : Cochains A) : tensorBicomplex C ⟶ (tensorBicomplex C).flip :=
  HomologicalComplex₂.homMk
    (fun ij => ModuleCat.ofHom (TensorProduct.comm A (C.X ij.1) (C.X ij.2)).toLinearMap)
    (by intros; apply ModuleCat.hom_ext; apply TensorProduct.ext; ext; rfl)
    (by intros; apply ModuleCat.hom_ext; apply TensorProduct.ext; ext; rfl)

private def koszulSwap (C : Cochains A) : totalTensor C C ⟶ totalTensor C C :=
  HomologicalComplex₂.total.map (cellSwap C) (.up ℤ) ≫
    ((tensorBicomplex C).totalFlipIso (.up ℤ)).hom

private theorem koszulSwap_generator (C : Cochains A) (i j k : ℤ) (h : i + j = k)
    (x : C.X i) (y : C.X j) :
    (koszulSwap C).f k (tensorGenerator C C i j k h x y) =
      (-1 : ℤ) ^ (i * j).natAbs • tensorGenerator C C j i k (by omega) y x := by
  let B := tensorBicomplex C
  have e := HomologicalComplex₂.ιTotal_map B B.flip (cellSwap C) (.up ℤ) i j k h
  have t := HomologicalComplex₂.ιTotal_totalFlipIso_f_hom B (.up ℤ) j i k h
  have ht := congrArg (fun f => f ≫ (B.totalFlipIso (.up ℤ)).hom.f k) e
  simp only [Category.assoc] at ht
  rw [t, Linear.comp_units_smul] at ht
  have w := congrArg (fun f : (B.X i).X j ⟶ (B.total (.up ℤ)).X k => f (x ⊗ₜ[A] y)) ht
  change _ = ((j * i).negOnePow : ℤ) • tensorGenerator C C j i k _ y x at w
  have hs : (((j * i).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ) ^ (i * j).natAbs := by
    simpa only [Int.cast_id, mul_comm j i] using Int.coe_negOnePow ℤ (j * i)
  rw [← hs]
  exact w

open SimplexCategory

private abbrev push {n m : SimplexCategory} (f : n ⟶ m) := (F.map f).hom

private theorem push_push {i j k : SimplexCategory} (f : i ⟶ j) (g : j ⟶ k) (x : F.obj i) :
    push F g (push F f x) = push F (f ≫ g) x :=
  congrArg (fun h : F.obj i ⟶ F.obj k => h.hom x) (F.map_comp f g).symm

private def paired {p q n : ℕ} (h : p + q = n) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) : F.obj ⦋n⦌ :=
  push F (subinterval 0 p (by omega)) x * push F (subinterval p q (by omega)) y

private theorem paired_eq_cup (p q : ℕ) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) :
    paired F rfl x y = cupRing F p q x y := by
  have f : subinterval 0 p (show 0 + p ≤ p + q by omega) = front p q := by
    ext i; simp [front]
  have g : subinterval p q (show p + q ≤ p + q by omega) = back p q := by
    ext i; simp [back, Nat.add_comm]
  rw [paired, cupRing, f, g]

private def coboundary {p : ℕ} (x : F.obj ⦋p⦌) : F.obj ⦋p + 1⦌ :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • push F (δ i) x

private theorem coboundary_eq {p : ℕ} (x : F.obj ⦋p⦌) :
    (natComplex F).d p (p + 1) x = coboundary F x := by
  simp only [natComplex, alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
    CochainComplex.of_d]
  change (AlternatingCofaceMapComplex.objD (moduleDiagram F) p).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply, coboundary]
  rfl

private theorem splice {T : Type*} [AddCommGroup T] (p q : ℕ)
    (d : Fin (p + q + 2) → T) (l : Fin (p + 2) → T) (r : Fin (q + 2) → T)
    (hl : ∀ i : Fin (p + 1), d ⟨i.val, by omega⟩ = l i.castSucc)
    (hr : ∀ i : Fin (q + 1), d ⟨p + 1 + i.val, by omega⟩ = r i.succ)
    (hc : l (Fin.last (p + 1)) = r 0) :
    ∑ i, (-1 : ℤ) ^ i.val • d i = (∑ i, (-1 : ℤ) ^ i.val • l i) +
      (-1 : ℤ) ^ p • ∑ i, (-1 : ℤ) ^ i.val • r i := by
  let e := finCongr (show (p + 1) + (q + 1) = p + q + 2 by omega)
  rw [← e.sum_comp (fun i => (-1 : ℤ) ^ i.val • d i), Fin.sum_univ_add,
    Fin.sum_univ_castSucc (fun i => (-1 : ℤ) ^ i.val • l i),
    Fin.sum_univ_succ (fun i => (-1 : ℤ) ^ i.val • r i)]
  change (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • d ⟨i.val, _⟩) +
      (∑ i : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + i.val) • d ⟨p + 1 + i.val, _⟩) = _
  simp only [hl, hr, hc, Fin.val_last, Fin.val_zero, pow_zero, one_smul,
    Fin.val_castSucc, Fin.val_succ, smul_add, Finset.smul_sum, smul_smul, ← pow_add]
  simp only [show ∀ i : ℕ, p + 1 + i = p + (i + 1) by omega, pow_succ (-1 : ℤ) p,
    mul_neg, mul_one, neg_smul]
  abel

private theorem paired_d {p q : ℕ} (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) :
    coboundary F (paired F rfl x y) =
      paired F (show p + 1 + q = p + q + 1 by omega) (coboundary F x) y +
      (-1 : ℤ) ^ p • paired F (show p + (q + 1) = p + q + 1 by omega) x (coboundary F y) := by
  unfold coboundary paired
  simp only [map_sum, map_zsmul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, map_mul, push_push]
  apply splice p q
  · intro i
    let k : Fin (p + q + 2) := ⟨i.val, by omega⟩
    rw [δ_comp_subinterval_zero i.castSucc k rfl,
      subinterval_comp_δ_of_le k (show i.val ≤ p by omega)]
  · intro i
    let k : Fin (p + q + 2) := ⟨p + 1 + i.val, by omega⟩
    rw [δ_succ_comp_subinterval (j := p) i k rfl,
      subinterval_zero_comp_δ_of_lt k (show p < p + 1 + i.val by omega)]
  · rw [δ_last_comp_subinterval_zero, δ_zero_comp_subinterval]

private theorem paired_assoc {i j k r s n : ℕ} (h₁ : i + j = r) (h₂ : j + k = s)
    (h₃ : r + k = n) (h₄ : i + s = n) (x : F.obj ⦋i⦌) (y : F.obj ⦋j⦌) (z : F.obj ⦋k⦌) :
    paired F h₃ (paired F h₁ x y) z = paired F h₄ x (paired F h₂ y z) := by
  simp only [paired, map_mul, push_push, mul_assoc]
  rw [MathlibExt.DGSource.SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _
    (show 0 + 0 = 0 by rfl),
    MathlibExt.DGSource.SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _
    (show 0 + i = i by omega),
    MathlibExt.DGSource.SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _
    (show i + 0 = i by omega),
    MathlibExt.DGSource.SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ h₁]

private abbrev C := complex F

private def cell (i j k : ℤ) (h : i + j = k) :
    ModuleCat.of A ((C F).X i ⊗[A] (C F).X j) ⟶ (C F).X k := by
  cases i with
  | negSucc _ => exact 0
  | ofNat p =>
    cases j with
    | negSucc _ => exact 0
    | ofNat q =>
      have hk : ((p + q : ℕ) : ℤ) = k := (Int.natCast_add p q).trans h
      subst k
      exact ModuleCat.ofHom ((cupTensor F p q).comp
        (TensorProduct.map (degreeIso F p).hom.hom (degreeIso F q).hom.hom)) ≫
        (degreeIso F (p + q)).inv

private def cupComponent (k : ℤ) : (totalTensor (C F) (C F)).X k ⟶ (C F).X k :=
  HomologicalComplex.mapBifunctorDesc (K₁ := C F) (K₂ := C F) (F := tensorBifunctor A)
    (c := .up ℤ) (fun i j h => cell F i j k h)

private abbrev gen (i j k : ℤ) (h : i + j = k) (x : (C F).X i) (y : (C F).X j) :=
  tensorGenerator (C F) (C F) i j k h x y

private theorem comp_gen (i j k : ℤ) (h : i + j = k) (x : (C F).X i) (y : (C F).X j) :
    cupComponent F k (gen F i j k h x y) = cell F i j k h (x ⊗ₜ[A] y) :=
  congrArg (fun f : ModuleCat.of A ((C F).X i ⊗[A] (C F).X j) ⟶ (C F).X k => f (x ⊗ₜ[A] y))
    (HomologicalComplex.ι_mapBifunctorDesc (K₁ := C F) (K₂ := C F) (F := tensorBifunctor A)
      (c := .up ℤ) (fun i j h => cell F i j k h) i j h)

private abbrev coord (p : ℕ) (x : (C F).X (p : ℤ)) : F.obj ⦋p⦌ := (degreeIso F p).hom x

private theorem coord_inj (p : ℕ) : Function.Injective (coord F p) :=
  (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (degreeIso F p).hom)

private theorem coord_mul (p q n : ℕ) (h : p + q = n) (x : (C F).X (p : ℤ))
    (y : (C F).X (q : ℤ)) :
    coord F n (cupComponent F n (gen F p q n (by omega) x y)) =
      paired F h (coord F p x) (coord F q y) := by
  subst n
  rw [comp_gen, paired_eq_cup]
  change (degreeIso F (p + q)).hom ((degreeIso F (p + q)).inv
    (cupTensor F p q ((coord F p x) ⊗ₜ[A] (coord F q y)))) = _
  rw [ModuleCat.hom_inv_apply, cupTensor_tmul]

private theorem coord_diff (p : ℕ) (x : (C F).X (p : ℤ)) :
    coord F (p + 1) ((C F).d (p : ℤ) ((p + 1 : ℕ) : ℤ) x) = coboundary F (coord F p x) := by
  rw [show (C F).d (p : ℤ) ((p + 1 : ℕ) : ℤ) = _ from diff_nat F p (p + 1)]
  exact (ModuleCat.hom_inv_apply (degreeIso F (p + 1)) _).trans (coboundary_eq F _)

private theorem neg_zero (n : ℕ) (x : (C F).X (.negSucc n)) : x = 0 :=
  (ModuleCat.isZero_iff_subsingleton.mp ((natComplex F).isZero_extend_X
    ComplexShape.embeddingUpNat (.negSucc n) (by
      intro m
      change (m : ℤ) ≠ Int.negSucc n
      omega))).elim _ _

private theorem diff_gen (i j k : ℤ) (h : i + j = k) (x : (C F).X i) (y : (C F).X j) :
    (totalTensor (C F) (C F)).d k (k + 1) (gen F i j k h x y) =
      gen F (i + 1) j (k + 1) (by omega) ((C F).d i (i + 1) x) y +
      (i.negOnePow : ℤ) • gen F i (j + 1) (k + 1) (by omega) x ((C F).d j (j + 1) y) := by
  let K := C F
  let T := tensorBifunctor A
  let c := ComplexShape.up ℤ
  have hd := HomologicalComplex.mapBifunctor.d_eq K K T c k (k + 1)
  have hd' := congrArg (fun f => HomologicalComplex.ιMapBifunctor K K T c i j k h ≫ f) hd
  rw [Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq K K T c (ComplexShape.up_mk i (i + 1) rfl) j
      (k + 1) (show i + 1 + j = k + 1 by omega),
    HomologicalComplex.mapBifunctor.d₂_eq K K T c i (ComplexShape.up_mk j (j + 1) rfl)
      (k + 1) (show i + (j + 1) = k + 1 by omega)] at hd'
  dsimp only [c] at hd'
  simp only [ComplexShape.ε₁_def, one_smul, ComplexShape.ε₂_def, ComplexShape.ε_up_ℤ,
    Units.smul_def] at hd'
  exact congrArg (fun f : ModuleCat.of A (K.X i ⊗[A] K.X j) ⟶ (totalTensor K K).X (k + 1) =>
    f (x ⊗ₜ[A] y)) hd'

private theorem cup_comm_gen (i j k : ℤ) (h : i + j = k) (x : (C F).X i) (y : (C F).X j) :
    (C F).d k (k + 1) (cupComponent F k (gen F i j k h x y)) =
      cupComponent F (k + 1) ((totalTensor (C F) (C F)).d k (k + 1) (gen F i j k h x y)) := by
  rw [diff_gen]
  cases i with
  | negSucc p => simp [neg_zero F p x, gen, tensorGenerator]
  | ofNat p =>
    cases j with
    | negSucc q => simp [neg_zero F q y, gen, tensorGenerator]
    | ofNat q =>
      have e : ((p + q : ℕ) : ℤ) = k := (Int.natCast_add p q).trans h
      cases e
      apply coord_inj F (p + q + 1)
      erw [coord_diff F (p + q), coord_mul F p q _ rfl, map_add, map_zsmul]
      change _ = (degreeIso F _).hom (_ + _)
      rw [map_add, map_zsmul]
      have l := coord_mul F (p + 1) q (p + q + 1) (by omega)
        ((C F).d (p : ℤ) ((p + 1 : ℕ) : ℤ) x) y
      have r := coord_mul F p (q + 1) (p + q + 1) (by omega) x
        ((C F).d (q : ℤ) ((q + 1 : ℕ) : ℤ) y)
      rw [coord_diff] at l r
      rw [show ((Int.ofNat p).negOnePow : ℤ) = (-1 : ℤ) ^ p from Int.coe_negOnePow_natCast p]
      exact (paired_d F _ _).trans (congrArg₂ (· + ·) l.symm
        (congrArg ((-1 : ℤ) ^ p • ·) r.symm))

private def multiplication : totalTensor (C F) (C F) ⟶ C F where
  f := cupComponent F
  comm' k k' hk := by
    obtain rfl : k' = k + 1 := hk.symm
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    exact cup_comm_gen F i j k h x y

-- The three rectangles are the faces of the output simplex and the faces of the two inputs.
-- At a cut r, the last two endpoint faces cancel those of the neighbouring cuts.
private theorem cuts_cancel {G : Type*} [AddCommGroup G] (p q : ℕ) (D L R : ℕ → ℕ → G)
    (before : ∀ r < p, ∀ t < r + 1, L (r + 1) t = -D r t)
    (inside : ∀ r < p, ∀ t < q, R r (1 + t) = -D r (r + 1 + t))
    (after : ∀ r < p, ∀ t < p - r, L r (r + 2 + t) = -D r (r + 1 + q + t))
    (start : ∀ r < p, L (r + 1) (r + 1) = -R r 0)
    (stop : ∀ r < p, L r (r + 1) = -R r (q + 1)) :
    (∑ r ∈ Finset.range p, ∑ t ∈ Finset.range (p + q + 1), D r t) +
      (∑ r ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p + 2), L r t) +
      (∑ r ∈ Finset.range p, ∑ t ∈ Finset.range (q + 2), R r t) = L 0 0 + L p (p + 1) := by
  let lo r := (∑ t ∈ Finset.range r, L r t) + L r r
  let hi r := L r (r + 1) + ∑ t ∈ Finset.range (p - r), L r (r + 2 + t)
  have spl (r : ℕ) (hr : r ≤ p) : ∑ t ∈ Finset.range (p + 2), L r t = lo r + hi r := by
    dsimp [lo, hi]
    conv_lhs => rw [show p + 2 = r + 2 + (p - r) by omega, Finset.sum_range_add,
      Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ _ r]
    abel
  rw [Finset.sum_congr rfl (fun r hr => spl r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))),
    Finset.sum_add_distrib, Finset.sum_range_succ' lo,
    Finset.sum_range_succ hi]
  have lo0 : lo 0 = L 0 0 := by simp [lo]
  have hip : hi p = L p (p + 1) := by simp [hi]
  rw [lo0, hip]
  suffices zero : ∑ r ∈ Finset.range p,
      ((∑ t ∈ Finset.range (p + q + 1), D r t) + lo (r + 1) + hi r +
        ∑ t ∈ Finset.range (q + 2), R r t) = 0 by
    simp only [Finset.sum_add_distrib] at zero
    rw [← sub_eq_zero]
    linear_combination (norm := abel) zero
  apply Finset.sum_eq_zero
  intro r hr
  have hrp := Finset.mem_range.mp hr
  have hd : ∑ t ∈ Finset.range (p + q + 1), D r t =
      (∑ t ∈ Finset.range (r + 1), D r t) +
      (∑ t ∈ Finset.range q, D r (r + 1 + t)) +
      ∑ t ∈ Finset.range (p - r), D r (r + 1 + q + t) := by
    conv_lhs => rw [show p + q + 1 = (r + 1 + q) + (p - r) by omega,
      Finset.sum_range_add, Finset.sum_range_add]
  have he : ∑ t ∈ Finset.range (q + 2), R r t =
      (∑ t ∈ Finset.range q, R r (1 + t)) + R r 0 + R r (q + 1) := by
    rw [Finset.sum_range_succ _ (q + 1), Finset.sum_range_succ' (R r) q]
    simp only [Nat.add_comm 1]
  rw [hd, he]
  dsimp [lo, hi]
  rw [Finset.sum_congr rfl (fun t ht => before r hrp t (Finset.mem_range.mp ht)),
    Finset.sum_congr rfl (fun t ht => inside r hrp t (Finset.mem_range.mp ht)),
    Finset.sum_congr rfl (fun t ht => after r hrp t (Finset.mem_range.mp ht)),
    start r hrp, stop r hrp]
  simp only [Finset.sum_neg_distrib]
  abel

-- A clipped map lets the finite sums be indexed by ordinary naturals. On their ranges no
-- vertex is clipped. The outer face keeps both endpoints of the inner block.
private def segment (p n r : ℕ) : ⦋p⦌ ⟶ ⦋n⦌ := mkHom
  ⟨fun v => ⟨min (r + v.val) n, by omega⟩,
    fun _ _ h => min_le_min_right _ (Nat.add_le_add_left h _)⟩

private def outerFace (p n r q : ℕ) : ⦋p⦌ ⟶ ⦋n⦌ := mkHom
  ⟨fun v => ⟨min (if v.val ≤ r then v.val else v.val + q - 1) n, by omega⟩, by
    intro v w hvw
    change min (if v.val ≤ r then v.val else v.val + q - 1) n ≤
      min (if w.val ≤ r then w.val else w.val + q - 1) n
    apply min_le_min_right
    change v.val ≤ w.val at hvw
    split_ifs <;> omega⟩

private def skipFace (p t : ℕ) : ⦋p⦌ ⟶ ⦋p + 1⦌ := mkHom
  ⟨fun v => ⟨if v.val < t then v.val else v.val + 1, by split <;> omega⟩, by
    intro v w h
    change v.val ≤ w.val at h
    change (if v.val < t then v.val else v.val + 1) ≤ (if w.val < t then w.val else w.val + 1)
    split_ifs <;> omega⟩

private def cutExp (p q r : ℕ) := (p + 1) * q + r * (q + 1)

private def cutValue {p q : ℕ} (n r : ℕ) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) : F.obj ⦋n⦌ :=
  push F (outerFace p n r q) x * push F (segment q n r) y

private def cupOne {p q : ℕ} (n : ℕ) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) : F.obj ⦋n⦌ :=
  ∑ r ∈ Finset.range p, (-1 : ℤ) ^ cutExp p q r • cutValue F n r x y

private theorem val_outer (p n r q : ℕ) (v : Fin (p + 1)) :
    ((outerFace p n r q).toOrderHom v).val =
      min (if v.val ≤ r then v.val else v.val + q - 1) n := rfl

private theorem val_segment (p n r : ℕ) (v : Fin (p + 1)) :
    ((segment p n r).toOrderHom v).val = min (r + v.val) n := rfl

private theorem val_skip (p t : ℕ) (v : Fin (p + 1)) :
    ((skipFace p t).toOrderHom v).val = if v.val < t then v.val else v.val + 1 := rfl

local macro "vertices" : tactic => `(tactic| (
  ext v : 3
  rw [Fin.ext_iff]
  have hv := v.isLt
  simp only [len_mk] at hv
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_outer,
    val_segment, val_skip, val_subinterval_toOrderHom_apply]
  try split_ifs
  all_goals omega))

private theorem coboundary_range {p : ℕ} (x : F.obj ⦋p⦌) :
    coboundary F x = ∑ t ∈ Finset.range (p + 2), (-1 : ℤ) ^ t • push F (skipFace p t) x := by
  rw [Finset.sum_range, coboundary]
  apply Finset.sum_congr rfl
  intro t _
  have e : δ t = skipFace p t.val := by
    ext v : 3
    rw [Fin.ext_iff]
    simp [δ, skipFace, Fin.succAbove, Fin.lt_def, apply_ite Fin.val]
  rw [e]

private def weight {p q n : ℕ} (s : ℕ) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌)
    (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) := (-1 : ℤ) ^ s • (push F f x * push F g y)

private theorem weight_cancel {p q n a b : ℕ} {f f' : ⦋p⦌ ⟶ ⦋n⦌} {g g' : ⦋q⦌ ⟶ ⦋n⦌}
    (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) (he : Even a ↔ Even (b + 1)) (hf : f = f') (hg : g = g') :
    weight F a f g x y = -weight F b f' g' x y := by
  rw [weight, weight, hf, hg, neg_one_pow_congr he, pow_succ, mul_neg, mul_one, neg_smul]

local macro "sign_parity" : tactic => `(tactic| (
  simp only [cutExp, Nat.even_add, Nat.even_mul, Nat.not_even_one, Even.zero, not_false_eq_true]
  tauto))

private def boundaryD (p q n r t : ℕ) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) :=
  weight F (t + cutExp p q r) (outerFace p n r q ≫ skipFace n t)
    (segment q n r ≫ skipFace n t) x y

private def boundaryL (p q n r t : ℕ) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) :=
  weight F (cutExp (p + 1) q r + t) (skipFace p t ≫ outerFace (p + 1) (n + 1) r q)
    (segment q (n + 1) r) x y

private def boundaryR (p q n r t : ℕ) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) :=
  weight F (p + (cutExp p (q + 1) r + t)) (outerFace p (n + 1) r (q + 1))
    (skipFace q t ≫ segment (q + 1) (n + 1) r) x y

local macro "cancel_faces" : tactic => `(tactic| (
  apply weight_cancel
  · sign_parity
  · vertices
  · vertices))

set_option maxHeartbeats 1200000 in
-- Check the two composite simplex maps on every position of a vertex relative to the cut.
private theorem cancel_before (p q n : ℕ) (h : p + q = n + 1)
    (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) (r : ℕ) (hr : r < p) (t : ℕ) (ht : t < r + 1) :
    boundaryL F p q n (r + 1) t x y = -boundaryD F p q n r t x y := by
  unfold boundaryL boundaryD
  cancel_faces

set_option maxHeartbeats 1200000 in
-- Check the two composite simplex maps on every position of a vertex relative to the cut.
private theorem cancel_inside (p q n : ℕ) (h : p + q = n + 1)
    (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) (r : ℕ) (hr : r < p) (t : ℕ) (ht : t < q) :
    boundaryR F p q n r (1 + t) x y = -boundaryD F p q n r (r + 1 + t) x y := by
  unfold boundaryR boundaryD
  cancel_faces

set_option maxHeartbeats 1200000 in
-- Check the two composite simplex maps on every position of a vertex relative to the cut.
private theorem cancel_after (p q n : ℕ) (h : p + q = n + 1)
    (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) (r : ℕ) (hr : r < p) (t : ℕ) :
    boundaryL F p q n r (r + 2 + t) x y = -boundaryD F p q n r (r + 1 + q + t) x y := by
  unfold boundaryL boundaryD
  apply weight_cancel
  · have e : cutExp (p + 1) q r + (r + 2 + t) = r + 1 + q + t + cutExp p q r + 1 := by
      unfold cutExp
      ring
    rw [e]
  · vertices
  · vertices

set_option maxHeartbeats 1200000 in
-- Check the two composite simplex maps on every position of a vertex relative to the cut.
private theorem cancel_start (p q n : ℕ) (h : p + q = n + 1)
    (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) (r : ℕ) (hr : r < p) :
    boundaryL F p q n (r + 1) (r + 1) x y = -boundaryR F p q n r 0 x y := by
  unfold boundaryL boundaryR
  cancel_faces

set_option maxHeartbeats 1200000 in
-- Check the two composite simplex maps on every position of a vertex relative to the cut.
private theorem cancel_stop (p q n : ℕ) (h : p + q = n + 1)
    (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) (r : ℕ) :
    boundaryL F p q n r (r + 1) x y = -boundaryR F p q n r (q + 1) x y := by
  unfold boundaryL boundaryR
  cancel_faces

set_option maxHeartbeats 2500000 in
-- Expanding both finite sums and comparing the two end faces yields the full boundary.
private theorem cupOne_d {p q n : ℕ} (h : p + q = n + 1) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) :
    coboundary F (cupOne F n x y) + cupOne F (n + 1) (coboundary F x) y +
      (-1 : ℤ) ^ p • cupOne F (n + 1) x (coboundary F y) =
      (-1 : ℤ) ^ (p * q) • paired F (show q + p = n + 1 by omega) y x - paired F h x y := by
  let D r t := boundaryD F p q n r t x y
  let L r t := boundaryL F p q n r t x y
  let R r t := boundaryR F p q n r t x y
  have hd : coboundary F (cupOne F n x y) =
      ∑ r ∈ Finset.range p, ∑ t ∈ Finset.range (p + q + 1), D r t := by
    rw [h, coboundary_range]
    simp only [D, boundaryD, weight, cupOne, cutValue, map_sum, map_zsmul, Finset.smul_sum,
      smul_smul, ← pow_add, map_mul, push_push]
    exact Finset.sum_comm
  have hl : cupOne F (n + 1) (coboundary F x) y =
      ∑ r ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p + 2), L r t := by
    simp only [L, boundaryL, weight, cupOne, cutValue, coboundary_range, map_sum, map_zsmul,
      Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul, ← pow_add, push_push]
  have hr : (-1 : ℤ) ^ p • cupOne F (n + 1) x (coboundary F y) =
      ∑ r ∈ Finset.range p, ∑ t ∈ Finset.range (q + 2), R r t := by
    simp only [R, boundaryR, weight, cupOne, cutValue, coboundary_range, map_sum, map_zsmul,
      Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul, ← pow_add, push_push]
  rw [hd, hl, hr, cuts_cancel p q D L R
    (cancel_before F p q n h x y) (cancel_inside F p q n h x y)
    (fun r hr t _ => cancel_after F p q n h x y r hr t) (cancel_start F p q n h x y)
    (fun r _ => cancel_stop F p q n h x y r)]
  · have h₀ : L 0 0 = (-1 : ℤ) ^ (p * q) • paired F (show q + p = n + 1 by omega) y x := by
      have e : Even (cutExp (p + 1) q 0 + 0) ↔ Even (p * q) := by sign_parity
      dsimp only [L, boundaryL, weight, paired]
      rw [neg_one_pow_congr e, mul_comm (push F _ x)]
      have ef : segment q (n + 1) 0 = subinterval 0 q (by omega) := by vertices
      have eg : skipFace p 0 ≫ outerFace (p + 1) (n + 1) 0 q =
          subinterval q p (by omega) := by vertices
      rw [ef, eg]
    have hp : L p (p + 1) = -paired F h x y := by
      have e : Odd (cutExp (p + 1) q p + (p + 1)) := by
        rw [← Nat.not_even_iff_odd]; sign_parity
      dsimp only [L, boundaryL, weight, paired]
      rw [e.neg_one_pow, neg_one_smul]
      have ef : skipFace p (p + 1) ≫ outerFace (p + 1) (n + 1) p q =
          subinterval 0 p (by omega) := by vertices
      have eg : segment q (n + 1) p = subinterval p q (by omega) := by vertices
      rw [ef, eg]
    rw [h₀, hp, sub_eq_add_neg]

private def oneTensor (p q n : ℕ) : (F.obj ⦋p⦌) ⊗[A] (F.obj ⦋q⦌) →ₗ[A] F.obj ⦋n⦌ :=
  ∑ r ∈ Finset.range p, (-1 : ℤ) ^ cutExp p q r •
    (LinearMap.mul' A (F.obj ⦋n⦌)).comp (TensorProduct.map
      (push F (outerFace p n r q)).toLinearMap (push F (segment q n r)).toLinearMap)

private theorem oneTensor_tmul (p q n : ℕ) (x : F.obj ⦋p⦌) (y : F.obj ⦋q⦌) :
    oneTensor F p q n (x ⊗ₜ[A] y) = cupOne F n x y := by
  simp [oneTensor, cupOne, cutValue, LinearMap.sum_apply]

private def oneCell : (i j n : ℤ) → ModuleCat.of A ((C F).X i ⊗[A] (C F).X j) ⟶ (C F).X n
  | .ofNat p, .ofNat q, .ofNat n => ModuleCat.ofHom ((oneTensor F p q n).comp
      (TensorProduct.map (degreeIso F p).hom.hom (degreeIso F q).hom.hom)) ≫ (degreeIso F n).inv
  | _, _, _ => 0

private def oneAt (k n : ℤ) : (totalTensor (C F) (C F)).X k ⟶ (C F).X n :=
  HomologicalComplex.mapBifunctorDesc (K₁ := C F) (K₂ := C F) (F := tensorBifunctor A)
    (c := .up ℤ) (fun i j _ => oneCell F i j n)

private theorem coord_one (p q n : ℕ) (k : ℤ) (h : (p : ℤ) + q = k)
    (x : (C F).X (p : ℤ)) (y : (C F).X (q : ℤ)) :
    coord F n (oneAt F k n (gen F p q k h x y)) = cupOne F n (coord F p x) (coord F q y) := by
  have e := HomologicalComplex.ι_mapBifunctorDesc (K₁ := C F) (K₂ := C F) (F := tensorBifunctor A)
    (c := .up ℤ) (j := k) (fun i j _ => oneCell F i j n) (p : ℤ) (q : ℤ) h
  have w := congrArg (fun f : ModuleCat.of A ((C F).X (p : ℤ) ⊗[A] (C F).X (q : ℤ)) ⟶
    (C F).X (n : ℤ) => f (x ⊗ₜ[A] y)) e
  change oneAt F k n (gen F p q k h x y) = (degreeIso F n).inv
    (oneTensor F p q n (coord F p x ⊗ₜ[A] coord F q y)) at w
  rw [w, coord, ModuleCat.hom_inv_apply, oneTensor_tmul]

private theorem paired_left (n : ℕ) (a : A) (x : F.obj ⦋n⦌) :
    paired F (Nat.zero_add n) (algebraMap A (F.obj ⦋0⦌) a) x = a • x := by
  simp [paired, push, Algebra.smul_def]

private theorem paired_right (n : ℕ) (a : A) (x : F.obj ⦋n⦌) :
    paired F (Nat.add_zero n) x (algebraMap A (F.obj ⦋0⦌) a) = a • x := by
  simp [paired, push, Algebra.smul_def, mul_comm]

private theorem associative (i j k r s t : ℤ) (hij : i + j = r) (hjk : j + k = s)
    (hrt : r + k = t) (hit : i + s = t) (x : (C F).X i) (y : (C F).X j) (z : (C F).X k) :
    multiply (multiplication F) r k t hrt (multiply (multiplication F) i j r hij x y) z =
      multiply (multiplication F) i s t hit x (multiply (multiplication F) j k s hjk y z) := by
  cases i with
  | negSucc p => simp [neg_zero F p x, multiply, tensorGenerator]
  | ofNat p =>
    cases j with
    | negSucc q => simp [neg_zero F q y, multiply, tensorGenerator]
    | ofNat q =>
      cases k with
      | negSucc u => simp [neg_zero F u z, multiply, tensorGenerator]
      | ofNat u =>
        have er : ((p + q : ℕ) : ℤ) = r := (Int.natCast_add p q).trans hij
        have es : ((q + u : ℕ) : ℤ) = s := (Int.natCast_add q u).trans hjk
        cases er
        cases es
        have et : ((p + q + u : ℕ) : ℤ) = t := (Int.natCast_add (p + q) u).trans hrt
        cases et
        apply coord_inj F (p + q + u)
        change coord F _ (cupComponent F _ (gen F _ _ _ _ _ _)) =
          coord F _ (cupComponent F _ (gen F _ _ _ _ _ _))
        erw [coord_mul F (p + q) u (p + q + u) rfl, coord_mul F p (q + u) (p + q + u) (by omega),
          coord_mul F p q (p + q) rfl, coord_mul F q u (q + u) rfl]
        exact paired_assoc F rfl rfl rfl (by omega) _ _ _

private theorem left_unit (i : ℤ) (a : A) (x : (C F).X i) :
    multiply (multiplication F) 0 i i (by omega) ((scalarUnit F).f 0 (scalarGenerator a)) x =
      a • x := by
  cases i with
  | negSucc p => simp [neg_zero F p x, multiply, tensorGenerator]
  | ofNat n =>
    apply coord_inj F n
    erw [coord_mul F 0 n n (Nat.zero_add n)]
    rw [show coord F 0 ((scalarUnit F).f 0 (scalarGenerator a)) = _ from scalarUnit_generator F a]
    exact (paired_left F n a _).trans ((degreeIso F n).hom.hom.map_smul a x).symm

private theorem right_unit (i : ℤ) (a : A) (x : (C F).X i) :
    multiply (multiplication F) i 0 i (by omega) x ((scalarUnit F).f 0 (scalarGenerator a)) =
      a • x := by
  cases i with
  | negSucc p => simp [neg_zero F p x, multiply, tensorGenerator]
  | ofNat n =>
    apply coord_inj F n
    erw [coord_mul F n 0 n (Nat.add_zero n)]
    rw [show coord F 0 ((scalarUnit F).f 0 (scalarGenerator a)) = _ from scalarUnit_generator F a]
    exact (paired_right F n a _).trans ((degreeIso F n).hom.hom.map_smul a x).symm

private theorem coord_add (n : ℕ) (x y : (C F).X (n : ℤ)) :
    coord F n (x + y) = coord F n x + coord F n y := (degreeIso F n).hom.hom.map_add x y

private theorem coord_smul (n : ℕ) (a : ℤ) (x : (C F).X (n : ℤ)) :
    coord F n (a • x) = a • coord F n x := map_zsmul (degreeIso F n).hom.hom a x

private theorem commutator_nat (p q n : ℕ) (h : p + q = n + 1)
    (x : (C F).X (p : ℤ)) (y : (C F).X (q : ℤ)) :
    (-1 : ℤ) ^ (p * q) • cupComponent F (n + 1 : ℕ)
        (gen F q p (n + 1 : ℕ) (by omega) y x) =
      (oneAt F (n + 2 : ℕ) (n + 1 : ℕ)
          (gen F (p + 1 : ℕ) q (n + 2 : ℕ) (by omega) ((C F).d p (p + 1 : ℕ) x) y) +
        (-1 : ℤ) ^ p • oneAt F (n + 2 : ℕ) (n + 1 : ℕ)
          (gen F p (q + 1 : ℕ) (n + 2 : ℕ) (by omega) x ((C F).d q (q + 1 : ℕ) y))) +
      (C F).d n (n + 1 : ℕ) (oneAt F (n + 1 : ℕ) n (gen F p q (n + 1 : ℕ) (by omega) x y)) +
      cupComponent F (n + 1 : ℕ) (gen F p q (n + 1 : ℕ) (by omega) x y) := by
  apply coord_inj F (n + 1)
  simp only [coord_add, coord_smul, coord_one, coord_diff, coord_mul F p q (n + 1) h,
    coord_mul F q p (n + 1) (by omega)]
  have e := cupOne_d F h (coord F p x) (coord F q y)
  linear_combination (norm := abel) -e

private theorem zero_cut (x y : F.obj ⦋0⦌) : cupOne F 0 (coboundary F x) y = 0 := by
  have e : δ (0 : Fin 2) ≫ outerFace 1 0 0 0 = δ (1 : Fin 2) ≫ outerFace 1 0 0 0 :=
    Subsingleton.elim _ _
  simp [cupOne, cutExp, cutValue, coboundary, Fin.sum_univ_two, push_push, e]

private theorem deg_zero_cup (x y : F.obj ⦋0⦌) : paired F rfl x y = x * y := by
  simp [paired, push]

private theorem commutator_zero (x y : (C F).X 0) :
    cupComponent F 0 (gen F 0 0 0 rfl y x) =
      (oneAt F 1 0 (gen F 1 0 1 rfl ((C F).d 0 1 x) y) +
        oneAt F 1 0 (gen F 0 1 1 rfl x ((C F).d 0 1 y))) +
      (C F).d (-1) 0 (oneAt F 0 (-1) (gen F 0 0 0 rfl x y)) +
      cupComponent F 0 (gen F 0 0 0 rfl x y) := by
  have l := coord_one F 1 0 0 1 rfl ((C F).d 0 1 x) y
  have r := coord_one F 0 1 0 1 rfl x ((C F).d 0 1 y)
  erw [coord_diff F 0, zero_cut] at l
  simp only [cupOne, Finset.range_zero, Finset.sum_empty] at r
  have l' := coord_inj F 0 (l.trans ((degreeIso F 0).hom.hom.map_zero).symm)
  have r' := coord_inj F 0 (r.trans ((degreeIso F 0).hom.hom.map_zero).symm)
  have hl : oneAt F 1 0 (gen F 1 0 1 rfl ((C F).d 0 1 x) y) = 0 := l'
  have hr : oneAt F 1 0 (gen F 0 1 1 rfl x ((C F).d 0 1 y)) = 0 := r'
  rw [hl, hr, neg_zero F 0 (oneAt F 0 (-1) (gen F 0 0 0 rfl x y)), map_zero]
  simp only [zero_add (0 : (C F).X 0), zero_add (cupComponent F 0 (gen F 0 0 0 rfl x y))]
  exact coord_inj F 0 <| (coord_mul F 0 0 0 rfl y x).trans <| (deg_zero_cup F _ _).trans <|
    (mul_comm _ _).trans <| (deg_zero_cup F _ _).symm.trans (coord_mul F 0 0 0 rfl x y).symm

private theorem commutator (i j k : ℤ) (h : i + j = k) (x : (C F).X i) (y : (C F).X j) :
    (-1 : ℤ) ^ (i * j).natAbs • cupComponent F k (gen F j i k (by omega) y x) =
      oneAt F (k + 1) k ((totalTensor (C F) (C F)).d k (k + 1) (gen F i j k h x y)) +
      (C F).d (k - 1) k (oneAt F k (k - 1) (gen F i j k h x y)) +
      cupComponent F k (gen F i j k h x y) := by
  rw [diff_gen, map_add, map_zsmul]
  cases i with
  | negSucc p => simp [neg_zero F p x, gen, tensorGenerator]
  | ofNat p =>
    cases j with
    | negSucc q => simp [neg_zero F q y, gen, tensorGenerator]
    | ofNat q =>
      have hk : ((p + q : ℕ) : ℤ) = k := (Int.natCast_add p q).trans h
      rw [show ((Int.ofNat p).negOnePow : ℤ) = (-1 : ℤ) ^ p from Int.coe_negOnePow_natCast p]
      cases k with
      | negSucc m => omega
      | ofNat m =>
        have e : p + q = m := Int.ofNat.inj hk
        cases m with
        | succ n =>
          rw [show Int.ofNat (n + 1) - 1 = (n : ℤ) by omega]
          exact commutator_nat F p q n e x y
        | zero =>
          obtain rfl : p = 0 := by omega
          obtain rfl : q = 0 := by omega
          change (-1 : ℤ) ^ 0 • cupComponent F 0 (gen F 0 0 0 rfl y x) =
            (oneAt F 1 0 (gen F 1 0 1 rfl ((C F).d 0 1 x) y) +
              (-1 : ℤ) ^ 0 • oneAt F 1 0 (gen F 0 1 1 rfl x ((C F).d 0 1 y))) +
            (C F).d (-1) 0 (oneAt F 0 (-1) (gen F 0 0 0 rfl x y)) +
            cupComponent F 0 (gen F 0 0 0 rfl x y)
          rw [pow_zero, one_smul, one_smul]
          exact commutator_zero F x y

private def cupHomotopy : Homotopy (koszulSwap (C F) ≫ multiplication F) (multiplication F) where
  hom i j := if j + 1 = i then oneAt F i j else 0
  zero i j h := ite_eq_right h
  comm k := by
    rw [dNext_eq _ (ComplexShape.up_mk k (k + 1) rfl),
      prevD_eq _ (ComplexShape.up_mk (k - 1) k (by omega))]
    simp only [sub_add_cancel, ite_true]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    change cupComponent F k ((koszulSwap (C F)).f k (gen F i j k h x y)) =
      oneAt F (k + 1) k ((totalTensor (C F) (C F)).d k (k + 1) (gen F i j k h x y)) +
      (C F).d (k - 1) k (oneAt F k (k - 1) (gen F i j k h x y)) + _
    rw [koszulSwap_generator, map_zsmul]
    exact commutator F i j k h x y

/-- Assemble the actual cosimplicial cup, scalar unit and Koszul commutativity homotopy. -/
public def cosimplicialAlgebra
    (A : Type) [CommRing A] (F : AlgebraDiagram A) : AlgebraAssembly F where
  multiplication := multiplication F
  unit := scalarUnit F
  product p q x y := by
    have e := coord_mul F p q (p + q) rfl ((degreeIso F p).inv x) ((degreeIso F q).inv y)
    have hx : coord F p ((degreeIso F p).inv x) = x := ModuleCat.hom_inv_apply _ _
    have hy : coord F q ((degreeIso F q).inv y) = y := ModuleCat.hom_inv_apply _ _
    rw [hx, hy, paired_eq_cup] at e
    exact e
  scalar := scalarUnit_generator F
  associative := associative F
  left_unit := left_unit F
  right_unit := right_unit F
  swap := koszulSwap (C F)
  swap_generator := koszulSwap_generator (C F)
  commutative := cupHomotopy F

end WantedExt.AlgebraicGeometry.PrismaticAlgebraModels
