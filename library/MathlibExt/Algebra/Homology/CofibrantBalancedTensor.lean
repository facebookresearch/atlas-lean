/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModelContracts
public import MathlibExt.CategoryTheory.DGModuleCone
public import MathlibExt.CategoryTheory.DGAlgebraCategoryModels
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import MathlibExt.Algebra.Homology.CyclicComplexHomology
import MathlibExt.Algebra.Homology.ShortComplex.KernelSequence

/-!
# Balanced tensor products with cofibrant DG modules

Let `D` be a graded-commutative DG algebra over a commutative ring `k`. A `DGMod D` is a left DG
module, given by its action map `D ⊗ X ⟶ X`; the presheaves of `RightModule` on the one-object
category of `D` give such modules through `ofRight`. This is the data of Mathlib's `ModObj` for the
action of cochain complexes on themselves, written with the tensor product itself so that it can be
computed on homogeneous elements. The balanced tensor product `tens Y X` is the coequalizer of the
two maps `(Y ⊗ D) ⊗ X ⟶ Y ⊗ X`.

For a cofibrant `Y` the functor `tens Y` is exact on short exact sequences of DG modules
(`tens_shortExact`) and preserves acyclic modules, so it sends a surjection with acyclic kernel to a
quasi-isomorphism (`tensMap_quasiIso`). Balanced maps `Y ⊗ X ⟶ K` are module maps from `Y` to the
Hom complex from `X` to `K`, on which `D` acts through `X`, and `Y` lifts against trivial fibrations
of such Hom complexes. The complexes `K` used here are built from one injective module `J`: a
contractible one with terms `J × J`, and one with terms `J` and zero differential.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

namespace MathlibExt.Algebra.Homology.CofibrantBalancedTensor

section Curry

variable {k : Type u} [CommRing k] {X Y K : Cochains k}

-- The tensor product of two homogeneous elements.
def tmul {a b n : ℤ} (h : a + b = n) (y : Y.X a) (x : X.X b) : (Y ⊗ X).X n :=
  HomologicalComplex.ιTensorObj Y X a b n h (y ⊗ₜ[k] x)

private theorem tmul_add {a b n : ℤ} (h : a + b = n) (y : Y.X a) (x x' : X.X b) :
    tmul h y (x + x') = tmul h y x + tmul h y x' := by
  rw [tmul, TensorProduct.tmul_add, map_add]; rfl

private theorem add_tmul {a b n : ℤ} (h : a + b = n) (y y' : Y.X a) (x : X.X b) :
    tmul h (y + y') x = tmul h y x + tmul h y' x := by
  rw [tmul, TensorProduct.add_tmul, map_add]; rfl

private theorem tmul_smul {a b n : ℤ} (h : a + b = n) (r : k) (y : Y.X a) (x : X.X b) :
    tmul h y (r • x) = r • tmul h y x := by
  rw [tmul, TensorProduct.tmul_smul, map_smul]; rfl

private theorem smul_tmul {a b n : ℤ} (h : a + b = n) (r : k) (y : Y.X a) (x : X.X b) :
    tmul h (r • y) x = r • tmul h y x := by
  rw [tmul, ← TensorProduct.smul_tmul', map_smul]; rfl

theorem hom_ext_degree {M : ModuleCat.{u} k} {n : ℤ} {φ ψ : (Y ⊗ X).X n ⟶ M}
    (h : ∀ (a b : ℤ) (h : a + b = n) (y : Y.X a) (x : X.X b), φ (tmul h y x) = ψ (tmul h y x)) :
    φ = ψ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b hab
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro y x
  exact h a b hab y x

theorem hom_ext_tmul {φ ψ : Y ⊗ X ⟶ K}
    (h : ∀ (a b n : ℤ) (h : a + b = n) (y : Y.X a) (x : X.X b),
      φ.f n (tmul h y x) = ψ.f n (tmul h y x)) : φ = ψ := by
  ext1 n
  exact hom_ext_degree fun a b hab y x => h a b n hab y x

private theorem d_tmul {a b n a' b' n' : ℤ} (h : a + b = n) (ha : a + 1 = a') (hb : b + 1 = b')
    (hn : n + 1 = n') (y : Y.X a) (x : X.X b) :
    (Y ⊗ X).d n n' (tmul h y x) = tmul (by omega) (Y.d a a' y) x +
      a.negOnePow • tmul (by omega) y (X.d b b' x) :=
  congrArg (fun f : Y.X a ⊗ X.X b ⟶ (Y ⊗ X).X n' => f (y ⊗ₜ[k] x))
    (HomologicalComplex.ι_tensorObj_d' Y X h ha hb hn)

theorem tensorHom_tmul {X' Y' : Cochains k} (f : Y ⟶ Y') (g : X ⟶ X') {a b n : ℤ}
    (h : a + b = n) (y : Y.X a) (x : X.X b) :
    (f ⊗ₘ g).f n (tmul h y x) = tmul h (f.f a y) (g.f b x) :=
  HomologicalComplex.ι_tensorHom_apply f g a b n h y x

-- The bilinear family attached to a map into a Hom complex.
def uncurryComponent (F : Y ⟶ linearHomComplex k X K) (n a b : ℤ) (h : a + b = n) :
    Y.X a ⊗ X.X b ⟶ K.X n :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
    (fun (y : Y.X a) (x : X.X b) => (F.f a y : Cochain X K a).v b n (by omega) x)
    (fun y y' x => by rw [map_add]; rfl) (fun r y x => by rw [map_smul]; rfl)
    (fun y x x' => map_add _ _ _) (fun r y x => map_smul _ _ _)))

-- The degree-`n` part of the uncurried map.
@[no_expose]
private def uncurryDegree (F : Y ⟶ linearHomComplex k X K) (n : ℤ) : (Y ⊗ X).X n ⟶ K.X n :=
  HomologicalComplex.mapBifunctorDesc (F := curriedTensor (ModuleCat.{u} k))
    fun a b h => uncurryComponent F n a b h

private theorem uncurryDegree_tmul (F : Y ⟶ linearHomComplex k X K) {a b n : ℤ} (h : a + b = n)
    (y : Y.X a) (x : X.X b) :
    uncurryDegree F n (tmul h y x) = (F.f a y : Cochain X K a).v b n (by omega) x :=
  congrArg (fun f : Y.X a ⊗ X.X b ⟶ K.X n => f (y ⊗ₜ[k] x))
    (HomologicalComplex.ι_mapBifunctorDesc (F := curriedTensor (ModuleCat.{u} k))
      (fun a b h => uncurryComponent F n a b h) a b h)

-- The map out of a tensor product attached to a map into a Hom complex.
@[no_expose]
def uncurryHom (F : Y ⟶ linearHomComplex k X K) : Y ⊗ X ⟶ K where
  f n := uncurryDegree F n
  comm' n n' hn := by
    obtain rfl : n + 1 = n' := hn
    apply hom_ext_degree
    intro a b h y x
    have h₁ : (F.f (a + 1) (Y.d a (a + 1) y) : Cochain X K (a + 1)) =
        δ a (a + 1) (F.f a y : Cochain X K a) := by
      have := ConcreteCategory.congr_hom (F.comm a (a + 1)) y
      exact this.symm.trans (linearHomComplex_d_hom_apply k X K a (a + 1) _)
    change K.d n (n + 1) (uncurryDegree F n (tmul h y x)) =
      uncurryDegree F (n + 1) ((Y ⊗ X).d n (n + 1) (tmul h y x))
    rw [d_tmul h rfl rfl rfl y x, map_add, Units.smul_def, map_zsmul, uncurryDegree_tmul,
      uncurryDegree_tmul, uncurryDegree_tmul, h₁,
      δ_v a (a + 1) rfl _ b (n + 1) (by omega) n (b + 1) (by omega) rfl]
    change _ = K.d n (n + 1) (_ : K.X n) + (a + 1).negOnePow • ((F.f a y : Cochain X K a).v _ _ _)
      (X.d b (b + 1) x) + _
    rw [Int.negOnePow_succ, Units.smul_def, Units.val_neg, neg_smul]
    abel

private theorem uncurryHom_tmul (F : Y ⟶ linearHomComplex k X K) {a b n : ℤ} (h : a + b = n)
    (y : Y.X a) (x : X.X b) :
    (uncurryHom F).f n (tmul h y x) = (F.f a y : Cochain X K a).v b n (by omega) x :=
  uncurryDegree_tmul F h y x

/-- The cochain attached to an element of the first factor. -/
private def curryCochain (φ : Y ⊗ X ⟶ K) (a : ℤ) (y : Y.X a) : Cochain X K a :=
  Cochain.mk fun b n h => ModuleCat.ofHom
    { toFun := fun x => φ.f n (tmul (by omega) y x)
      map_add' := fun x x' => by rw [tmul_add, map_add]
      map_smul' := fun r x => by rw [tmul_smul, map_smul]; rfl }

private theorem curryCochain_v (φ : Y ⊗ X ⟶ K) {a b n : ℤ} (h : b + a = n) (y : Y.X a) (x : X.X b) :
    (curryCochain φ a y).v b n h x = φ.f n (tmul (by omega) y x) := rfl

/-- The map into a Hom complex attached to a map out of a tensor product. -/
private def curryHom (φ : Y ⊗ X ⟶ K) : Y ⟶ linearHomComplex k X K where
  f a := ModuleCat.ofHom
    { toFun := fun y => curryCochain φ a y
      map_add' := fun y y' => by
        refine Cochain.ext _ _ fun b n h => ?_
        ext x
        change φ.f n (tmul _ (y + y') x) = φ.f n (tmul _ y x) + φ.f n (tmul _ y' x)
        rw [add_tmul, map_add]
      map_smul' := fun r y => by
        refine Cochain.ext _ _ fun b n h => ?_
        ext x
        change φ.f n (tmul _ (r • y) x) = r • φ.f n (tmul _ y x)
        rw [smul_tmul, map_smul] }
  comm' a a' ha := by
    obtain rfl : a + 1 = a' := ha
    ext y
    refine (linearHomComplex_d_hom_apply k X K a (a + 1) _).trans ?_
    refine Cochain.ext _ _ fun b n h => ?_
    ext x
    change (δ a (a + 1) (curryCochain φ a y)).v b n h x =
      (curryCochain φ (a + 1) (Y.d a (a + 1) y)).v b n h x
    rw [curryCochain_v, δ_v a (a + 1) rfl _ b n h (n - 1) (b + 1) rfl rfl]
    change K.d (n - 1) n ((curryCochain φ a y).v b (n - 1) (by omega) x) +
      (a + 1).negOnePow • (curryCochain φ a y).v (b + 1) n (by omega) (X.d b (b + 1) x) = _
    rw [curryCochain_v, curryCochain_v]
    have h₁ := ConcreteCategory.congr_hom (φ.comm (n - 1) n) (tmul (by omega) y x)
    change K.d (n - 1) n (φ.f (n - 1) _) = φ.f n ((Y ⊗ X).d (n - 1) n _) at h₁
    rw [h₁, d_tmul (by omega : a + b = n - 1) rfl rfl (by omega) y x, map_add, Units.smul_def,
      map_zsmul, Int.negOnePow_succ, Units.smul_def, Units.val_neg, neg_smul]
    abel

private theorem curryHom_apply (φ : Y ⊗ X ⟶ K) {a b n : ℤ} (h : b + a = n) (y : Y.X a) (x : X.X b) :
    ((curryHom φ).f a y : Cochain X K a).v b n h x = φ.f n (tmul (by omega) y x) := rfl

end Curry

section InjectiveTests

variable {k : Type u} [CommRing k]

section TestComplexes

variable (J : ModuleCat.{u} k)

/-- A contractible complex, equal to `J × J` in every degree. -/
private def cof : Cochains k :=
  CochainComplex.of (fun _ => ModuleCat.of k (J × J))
    (fun _ => ModuleCat.ofHom ((LinearMap.inr k J J).comp (LinearMap.fst k J J)))
    (fun _ => rfl)

/-- The complex equal to `J` in every degree, with zero differential. -/
private def triv : Cochains k := CochainComplex.of (fun _ => J) (fun _ => 0) (fun _ => zero_comp)

private theorem cof_d (n : ℤ) (x : J × J) : (cof J).d n (n + 1) x = ((0 : J), x.1) := by
  have h : (cof J).d n (n + 1) = _ := CochainComplex.of_d (fun _ => ModuleCat.of k (J × J))
    (fun _ : ℤ => ModuleCat.ofHom ((LinearMap.inr k J J).comp (LinearMap.fst k J J))) n
  exact ConcreteCategory.congr_hom h x

private theorem triv_d (m n : ℤ) : (triv J).d m n = 0 := by
  by_cases h : m + 1 = n
  · subst h
    exact CochainComplex.of_d (fun _ => J) (fun _ : ℤ => 0) m
  · exact (triv J).shape m n h

/-- The first projection. -/
private def cofπ : cof J ⟶ triv J where
  f _ := ModuleCat.ofHom (LinearMap.fst k J J)
  comm' m n h := by
    obtain rfl : m + 1 = n := h
    rw [triv_d, comp_zero]
    ext x
    exact (congrArg Prod.fst (cof_d J m x)).symm

variable {J} {Z : Cochains k}

/-- The map to the contractible complex determined by a map in one degree. -/
private def cofLift {n : ℤ} (g : Z.X n ⟶ J) : Z ⟶ cof J where
  f i := ModuleCat.ofHom (LinearMap.prod (Z.d i n ≫ g).hom
    (if h : i = n then (Z.XIsoOfEq h).hom ≫ g else 0).hom)
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    ext x
    refine (cof_d J i _).trans ?_
    refine Prod.ext ?_ ?_
    · change 0 = g (Z.d (i + 1) n (Z.d i (i + 1) x))
      rw [← ConcreteCategory.comp_apply (Z.d i (i + 1)), Z.d_comp_d]
      exact (map_zero g.hom).symm
    · change g (Z.d i n x) = (if h : i + 1 = n then (Z.XIsoOfEq h).hom ≫ g else 0) (Z.d i (i + 1) x)
      split_ifs with h
      · subst h
        rw [HomologicalComplex.XIsoOfEq_rfl]
        rfl
      · rw [Z.shape i n h]
        exact map_zero g.hom

private theorem cofLift_snd {n : ℤ} (g : Z.X n ⟶ J) (x : Z.X n) :
    ((cofLift g).f n x : J × J).2 = g x := by
  change (if h : n = n then (Z.XIsoOfEq h).hom ≫ g else 0) x = g x
  rw [dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl]
  rfl

/-- The map to the complex with zero differential determined by a map in one degree. -/
private def trivLift {n : ℤ} (g : Z.X n ⟶ J) (hg : ∀ m, Z.d m n ≫ g = 0) : Z ⟶ triv J where
  f i := if h : i = n then (Z.XIsoOfEq h).hom ≫ g else 0
  comm' i j h := by
    rw [triv_d, comp_zero]
    split_ifs with h
    · subst h
      rw [HomologicalComplex.XIsoOfEq_rfl]
      simpa using (hg i).symm
    · exact comp_zero.symm

private theorem trivLift_f {n : ℤ} (g : Z.X n ⟶ J) (hg : ∀ m, Z.d m n ≫ g = 0) (x : Z.X n) :
    (trivLift g hg).f n x = g x := by
  change (if h : n = n then (Z.XIsoOfEq h).hom ≫ g else 0) x = g x
  rw [dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl]
  rfl

variable (J)

/-- The contraction of the contractible complex. -/
private def cofContraction : Cochain (cof J) (cof J) (-1) :=
  Cochain.mk fun _ _ _ => ModuleCat.ofHom ((LinearMap.inl k J J).comp (LinearMap.snd k J J))

private theorem δ_cofContraction : δ (-1) 0 (cofContraction J) = Cochain.ofHom (𝟙 (cof J)) := by
  refine Cochain.ext _ _ fun p q h => ?_
  obtain rfl : p = q := by omega
  rw [δ_v (-1) 0 (by omega) _ p p h (p - 1) (p + 1) (by omega) rfl, Cochain.ofHom_v]
  ext x
  obtain ⟨a, b⟩ : J × J := x
  have h₁ : (cof J).d (p - 1) p ((b, 0) : J × J) = ((0, b) : J × J) := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have : m + 1 - 1 = m := by omega
    rw [this]
    exact cof_d J m _
  refine (congrArg₂ (fun u v : J × J => u + (0 : ℤ).negOnePow • ((v.2, 0) : J × J)) h₁
    (cof_d J p (a, b))).trans ?_
  rw [Int.negOnePow_zero, one_smul]
  exact Prod.ext (zero_add a) (add_zero b)

variable {J} in
private theorem acyclic_iff (K : Cochains k) :
    K.Acyclic ↔ ∀ (n : ℤ) (x : K.X (n + 1)), K.d (n + 1) (n + 1 + 1) x = 0 →
      ∃ y : K.X n, K.d n (n + 1) y = x := by
  constructor
  · intro h n x hx
    have h₁ := (K.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)).1 (h (n + 1))
    exact (ShortComplex.moduleCat_exact_iff _).1 h₁ x hx
  · intro h i
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    rw [K.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)]
    exact (ShortComplex.moduleCat_exact_iff _).2 (h n)

private theorem acyclic_linearHomComplex_cof (X : Cochains k) :
    (linearHomComplex k X (cof J)).Acyclic := by
  rw [acyclic_iff]
  intro n x hx
  let z : Cochain X (cof J) (n + 1) := x
  have hz : δ (n + 1) (n + 1 + 1) z = 0 := (linearHomComplex_d_hom_apply k _ _ _ _ z).symm.trans hx
  let y : Cochain X (cof J) n := z.comp (cofContraction J) (by omega)
  refine ⟨y, (linearHomComplex_d_hom_apply k _ _ _ _ y).trans ?_⟩
  change δ n (n + 1) (z.comp (cofContraction J) _) = z
  rw [δ_comp z (cofContraction J) (by omega) (n + 1 + 1) 0 (n + 1) rfl rfl (by omega), hz,
    δ_cofContraction, Cochain.zero_comp, smul_zero, add_zero, Cochain.comp_id]

private theorem acyclic_linearHomComplex_triv [Injective J] (X : Cochains k) (hX : X.Acyclic) :
    (linearHomComplex k X (triv J)).Acyclic := by
  rw [acyclic_iff]
  intro n x hx
  let z : Cochain X (triv J) (n + 1) := x
  have hz : δ (n + 1) (n + 1 + 1) z = 0 := (linearHomComplex_d_hom_apply k _ _ _ _ z).symm.trans hx
  have h₁ : ∀ p q (h : p + 1 + (n + 1) = q), X.d p (p + 1) ≫ z.v (p + 1) q h = 0 := by
    intro p q h
    have h₂ := congrArg (fun w : Cochain X (triv J) (n + 1 + 1) => w.v p q (by omega)) hz
    rw [δ_v (n + 1) (n + 1 + 1) rfl z p q (by omega) (p + (n + 1)) (p + 1) (by omega) rfl,
      triv_d, comp_zero, zero_add, Cochain.zero_v] at h₂
    exact (smul_eq_zero_iff_eq _).1 h₂
  have h₂ : ∀ p q (h : p + (n + 1) = q), ∃ l : X.X (p + 1) ⟶ (triv J).X q,
      X.d p (p + 1) ≫ l = z.v p q h := by
    intro p q h
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have h₃ := (X.exactAt_iff' m (m + 1) (m + 1 + 1) (by simp) (by simp)).1 (hX (m + 1))
    have : Injective ((triv J).X q) := inferInstanceAs (Injective J)
    exact ⟨h₃.descToInjective (z.v (m + 1) q h) (h₁ m q h), h₃.comp_descToInjective _ _⟩
  choose l hl using h₂
  let y : Cochain X (triv J) n := Cochain.mk fun p q h => (n + 1).negOnePow •
    (X.XIsoOfEq (by omega : p = p - 1 + 1)).hom ≫ l (p - 1) q (by omega)
  refine ⟨y, (linearHomComplex_d_hom_apply k _ _ _ _ y).trans ?_⟩
  change δ n (n + 1) y = z
  refine Cochain.ext _ _ fun p q h => ?_
  rw [δ_v n (n + 1) rfl y p q h (p + n) (p + 1) (by omega) rfl, triv_d, comp_zero, zero_add]
  have h₃ : ∀ p₀ (h₀ : p₀ = p), X.d p (p + 1) ≫ (X.XIsoOfEq (by omega : p + 1 = p₀ + 1)).hom ≫
      l p₀ q (by omega) = z.v p q h := by
    rintro _ rfl
    rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp, hl]
  change (n + 1).negOnePow • X.d p (p + 1) ≫ ((n + 1).negOnePow • _) = _
  rw [Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul]
  exact h₃ _ (by omega)

end TestComplexes

end InjectiveTests

section Balanced

variable {k : Type u} [CommRing k]

-- A left module over a DG algebra, by its action map.
structure DGMod (D : DGAlgebra k) where
  X : Cochains k
  act : D.X ⊗ X ⟶ X
  one_act : (MonObj.one (X := D.X) ▷ X) ≫ act = (λ_ X).hom
  mul_act : (MonObj.mul (X := D.X) ▷ X) ≫ act = (α_ D.X D.X X).hom ≫ (D.X ◁ act) ≫ act

-- Maps of DG modules: chain maps that commute with the actions.
@[ext]
structure DGMod.Hom {D : DGAlgebra k} (X Y : DGMod D) where
  map : X.X ⟶ Y.X
  comm : (D.X ◁ map) ≫ Y.act = X.act ≫ map

section Elements

private theorem associator_tmul {X Y Z : Cochains k} {a b c ab bc n : ℤ} (h₁ : a + b = ab)
    (h₂ : ab + c = n) (h₃ : b + c = bc) (h₄ : a + bc = n) (x : X.X a) (y : Y.X b) (z : Z.X c) :
    (α_ X Y Z).hom.f n (tmul h₂ (tmul h₁ x y) z) = tmul h₄ x (tmul h₃ y z) :=
  congrArg (fun f : (X.X a ⊗ Y.X b) ⊗ Z.X c ⟶ (X ⊗ Y ⊗ Z).X n => f ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    (HomologicalComplex.ι_ι_associator_hom X Y Z a b c ab bc n h₁ h₃ h₂ h₄)

private theorem braiding_tmul {X Y : Cochains k} {a b n : ℤ} (h : a + b = n) (x : X.X a)
    (y : Y.X b) :
    (β_ X Y).hom.f n (tmul h x y) = (a * b).negOnePow • tmul (by omega) y x := by
  have h₁ : HomologicalComplex.ιTensorObj X Y a b n h ≫ (β_ X Y).hom.f n =
      (a * b).negOnePow • ((β_ (X.X a) (Y.X b)).hom ≫
        HomologicalComplex.ιTensorObj Y X b a n (by omega)) := by
    rw [braiding_eq_koszulBraiding, koszulBraiding_hom, ι_koszulBraidingHom,
      koszulBraidingSummand_def]
  exact ConcreteCategory.congr_hom h₁ (x ⊗ₜ[k] y)

private theorem hom_ext_tmul₃ {X Y Z K : Cochains k} {φ ψ : (X ⊗ Y) ⊗ Z ⟶ K}
    (h : ∀ (a b c m t : ℤ) (h₁ : a + b = m) (h₂ : m + c = t) (x : X.X a) (y : Y.X b) (z : Z.X c),
      φ.f t (tmul h₂ (tmul h₁ x y) z) = ψ.f t (tmul h₂ (tmul h₁ x y) z)) : φ = ψ := by
  apply HomologicalComplex.hom_ext
  intro t
  apply hom_ext_degree
  intro m c h₂ w z
  have aux : ∀ χ : (X ⊗ Y) ⊗ Z ⟶ K, ∃ χ' : (X ⊗ Y).X m ⟶ K.X t,
      ∀ w, χ' w = χ.f t (tmul h₂ w z) := fun χ =>
    ⟨ModuleCat.ofHom ((χ.f t).hom.comp
      ((HomologicalComplex.ιTensorObj _ Z m c t h₂).hom.comp
        ((TensorProduct.mk k _ _).flip z))), fun _ => rfl⟩
  obtain ⟨φ', hφ'⟩ := aux φ
  obtain ⟨ψ', hψ'⟩ := aux ψ
  rw [← hφ', ← hψ']
  refine ConcreteCategory.congr_hom (hom_ext_degree fun a b h₁ x y => ?_) w
  rw [hφ', hψ']
  exact h a b c m t h₁ h₂ x y z

theorem whiskerRight_tmul {X X' : Cochains k} (f : X ⟶ X') (Y : Cochains k) {a b n : ℤ}
    (h : a + b = n) (x : X.X a) (y : Y.X b) :
    (f ▷ Y).f n (tmul h x y) = tmul h (f.f a x) y :=
  tensorHom_tmul f (𝟙 Y) h x y

theorem whiskerLeft_tmul (X : Cochains k) {Y Y' : Cochains k} (f : Y ⟶ Y') {a b n : ℤ}
    (h : a + b = n) (x : X.X a) (y : Y.X b) :
    (X ◁ f).f n (tmul h x y) = tmul h x (f.f b y) :=
  tensorHom_tmul (𝟙 X) f h x y

-- The generator of the tensor unit.
def oneElt : (𝟙_ (Cochains k)).X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).inv (1 : k)

private theorem leftUnitor_inv_apply {X : Cochains k} {n : ℤ} (x : X.X n) :
    (λ_ X).inv.f n x = tmul (zero_add n) oneElt x := by
  rw [HomologicalComplex.leftUnitor_inv_f, HomologicalComplex.leftUnitor'_inv]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply]
  rfl

private theorem leftUnitor_tmul {X : Cochains k} {n : ℤ} (x : X.X n) :
    (λ_ X).hom.f n (tmul (zero_add n) oneElt x) = x := by
  rw [← leftUnitor_inv_apply, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
    Iso.inv_hom_id]
  rfl

variable {D : DGAlgebra k}

-- The unit element.
def unitElt (D : DGAlgebra k) : D.X.X 0 := (MonObj.one (X := D.X)).f 0 oneElt

-- The product of homogeneous elements.
def mul {a b n : ℤ} (h : a + b = n) (x : D.X.X a) (y : D.X.X b) : D.X.X n :=
  (MonObj.mul (X := D.X)).f n (tmul h x y)

private theorem dgMul_comm (hD : (β_ D.X D.X).hom ≫ MonObj.mul (X := D.X) = MonObj.mul (X := D.X))
    {a b n : ℤ} (h : a + b = n) (x : D.X.X a) (y : D.X.X b) :
    mul h x y = (a * b).negOnePow • mul (by omega) y x := by
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hD n) (tmul h x y)
  refine h₁.symm.trans ?_
  change (MonObj.mul (X := D.X)).f n ((β_ D.X D.X).hom.f n _) = _
  rw [braiding_tmul, Units.smul_def, map_zsmul]
  rfl

variable (X : DGMod D)

-- The action of homogeneous elements.
def DGMod.smul {a b n : ℤ} (h : a + b = n) (r : D.X.X a) (x : X.X.X b) : X.X.X n :=
  X.act.f n (tmul h r x)

private theorem DGMod.unit_smul {n : ℤ} (x : X.X.X n) : X.smul (zero_add n) (unitElt D) x = x := by
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom X.one_act n)
    (tmul (zero_add n) oneElt x)
  refine Eq.trans ?_ (h₁.trans (leftUnitor_tmul x))
  change _ = X.act.f n ((_ ▷ X.X).f n _)
  rw [whiskerRight_tmul]
  rfl

private theorem DGMod.mul_smul {a b c m n t : ℤ} (h₁ : a + b = m) (h₂ : m + c = t) (h₃ : b + c = n)
    (h₄ : a + n = t) (r : D.X.X a) (s : D.X.X b) (x : X.X.X c) :
    X.smul h₂ (mul h₁ r s) x = X.smul h₄ r (X.smul h₃ s x) := by
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom X.mul_act t)
    (tmul h₂ (tmul h₁ r s) x)
  change X.act.f t ((_ ▷ X.X).f t _) =
    X.act.f t ((D.X ◁ X.act).f t ((α_ D.X D.X X.X).hom.f t _)) at h₁
  rw [whiskerRight_tmul, associator_tmul _ _ h₃ h₄, whiskerLeft_tmul] at h₁
  exact h₁

end Elements

section HomModule

variable {D : DGAlgebra k} (hD : (β_ D.X D.X).hom ≫ MonObj.mul (X := D.X) = MonObj.mul (X := D.X))
  (X : DGMod D) (K : Cochains k)

/-- The action of a homogeneous element as a cochain. -/
private def actCochain (n : ℤ) : D.X.X n →ₗ[k] Cochain X.X X.X n := ((curryHom X.act).f n).hom

private theorem actCochain_d (n : ℤ) (r : D.X.X n) :
    actCochain X (n + 1) (D.X.d n (n + 1) r) = δ n (n + 1) (actCochain X n r) :=
  (ConcreteCategory.congr_hom ((curryHom X.act).comm n (n + 1)) r).symm.trans
    (linearHomComplex_d_hom_apply k X.X X.X n (n + 1) _)

private theorem actCochain_unit : actCochain X 0 (unitElt D) = Cochain.ofHom (𝟙 X.X) := by
  refine Cochain.ext _ _ fun p q h => ?_
  obtain rfl : p = q := by omega
  ext x
  rw [Cochain.ofHom_v]
  exact X.unit_smul x

private theorem actCochain_mul {a b n : ℤ} (h : a + b = n) (r : D.X.X a) (s : D.X.X b) :
    actCochain X n (mul h r s) =
      (actCochain X b s).comp (actCochain X a r) (by omega : b + a = n) := by
  refine Cochain.ext _ _ fun p q hpq => ?_
  rw [Cochain.comp_v _ _ _ p (p + b) q rfl (by omega)]
  ext x
  exact X.mul_smul h (by omega) (by omega) (by omega) r s x

/-- The action on a Hom complex. -/
private def homAct (n : ℤ) : D.X.X n →ₗ[k]
    Cochain (dgHomComplex k X.X K) (dgHomComplex k X.X K) n :=
  (dgPrecomp k (C := Cochains k) K (Y := X.X) (Z := X.X) n).comp (actCochain X n)

private theorem homAct_mul {a b n : ℤ} (h : a + b = n) (r : D.X.X a) (s : D.X.X b) :
    homAct X K n (mul h r s) = (a * b).negOnePow •
      (homAct X K a r).comp (homAct X K b s) h := by
  have h₁ : actCochain X n (mul h r s) = (b * a).negOnePow •
      dgComp k (C := Cochains k) (actCochain X b s) (actCochain X a r) (by omega : b + a = n) := by
    rw [dgComp_linearHomComplex, smul_smul, Int.units_mul_self, one_smul]
    exact actCochain_mul X h r s
  change dgPrecomp k (C := Cochains k) K n (actCochain X n (mul h r s)) = _
  rw [h₁, Units.smul_def, map_zsmul, dgPrecomp_dgComp, mul_comm b a]
  rfl

private theorem dgComp_algebra {x y z : algebraCategory D} {a b n : ℤ} (h : a + b = n) (r : D.X.X a)
    (s : D.X.X b) :
    dgComp k (C := algebraCategory D) (X := x) (Y := y) (Z := z) r s h = mul h r s := by
  rw [← dgCompMap_tmul k h, dgCompMap_def]
  rfl

include hD in
private theorem dgComp_algebra_op {x y z : (algebraCategory D)ᵒᵖ} {a b n : ℤ} (h : a + b = n)
    (r : D.X.X a) (s : D.X.X b) :
    dgComp k (C := (algebraCategory D)ᵒᵖ) (X := x) (Y := y) (Z := z) r s h = mul h r s := by
  cases x
  cases y
  cases z
  refine (dgComp_op k (C := algebraCategory D) r s h).trans ?_
  rw [dgMul_comm hD]
  exact congrArg ((a * b).negOnePow • ·) (dgComp_algebra (by omega : b + a = n) s r)

private theorem dgId_algebra_op (x : (algebraCategory D)ᵒᵖ) :
    (dgId k x : D.X.X 0) = unitElt D := by
  rw [dgId_def]
  rfl

private theorem homAct_d (n : ℤ) (r : D.X.X n) :
    (homAct X K (n + 1) (D.X.d n (n + 1) r) : DGHom k (n + 1) _ _) =
      dgDifferential k (C := Cochains k) n (homAct X K n r) := by
  change dgPrecomp k (C := Cochains k) K (n + 1) (actCochain X (n + 1) (D.X.d n (n + 1) r)) = _
  have h : actCochain X (n + 1) (D.X.d n (n + 1) r) =
      dgDifferential k (C := Cochains k) n (actCochain X n r) :=
    (actCochain_d X n r).trans (dgDifferential_linearHomComplex k n _).symm
  rw [h, dgPrecomp_dgDifferential, dgDifferential_linearHomComplex]
  rfl

private theorem homAct_unit :
    (homAct X K 0 (unitElt D) : DGHom k 0 _ _) =
      dgId k (C := Cochains k) (dgHomComplex k X.X K) := by
  change dgPrecomp k (C := Cochains k) K 0 (actCochain X 0 (unitElt D)) = _
  have h : actCochain X 0 (unitElt D) = dgId k (C := Cochains k) X.X :=
    (actCochain_unit X).trans (dgId_linearHomComplex k X.X).symm
  rw [h, dgPrecomp_dgId, dgId_linearHomComplex]

private theorem homAct_mul' {a b n : ℤ} (h : a + b = n) (r : D.X.X a) (s : D.X.X b) :
    (homAct X K n (mul h r s) : DGHom k n _ _) =
      dgComp k (C := Cochains k) (homAct X K a r) (homAct X K b s) h :=
  (homAct_mul X K h r s).trans (dgComp_linearHomComplex k _ _ h).symm

/-- The Hom complex out of a DG module, with its module structure. -/
private def homModule : RightModule k (algebraCategory D) :=
  ⟨EnrichedFunctor.ofDGMap (C := (algebraCategory D)ᵒᵖ) (D := Cochains k)
    (fun _ => dgHomComplex k X.X K) (fun {_ _} n => homAct X K n)
    (fun {_ _} n r => homAct_d X K n r)
    (fun x => (congrArg (homAct X K 0) (dgId_algebra_op x)).trans (homAct_unit X K))
    (fun {_ _ _ _ _ n} r s h => (congrArg (homAct X K n) (dgComp_algebra_op hD h r s)).trans
      (homAct_mul' X K h r s))⟩

-- The value of a module over the one-object category of a DG algebra.
abbrev val (M : RightModule k (algebraCategory D)) : Cochains k :=
  M.toEnrichedFunctor.obj (op PUnit.unit)

-- The action on the value of a module, as a chain map.
def valMap (M : RightModule k (algebraCategory D)) : D.X ⟶ linearHomComplex k (val M) (val M) :=
  M.toEnrichedFunctor.map (op PUnit.unit) (op PUnit.unit)

-- The action on the value of a module.
def valAct (M : RightModule k (algebraCategory D)) (n : ℤ) :
    D.X.X n →ₗ[k] Cochain (val M) (val M) n :=
  M.toEnrichedFunctor.dgMap n (X := op PUnit.unit) (Y := op PUnit.unit)

private theorem homOfLinear_naturality {M N : RightModule k (algebraCategory D)} (f : val M ⟶ val N)
    (hf : ∀ (a b n : ℤ) (h : b + a = n) (r : D.X.X a) (y : (val M).X b),
      f.f n ((valAct M a r).v b n h y) = (valAct N a r).v b n h (f.f b y))
    {x y : (algebraCategory D)ᵒᵖ} (n : ℤ) (r : DGHom k n x y) :
    dgComp k (C := Cochains k) (M.toEnrichedFunctor.dgMap n r)
        (Cochain.ofHom f : Cochain (val M) (val N) 0) (add_zero n) =
      dgComp k (C := Cochains k) (Cochain.ofHom f : Cochain (val M) (val N) 0)
        (N.toEnrichedFunctor.dgMap n r) (zero_add n) := by
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
  refine Cochain.ext _ _ fun p q hpq => ?_
  refine (Cochain.comp_v _ _ _ p q q hpq (add_zero q)).trans
    (Eq.trans ?_ (Cochain.comp_v _ _ _ p p q (add_zero p) hpq).symm)
  rw [Cochain.ofHom_v, Cochain.ofHom_v]
  ext z
  exact hf n p q hpq r z

private theorem ofHom_mem_dgCycles {K L : Cochains k} (f : K ⟶ L) :
    (Cochain.ofHom f : Cochain K L 0) ∈ dgCycles k (C := Cochains k) K L := by
  rw [mem_dgCycles, dgDifferential_linearHomComplex]
  exact δ_ofHom f

private theorem valMap_f (M : RightModule k (algebraCategory D)) {n : ℤ} (r : D.X.X n) :
    ((valMap M).f n r : Cochain (val M) (val M) n) = valAct M n r :=
  (EnrichedFunctor.dgMap_apply M.toEnrichedFunctor
    (X := op PUnit.unit) (Y := op PUnit.unit) r).symm

/-- A module map from a linear chain map. -/
private def homOfLinear {M N : RightModule k (algebraCategory D)} (f : val M ⟶ val N)
    (hf : ∀ (a b n : ℤ) (h : b + a = n) (r : D.X.X a) (y : (val M).X b),
      f.f n ((valAct M a r).v b n h y) = (valAct N a r).v b n h (f.f b y)) : M ⟶ N :=
  DGNatTrans.ofDGApp (fun _ => (Cochain.ofHom f : Cochain (val M) (val N) 0))
    (fun _ => ofHom_mem_dgCycles f) (fun {_ _} n r => homOfLinear_naturality f hf n r)

private theorem moduleComponent_homOfLinear {M N : RightModule k (algebraCategory D)}
    (f : val M ⟶ val N)
    (hf : ∀ (a b n : ℤ) (h : b + a = n) (r : D.X.X a) (y : (val M).X b),
      f.f n ((valAct M a r).v b n h y) = (valAct N a r).v b n h (f.f b y)) :
    moduleComponent (homOfLinear f hf) (op PUnit.unit) = f := by
  ext1 n
  rw [moduleComponent_f]
  have h : (homOfLinear f hf).dgApp (op PUnit.unit) = Cochain.ofHom f :=
    DGNatTrans.dgApp_ofDGApp _ _ (fun {_ _} n r => homOfLinear_naturality f hf n r) _
  rw [h]
  exact Cochain.ofHom_v f n

private theorem moduleComponent_valAct {M N : RightModule k (algebraCategory D)} (f : M ⟶ N)
    {a b n : ℤ} (h : b + a = n) (r : D.X.X a) (y : (val M).X b) :
    (moduleComponent f (op PUnit.unit)).f n ((valAct M a r).v b n h y) =
      (valAct N a r).v b n h ((moduleComponent f (op PUnit.unit)).f b y) :=
  ConcreteCategory.congr_hom
    (moduleComponent_dgMap f (x := op PUnit.unit) (y := op PUnit.unit) r b n h) y

private theorem valAct_homModule (n : ℤ) (r : D.X.X n) :
    valAct (homModule hD X K) n r = homAct X K n r := by
  refine (EnrichedFunctor.dgMap_apply (homModule hD X K).toEnrichedFunctor
    (X := op PUnit.unit) (Y := op PUnit.unit) r).trans ?_
  rfl

private theorem homAct_v {a b n : ℤ} (h : b + a = n) (r : D.X.X a) (z : Cochain X.X K b) :
    ((homAct X K a r).v b n h z : Cochain X.X K n) = (a * b).negOnePow •
      (actCochain X a r).comp z (by omega) :=
  (dgPrecomp_v k (C := Cochains k) K (actCochain X a r) b n h z).trans
    (dgComp_linearHomComplex k _ _ _)

private theorem homAct_v_apply {a b n p p' q : ℤ} (h : b + a = n) (hpq : p + n = q)
    (h₁ : a + p = p') (h₂ : p' + b = q) (r : D.X.X a) (z : Cochain X.X K b) (x : X.X.X p) :
    ((homAct X K a r).v b n h z : Cochain X.X K n).v p q hpq x =
      (a * b).negOnePow • z.v p' q h₂ (X.smul h₁ r x) := by
  rw [homAct_v, Cochain.units_smul_v, Cochain.comp_v _ _ _ p p' q (by omega) h₂]
  rfl

end HomModule

section Tensor

variable {D : DGAlgebra k} (hD : (β_ D.X D.X).hom ≫ MonObj.mul (X := D.X) = MonObj.mul (X := D.X))
  (Y X X' : DGMod D)

-- The first of the two maps defining the balanced tensor product.
def relL : (Y.X ⊗ D.X) ⊗ X.X ⟶ Y.X ⊗ X.X := ((β_ Y.X D.X).hom ≫ Y.act) ⊗ₘ 𝟙 _

-- The second of the two maps defining the balanced tensor product.
def relR : (Y.X ⊗ D.X) ⊗ X.X ⟶ Y.X ⊗ X.X := (α_ Y.X D.X X.X).hom ≫ (𝟙 _ ⊗ₘ X.act)

-- The balanced tensor product.
def tens : Cochains k := coequalizer (relL Y X) (relR Y X)

-- The quotient map onto the balanced tensor product.
def tensπ : Y.X ⊗ X.X ⟶ tens Y X := coequalizer.π _ _

theorem tensπ_balance : relL Y X ≫ tensπ Y X = relR Y X ≫ tensπ Y X := coequalizer.condition _ _

variable {Y X X'}

private theorem relL_tmul {a b c m t : ℤ} (h₁ : a + b = m) (h₂ : m + c = t) (y : Y.X.X a)
    (r : D.X.X b) (x : X.X.X c) :
    (relL Y X).f t (tmul h₂ (tmul h₁ y r) x) =
      (a * b).negOnePow • tmul h₂ (Y.smul (by omega) r y) x := by
  refine (tensorHom_tmul _ _ h₂ _ x).trans ?_
  change tmul h₂ (Y.act.f m ((β_ Y.X D.X).hom.f m _)) x = _
  rw [braiding_tmul, Units.smul_def, Units.smul_def, map_zsmul]
  exact map_zsmul (((HomologicalComplex.ιTensorObj Y.X X.X m c t h₂).hom.comp
    ((TensorProduct.mk k _ _).flip x))) _ _

private theorem relR_tmul {a b c m n t : ℤ} (h₁ : a + b = m) (h₂ : m + c = t) (h₃ : b + c = n)
    (h₄ : a + n = t) (y : Y.X.X a) (r : D.X.X b) (x : X.X.X c) :
    (relR Y X).f t (tmul h₂ (tmul h₁ y r) x) = tmul h₄ y (X.smul h₃ r x) := by
  change (𝟙 Y.X ⊗ₘ X.act).f t ((α_ Y.X D.X X.X).hom.f t _) = _
  rw [associator_tmul _ _ h₃ h₄]
  exact tensorHom_tmul _ _ h₄ _ _

-- Balanced maps, elementwise.
theorem balanced_iff {K : Cochains k} (φ : Y.X ⊗ X.X ⟶ K) :
    relL Y X ≫ φ = relR Y X ≫ φ ↔
      ∀ (a b c m n t : ℤ) (h₁ : a + b = m) (h₂ : m + c = t) (h₃ : b + c = n) (h₄ : a + n = t)
        (y : Y.X.X a) (r : D.X.X b) (x : X.X.X c),
        φ.f t (tmul h₂ (Y.smul (by omega) r y) x) =
          (a * b).negOnePow • φ.f t (tmul h₄ y (X.smul h₃ r x)) := by
  have key : ∀ (a b c m n t : ℤ) (h₁ : a + b = m) (h₂ : m + c = t) (h₃ : b + c = n)
      (h₄ : a + n = t) (y : Y.X.X a) (r : D.X.X b) (x : X.X.X c),
      ((relL Y X ≫ φ).f t (tmul h₂ (tmul h₁ y r) x) = (relR Y X ≫ φ).f t (tmul h₂ (tmul h₁ y r) x) ↔
        φ.f t (tmul h₂ (Y.smul (by omega) r y) x) =
          (a * b).negOnePow • φ.f t (tmul h₄ y (X.smul h₃ r x))) := by
    intro a b c m n t h₁ h₂ h₃ h₄ y r x
    change (φ.f t ((relL Y X).f t _) = φ.f t ((relR Y X).f t _)) ↔ _
    rw [relL_tmul h₁ h₂, relR_tmul h₁ h₂ h₃ h₄, Units.smul_def, map_zsmul, ← Units.smul_def,
      smul_eq_iff_eq_inv_smul, Int.units_inv_eq_self]
  constructor
  · intro h a b c m n t h₁ h₂ h₃ h₄ y r x
    exact (key a b c m n t h₁ h₂ h₃ h₄ y r x).1 (by rw [h])
  · intro h
    apply hom_ext_tmul₃
    intro a b c m t h₁ h₂ y r x
    exact (key a b c m _ t h₁ h₂ rfl (by omega) y r x).2
      (h a b c m _ t h₁ h₂ rfl (by omega) y r x)

private theorem valAct_unit (M : RightModule k (algebraCategory D)) :
    valAct M 0 (unitElt D) = Cochain.ofHom (𝟙 (val M)) :=
  (congrArg (valAct M 0) (dgId_algebra_op (D := D) (op PUnit.unit)).symm).trans
    ((M.toEnrichedFunctor.dgMap_dgId (op PUnit.unit)).trans (dgId_linearHomComplex k (val M)))

private theorem valAct_mul (M : RightModule k (algebraCategory D)) {a b n c m t : ℤ} (h : a + b = n)
    (h₁ : c + b = m) (h₂ : c + n = t) (r : D.X.X a) (s : D.X.X b) (y : (val M).X c) :
    (valAct M n (mul h r s)).v c t h₂ y =
      (valAct M a r).v m t (by omega) ((valAct M b s).v c m h₁ y) := by
  rw [← dgComp_algebra (x := PUnit.unit) (y := PUnit.unit) (z := PUnit.unit) h r s]
  exact dgMap_dgComp_v_apply (C := algebraCategory D) PUnit.unit M.toEnrichedFunctor
    (Y := PUnit.unit) (Z := PUnit.unit) r s h y m t h₁ h₂

private theorem uncurry_valMap_tmul (M : RightModule k (algebraCategory D)) {a b n : ℤ}
    (h : a + b = n) (r : D.X.X a) (y : (val M).X b) :
    (uncurryHom (valMap M)).f n (tmul h r y) = (valAct M a r).v b n (by omega) y := by
  rw [uncurryHom_tmul, valMap_f]

-- The action map of a module over the one-object category of a DG algebra.
def ofRight (M : RightModule k (algebraCategory D)) : DGMod D where
  X := val M
  act := uncurryHom (valMap M)
  one_act := by
    rw [← cancel_epi (λ_ (val M)).inv, Iso.inv_hom_id]
    apply HomologicalComplex.hom_ext
    intro n
    ext y
    change (uncurryHom _).f n ((_ ▷ val M).f n ((λ_ (val M)).inv.f n y)) = y
    rw [leftUnitor_inv_apply, whiskerRight_tmul]
    refine (uncurry_valMap_tmul M (zero_add n) (unitElt D) y).trans ?_
    rw [valAct_unit, Cochain.ofHom_v]
    rfl
  mul_act := by
    apply hom_ext_tmul₃
    intro a b c m t h₁ h₂ r s y
    change (uncurryHom (valMap M)).f t ((_ ▷ val M).f t _) =
      (uncurryHom (valMap M)).f t ((D.X ◁ uncurryHom (valMap M)).f t
        ((α_ D.X D.X (val M)).hom.f t _))
    rw [whiskerRight_tmul, associator_tmul h₁ h₂ rfl (by omega), whiskerLeft_tmul,
      uncurry_valMap_tmul, uncurry_valMap_tmul, uncurry_valMap_tmul]
    exact valAct_mul M h₁ (by omega) (by omega) r s y

theorem ofRight_smul (M : RightModule k (algebraCategory D)) {a b n : ℤ} (h : a + b = n)
    (r : D.X.X a) (y : (val M).X b) :
    (ofRight M).smul h r y = (valAct M a r).v b n (by omega) y :=
  uncurry_valMap_tmul M h r y

private theorem hom_smul {X X' : DGMod D} (f : DGMod.Hom X' X) {a b n : ℤ} (h : a + b = n)
    (r : D.X.X a) (x : X'.X.X b) : f.map.f n (X'.smul h r x) = X.smul h r (f.map.f b x) := by
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom f.comm n) (tmul h r x)
  change X.act.f n ((D.X ◁ f.map).f n _) = f.map.f n (X'.act.f n _) at h₁
  rw [whiskerLeft_tmul] at h₁
  exact h₁.symm

/-- The restriction map between Hom complexes. -/
private def resMap {X X' : DGMod D} (f : DGMod.Hom X' X) {K K' : Cochains k} (g : K ⟶ K') :
    linearHomComplex k X.X K ⟶ linearHomComplex k X'.X K' :=
  linearHomComplexPrecomp k f.map K ≫ linearHomComplexPostcomp k X'.X g

private theorem resMap_v {X X' : DGMod D} (f : DGMod.Hom X' X) {K K' : Cochains k} (g : K ⟶ K')
    {a b n : ℤ} (h : b + a = n) (z : Cochain X.X K a) (x : X'.X.X b) :
    ((resMap f g).f a z : Cochain X'.X K' a).v b n h x = g.f n (z.v b n h (f.map.f b x)) := by
  have h₁ : ((resMap f g).f a z : Cochain X'.X K' a) =
      ((Cochain.ofHom f.map).comp z (zero_add a)).comp (Cochain.ofHom g) (add_zero a) :=
    (linearHomComplexPostcomp_f_apply X'.X g a _).trans
      (congrArg (fun z : Cochain X'.X K a => z.comp (Cochain.ofHom g) (add_zero a))
        (linearHomComplexPrecomp_f_apply f.map K a z))
  rw [h₁, Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.ofHom_v]
  rfl

private theorem resMap_act {X X' : DGMod D} (f : DGMod.Hom X' X) {K K' : Cochains k} (g : K ⟶ K')
    {a b n : ℤ} (h : b + a = n) (r : D.X.X a) (z : Cochain X.X K b) :
    ((resMap f g).f n ((homAct X K a r).v b n h z) : Cochain X'.X K' n) =
      (homAct X' K' a r).v b n h ((resMap f g).f b z) := by
  rw [homAct_v, homAct_v, Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  refine Cochain.ext _ _ fun p q hpq => ?_
  ext x
  refine (resMap_v f g hpq _ x).trans ?_
  rw [Cochain.comp_v _ _ _ p (p + a) q rfl (by omega),
    Cochain.comp_v _ _ _ p (p + a) q rfl (by omega)]
  refine Eq.trans ?_ (resMap_v f g _ z _).symm
  exact congrArg (fun y => g.f q (z.v (p + a) q (by omega) y))
    (hom_smul f (add_comm a p) r x).symm

private theorem curry_act (M : RightModule k (algebraCategory D)) {X : DGMod D} {K : Cochains k}
    (φ : val M ⊗ X.X ⟶ K) (hφ : relL (ofRight M) X ≫ φ = relR (ofRight M) X ≫ φ)
    {a b n : ℤ} (h : b + a = n) (r : D.X.X a) (y : (val M).X b) :
    ((curryHom φ).f n ((valAct M a r).v b n h y) : Cochain X.X K n) =
      (homAct X K a r).v b n h ((curryHom φ).f b y) := by
  refine Cochain.ext _ _ fun p q hpq => ?_
  ext x
  refine Eq.trans ?_ (homAct_v_apply X K h hpq rfl (by omega) r _ x).symm
  refine (curryHom_apply φ hpq _ x).trans ?_
  refine Eq.trans ?_ (congrArg ((a * b).negOnePow • ·) (curryHom_apply φ (by omega) y _).symm)
  have h₃ := (balanced_iff (Y := ofRight M) φ).1 hφ b a p n (a + p) q (by omega) (by omega) rfl
    (by omega) y r x
  rw [ofRight_smul, mul_comm] at h₃
  exact h₃

private theorem uncurry_balanced (M : RightModule k (algebraCategory D)) {X : DGMod D}
    {K : Cochains k} (γ : val M ⟶ linearHomComplex k X.X K)
    (hγ : ∀ (a b n : ℤ) (h : b + a = n) (r : D.X.X a) (y : (val M).X b),
      (γ.f n ((valAct M a r).v b n h y) : Cochain X.X K n) = (homAct X K a r).v b n h (γ.f b y)) :
    relL (ofRight M) X ≫ uncurryHom γ = relR (ofRight M) X ≫ uncurryHom γ := by
  refine (balanced_iff (Y := ofRight M) (uncurryHom γ)).2 ?_
  intro a b c m n t h₁ h₂ h₃ h₄ y r x
  rw [ofRight_smul]
  refine (uncurryHom_tmul γ h₂ _ x).trans (Eq.trans ?_
    (congrArg ((a * b).negOnePow • ·) (uncurryHom_tmul γ h₄ y _).symm))
  rw [hγ, homAct_v_apply X K h₁ (by omega) h₃ (by omega), mul_comm]

include hD in
/-- Balanced maps out of a cofibrant module lift. -/
private theorem exists_lift (M : RightModule k (algebraCategory D)) (hM : IsCofibrantModule M)
    {X X' : DGMod D} (f : DGMod.Hom X' X) {K K' : Cochains k} (g : K ⟶ K')
    (h₁ : QuasiIso (resMap f g)) (h₂ : ∀ n, Function.Surjective ((resMap f g).f n))
    (φ : val M ⊗ X'.X ⟶ K') (hφ : relL (ofRight M) X' ≫ φ = relR (ofRight M) X' ≫ φ) :
    ∃ ψ : val M ⊗ X.X ⟶ K, relL (ofRight M) X ≫ ψ = relR (ofRight M) X ≫ ψ ∧
      (val M ◁ f.map) ≫ ψ ≫ g = φ := by
  have hp' : ∀ (a b n : ℤ) (h : b + a = n) (r : D.X.X a) (z : (val (homModule hD X K)).X b),
      (resMap f g).f n ((valAct (homModule hD X K) a r).v b n h z) =
        (valAct (homModule hD X' K') a r).v b n h ((resMap f g).f b z) := by
    intro a b n h r z
    rw [valAct_homModule, valAct_homModule]
    exact resMap_act f g h r z
  let p : homModule hD X K ⟶ homModule hD X' K' := homOfLinear (resMap f g) hp'
  have hpc : moduleComponent p (op PUnit.unit) = resMap f g := moduleComponent_homOfLinear _ hp'
  have hp : IsModuleTrivialFibration p := by
    rintro ⟨x⟩
    change QuasiIso (moduleComponent p (op PUnit.unit)) ∧
      ∀ n, Function.Surjective ((moduleComponent p (op PUnit.unit)).f n)
    rw [hpc]
    exact ⟨h₁, h₂⟩
  have hF' : ∀ (a b n : ℤ) (h : b + a = n) (r : D.X.X a) (y : (val M).X b),
      (curryHom φ).f n ((valAct M a r).v b n h y) =
        (valAct (homModule hD X' K') a r).v b n h ((curryHom φ).f b y) := by
    intro a b n h r y
    rw [valAct_homModule]
    exact curry_act M φ hφ h r y
  let F : M ⟶ homModule hD X' K' := homOfLinear (curryHom φ) hF'
  have hFc : moduleComponent F (op PUnit.unit) = curryHom φ := moduleComponent_homOfLinear _ hF'
  obtain ⟨G, hG⟩ := hM _ _ p hp F
  let γ : val M ⟶ linearHomComplex k X.X K := moduleComponent G (op PUnit.unit)
  have hγ : γ ≫ resMap f g = curryHom φ := by
    have h := congrArg (fun F : M ⟶ homModule hD X' K' => moduleComponent F (op PUnit.unit)) hG
    refine Eq.trans ?_ ((moduleComponent_comp G p (op PUnit.unit)).symm.trans (h.trans hFc))
    exact congrArg (γ ≫ ·) hpc.symm
  refine ⟨uncurryHom γ, uncurry_balanced M γ fun a b n h r y => ?_, ?_⟩
  · have h₅ := moduleComponent_valAct G h r y
    rw [valAct_homModule] at h₅
    exact h₅
  · apply hom_ext_tmul
    intro a b n h y x
    change g.f n ((uncurryHom γ).f n ((val M ◁ f.map).f n _)) = _
    rw [whiskerLeft_tmul]
    refine (congrArg (g.f n) (uncurryHom_tmul γ h y _)).trans ?_
    have h₅ := congrArg (fun z : Cochain X'.X K' a => z.v b n (by omega) x)
      (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hγ a) y)
    exact (resMap_v f g (by omega) _ x).symm.trans h₅

end Tensor

end Balanced

section Cofibrant

variable {k : Type u} [CommRing k] {D : DGAlgebra k}
  (hD : (β_ D.X D.X).hom ≫ MonObj.mul (X := D.X) = MonObj.mul (X := D.X))

section Functor

variable {Y X X' : DGMod D}

-- Maps out of the balanced tensor product.
def tensDesc {K : Cochains k} (φ : Y.X ⊗ X.X ⟶ K) (hφ : relL Y X ≫ φ = relR Y X ≫ φ) :
    tens Y X ⟶ K := coequalizer.desc φ hφ

@[reassoc]
theorem tensπ_desc {K : Cochains k} (φ : Y.X ⊗ X.X ⟶ K) (hφ : relL Y X ≫ φ = relR Y X ≫ φ) :
    tensπ Y X ≫ tensDesc φ hφ = φ := coequalizer.π_desc _ _

instance instEpiTensπ : Epi (tensπ Y X) := inferInstanceAs (Epi (coequalizer.π _ _))

private theorem relL_naturality (Y : DGMod D) (f : DGMod.Hom X' X) :
    relL Y X' ≫ (Y.X ◁ f.map) = ((Y.X ⊗ D.X) ◁ f.map) ≫ relL Y X := by
  rw [relL, relL, tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, Category.id_comp,
    Category.comp_id]

private theorem relR_naturality (Y : DGMod D) (f : DGMod.Hom X' X) :
    relR Y X' ≫ (Y.X ◁ f.map) = ((Y.X ⊗ D.X) ◁ f.map) ≫ relR Y X := by
  simp only [relR, id_tensorHom, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← f.comm]
  simp

private theorem balanced_comp (Y : DGMod D) (f : DGMod.Hom X' X) {K : Cochains k}
    (φ : Y.X ⊗ X.X ⟶ K) (hφ : relL Y X ≫ φ = relR Y X ≫ φ) :
    relL Y X' ≫ (Y.X ◁ f.map) ≫ φ = relR Y X' ≫ (Y.X ◁ f.map) ≫ φ := by
  rw [← Category.assoc, relL_naturality, Category.assoc, hφ, ← Category.assoc, ← relR_naturality,
    Category.assoc]

-- Functoriality of the balanced tensor product.
def tensMap (Y : DGMod D) (f : DGMod.Hom X' X) : tens Y X' ⟶ tens Y X :=
  tensDesc ((Y.X ◁ f.map) ≫ tensπ Y X) (by exact balanced_comp Y f _ (tensπ_balance Y X))

@[reassoc (attr := simp)]
theorem tensπ_map (Y : DGMod D) (f : DGMod.Hom X' X) :
    tensπ Y X' ≫ tensMap Y f = (Y.X ◁ f.map) ≫ tensπ Y X := tensπ_desc _ _

theorem tens_hom_ext {K : Cochains k} {φ ψ : tens Y X ⟶ K}
    (h : tensπ Y X ≫ φ = tensπ Y X ≫ ψ) : φ = ψ := (cancel_epi _).1 h

end Functor

variable (M : RightModule k (algebraCategory D)) (hM : IsCofibrantModule M)

include hD hM in
/-- Lifting for maps out of balanced tensor products. -/
private theorem exists_tens_lift {X X' : DGMod D} (f : DGMod.Hom X' X) {K K' : Cochains k}
    (g : K ⟶ K') (h₁ : QuasiIso (resMap f g))
    (h₂ : ∀ n, Function.Surjective ((resMap f g).f n)) (φ : tens (ofRight M) X' ⟶ K') :
    ∃ ψ : tens (ofRight M) X ⟶ K, tensMap (ofRight M) f ≫ ψ ≫ g = φ := by
  obtain ⟨ψ, hψ, h⟩ := exists_lift hD M hM f g h₁ h₂ (tensπ (ofRight M) X' ≫ φ) (by
    rw [← Category.assoc, tensπ_balance, Category.assoc])
  refine ⟨tensDesc ψ hψ, tens_hom_ext ?_⟩
  rw [tensπ_map_assoc, tensπ_desc_assoc]
  exact h

/-- The identity map. -/
private def idHom (X : DGMod D) : DGMod.Hom X X := ⟨𝟙 _, by simp⟩

private theorem tensMap_id (Y X : DGMod D) : tensMap Y (idHom X) = 𝟙 _ :=
  tens_hom_ext (by rw [tensπ_map]; simp [idHom])

/-- Cochains with injective terms extend along injections. -/
private theorem resMap_surjective_of_injective {X X' : DGMod D} (f : DGMod.Hom X' X)
    (hf : ∀ n, Function.Injective (f.map.f n)) (J : ModuleCat.{u} k) [Injective J] (n : ℤ) :
    Function.Surjective ((resMap f (𝟙 (cof J))).f n) := by
  intro z
  let z' : Cochain X'.X (cof J) n := z
  have hf' : ∀ p, Mono (f.map.f p) := fun p => (ModuleCat.mono_iff_injective _).2 (hf p)
  let z₁ : ∀ p q (_ : p + n = q), X'.X.X p ⟶ J := fun p q h =>
    z'.v p q h ≫ (cofπ J).f q
  let z₂ : ∀ p q (_ : p + n = q), X'.X.X p ⟶ J := fun p q h =>
    z'.v p q h ≫ ModuleCat.ofHom (LinearMap.snd k J J)
  let w : Cochain X.X (cof J) n := Cochain.mk fun p q h => ModuleCat.ofHom
    (LinearMap.prod (Injective.factorThru (z₁ p q h) (f.map.f p)).hom
      (Injective.factorThru (z₂ p q h) (f.map.f p)).hom)
  refine ⟨w, ?_⟩
  change (_ : Cochain X'.X (cof J) n) = z'
  refine Cochain.ext _ _ fun p q h => ?_
  ext x
  refine (resMap_v f (𝟙 (cof J)) h w x).trans ?_
  change ((Injective.factorThru (z₁ p q h) (f.map.f p) (f.map.f p x),
    Injective.factorThru (z₂ p q h) (f.map.f p) (f.map.f p x)) : J × J) = z'.v p q h x
  have h₁ := ConcreteCategory.congr_hom (Injective.comp_factorThru (z₁ p q h) (f.map.f p)) x
  have h₂ := ConcreteCategory.congr_hom (Injective.comp_factorThru (z₂ p q h) (f.map.f p)) x
  exact Prod.ext h₁ h₂

/-- Cochains lift along the projection of the contractible test complex. -/
private theorem resMap_surjective_cofπ (X : DGMod D) (J : ModuleCat.{u} k) (n : ℤ) :
    Function.Surjective ((resMap (idHom X) (cofπ J)).f n) := by
  intro z
  let z' : Cochain X.X (triv J) n := z
  let w : Cochain X.X (cof J) n := Cochain.mk fun p q h =>
    z'.v p q h ≫ ModuleCat.ofHom (LinearMap.inl k J J)
  refine ⟨w, ?_⟩
  change (_ : Cochain X.X (triv J) n) = z'
  refine Cochain.ext _ _ fun p q h => ?_
  ext x
  exact resMap_v (idHom X) (cofπ J) h w x

include hD hM in
/-- Tensoring with a cofibrant module preserves injections. -/
private theorem tensMap_injective {X X' : DGMod D} (f : DGMod.Hom X' X)
    (hf : ∀ n, Function.Injective (f.map.f n)) (n : ℤ) :
    Function.Injective ((tensMap (ofRight M) f).f n) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let J := Injective.under ((tens (ofRight M) X').X n)
  let g : (tens (ofRight M) X').X n ⟶ J := Injective.ι _
  have hg : Function.Injective g := (ModuleCat.mono_iff_injective g).1 inferInstance
  obtain ⟨ψ, hψ⟩ := exists_tens_lift hD M hM f (𝟙 (cof J))
    (HomologicalComplex.quasiIso_of_acyclic _ (acyclic_linearHomComplex_cof J _)
      (acyclic_linearHomComplex_cof J _))
    (resMap_surjective_of_injective f hf J) (cofLift g)
  apply hg
  rw [map_zero]
  have h₁ : (cofLift g).f n t = 0 := by
    rw [← hψ]
    change (𝟙 (cof J) : cof J ⟶ cof J).f n (ψ.f n ((tensMap (ofRight M) f).f n t)) = 0
    rw [ht, map_zero, map_zero]
  exact (cofLift_snd g t).symm.trans (congrArg Prod.snd h₁)

include hD hM in
-- Tensoring with a cofibrant module preserves acyclic modules.
theorem tens_acyclic {X : DGMod D} (hX : X.X.Acyclic) : (tens (ofRight M) X).Acyclic := by
  rw [acyclic_iff]
  intro n t ht
  let T := tens (ofRight M) X
  let J := Injective.under (cokernel (T.d n (n + 1)))
  let g : T.X (n + 1) ⟶ J := cokernel.π (T.d n (n + 1)) ≫ Injective.ι _
  have hg : ∀ m, T.d m (n + 1) ≫ g = 0 := by
    intro m
    by_cases h : m + 1 = n + 1
    · obtain rfl : m = n := by omega
      rw [cokernel.condition_assoc, zero_comp]
    · rw [T.shape m (n + 1) h, zero_comp]
  obtain ⟨ψ, hψ⟩ := exists_tens_lift hD M hM (idHom X) (cofπ J)
    (HomologicalComplex.quasiIso_of_acyclic _ (acyclic_linearHomComplex_cof J _)
      (acyclic_linearHomComplex_triv J _ hX))
    (resMap_surjective_cofπ X J) (trivLift g hg)
  rw [tensMap_id, Category.id_comp] at hψ
  have h₁ : g t = (ψ.f (n + 1) t : J × J).1 := by
    rw [← trivLift_f g hg t, ← hψ]
    rfl
  have h₂ : (cof J).d (n + 1) (n + 1 + 1) (ψ.f (n + 1) t) = 0 := by
    have h := ConcreteCategory.congr_hom (ψ.comm (n + 1) (n + 1 + 1)) t
    refine h.trans ?_
    change ψ.f (n + 1 + 1) (T.d (n + 1) (n + 1 + 1) t) = 0
    rw [ht, map_zero]
  have h₃ : g t = 0 := h₁.trans (congrArg Prod.snd ((cof_d J (n + 1) _).symm.trans h₂))
  have h₄ : cokernel.π (T.d n (n + 1)) t = 0 := by
    have hι : Function.Injective (Injective.ι (cokernel (T.d n (n + 1)))) :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hι
    rw [map_zero]
    exact h₃
  have h₅ := (ShortComplex.mk _ _ (cokernel.condition (T.d n (n + 1)))).exact_of_g_is_cokernel
    (cokernelIsCokernel _)
  exact (ShortComplex.moduleCat_exact_iff _).1 h₅ t h₄

section Exact

variable {X₁ X₂ X₃ : DGMod D} (f : DGMod.Hom X₁ X₂) (g : DGMod.Hom X₂ X₃)

private theorem exact_eval {S : ShortComplex (Cochains k)} (hS : S.Exact) (n : ℤ) :
    (S.map (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) n)).Exact := hS.map _

/-- Hom complexes out of the terms of an exact sequence, with a surjection at its end, form an exact
sequence, so maps into the kernel of the restriction factor. -/
private theorem exists_hom_desc (w : f.map ≫ g.map = 0) (hS : (ShortComplex.mk f.map g.map w).Exact)
    (hg : ∀ n, Function.Surjective (g.map.f n)) {A K : Cochains k}
    (α : A ⟶ linearHomComplex k X₂.X K) (hα : α ≫ resMap f (𝟙 K) = 0) :
    ∃ β : A ⟶ linearHomComplex k X₃.X K, β ≫ resMap g (𝟙 K) = α := by
  have hw : resMap g (𝟙 K) ≫ resMap f (𝟙 K) = 0 := by
    ext n z
    change (_ : Cochain X₁.X K n) = 0
    refine Cochain.ext _ _ fun p q h => ?_
    ext x
    refine (resMap_v f (𝟙 K) h _ x).trans ?_
    refine (congrArg _ (resMap_v g (𝟙 K) h z _)).trans ?_
    have h₁ : g.map.f p (f.map.f p x) = 0 :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom w p) x
    rw [h₁, map_zero, map_zero, map_zero]
    rfl
  let S : ShortComplex (Cochains k) := ShortComplex.mk _ _ hw
  have hge : ∀ n, Epi (g.map.f n) := fun n => (ModuleCat.epi_iff_surjective _).2 (hg n)
  have hSe : S.Exact := by
    apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    refine (ShortComplex.moduleCat_exact_iff _).2 fun z hz => ?_
    let z' : Cochain X₂.X K n := z
    have hz' : ∀ p q (h : p + n = q), f.map.f p ≫ z'.v p q h = 0 := by
      intro p q h
      ext x
      have h₁ := resMap_v f (𝟙 K) h z' x
      have h₂ : ((resMap f (𝟙 K)).f n z' : Cochain X₁.X K n) = 0 := hz
      rw [h₂, Cochain.zero_v] at h₁
      exact h₁.symm
    have : ∀ p, Epi (((ShortComplex.mk f.map g.map w).map
        (HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) p)).g) := hge
    let y : Cochain X₃.X K n := Cochain.mk fun p q h =>
      (exact_eval hS p).desc (z'.v p q h) (hz' p q h)
    refine ⟨y, ?_⟩
    change (_ : Cochain X₂.X K n) = z'
    refine Cochain.ext _ _ fun p q h => ?_
    ext x
    refine (resMap_v g (𝟙 K) h y x).trans ?_
    exact ConcreteCategory.congr_hom ((exact_eval hS p).g_desc (z'.v p q h) (hz' p q h)) x
  have hSm : Mono S.f := by
    refine HomologicalComplex.mono_of_mono_f _ fun n => (ModuleCat.mono_iff_injective _).2 ?_
    intro z₁ z₂ h
    let z₁' : Cochain X₃.X K n := z₁
    let z₂' : Cochain X₃.X K n := z₂
    change z₁' = z₂'
    refine Cochain.ext _ _ fun p q hpq => ?_
    ext x
    obtain ⟨x, rfl⟩ := hg p x
    have h₁ := resMap_v g (𝟙 K) hpq z₁' x
    have h₂ := resMap_v g (𝟙 K) hpq z₂' x
    have h' : (resMap g (𝟙 K)).f n z₁' = (resMap g (𝟙 K)).f n z₂' := h
    rw [h'] at h₁
    exact h₁.symm.trans h₂
  exact ⟨hSe.lift α hα, hSe.lift_f α hα⟩

/-- Balanced tensor products of the terms of an exact sequence, with a surjection at its end: a map
out of the middle one that vanishes on the first one factors through the last one. -/
private theorem exists_desc (w : f.map ≫ g.map = 0) (hS : (ShortComplex.mk f.map g.map w).Exact)
    (hg : ∀ n, Function.Surjective (g.map.f n)) {K : Cochains k}
    (φ : tens (ofRight M) X₂ ⟶ K) (hφ : tensMap (ofRight M) f ≫ φ = 0) :
    ∃ ψ : tens (ofRight M) X₃ ⟶ K, tensMap (ofRight M) g ≫ ψ = φ := by
  let φ' : val M ⊗ X₂.X ⟶ K := tensπ (ofRight M) X₂ ≫ φ
  have hφ' : (val M ◁ f.map) ≫ φ' = 0 := by
    have h := tensπ_map_assoc (ofRight M) f φ
    rw [hφ, comp_zero] at h
    exact h.symm
  have hφb : relL (ofRight M) X₂ ≫ φ' = relR (ofRight M) X₂ ≫ φ' :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ φ) (tensπ_balance (ofRight M) X₂))).trans (Category.assoc _ _ _)
  obtain ⟨β, hβ⟩ := exists_hom_desc f g w hS hg (curryHom φ') (by
    ext a y
    change (_ : Cochain X₁.X K a) = 0
    refine Cochain.ext _ _ fun p q h => ?_
    ext x
    refine (resMap_v f (𝟙 K) h _ x).trans ?_
    refine (curryHom_apply φ' h y _).trans ?_
    have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hφ' q)
      (tmul (by omega : a + p = q) y x)
    refine Eq.trans ?_ h₂
    exact congrArg (φ'.f q) (whiskerLeft_tmul (val M) f.map _ y x).symm)
  have hβv : ∀ (a b n : ℤ) (h : b + a = n) (y : (val M).X a) (x : X₂.X.X b),
      (β.f a y : Cochain X₃.X K a).v b n h (g.map.f b x) = φ'.f n (tmul (by omega) y x) := by
    intro a b n h y x
    refine (resMap_v g (𝟙 K) h _ x).symm.trans ?_
    refine Eq.trans ?_ (curryHom_apply φ' h y x)
    exact congrArg (fun z : Cochain X₂.X K a => z.v b n h x)
      (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hβ a) y)
  have hψ : (val M ◁ g.map) ≫ uncurryHom β = φ' := by
    apply hom_ext_tmul
    intro a b n h y x
    change (uncurryHom β).f n ((val M ◁ g.map).f n _) = _
    rw [whiskerLeft_tmul]
    exact (uncurryHom_tmul β h y _).trans (hβv a b n (by omega) y x)
  have hψb : relL (ofRight M) X₃ ≫ uncurryHom β = relR (ofRight M) X₃ ≫ uncurryHom β := by
    refine (balanced_iff (Y := ofRight M) (uncurryHom β)).2 ?_
    intro a b c m n t h₁ h₂ h₃ h₄ y r x
    obtain ⟨x, rfl⟩ := hg c x
    have h := (balanced_iff (Y := ofRight M) φ').1 hφb a b c m n t h₁ h₂ h₃ h₄ y r x
    rw [← hom_smul g h₃ r x]
    refine (uncurryHom_tmul β h₂ _ _).trans ((hβv _ _ _ (by omega) _ x).trans (h.trans ?_))
    refine congrArg ((a * b).negOnePow • ·) ?_
    exact ((uncurryHom_tmul β h₄ y _).trans (hβv _ _ _ (by omega) y _)).symm
  refine ⟨tensDesc (uncurryHom β) hψb, tens_hom_ext ?_⟩
  rw [tensπ_map_assoc, tensπ_desc]
  exact hψ

/-- Tensoring with a module preserves surjections. -/
private theorem tensMap_epi (hg : ∀ n, Function.Surjective (g.map.f n)) :
    Epi (tensMap (ofRight M) g) := by
  constructor
  intro K u v huv
  apply tens_hom_ext
  have h : (val M ◁ g.map) ≫ tensπ (ofRight M) X₃ ≫ u =
      (val M ◁ g.map) ≫ tensπ (ofRight M) X₃ ≫ v := by
    have h₁ := tensπ_map_assoc (ofRight M) g u
    have h₂ := tensπ_map_assoc (ofRight M) g v
    exact h₁.symm.trans ((congrArg (tensπ (ofRight M) X₂ ≫ ·) huv).trans h₂)
  apply hom_ext_tmul
  intro a b n hab y x
  obtain ⟨x, rfl⟩ := hg b x
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) (tmul hab y x)
  have h₂ := whiskerLeft_tmul (val M) g.map hab y x
  exact (congrArg ((tensπ (ofRight M) X₃ ≫ u).f n) h₂.symm).trans
    (h₁.trans (congrArg ((tensπ (ofRight M) X₃ ≫ v).f n) h₂))

theorem tensMap_comp_eq_zero (Y : DGMod D) (w : f.map ≫ g.map = 0) :
    tensMap Y f ≫ tensMap Y g = 0 := by
  apply tens_hom_ext
  rw [tensπ_map_assoc, tensπ_map, comp_zero]
  apply hom_ext_tmul
  intro a b n h y x
  change (tensπ Y X₃).f n ((Y.X ◁ g.map).f n ((Y.X ◁ f.map).f n _)) = 0
  rw [whiskerLeft_tmul, whiskerLeft_tmul]
  have h₁ : g.map.f b (f.map.f b x) = 0 :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom w b) x
  rw [h₁, tmul, TensorProduct.tmul_zero, map_zero, map_zero]

include hD hM in
-- Tensoring with a cofibrant module is exact.
theorem tens_shortExact (w : f.map ≫ g.map = 0)
    (hS : (ShortComplex.mk f.map g.map w).ShortExact) :
    (ShortComplex.mk (tensMap (ofRight M) f) (tensMap (ofRight M) g)
      (tensMap_comp_eq_zero f g _ w)).ShortExact := by
  have hf' : ∀ n, Function.Injective (f.map.f n) := fun n => by
    have := hS.mono_f
    exact (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono (f.map.f n)))
  have hg' : ∀ n, Function.Surjective (g.map.f n) := fun n => by
    have := hS.epi_g
    exact (ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi (g.map.f n)))
  have h₁ : Mono (tensMap (ofRight M) f) := HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).2 (tensMap_injective hD M hM f hf' n)
  have h₂ : Epi (tensMap (ofRight M) g) := tensMap_epi M g hg'
  refine { exact := ?_, mono_f := h₁, epi_g := h₂ }
  apply ShortComplex.exact_of_g_is_cokernel
  exact CokernelCofork.IsColimit.ofπ' _ _ fun φ hφ =>
    ⟨(exists_desc M f g w hS.exact hg' φ hφ).choose,
      (exists_desc M f g w hS.exact hg' φ hφ).choose_spec⟩

include hD hM in
-- Tensoring with a cofibrant module preserves surjective quasi-isomorphisms.
theorem tensMap_quasiIso (w : f.map ≫ g.map = 0)
    (hS : (ShortComplex.mk f.map g.map w).ShortExact) (h : X₁.X.Acyclic) :
    QuasiIso (tensMap (ofRight M) g) :=
  (tens_shortExact hD M hM f g w hS).quasiIso_g_iff.2 (tens_acyclic hD M hM h)

end Exact

end Cofibrant

end MathlibExt.Algebra.Homology.CofibrantBalancedTensor
