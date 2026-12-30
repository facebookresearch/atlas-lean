/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Triangulated.HomBijective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic

import MathlibExt.LinearAlgebra.CountableRankSpectrum
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Comparison theorems by Noetherian induction and countable dimension

Let `G : C ⥤ D` be a triangulated functor, `T` an object of `C`, and `Φ` an additive functor from
the modules over a Noetherian complex algebra `A` to `C` that takes short exact sequences to
distinguished triangles. This file gives conditions under which `G` is bijective on the morphisms
from `T` to every shift of `Φ M`, for every finitely generated module `M`. The main condition is
that the target groups have at most countable complex dimension.
-/

public noncomputable section

universe w v₁ v₂ u₁ u₂

namespace MathlibExt.CategoryTheory.Triangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Pretriangulated Cardinal

section Triangle

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (A : C)

private theorem exists_map_eq_of_comp (T : Triangle C) (hT : T ∈ distTriang C)
    (h₃ : Function.Injective (fun f : A ⟶ T.obj₃ ↦ F.map f))
    (h₀ : Function.Surjective (fun f : A ⟶ T.obj₃⟦(-1 : ℤ)⟧ ↦ F.map f))
    (v : F.obj A ⟶ F.obj T.obj₁) (u : A ⟶ T.obj₂) (hv : v ≫ F.map T.mor₁ = F.map u) :
    ∃ u' : A ⟶ T.obj₁, F.map u' = v := by
  have hu : u ≫ T.mor₂ = 0 := h₃ (by
    change F.map (u ≫ T.mor₂) = F.map 0
    rw [F.map_comp, ← hv, Category.assoc, ← F.map_comp, comp_distTriang_mor_zero₁₂ T hT,
      F.map_zero, F.map_zero, comp_zero])
  obtain ⟨u₁, hu₁⟩ := T.coyoneda_exact₂ hT u hu
  have h : (v - F.map u₁) ≫ F.map T.mor₁ = 0 := by
    rw [Preadditive.sub_comp, hv, ← F.map_comp, ← hu₁, sub_self]
  let i : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
  obtain ⟨x, h'⟩ : ∃ x : F.obj A ⟶ F.obj (T.obj₃⟦(-1 : ℤ)⟧), v - F.map u₁ = x ≫ F.map i :=
    Triangle.coyoneda_exact₂ _
      (F.map_distinguished _ (inv_rot_of_distTriang _ hT)) (v - F.map u₁) h
  obtain ⟨x', hx'⟩ := h₀ x
  have hx'' : F.map x' = x := hx'
  refine ⟨u₁ + x' ≫ i, ?_⟩
  rw [F.map_add, F.map_comp, hx'', ← h']
  abel

private theorem exists_sub_comp_eq_map (T : Triangle C) (hT : T ∈ distTriang C)
    (h₃ : Function.Surjective (fun f : A ⟶ T.obj₃ ↦ F.map f))
    (h₁ : Subsingleton (A ⟶ T.obj₁⟦(1 : ℤ)⟧)) (v : F.obj A ⟶ F.obj T.obj₂) :
    ∃ (v' : F.obj A ⟶ F.obj T.obj₁) (u : A ⟶ T.obj₂), v - v' ≫ F.map T.mor₁ = F.map u := by
  obtain ⟨q, hq⟩ := h₃ (v ≫ F.map T.mor₂)
  obtain ⟨u, hu⟩ := T.coyoneda_exact₃ hT q (Subsingleton.elim _ _)
  have hq' : F.map q = v ≫ F.map T.mor₂ := hq
  have h : (v - F.map u) ≫ F.map T.mor₂ = 0 := by
    rw [Preadditive.sub_comp, ← hq', hu, F.map_comp, sub_self]
  obtain ⟨v', hv'⟩ := Triangle.coyoneda_exact₂ _ (F.map_distinguished _ hT) (v - F.map u) h
  have h' : v - F.map u = v' ≫ F.map T.mor₁ := hv'
  exact ⟨v', u, by rw [← h']; abel⟩

end Triangle

section Module

variable {R : Type w} [CommRing R] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  (Ψ : ModuleCat.{w} R ⥤ D) [Ψ.Additive]

/-- The action of `R` on the morphisms from `X` to `Ψ.obj M` through the scalar endomorphisms of
the module `M`. -/
@[reducible]
def homModule (X : D) (M : ModuleCat.{w} R) : Module R (X ⟶ Ψ.obj M) where
  smul a v := v ≫ Ψ.map (a • 𝟙 M)
  one_smul v := by
    change v ≫ Ψ.map ((1 : R) • 𝟙 M) = v
    rw [one_smul, Ψ.map_id, Category.comp_id]
  mul_smul a b v := by
    change v ≫ Ψ.map ((a * b) • 𝟙 M) = (v ≫ Ψ.map (b • 𝟙 M)) ≫ Ψ.map (a • 𝟙 M)
    rw [Category.assoc, ← Ψ.map_comp]
    congr 2
    rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]
  smul_zero a := zero_comp
  smul_add a v w := Preadditive.add_comp _ _ _ _ _ _
  add_smul a b v := by
    change v ≫ Ψ.map ((a + b) • 𝟙 M) = v ≫ Ψ.map (a • 𝟙 M) + v ≫ Ψ.map (b • 𝟙 M)
    rw [add_smul, Ψ.map_add, Preadditive.comp_add]
  zero_smul v := by
    change v ≫ Ψ.map ((0 : R) • 𝟙 M) = 0
    rw [zero_smul, Ψ.map_zero, comp_zero]

/-- The morphisms from `X` to `Ψ.obj M`, with the complex vector space structure given by the
scalar endomorphisms of the module `M`, have at most countable dimension. -/
def CountableHomRank [Algebra ℂ R] (X : D) (M : ModuleCat.{w} R) : Prop :=
  letI := homModule Ψ X M
  letI : Module ℂ (X ⟶ Ψ.obj M) := Module.compHom _ (algebraMap ℂ R)
  Module.rank ℂ (X ⟶ Ψ.obj M) ≤ ℵ₀

/-- The morphisms from `X` to `Ψ.obj M` have at most countable dimension if they embed, compatibly
with complex constants, in a vector space of at most countable dimension. -/
theorem countableHomRank_of_injective [Algebra ℂ R] {X : D} {M : ModuleCat.{w} R} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (hV : Module.rank ℂ V ≤ ℵ₀) (φ : (X ⟶ Ψ.obj M) →+ V)
    (hφ : Function.Injective φ)
    (hsmul : ∀ (r : ℂ) (v : X ⟶ Ψ.obj M), φ (v ≫ Ψ.map (algebraMap ℂ R r • 𝟙 M)) = r • φ v) :
    CountableHomRank Ψ X M := by
  let _ := homModule Ψ X M
  let _ : Module ℂ (X ⟶ Ψ.obj M) := Module.compHom _ (algebraMap ℂ R)
  have h := lift_rank_le_of_surjective_injective (id : ℂ → ℂ) φ Function.surjective_id hφ hsmul
  exact Cardinal.lift_le_aleph0.1 (h.trans (Cardinal.lift_le_aleph0.2 hV))

omit [CommRing R] in
private theorem eq_top_of_rank_le [CommRing R] [Algebra ℂ R] {V : Type*} [AddCommGroup V]
    [Module R V] (N : Submodule R V) (f : R)
    (h₁ : ∀ (c : ℂ) (v : V), (f - algebraMap ℂ R c) • v ∈ N → v ∈ N)
    (h₂ : ∀ (c : ℂ) (v : V), ∃ v' : V, v - (f - algebraMap ℂ R c) • v' ∈ N)
    (hV : letI : Module ℂ V := Module.compHom V (algebraMap ℂ R); Module.rank ℂ V ≤ ℵ₀) :
    N = ⊤ := by
  let _ : Module ℂ V := Module.compHom V (algebraMap ℂ R)
  have : IsScalarTower ℂ R V := ⟨fun c r v ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let φ : Module.End ℂ (V ⧸ N) := (LinearMap.lsmul R (V ⧸ N) f).restrictScalars ℂ
  have hφ (c : ℂ) (v : V) : (φ - algebraMap ℂ (Module.End ℂ (V ⧸ N)) c) (N.mkQ v) =
      N.mkQ ((f - algebraMap ℂ R c) • v) := by
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_smul, map_sub, algebraMap_smul]
    rfl
  have hQ : Subsingleton (V ⧸ N) := by
    refine LinearAlgebra.subsingleton_of_rank_le_aleph0 φ (fun c ↦ ⟨?_, ?_⟩) ?_
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨v, rfl⟩ := N.mkQ_surjective q
      rw [hφ] at hq
      exact (Submodule.Quotient.mk_eq_zero N).2 (h₁ c v ((Submodule.Quotient.mk_eq_zero N).1 hq))
    · intro q
      obtain ⟨v, rfl⟩ := N.mkQ_surjective q
      obtain ⟨v', hv'⟩ := h₂ c v
      refine ⟨N.mkQ v', ?_⟩
      rw [hφ]
      exact ((Submodule.Quotient.eq N).2 hv').symm
    · exact (LinearMap.rank_le_of_surjective (N.mkQ.restrictScalars ℂ) N.mkQ_surjective).trans hV
  exact Submodule.Quotient.subsingleton_iff.1 hQ

end Module

section Main

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (A : C)
  {R : Type w} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
  (Φ : ModuleCat.{w} R ⥤ C) [Φ.Additive]

omit [IsNoetherianRing R] in
/-- The inductive step at a prime ideal `p`: the operators `f - c` act bijectively on the cokernel
of the comparison map for `R ⧸ p`. -/
private theorem homBijective_quotient (p : Ideal R) (hp : p.IsPrime) (f : R)
    (hf : ∀ c : ℂ, f - algebraMap ℂ R c ∉ p)
    (hΦ : ∀ S : ShortComplex (ModuleCat.{w} R), S.ShortExact →
      ∃ δ, Triangle.mk (Φ.map S.f) (Φ.map S.g) δ ∈ distTriang C)
    (hU : ∀ (M : ModuleCat.{w} R) [Module.Finite R M] (n : ℤ), n ≠ 0 →
      Subsingleton (A ⟶ (Φ.obj M)⟦n⟧))
    (hV : ∀ (M : ModuleCat.{w} R) [Module.Finite R M] (n : ℤ), n < 0 →
      Subsingleton (F.obj A ⟶ F.obj ((Φ.obj M)⟦n⟧)))
    (h₀ : ∀ (M : ModuleCat.{w} R) [Module.Finite R M],
      Function.Injective (fun f : A ⟶ (Φ.obj M)⟦(0 : ℤ)⟧ ↦ F.map f))
    (hcount : ∀ n : ℤ, 0 ≤ n →
      CountableHomRank (Φ ⋙ shiftFunctor C n ⋙ F) (F.obj A) (ModuleCat.of R (R ⧸ p)))
    (ih : ∀ J : Ideal R, p < J → ∀ (N : Type w) [AddCommGroup N] [Module R N]
      [Module.Finite R N], J ≤ Module.annihilator R N →
      homBijective F A (Φ.obj (ModuleCat.of R N))) :
    homBijective F A (Φ.obj (ModuleCat.of R (R ⧸ p))) := by
  rw [homBijective_iff]
  intro n
  set B : C := Φ.obj (ModuleCat.of R (R ⧸ p)) with hB
  rcases lt_or_ge n 0 with hn | hn
  · have h₁ := hU (ModuleCat.of R (R ⧸ p)) n hn.ne
    have h₂ := hV (ModuleCat.of R (R ⧸ p)) n hn
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun v ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  refine ⟨?_, ?_⟩
  · by_cases hn₀ : n = 0
    · subst hn₀
      exact h₀ (ModuleCat.of R (R ⧸ p))
    · have := hU (ModuleCat.of R (R ⧸ p)) n hn₀
      exact fun _ _ _ ↦ Subsingleton.elim _ _
  -- The triangle attached to multiplication by `f - c` on `R ⧸ p`.
  have htri (c : ℂ) : ∃ (B₃ : C) (π : B⟦n⟧ ⟶ B₃) (δ : B₃ ⟶ (B⟦n⟧)⟦(1 : ℤ)⟧),
      Triangle.mk (n.negOnePow • (Φ.map ((f - algebraMap ℂ R c) • 𝟙 (ModuleCat.of R (R ⧸ p))))⟦n⟧')
        π δ ∈ distTriang C ∧ homBijective F A B₃ := by
    set g := f - algebraMap ℂ R c with hg
    let m : (R ⧸ p) →ₗ[R] (R ⧸ p) := LinearMap.lsmul R (R ⧸ p) g
    have hm : Function.Injective m := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hx' : Ideal.Quotient.mk p (g * r) = 0 := hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx' ⊢
      exact (hp.mem_or_mem hx').resolve_left (hf c)
    let S : ShortComplex (ModuleCat.{w} R) :=
      ShortComplex.mk (ModuleCat.ofHom m) (ModuleCat.ofHom (LinearMap.range m).mkQ)
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦
          (LinearMap.exact_map_mkQ_range m).apply_apply_eq_zero x))
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (LinearMap.exact_map_mkQ_range m) hm (Submodule.mkQ_surjective _)
    obtain ⟨δ, hδ⟩ := hΦ S hS
    have hQ : homBijective F A (Φ.obj (ModuleCat.of R ((R ⧸ p) ⧸ LinearMap.range m))) := by
      have hlt : p < p ⊔ Ideal.span {g} :=
        lt_of_le_of_ne le_sup_left fun h ↦ hf c (h ▸ Ideal.mem_sup_right
          (Ideal.mem_span_singleton_self g))
      refine ih _ hlt _ (sup_le ?_ ?_)
      · exact (Ideal.annihilator_quotient (I := p)).ge.trans
          ((LinearMap.range m).mkQ.annihilator_le_of_surjective (Submodule.mkQ_surjective _))
      · rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
        intro x
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
        rw [← map_smul]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩
    exact ⟨_, _, _, Triangle.shift_distinguished _ hδ n, ObjectProperty.le_shift _ n _ hQ⟩
  -- The image of the comparison map is a submodule, and it is everything.
  let _ : Module R (F.obj A ⟶ F.obj (B⟦n⟧)) :=
    homModule (Φ ⋙ shiftFunctor C n ⋙ F) (F.obj A) (ModuleCat.of R (R ⧸ p))
  have hsmul (a : R) (v : F.obj A ⟶ F.obj (B⟦n⟧)) :
      a • v = v ≫ F.map ((Φ.map (a • 𝟙 (ModuleCat.of R (R ⧸ p))))⟦n⟧') := rfl
  let N : Submodule R (F.obj A ⟶ F.obj (B⟦n⟧)) :=
    { carrier := Set.range (fun u : A ⟶ B⟦n⟧ ↦ F.map u)
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
        exact ⟨u + u', F.map_add⟩
      zero_mem' := ⟨0, F.map_zero _ _⟩
      smul_mem' := by
        rintro a _ ⟨u, rfl⟩
        exact ⟨u ≫ (Φ.map (a • 𝟙 (ModuleCat.of R (R ⧸ p))))⟦n⟧', by rw [hsmul, ← F.map_comp]⟩ }
  have hN : N = ⊤ := by
    refine eq_top_of_rank_le N f (fun c v hv ↦ ?_) (fun c v ↦ ?_) (hcount n hn)
    · obtain ⟨u, hu⟩ := hv
      obtain ⟨B₃, π, δ, hT, hB₃⟩ := htri c
      have hu' : F.map u = (f - algebraMap ℂ R c) • v := hu
      refine exists_map_eq_of_comp F A _ hT ?_ ?_ v (n.negOnePow • u) ?_
      · exact hB₃.bijective.1
      · exact ((homBijective_iff F A _).1 hB₃ (-1)).2
      · change v ≫ F.map (n.negOnePow • _) = _
        rw [F.map_units_smul, F.map_units_smul, Linear.comp_units_smul, hu', hsmul]
    · obtain ⟨B₃, π, δ, hT, hB₃⟩ := htri c
      have hs : Subsingleton (A ⟶ (B⟦n⟧)⟦(1 : ℤ)⟧) :=
        have := hU (ModuleCat.of R (R ⧸ p)) (n + 1) (by lia)
        ((shiftFunctorAdd C n 1).app B).homToEquiv.symm.subsingleton
      obtain ⟨v', u, hu⟩ : ∃ (v' : F.obj A ⟶ F.obj (B⟦n⟧)) (u : A ⟶ B⟦n⟧),
          v - v' ≫ F.map (n.negOnePow •
            (Φ.map ((f - algebraMap ℂ R c) • 𝟙 (ModuleCat.of R (R ⧸ p))))⟦n⟧') = F.map u :=
        exists_sub_comp_eq_map F A _ hT hB₃.bijective.2 hs v
      refine ⟨n.negOnePow • v', u, ?_⟩
      change F.map u = _
      rw [← hu, hsmul, Linear.units_smul_comp, F.map_units_smul, Linear.comp_units_smul]
  intro v
  have hv : v ∈ N := by rw [hN]; exact Submodule.mem_top
  exact hv

/-- Let `R` be a Noetherian complex algebra such that every prime ideal `p` that is not maximal has
an element `f` of `R` with `f - c` outside `p` for every complex number `c`. Let `Φ` be an additive
functor from `R`-modules to `C` that takes short exact sequences to distinguished triangles, and
suppose that, for finitely generated modules `M`:

* there is no nonzero morphism from `A` to `(Φ M)⟦n⟧` for `n ≠ 0`, nor from `F A` to `F ((Φ M)⟦n⟧)`
  for `n < 0`;
* `F` is injective on the morphisms from `A` to `(Φ M)⟦0⟧`;
* for `p` prime and not maximal and `n ≥ 0`, the morphisms from `F A` to `F ((Φ (R ⧸ p))⟦n⟧)` form
  a complex vector space of at most countable dimension;
* for `p` maximal, `Φ (R ⧸ p)` lies in `homBijective F A`.

Then `Φ M` lies in `homBijective F A` for every finitely generated module `M`. -/
theorem homBijective_of_countableHomRank
    (hR : ∀ p : Ideal R, p.IsPrime → ¬ p.IsMaximal →
      ∃ f : R, ∀ c : ℂ, f - algebraMap ℂ R c ∉ p)
    (hΦ : ∀ S : ShortComplex (ModuleCat.{w} R), S.ShortExact →
      ∃ δ, Triangle.mk (Φ.map S.f) (Φ.map S.g) δ ∈ distTriang C)
    (hU : ∀ (M : ModuleCat.{w} R) [Module.Finite R M] (n : ℤ), n ≠ 0 →
      Subsingleton (A ⟶ (Φ.obj M)⟦n⟧))
    (hV : ∀ (M : ModuleCat.{w} R) [Module.Finite R M] (n : ℤ), n < 0 →
      Subsingleton (F.obj A ⟶ F.obj ((Φ.obj M)⟦n⟧)))
    (h₀ : ∀ (M : ModuleCat.{w} R) [Module.Finite R M],
      Function.Injective (fun f : A ⟶ (Φ.obj M)⟦(0 : ℤ)⟧ ↦ F.map f))
    (hcount : ∀ (p : Ideal R) (n : ℤ), p.IsPrime → ¬ p.IsMaximal → 0 ≤ n →
      CountableHomRank (Φ ⋙ shiftFunctor C n ⋙ F) (F.obj A) (ModuleCat.of R (R ⧸ p)))
    (hmax : ∀ p : Ideal R, p.IsMaximal → homBijective F A (Φ.obj (ModuleCat.of R (R ⧸ p))))
    (M : ModuleCat.{w} R) [Module.Finite R M] : homBijective F A (Φ.obj M) := by
  suffices key : ∀ (I : Ideal R) (N : Type w) [AddCommGroup N] [Module R N] [Module.Finite R N],
      I ≤ Module.annihilator R N → homBijective F A (Φ.obj (ModuleCat.of R N)) from
    key ⊥ M bot_le
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
  intro N _ _ hN
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    exact fun _ ↦ ObjectProperty.prop_of_isZero _
      (Φ.map_isZero (ModuleCat.isZero_of_subsingleton (ModuleCat.of R N)))
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    intro hI
    let S : ShortComplex (ModuleCat.{w} R) :=
      ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
        (by ext x; exact hfg.apply_apply_eq_zero x)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hfg hf hg
    obtain ⟨δ, hδ⟩ := hΦ S hS
    exact ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ hδ
      (h₁ (hI.trans (f.annihilator_le_of_injective hf)))
      (h₃ (hI.trans (g.annihilator_le_of_surjective hg)))
  | quotient N p e =>
    intro hI
    have hIp : I ≤ p.asIdeal := by
      rw [e.annihilator_eq, Ideal.annihilator_quotient] at hI
      exact hI
    refine ObjectProperty.prop_of_iso _ (Φ.mapIso (LinearEquiv.toModuleIso e).symm) ?_
    by_cases hmp : p.asIdeal.IsMaximal
    · exact hmax _ hmp
    rcases hIp.lt_or_eq with hlt | rfl
    · exact ih _ hlt _ (Ideal.annihilator_quotient (I := p.asIdeal)).ge
    obtain ⟨f, hf⟩ := hR _ p.2 hmp
    exact homBijective_quotient F A Φ _ p.2 f hf hΦ hU hV h₀ (fun n hn ↦ hcount _ n p.2 hmp hn)
      fun J hJ N _ _ _ hN ↦ ih J hJ N hN

end Main

end MathlibExt.CategoryTheory.Triangulated
