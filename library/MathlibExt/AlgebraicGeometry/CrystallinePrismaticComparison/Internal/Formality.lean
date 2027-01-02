/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.PrincipalIdealDomain
public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeModuleCat

/-!
# Complexes over a principal ideal domain are determined by their cohomology

Over a principal ideal domain, two cochain complexes of modules with isomorphic cohomology modules
are isomorphic in the derived category (`nonempty_iso_of_equiv`).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace MathlibExt.CrystallineComparison.Internal.PrincipalIdealFormality

variable {R : Type} [CommRing R]

/-- Over a commutative principal ideal ring, a module divisible by every nonzero scalar satisfies
Baer’s criterion. -/
private theorem injective_of_divisible [IsPrincipalIdealRing R] (Q : Type u) [AddCommGroup Q]
    [Module R Q] (h : ∀ (a : R), a ≠ 0 → ∀ x : Q, ∃ y : Q, a • y = x) : Module.Baer R Q := by
  intro I g
  obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
  by_cases ha : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    have h0 : x = 0 := by
      subst ha
      simpa using hx
    subst h0
    have h1 : (⟨0, hx⟩ : (Submodule.span R {a} : Submodule R R)) = 0 := rfl
    rw [h1, map_zero, map_zero]
  · obtain ⟨y, hy⟩ := h a ha (g ⟨a, Submodule.mem_span_singleton_self a⟩)
    refine ⟨LinearMap.toSpanSingleton R Q y, fun x hx => ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h1 : (⟨r • a, hx⟩ : (Submodule.span R {a} : Submodule R R)) =
        r • ⟨a, Submodule.mem_span_singleton_self a⟩ := rfl
    rw [h1, map_smul g, ← hy, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_smul]

/-- Over a domain, a module satisfying Baer’s criterion is divisible. -/
private theorem divisible_of_injective [IsDomain R] (Q : Type u) [AddCommGroup Q] [Module R Q]
    (hQ : Module.Baer R Q) (a : R) (ha : a ≠ 0) (x : Q) : ∃ y : Q, a • y = x := by
  let e := LinearEquiv.toSpanNonzeroSingleton R R a ha
  obtain ⟨g, hg⟩ := hQ (Submodule.span R {a}) ((LinearMap.toSpanSingleton R Q x).comp
    e.symm.toLinearMap)
  refine ⟨g 1, ?_⟩
  have h1 := hg a (Submodule.mem_span_singleton_self a)
  have h2 : e.symm ⟨a, Submodule.mem_span_singleton_self a⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [e])
  rw [← map_smul, smul_eq_mul, mul_one, h1]
  simp [h2]

/-- Quotients of injective modules over a principal ideal domain are injective. -/
private theorem injective_quotient [IsDomain R] [IsPrincipalIdealRing R] (Q : Type u)
    [AddCommGroup Q] [Module R Q] (hQ : Module.Baer R Q) (N : Submodule R Q) :
    Module.Baer R (Q ⧸ N) := by
  apply injective_of_divisible
  intro a ha x
  obtain ⟨x, rfl⟩ := N.mkQ_surjective x
  obtain ⟨y, rfl⟩ := divisible_of_injective Q hQ a ha x
  exact ⟨N.mkQ y, (map_smul _ _ _).symm⟩

/-- Every module over a commutative ring embeds in a module satisfying Baer’s criterion. -/
private theorem exists_embedding (H : Type u) [AddCommGroup H] [Module R H] :
    ∃ (J : Type u) (_ : AddCommGroup J) (_ : Module R J) (j : H →ₗ[R] J),
      Function.Injective j ∧ Module.Baer R J := by
  let S := (EnoughInjectives.presentation (ModuleCat.of R H)).some
  have h1 : Injective S.J := S.injective
  have h2 : Module.Injective R S.J := Module.injective_module_of_injective_object R S.J
  exact ⟨S.J, inferInstance, inferInstance, S.f.hom,
    (ModuleCat.mono_iff_injective S.f).mp S.mono, Module.Baer.of_injective h2⟩

/-- A linear map on a submodule with values in a module satisfying Baer’s criterion extends to the
ambient module. -/
private theorem exists_extend {N Q : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] (hQ : Module.Baer R Q) (S : Submodule R N) (f : S →ₗ[R] Q) :
    ∃ g : N →ₗ[R] Q, ∀ x : S, g x = f x := by
  obtain ⟨g, hg⟩ := Module.Baer.extension_property hQ S.subtype S.injective_subtype f
  exact ⟨g, fun x => LinearMap.congr_fun hg x⟩

section Model

variable (J : ℤ → Type u) [∀ n, AddCommGroup (J n)] [∀ n, Module R (J n)]
  (N : ∀ n, Submodule R (J n))

/-- The terms of the complex `model`. -/
private abbrev Term (n : ℤ) : Type u := J n × ((m : {m : ℤ // m + 1 = n}) → J m.1 ⧸ N m.1)

private theorem term_ext {n : ℤ} {x y : Term J N n} (h1 : x.1 = y.1)
    (h2 : ∀ (m : ℤ) (hm : m + 1 = n), x.2 ⟨m, hm⟩ = y.2 ⟨m, hm⟩) : x = y :=
  Prod.ext h1 (funext fun m => h2 m.1 m.2)

/-- The complex with terms `Term J N n` and differential given by projection to `J n` followed by
the quotient by `N n` in the next term. -/
private def model : CochainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.of R (Term J N n)
  d i j := ModuleCat.ofHom
    { toFun x := (0, fun m => if h : i = m.1 then (N m.1).mkQ (h ▸ x.1) else 0)
      map_add' x y := by
        refine term_ext J N (add_zero _).symm fun m hm => ?_
        by_cases h : i = m
        · subst h; simp
        · simp [h]
      map_smul' r x := by
        refine term_ext J N (smul_zero r).symm fun m hm => ?_
        by_cases h : i = m
        · subst h; simp
        · simp [h] }
  shape i j hij := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine term_ext J N rfl fun m hm => ?_
    have h : ¬ i = m := fun h => hij (by simp [h, hm])
    exact dite_eq_right h
  d_comp_d' i j k hij hjk := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine term_ext J N rfl fun m hm => ?_
    by_cases h : j = m
    · subst h
      exact (dite_eq_left rfl).trans (map_zero (N j).mkQ)
    · exact dite_eq_right h

private theorem model_d_snd {i j : ℤ} (h : i + 1 = j) (x : Term J N i) :
    (((model J N).d i j).hom x : Term J N j).2 ⟨i, h⟩ = (N i).mkQ x.1 := by
  change (if h : i = i then (N i).mkQ (h ▸ x.1) else 0) = _
  rw [dite_eq_left rfl]

end Model

/-- A linear map which vanishes on the kernel of `d` factors through `d`, for values in a module
satisfying Baer's criterion. -/
private theorem exists_factor {M M' Q : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [AddCommGroup Q] [Module R Q] (hQ : Module.Baer R Q) (d : M →ₗ[R] M')
    (h : M →ₗ[R] Q) (hd : LinearMap.ker d ≤ LinearMap.ker h) :
    ∃ g : M' →ₗ[R] Q, ∀ x, g (d x) = h x := by
  let e : (M ⧸ LinearMap.ker d) ≃ₗ[R] LinearMap.range d := d.quotKerEquivRange
  let h' : (M ⧸ LinearMap.ker d) →ₗ[R] Q := (LinearMap.ker d).liftQ h hd
  obtain ⟨g, hg⟩ := exists_extend hQ (LinearMap.range d) (h'.comp e.symm.toLinearMap)
  refine ⟨g, fun x => ?_⟩
  have h1 := hg ⟨d x, x, rfl⟩
  have h2 : e.symm ⟨d x, x, rfl⟩ = (LinearMap.ker d).mkQ x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [h1, LinearMap.comp_apply, LinearEquiv.coe_coe, h2]
  exact (LinearMap.ker d).liftQ_apply h x

section Comparison

variable (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- Cocycles. -/
abbrev Cocycle (n : ℤ) : Submodule R (K.X n) := LinearMap.ker (K.d n (n + 1)).hom

/-- Coboundaries, inside the cocycles. -/
abbrev Coboundary (n : ℤ) : Submodule R (Cocycle K n) :=
  (LinearMap.range (K.d (n - 1) n).hom).comap (Cocycle K n).subtype

/-- Cohomology in terms of elements. -/
abbrev Coh (n : ℤ) : Type u := Cocycle K n ⧸ Coboundary K n

/-- Over a principal ideal domain, a complex whose cohomology embeds in injective modules maps
quasi-isomorphically to the model built from these embeddings. -/
private theorem exists_quasiIso_model [IsDomain R] [IsPrincipalIdealRing R] (J : ℤ → Type u)
    [∀ n, AddCommGroup (J n)] [∀ n, Module R (J n)] (hJ : ∀ n, Module.Baer R (J n))
    (N : ∀ n, Submodule R (J n)) (j : ∀ n, Coh K n →ₗ[R] J n) (hj : ∀ n, Function.Injective (j n))
    (hN : ∀ n, LinearMap.range (j n) = N n) : ∃ φ : K ⟶ model J N, QuasiIso φ := by
  choose f hf using fun n => exists_extend (hJ n) (Cocycle K n)
    ((j n).comp (Coboundary K n).mkQ)
  have hmem (n : ℤ) (x : K.X n) (hx : K.d n (n + 1) x = 0) : f n x ∈ N n := by
    rw [← hN n, hf n ⟨x, hx⟩]
    exact ⟨_, rfl⟩
  have hzero (i n : ℤ) (h : i + 1 = n) (x : K.X i) : f n (K.d i n x) = 0 := by
    obtain rfl : i = n - 1 := by omega
    have h1 : K.d n (n + 1) (K.d (n - 1) n x) = 0 := by
      rw [← ConcreteCategory.comp_apply, K.d_comp_d]
      rfl
    have h2 := hf n ⟨K.d (n - 1) n x, h1⟩
    refine h2.trans ?_
    rw [LinearMap.comp_apply]
    have h3 : (Coboundary K n).mkQ ⟨K.d (n - 1) n x, h1⟩ = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    rw [h3, map_zero]
  have hg (m n : ℤ) (h : m + 1 = n) : ∃ g : K.X n →ₗ[R] J m ⧸ N m,
      ∀ x, g (K.d m n x) = (N m).mkQ (f m x) := by
    subst h
    refine exists_factor (injective_quotient (J m) (hJ m) (N m)) (K.d m (m + 1)).hom
      ((N m).mkQ.comp (f m)) fun x hx => ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hmem m x hx
  choose g hg using hg
  let φ : K ⟶ model J N :=
    { f := fun n => ModuleCat.ofHom ((f n).prod
        (LinearMap.pi fun m : {m : ℤ // m + 1 = n} => g m.1 n m.2))
      comm' := fun i n hin => by
        have hin' : i + 1 = n := hin
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        refine term_ext J N ?_ fun m hm => ?_
        · exact (hzero i n hin' x).symm
        · have h : i = m := by omega
          subst h
          exact (dite_eq_left rfl).trans (hg i n hin' x).symm }
  refine ⟨φ, (CochainComplex.quasiIso_iff_exists φ).mpr fun i n l hi hl => ⟨?_, ?_⟩⟩
  · intro a ha b hb
    obtain rfl : l = n + 1 := hl.symm
    obtain rfl : i = n - 1 := by omega
    have h1 : f n a = 0 := (congrArg Prod.fst hb).symm
    rw [hf n ⟨a, ha⟩, LinearMap.comp_apply] at h1
    have h2 := hj n (h1.trans (map_zero _).symm)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
    exact h2
  · intro b hb
    obtain rfl : l = n + 1 := hl.symm
    have h1 : (N n).mkQ b.1 = 0 := by
      have h2 := congrFun (congrArg Prod.snd hb) ⟨n, rfl⟩
      exact ((dite_eq_left rfl).symm.trans h2)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hN n] at h1
    obtain ⟨a, ha⟩ := h1
    obtain ⟨a, rfl⟩ := (Coboundary K n).mkQ_surjective a
    obtain ⟨c, hc⟩ := (N i).mkQ_surjective (g i n hi a.1 - b.2 ⟨i, hi⟩)
    refine ⟨a.1, (c, 0), a.2, ?_⟩
    refine term_ext J N ?_ fun m hm => ?_
    · refine (hf n a).trans (ha.trans ?_)
      exact (add_zero b.1).symm
    · have h : i = m := by omega
      subst h
      have h3 : g i n hi a.1 = b.2 ⟨i, hi⟩ + (N i).mkQ c := by rw [hc]; abel
      exact h3.trans (congrArg (b.2 ⟨i, hi⟩ + ·) (model_d_snd J N hi (c, 0)).symm)

variable {K} {L : CochainComplex (ModuleCat.{u} R) ℤ}

/-- **Formality over a principal ideal domain.** Two complexes of modules over a principal ideal
domain with isomorphic cohomology modules are isomorphic in the derived category. -/
theorem nonempty_iso_of_equiv [IsDomain R] [IsPrincipalIdealRing R]
    [HasDerivedCategory (ModuleCat.{u} R)] (e : ∀ n, Coh K n ≃ₗ[R] Coh L n) :
    Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) := by
  choose J h1 h2 j hj hJ using fun n => exists_embedding (R := R) (Coh K n)
  obtain ⟨φ, hφ⟩ := exists_quasiIso_model K J hJ (fun n => LinearMap.range (j n)) j hj fun _ => rfl
  obtain ⟨ψ, hψ⟩ := exists_quasiIso_model L J hJ (fun n => LinearMap.range (j n))
    (fun n => (j n).comp (e n).symm.toLinearMap)
    (fun n => (hj n).comp (e n).symm.injective) fun n => by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have h3 : IsIso (DerivedCategory.Q.map φ) := inferInstance
  have h4 : IsIso (DerivedCategory.Q.map ψ) := inferInstance
  exact ⟨asIso (DerivedCategory.Q.map φ) ≪≫ (asIso (DerivedCategory.Q.map ψ)).symm⟩

end Comparison

end MathlibExt.CrystallineComparison.Internal.PrincipalIdealFormality

end
