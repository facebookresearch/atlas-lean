/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.RingTheory.DerivedAdicCompleteness

/-!
# Derived completeness from completeness modulo a regular element

An `A`-module `M`, placed in degree `0`, is derived complete at `f ∈ A` exactly when the map
`b ↦ (b n - f • b (n + 1))ₙ` on sequences in `M` is bijective.

If `A` is `p`-adically complete for a regular element `p` and `A ⧸ p A` is `I`-adically complete,
then `A` is derived complete for `(p) + I`.

If `A` is derived complete for an ideal, then so is its quotient by any finitely generated ideal.
-/

open CategoryTheory CategoryTheory.Abelian
open MathlibExt.RingTheory.DerivedAdicCompleteness

namespace DirectSummandAux.Internal.Telescope

universe u

variable {A : Type u} [CommRing A]

private noncomputable def diff (f : A) : (ℕ → A) →ₗ[A] (ℕ → A) :=
  LinearMap.pi fun n => LinearMap.proj n - f • LinearMap.proj (n + 1)

private theorem diff_apply (f : A) (x : ℕ → A) (n : ℕ) :
    diff f x n = x n - f * x (n + 1) := rfl

private theorem approximate (I : Ideal A) [IsAdicComplete I A] (f : A) (b : ℕ → A)
    (a : ℕ → ℕ → A) (ha : ∀ n i, a (n + 1) i - a n i ∈ I ^ n)
    (he : ∀ n i, diff f (a n) i - b i ∈ I ^ n) : ∃ x, diff f x = b := by
  have hc (i : ℕ) : ∀ {m n}, m ≤ n → a m i ≡ a n i [SMOD
      (I ^ m • ⊤ : Submodule A A)] := by
    intro m n h
    induction h with
    | refl => exact SModEq.refl _
    | @step n h ih =>
      apply ih.trans
      apply SModEq.symm
      apply SModEq.mono (Submodule.pow_smul_top_le I A h)
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      exact ha n i
  choose x hx using fun i => IsPrecomplete.prec (I := I) (M := A) inferInstance (hc i)
  refine ⟨x, funext fun i => (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_⟩
  have hh (j : ℕ) : a n j - x j ∈ I ^ n := by
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hx j n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  have h := (I ^ n).add_mem ((I ^ n).sub_mem (he n i) (hh i))
    ((I ^ n).mul_mem_left f (hh (i + 1)))
  convert h using 1
  simp only [diff_apply]
  ring

private theorem complete_diff (I : Ideal A) [IsAdicComplete I A] (f : A) (hf : f ∈ I) :
    Function.Bijective (diff f) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h (i : ℕ) : x i = f * x (i + 1) := sub_eq_zero.mp (congrFun hx i)
    have hh (n i : ℕ) : x i ∈ I ^ n := by
      induction n generalizing i with
      | zero => simp
      | succ n ih => rw [h i, pow_succ']; exact Ideal.mul_mem_mul hf (ih _)
    ext i
    apply IsHausdorff.haus' (I := I)
    intro n
    rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hh n i
  · intro b
    let a : ℕ → ℕ → A := Nat.rec 0 fun _ y i => b i + f * y (i + 1)
    have step (n i : ℕ) : a (n + 1) i = b i + f * a n (i + 1) := rfl
    have ha (n i : ℕ) : a (n + 1) i - a n i ∈ I ^ n := by
      induction n generalizing i with
      | zero => simp
      | succ n ih =>
        rw [step (n + 1) i, step n i, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
        exact Ideal.mul_mem_mul hf (ih _)
    refine approximate I f b a ha fun n i => ?_
    convert (I ^ n).neg_mem (ha n i) using 1
    rw [diff_apply, step]
    ring

private theorem lift_diff (p f : A) [IsAdicComplete (Ideal.span {p}) A]
    (hp : IsRegular p)
    (h : Function.Bijective (diff (Ideal.Quotient.mk (Ideal.span {p}) f))) :
    Function.Bijective (diff f) := by
  let I := Ideal.span {p}
  let q := Ideal.Quotient.mk I
  have hq (x : ℕ → A) : diff (q f) (q ∘ x) = q ∘ diff f x := by
    ext i
    simp only [Function.comp_apply, diff_apply, map_sub, map_mul]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hd (n : ℕ) (x : ℕ → A) (hx : diff f x = 0) (i : ℕ) : p ^ n ∣ x i := by
      induction n generalizing x with
      | zero => simp
      | succ n ih =>
        have he : q ∘ x = 0 := h.1 (by rw [hq, hx]; ext; simp)
        have hm (j : ℕ) : p ∣ x j := Ideal.mem_span_singleton.mp
          (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he j))
        choose y hy using hm
        have hy' : diff f y = 0 := by
          ext j
          apply hp.left.mul_left_eq_zero_iff.mp
          rw [diff_apply, mul_sub, mul_left_comm p f, ← hy, ← hy]
          exact congrFun hx j
        rw [hy i, pow_succ']
        exact mul_dvd_mul_left p (ih y hy')
    ext i
    apply IsHausdorff.haus' (I := I)
    intro n
    rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hd n _ hx i
  · have hl (y : ℕ → A) : ∃ x z : ℕ → A, ∀ i, y i - diff f x i = p * z i := by
      obtain ⟨v, hv⟩ := h.2 (q ∘ y)
      choose x hx using fun i => Ideal.Quotient.mk_surjective (v i)
      have eq : q ∘ x = v := funext hx
      have hz (i : ℕ) : p ∣ y i - diff f x i := by
        apply Ideal.mem_span_singleton.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, sub_eq_zero]
        exact congrFun (show q ∘ y = q ∘ diff f x by rw [← hq, eq, hv]) i
      choose z hz' using hz
      exact ⟨x, z, hz'⟩
    choose X Z hXZ using hl
    intro b
    let y : ℕ → ℕ → A := Nat.rec b fun _ z => Z z
    let a : ℕ → ℕ → A := Nat.rec 0 fun n x i => x i + p ^ n * X (y n) i
    have step (n i : ℕ) : a (n + 1) i = a n i + p ^ n * X (y n) i := rfl
    refine approximate I f b a (fun n i => ?_) (fun n i => ?_)
    · rw [step, add_sub_cancel_left, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    · have he (m : ℕ) : diff f (a m) i - b i = p ^ m * (-y m i) := by
        induction m with
        | zero => change diff f 0 i - b i = p ^ 0 * (-b i); simp
        | succ m ih =>
          have h := hXZ (y m) i
          rw [diff_apply] at ih h
          rw [diff_apply, step, step, pow_succ, show y (m + 1) = Z (y m) from rfl]
          linear_combination ih - p ^ m * h
      rw [he, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _

private noncomputable def rel (f : A) : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) :=
  LinearMap.id - f • Finsupp.lmapDomain A A Nat.succ

private noncomputable def ev (f : A) : (ℕ →₀ A) →ₗ[A] Localization.Away f :=
  Finsupp.linearCombination A fun n : ℕ => (IsLocalization.Away.invSelf f) ^ n

private theorem rel_single (f : A) (n : ℕ) (a : A) :
    rel f (Finsupp.single n a) = Finsupp.single n a - Finsupp.single (n + 1) (f * a) := by
  simp only [rel, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]

private theorem rel_inj (f : A) : Function.Injective (rel f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  ext i
  have he (n : ℕ) : x n = f * (Finsupp.mapDomain Nat.succ x) n := sub_eq_zero.mp (congrArg
    (fun y : ℕ →₀ A => y n) hx)
  induction i with
  | zero =>
    rw [he, Finsupp.mapDomain_of_notMem_range x 0 (by simp : 0 ∉ Set.range Nat.succ), mul_zero]
    rfl
  | succ i ih =>
    rw [he, Finsupp.mapDomain_apply_of_injective Nat.succ_injective x i, ih]
    simp

private theorem ev_single (f : A) (n : ℕ) (a : A) :
    ev f (Finsupp.single n a) = algebraMap A (Localization.Away f) a *
      IsLocalization.Away.invSelf f ^ n := by
  rw [ev, Finsupp.linearCombination_single, Algebra.smul_def]

private theorem ev_surj (f : A) : Function.Surjective (ev f) := by
  intro z
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f z
  refine ⟨Finsupp.single n a, ?_⟩
  rw [ev_single, ← ha, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private theorem rel_exact (f : A) : Function.Exact (rel f) (ev f) := by
  let D := LinearMap.range (rel f)
  let M := D.mkQ
  have step (n k : ℕ) (a : A) : M (Finsupp.single n a) =
      M (Finsupp.single (n + k) (f ^ k * a)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, Nat.add_succ, pow_succ', mul_assoc, ← sub_eq_zero, ← map_sub, ← rel_single]
      exact (Submodule.Quotient.mk_eq_zero D).mpr (LinearMap.mem_range_self _ _)
  have rep (x : ℕ →₀ A) : ∃ n a, M x = M (Finsupp.single n a) := by
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | single n a => exact ⟨n, a, rfl⟩
    | add x y hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨m, b, hb⟩ := hy
      refine ⟨n + m, f ^ m * a + f ^ n * b, ?_⟩
      rw [map_add, ha, hb, step n m a, step m n b, add_comm m n, Finsupp.single_add, map_add]
  have van (x : ℕ →₀ A) : ev f (rel f x) = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | single n a =>
      rw [rel_single, map_sub, ev_single, ev_single, map_mul, pow_succ', sub_eq_zero]
      have hh := IsLocalization.Away.mul_invSelf (S := Localization.Away f) f
      rw [mul_comm (algebraMap A (Localization.Away f) f), mul_assoc, ← mul_assoc
        (algebraMap A (Localization.Away f) f), hh, one_mul]
  intro x
  constructor
  · intro hx
    obtain ⟨n, a, ha⟩ := rep x
    have hmem : x - Finsupp.single n a ∈ D :=
      (Submodule.Quotient.mk_eq_zero D).mp (by change M _ = _; rw [map_sub, ha, sub_self])
    obtain ⟨y, hy⟩ := hmem
    have hzero := van y
    rw [hy, map_sub, hx, zero_sub, neg_eq_zero, ev_single] at hzero
    have h : algebraMap A (Localization.Away f) a = algebraMap A (Localization.Away f) 0 := by
      rw [map_zero]
      have hh := congrArg (fun z => (algebraMap A (Localization.Away f) f) ^ n * z) hzero
      rwa [mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one,
        mul_zero] at hh
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f)
      (Localization.Away f)).mp h
    change f ^ k * a = f ^ k * 0 at hk
    change x ∈ D
    apply (Submodule.Quotient.mk_eq_zero D).mp
    change M x = 0
    rw [ha, step n k a, hk, mul_zero, Finsupp.single_zero, map_zero]
  · rintro ⟨y, rfl⟩
    exact van y

private theorem bijective_congr {X Y : Type*} (E : X ≃ Y) (u : X → X) (v : Y → Y)
    (h : ∀ g, E (u g) = v (E g)) : Function.Bijective u ↔ Function.Bijective v := by
  rw [← Function.Bijective.of_comp_iff' E.bijective u, show E ∘ u = v ∘ E from funext h,
    Function.Bijective.of_comp_iff v E.bijective]

private theorem hom_bijective (f : A) (M : Type u) [AddCommGroup M] [Module A M] :
    Function.Bijective (LinearMap.lcomp A M (rel f)) ↔
      Function.Bijective (fun b : ℕ → M => fun i => b i - f • b (i + 1)) := by
  let L := (ℕ →₀ A) →ₗ[A] M
  let E (g : L) : ℕ → M := fun n => g (Finsupp.single n 1)
  have hi : Function.Injective E := by
    intro g k hg
    ext i
    exact congrFun hg i
  have hs : Function.Surjective E := by
    intro x
    refine ⟨Finsupp.linearCombination A x, funext fun i => ?_⟩
    exact (Finsupp.linearCombination_single A (v := x) 1 i).trans (one_smul A _)
  apply bijective_congr (Equiv.ofBijective E ⟨hi, hs⟩)
  intro g
  ext i
  change g (rel f (Finsupp.single i 1)) = g _ - f • g _
  rw [rel_single, map_sub, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]

private theorem ext_of_presentation {C : Type*} [Category C] [Abelian C] [HasExt C]
    (S : ShortComplex C) (hS : S.ShortExact) (Y : C) [Projective S.X₁] [Projective S.X₂]
    (hb : Function.Bijective (fun g : S.X₂ ⟶ Y => S.f ≫ g)) (n : ℕ) :
    Subsingleton (Ext S.X₃ Y n) := by
  match n with
  | 0 =>
    have := hS.epi_g
    apply Ext.homEquiv₀.subsingleton_congr.mpr
    constructor
    intro a b
    rw [← cancel_epi S.g]
    apply hb.1
    simp only [← Category.assoc, S.zero, Limits.zero_comp]
  | 1 =>
    rw [Ext.one_subsingleton_iff_of_projective Y S hS inferInstance]
    intro x
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    obtain ⟨k, rfl⟩ := hb.2 g
    exact ⟨Ext.mk₀ k, Ext.mk₀_comp_mk₀ _ _⟩
  | n + 2 =>
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS Y x
      (Ext.eq_zero_of_projective _) (n₀ := n + 1) (by omega)
    rw [← hy, Ext.eq_zero_of_projective y, Ext.comp_zero]

private theorem bijective_of_ext {C : Type*} [Category C] [Abelian C] [HasExt C]
    (S : ShortComplex C) (hS : S.ShortExact) (Y : C) [Projective S.X₂]
    (h : ∀ n : ℕ, Subsingleton (Ext S.X₃ Y n)) :
    Function.Bijective (fun g : S.X₂ ⟶ Y => S.f ≫ g) := by
  constructor
  · intro a b hab
    have := hS.epi_g
    have hz : S.f ≫ (a - b) = 0 := by rw [Preadditive.comp_sub, sub_eq_zero]; exact hab
    obtain ⟨l, hl⟩ := hS.exact.desc' _ hz
    have h₀ := Ext.homEquiv₀.subsingleton_congr.mp (h 0)
    rw [h₀.elim l 0, Limits.comp_zero] at hl
    exact sub_eq_zero.mp hl.symm
  · intro g
    have hs := (Ext.one_subsingleton_iff_of_projective Y S hS inferInstance).mp (h 1)
    obtain ⟨x, hx⟩ := hs (Ext.mk₀ g)
    obtain ⟨k, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    refine ⟨k, (Ext.mk₀_bijective _ _).injective ?_⟩
    exact (Ext.mk₀_comp_mk₀ _ _).symm.trans hx

private theorem ext_vanish (f : A) (M : Type u) [AddCommGroup M] [Module A M] :
    (∀ n : ℕ, Subsingleton (Ext (localizedModule A f) (ModuleCat.of A (ULift.{u + 1} M)) n)) ↔
      Function.Bijective (fun b : ℕ → M => fun i => b i - f • b (i + 1)) := by
  have hi := rel_inj f
  have hs := ev_surj f
  have he := rel_exact f
  let F := ℕ →₀ A
  let L := Localization.Away f
  let eF : ULift.{u + 1} F ≃ₗ[A] F := ULift.moduleEquiv
  let eM : ULift.{u + 1} M ≃ₗ[A] M := ULift.moduleEquiv
  let eL : ULift.{u + 1} L ≃ₗ[A] L := ULift.moduleEquiv
  let S := ModuleCat.shortComplexOfConj eF eF eL (rel f) (ev f) he.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplexOfConj_shortExact eF eF eL _ _ he hi hs
  let Y := ModuleCat.of A (ULift.{u + 1} M)
  have hP : Projective S.X₁ := ModuleCat.projective_of_free
    ((Finsupp.basisSingleOne (R := A) (ι := ℕ)).map eF.symm)
  have : Projective S.X₂ := hP
  let E : (S.X₂ ⟶ Y) ≃ (F →ₗ[A] M) := ModuleCat.homEquiv.trans (eF.arrowCongr eM).toEquiv
  have hE (g : S.X₂ ⟶ Y) : E (S.f ≫ g) = LinearMap.lcomp A M (rel f) (E g) := by
    ext x
    rfl
  rw [← hom_bijective, ← bijective_congr E (fun g => S.f ≫ g) _ hE]
  exact ⟨bijective_of_ext S hS Y, fun hb => ext_of_presentation S hS Y hb⟩

attribute [local instance] HasDerivedCategory.standard

private theorem shift_vanish (f : A) (Y : ModuleCat.{u + 1} A)
    (h : ∀ n : ℕ, Subsingleton (Ext (localizedModule A f) Y n)) :
    IsCompleteAt A ((DerivedCategory.singleFunctor _ 0).obj Y) f := by
  intro n g
  let C := ModuleCat.{u + 1} A
  let X := localizedModule A f
  by_cases hn : n ≤ 0
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn)
    let e := (shiftEquiv' (DerivedCategory C) n (k : ℤ) (by omega)).toAdjunction.homEquiv
      (localizationObject A f) ((DerivedCategory.singleFunctor _ 0).obj Y)
    apply e.injective
    have hs := h k
    exact (Equiv.subsingleton_congr (Ext.homEquiv (X := X) (Y := Y) (n := k))).mp hs |>.elim _ _
  · let U := (CochainComplex.singleFunctor C 0).obj X
    let V := (CochainComplex.singleFunctor C 0).obj Y
    have : (U⟦n⟧).IsStrictlyLE (-n) := CochainComplex.isStrictlyLE_shift U 0 n _ (by omega)
    change (g : (DerivedCategory.Q.obj U)⟦n⟧ ⟶ DerivedCategory.Q.obj V) = 0
    rw [← cancel_epi ((DerivedCategory.Q.commShiftIso n).hom.app U)]
    exact (DerivedCategory.subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE
      (U⟦n⟧) V (-n) 0 (by omega)).elim _ _

/-- Derived completeness at `f` means that `b ↦ (b i - f • b (i + 1))` is bijective. -/
public theorem completeAt_iff_bijective (f : A) (M : Type u) [AddCommGroup M] [Module A M] :
    IsCompleteAt A ((DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).obj
      (ModuleCat.of A (ULift.{u + 1} M))) f ↔
      Function.Bijective (fun b : ℕ → M => fun i => b i - f • b (i + 1)) := by
  rw [← ext_vanish]
  refine ⟨fun h k => ?_, shift_vanish f _⟩
  let C := ModuleCat.{u + 1} A
  let X := localizedModule A f
  let Y := ModuleCat.of A (ULift.{u + 1} M)
  let e := (shiftEquiv' (DerivedCategory C) (-(k : ℤ)) (k : ℤ) (by omega)).toAdjunction.homEquiv
    (localizationObject A f) ((DerivedCategory.singleFunctor _ 0).obj Y)
  apply (Ext.homEquiv (X := X) (Y := Y) (n := k)).subsingleton_congr.mpr
  apply e.subsingleton_congr.mp
  exact (isCompleteAt_iff_subsingleton A _ f).mp h _

/-- Completeness for regular `p` and for `I` modulo `p` gives derived completeness for `(p) + I`. -/
public theorem complete_of_mod (p : A) [IsAdicComplete (Ideal.span {p}) A] (I : Ideal A)
    (hc : IsAdicComplete (I.map (Ideal.Quotient.mk (Ideal.span {p}))) (A ⧸ Ideal.span {p}))
    (hreg : IsRegular p) : IsCompleteRing A (Ideal.span {p} ⊔ I) := by
  intro f hf
  let q := Ideal.Quotient.mk (Ideal.span {p})
  have hq : q f ∈ I.map q := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add, show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    exact Ideal.mem_map_of_mem _ hb
  have hd := lift_diff p f hreg (complete_diff (I.map q) (q f) hq)
  exact (completeAt_iff_bijective f A).mpr hd

private theorem solve_in_ideal (f : A) (hs : Function.Surjective (diff f))
    (I : Ideal A) (hI : I.FG) (a : ℕ → A) (ha : ∀ n, a n ∈ I) :
    ∃ b : ℕ → A, (∀ n, b n ∈ I) ∧ diff f b = a := by
  induction I, hI using Submodule.fg_induction generalizing a with
  | singleton x =>
    choose v hv using fun i => Ideal.mem_span_singleton.mp (ha i)
    obtain ⟨w, hw⟩ := hs v
    refine ⟨x • w, fun n => Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩
    rw [map_smul, hw]
    exact funext fun i => (hv i).symm
  | sup I J _ _ hi hj =>
    choose x hx y hy he using fun n => Submodule.mem_sup.mp (ha n)
    obtain ⟨v, hv, hv'⟩ := hi x hx
    obtain ⟨w, hw, hw'⟩ := hj y hy
    refine ⟨v + w, fun n => Submodule.mem_sup.mpr ⟨_, hv n, _, hw n, rfl⟩, ?_⟩
    rw [map_add, hv', hw']
    exact funext he

/-- The quotient by a finitely generated ideal stays derived complete. -/
public theorem complete_quotient (J I : Ideal A) (hI : I.FG) (hc : IsCompleteRing A J) :
    IsComplete A J ((DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).obj
      (ModuleCat.of A (ULift.{u + 1} (A ⧸ I)))) := by
  intro f hf
  have h : Function.Bijective (diff f) := (completeAt_iff_bijective f A).mp (hc f hf)
  let q := Ideal.Quotient.mk I
  have hq (x : ℕ → A) : diff (q f) (q ∘ x) = q ∘ diff f x := by
    ext i
    simp only [Function.comp_apply, diff_apply, map_sub, map_mul]
  apply (completeAt_iff_bijective f (A ⧸ I)).mpr
  change Function.Bijective (diff (q f))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    choose x hx using fun n => Ideal.Quotient.mk_surjective (a n)
    have he : q ∘ x = a := funext hx
    have hz : q ∘ diff f x = 0 := by rw [← hq, he, ha]
    obtain ⟨b, hb, hb'⟩ := solve_in_ideal f h.2 I hI (diff f x)
      (fun i => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz i))
    rw [← he, ← h.1 hb']
    exact funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hb i)
  · intro a
    choose x hx using fun n => Ideal.Quotient.mk_surjective (a n)
    obtain ⟨b, hb⟩ := h.2 x
    exact ⟨q ∘ b, by rw [hq, hb]; exact funext hx⟩

end DirectSummandAux.Internal.Telescope
