/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PrismaticBreuilKisinSeeds
import MathlibExt.AlgebraicGeometry.GeneralPrismaticComparisonIdealBaseChange
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# The classical Breuil–Kisin seed of a perfect prism with $p$-torsion-free reduction

The seed has the prescribed divided transition maps, inverse limit and residue maps
of `PrismaticBreuilKisinSeeds.ClassicalSeed`.
-/

noncomputable section

open CategoryTheory MathlibExt.RingTheory MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.PrismaticBreuilKisinSeeds

namespace MathlibExt.AlgebraicGeometry.PrismaticBreuilKisinSeeds

open GeneralPrismaticComparison

variable {p : ℕ} [Fact p.Prime] {P : Prism.{0} p}

private lemma regular_generator {A : Type} [CommRing A] {d : A}
    (h : IsCartierIdeal (Ideal.span {d})) : IsLeftRegular d := by
  refine isLeftRegular_of_non_zero_divisor d fun x hx ↦ eq_zero_of_localization x ?_
  intro m hm
  obtain ⟨s, hs, a, ha, he⟩ := h ⟨m, inferInstance⟩
  let f := algebraMap A (Localization.Away s)
  rw [Ideal.map_span, Set.image_singleton] at he
  have hmem : a ∈ Ideal.span {f d} := he.symm ▸ Ideal.subset_span (Set.mem_singleton a)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hfx : f x = 0 := by
    apply ha.left
    change a * f x = a * 0
    rw [← hc, mul_assoc, ← map_mul, hx, map_zero, mul_zero, mul_zero]
  have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s).mpr hs
  rw [← IsLocalization.Away.lift_eq (S := Localization.Away s) s hu x, hfx, map_zero]

-- The inverse image in P of the residues of δ(I).
private def deltaImage (P : Prism.{0} p)
    (hPerfect : Function.Bijective (DeltaRing.frobenius p P.ring)) : Ideal P.ring where
  carrier := {x | ∃ d ∈ P.ideal,
    Ideal.Quotient.mk P.ideal (DeltaRing.delta p d) = Ideal.Quotient.mk P.ideal x}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    refine ⟨a + b, add_mem ha hb, ?_⟩
    rw [DeltaRing.delta_add, map_add, map_add, DeltaRing.map_addCorrection,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, DeltaRing.addCorrection_zero_left, add_zero, hax,
      hby, map_add]
  smul_mem' r x := by
    rintro ⟨a, ha, hax⟩
    obtain ⟨s, rfl⟩ := hPerfect.surjective r
    refine ⟨s * a, P.ideal.mul_mem_left _ ha, ?_⟩
    simp only [smul_eq_mul, DeltaRing.delta_mul, DeltaRing.frobenius_apply, map_mul, map_add,
      map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_pow (Fact.out : p.Prime).ne_zero,
      zero_mul, add_zero, hax, add_mul]

/-- For a prime $p$, if Frobenius on a bounded prism $(P,I)$ is bijective, then $I$ has a
regular generator $d$ with $\delta(d)$ a unit. -/
public theorem exists_distinguished_generator (P : Prism.{0} p)
    (hPerfect : Function.Bijective (DeltaRing.frobenius p P.ring)) :
    ∃ d : P.ring, P.ideal = Ideal.span {d} ∧ IsLeftRegular d ∧ IsUnit (DeltaRing.delta p d) := by
  have hj := complete_le_jacobson _ _ P.complete
  have him : deltaImage P hPerfect = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have h : completionIdeal p P.ideal ≤ m := hj.trans (Ring.jacobson_le_of_isMaximal m)
    have hp : (p : P.ring) ∈ m :=
      h (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨d, hd, hδ⟩ := exists_delta_notMem p _ _ m hm.ne_top hp (le_sup_right.trans h) P.p_mem
    exact hδ (hle ⟨d, hd, rfl⟩)
  obtain ⟨d, hd, he⟩ := (Ideal.eq_top_iff_one _).mp him
  have hu : IsUnit (DeltaRing.delta p d) :=
    Ideal.isUnit_of_sub_one_mem_jacobson _ (hj (Submodule.mem_sup_right (Ideal.Quotient.eq.mp he)))
  let K := Ideal.span {d}
  have hk : K ≤ P.ideal := Ideal.span_le.mpr (by simpa using hd)
  have hdK : d ∈ K := Ideal.subset_span (Set.mem_singleton d)
  have he : K = P.ideal := by
    apply rigidity_from_jacobson p _ _ _ hk P.cartier hj
    apply (Ideal.mul_unit_mem_iff_mem _ hu).mp
    rw [← DeltaRing.frobenius_sub_pow]
    exact sub_mem (Submodule.mem_sup_right (Ideal.mem_map_of_mem _ hdK))
      (Submodule.mem_sup_left (K.pow_mem_of_mem hdK _ (Fact.out : p.Prime).pos))
  exact ⟨d, he.symm, regular_generator (show IsCartierIdeal K by rw [he]; exact P.cartier), hu⟩

section Telescope

open Polynomial DerivedAdicCompleteness CategoryTheory.Pretriangulated

attribute [local instance] HasDerivedCategory.standard

variable {A : Type} [CommRing A]

private lemma precomp_bijective {x : A} (h : IsCompleteAt A (ringObject A) x)
    {M : ModuleCat.{1} A} (f : M ⟶ M) (g : M ⟶ localizedModule A x) (w : f ≫ g = 0)
    (hs : (ShortComplex.mk f g w).ShortExact) :
    Function.Bijective (fun k : M ⟶ ModuleCat.of A (ULift.{1} A) ↦ f ≫ k) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{1} A) 0
  let T := hs.singleTriangle
  have hT := hs.singleTriangle_distinguished
  constructor
  · intro k l hkl
    have he : T.mor₁ ≫ F.map (k - l) = 0 := by
      change F.map f ≫ F.map (k - l) = 0
      rw [← F.map_comp, Preadditive.comp_sub, show f ≫ k = f ≫ l from hkl, sub_self, F.map_zero]
    obtain ⟨u, hu⟩ := T.yoneda_exact₂ hT _ he
    have hz : u = 0 := by
      rw [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app T.obj₃), Limits.comp_zero]
      exact h 0 _
    apply sub_eq_zero.mp
    apply F.map_injective
    rw [hu, hz, Limits.comp_zero, F.map_zero]
  · intro k
    obtain ⟨u, hu⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T hT) (F.map k) (h (-1) _)
    obtain ⟨l, hl⟩ := F.map_surjective (X := M) (Y := ModuleCat.of A (ULift.{1} A)) u
    refine ⟨l, F.map_injective ?_⟩
    change F.map (f ≫ l) = F.map k
    rw [F.map_comp, hl]
    exact hu.symm

private lemma telescope_injective (x : A) : IsLeftRegular (C x * X - 1) := by
  apply isLeftRegular_of_non_zero_divisor
  intro q hq
  have he : C x * (X * q) = q := by
    rw [sub_mul, one_mul, mul_assoc] at hq
    exact sub_eq_zero.mp hq
  ext n
  induction n with
  | zero => simpa using (congrArg (fun r : A[X] ↦ r.coeff 0) he).symm
  | succ n ih =>
    simpa only [coeff_C_mul, coeff_X_mul, ih, coeff_zero, mul_zero] using
      (congrArg (fun r : A[X] ↦ r.coeff (n + 1)) he).symm

-- The difference operator dual to multiplication by xX - 1 on A[X], up to sign.
public theorem telescope (x : A) (h : IsCompleteAt A (ringObject A) x) :
    Function.Bijective (fun z : ℕ → A ↦ fun n ↦ z n - x * z (n + 1)) := by
  let M := ModuleCat.of A (ULift.{1} A[X])
  let N := ModuleCat.of A (ULift.{1} A)
  let e : ULift.{1} A[X] ≃ₗ[A] A[X] := ULift.moduleEquiv
  let u : ULift.{1} A ≃ₗ[A] A := ULift.moduleEquiv
  let v : ULift.{1} (Localization.Away x) ≃ₗ[A] Localization.Away x := ULift.moduleEquiv
  let r := C x * X - 1
  let L := (Localization.awayEquivAdjoin x).symm
  let f : M ⟶ M := ModuleCat.ofHom (e.symm.toLinearMap.comp ((LinearMap.mulLeft A r).comp
    e.toLinearMap))
  let g : M ⟶ localizedModule A x := ModuleCat.ofHom (v.symm.toLinearMap.comp
    (L.toLinearMap.comp ((AdjoinRoot.mkₐ r).toLinearMap.comp e.toLinearMap)))
  have hg (y : M) : g.hom y = 0 ↔ ∃ z : M, f.hom z = y := by
    change v.symm (L (AdjoinRoot.mk r (e y))) = 0 ↔ ∃ z : M, e.symm (r * e z) = y
    rw [map_eq_zero_iff _ v.symm.injective, map_eq_zero_iff _ L.injective, AdjoinRoot.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨e.symm a, by rw [e.apply_symm_apply, ← ha, e.symm_apply_apply]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨e z, e.apply_symm_apply _⟩
  have w : f ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext fun y ↦ (hg _).mpr ⟨y, rfl⟩)
  have hs : (ShortComplex.mk f g w).ShortExact := by
    have : Mono f := (ModuleCat.mono_iff_injective f).mpr fun _ _ hy ↦
      e.injective (telescope_injective x (e.symm.injective hy))
    have : Epi g := (ModuleCat.epi_iff_surjective g).mpr
      (v.symm.surjective.comp (L.surjective.comp (AdjoinRoot.mk_surjective.comp e.surjective)))
    exact { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hg }
  let B := (basisMonomials A).map e.symm
  let coord : (M ⟶ N) → ℕ → A := fun k n ↦ u (k.hom (B n))
  have hc : Function.Bijective coord := by
    constructor
    · intro k l hkl
      exact ModuleCat.hom_ext (B.ext fun n ↦ u.injective (congrFun hkl n))
    · intro z
      refine ⟨ModuleCat.ofHom (B.constr A (fun n ↦ u.symm (z n))), funext fun n ↦ ?_⟩
      change u (B.constr A (fun n ↦ u.symm (z n)) (B n)) = z n
      rw [Module.Basis.constr_basis, u.apply_symm_apply]
  have he (k : M ⟶ N) : (fun n ↦ coord k n - x * coord k (n + 1)) = -coord (f ≫ k) := by
    funext n
    have hf : f.hom (B n) = x • B (n + 1) - B n := by
      apply e.injective
      change e (e.symm (r * e (B n))) = _
      simp [B, r, e, coe_basisMonomials, monomial_one_right_eq_X_pow, sub_mul, mul_assoc,
        ← pow_succ', smul_eq_C_mul]
    change u (k.hom (B n)) - x * u (k.hom (B (n + 1))) = -u (k.hom (f.hom (B n)))
    rw [hf, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, neg_sub]
  rw [← Function.Bijective.of_comp_iff _ hc]
  change Function.Bijective (fun k n ↦ coord k n - x * coord k (n + 1))
  rw [funext he]
  exact (Equiv.neg (ℕ → A)).bijective.comp (hc.comp (precomp_bijective h f g w hs))

private lemma geometric (d : A) (h : IsCompleteAt A (ringObject A) d)
    (T : Module.End A (ℕ → A)) : Function.Bijective (fun z ↦ z - d • T z) := by
  have hs : Function.Bijective (fun z : ℕ → ℕ → A ↦ fun k ↦ z k - d • z (k + 1)) := by
    constructor
    · intro z w he
      exact funext fun k ↦ funext fun n ↦ congrFun ((telescope d h).injective
        (a₁ := fun i ↦ z i n) (a₂ := fun i ↦ w i n)
        (funext fun i ↦ congrFun (congrFun he i) n)) k
    · intro a
      choose z hz using fun n ↦ (telescope d h).surjective (fun i ↦ a i n)
      exact ⟨fun i n ↦ z n i, funext fun i ↦ funext fun n ↦ congrFun (hz n) i⟩
  let orbit (a : ℕ → A) (k : ℕ) := (T ^ k) a
  have step (a : ℕ → A) (k : ℕ) : orbit a (k + 1) = T (orbit a k) := by
    simp only [orbit, pow_succ', mul_apply_eq_comp]
  constructor
  · intro a b he
    have ho : orbit a = orbit b := by
      apply hs.injective
      funext k
      have hk := congrArg (T ^ k) he
      dsimp only at hk ⊢
      rw [map_sub, map_sub, map_smul, map_smul] at hk
      simpa only [orbit, pow_succ, mul_apply_eq_comp] using hk
    simpa [orbit] using congrFun ho 0
  · intro a
    obtain ⟨z, hz⟩ := hs.surjective (orbit a)
    have he : (fun k ↦ z (k + 1)) = fun k ↦ T (z k) := by
      apply hs.injective
      funext k
      change z (k + 1) - d • z (k + 1 + 1) = T (z k) - d • T (z (k + 1))
      rw [← map_smul, ← map_sub, show z k - d • z (k + 1) = orbit a k from congrFun hz k,
        ← step]
      exact congrFun hz (k + 1)
    refine ⟨z 0, ?_⟩
    have h0 : z 0 - d • z 1 = orbit a 0 := congrFun hz 0
    rw [show z 1 = T (z 0) from congrFun he 0] at h0
    simpa [orbit] using h0

private def weightedShift (c : ℕ → A) : Module.End A (ℕ → A) where
  toFun z n := c n * z (n + 1)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

private lemma variable_telescope {d t : A} (hd : IsCompleteAt A (ringObject A) d)
    (ht : IsCompleteAt A (ringObject A) t) (b : ℕ → A) (hb : ∀ n, d ∣ b n - t) :
    Function.Bijective (fun z : ℕ → A ↦ fun n ↦ z n - b n * z (n + 1)) := by
  choose c hc using hb
  let e := LinearEquiv.ofBijective (LinearMap.id - weightedShift (fun _ ↦ t)) (telescope t ht)
  let T := e.symm.toLinearMap.comp (weightedShift c)
  have he : (fun z : ℕ → A ↦ fun n ↦ z n - b n * z (n + 1)) =
      e ∘ (fun z ↦ z - d • T z) := by
    funext z n
    rw [Function.comp_apply, map_sub, map_smul, show T z = e.symm (weightedShift c z) from rfl,
      e.apply_symm_apply]
    change z n - b n * z (n + 1) = z n - t * z (n + 1) - d * (c n * z (n + 1))
    rw [← mul_assoc, ← hc, sub_mul]
    abel
  rw [he]
  exact e.bijective.comp (geometric d hd T)

end Telescope

private structure Parameters (P : Prism.{0} p) where
  perfect : Function.Bijective (DeltaRing.frobenius p P.ring)
  torsion : IsLeftRegular (p : P.Residue)
  d : P.ring
  ideal : P.ideal = Ideal.span {d}
  regular : IsLeftRegular d
  distinguished : IsUnit (DeltaRing.delta p d)

namespace Parameters

variable (D : Parameters P)

private def prefixIdeal (p : ℕ) [Fact p.Prime] (P : Prism.{0} p) : ℕ → Ideal P.ring
  | 0 => ⊤
  | n + 1 => periodIdeal p P n

private lemma prefix_step (n : ℕ) : prefixIdeal p P (n + 1) =
    prefixIdeal p P n * P.ideal.map (phiPower p P (n + 1)) := by
  cases n with
  | zero => simp [prefixIdeal, periodIdeal]
  | succ n => rfl

private lemma phi_succ (n : ℕ) (a : P.ring) :
    phiPower p P (n + 1) a = phiPower p P n (DeltaRing.frobenius p P.ring a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (DeltaRing.frobenius p P.ring) ih

private lemma unit_add {A : Type} [CommRing A] {u x : A} (hu : IsUnit u)
    (hx : x ∈ Ring.jacobson A) : IsUnit (u + x) := by
  obtain ⟨a, rfl⟩ := hu
  have h := a.isUnit.mul (Ring.mem_jacobson_iff.mp hx ↑a⁻¹)
  rw [mul_add, mul_one, mul_left_comm, Units.mul_inv, mul_one, add_comm] at h
  exact h

private lemma normalized_aux (n : ℕ) :
    ∃ u : P.ringˣ, phiPower p P (n + 1) D.d - (p : P.ring) * (u : P.ring) ∈
      P.ideal * prefixIdeal p P n := by
  have hd : D.d ∈ P.ideal := D.ideal.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hp := (Fact.out : p.Prime)
  induction n with
  | zero =>
    refine ⟨D.distinguished.unit, ?_⟩
    rw [phi_succ, phiPower, RingHom.id_apply, DeltaRing.frobenius_apply, IsUnit.unit_spec,
      add_sub_cancel_right, prefixIdeal, Ideal.mul_top]
    exact P.ideal.pow_mem_of_mem hd p hp.pos
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    let x := phiPower p P (n + 1) D.d
    let a := phiPower p P (n + 1) (DeltaRing.delta p D.d)
    have hx : x ∈ Ring.jacobson P.ring := by
      apply complete_le_jacobson _ _ P.complete
      have hm : x - p * (u : P.ring) ∈ P.ideal := Ideal.mul_le_left hu
      exact Submodule.mem_sup.mpr ⟨p * (u : P.ring),
        Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), _, hm, add_sub_cancel _ _⟩
    have hv : IsUnit (a + x * (x ^ (p - 2) * (u : P.ring))) := unit_add
      (D.distinguished.map (phiPower p P (n + 1))) ((Ring.jacobson _).mul_mem_right _ hx)
    refine ⟨hv.unit, ?_⟩
    rw [phi_succ, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast,
      IsUnit.unit_spec, prefix_step, ← mul_assoc]
    have hpow : x ^ p = x ^ (p - 2) * x * x := by
      rw [← pow_succ, ← pow_succ, show p - 2 + 1 + 1 = p by have := hp.two_le; omega]
    change x ^ p + p * a - p * (a + x * (x ^ (p - 2) * (u : P.ring))) ∈ _
    rw [hpow, show x ^ (p - 2) * x * x + p * a - p * (a + x * (x ^ (p - 2) * (u : P.ring))) =
      x ^ (p - 2) * ((x - p * (u : P.ring)) * x) by ring]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hu (Ideal.mem_map_of_mem _ hd))

-- A generator of φ^(n+1)(I) congruent to p modulo I times the preceding factors.
private def factor (n : ℕ) : P.ring :=
  ((D.normalized_aux n).choose⁻¹).val * phiPower p P (n + 1) D.d

private lemma factor_sub (n : ℕ) : D.factor n - (p : P.ring) ∈ P.ideal * prefixIdeal p P n := by
  let u := (D.normalized_aux n).choose
  have h := (P.ideal * prefixIdeal p P n).mul_mem_left (↑u⁻¹) (D.normalized_aux n).choose_spec
  rw [mul_sub, mul_left_comm (↑u⁻¹) (p : P.ring), show (↑u⁻¹ : P.ring) * u = 1 from u.inv_mul,
    mul_one] at h
  exact h

private lemma factor_span (n : ℕ) : Ideal.span {D.factor n} =
    P.ideal.map (phiPower p P (n + 1)) := by
  rw [factor, Ideal.span_singleton_mul_left_unit (Units.isUnit _), D.ideal, Ideal.map_span,
    Set.image_singleton]

include D in
private lemma phi_bijective (n : ℕ) : Function.Bijective (phiPower p P n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ n ih => exact D.perfect.comp ih

private lemma factor_regular (n : ℕ) : IsLeftRegular (D.factor n) := by
  apply (Units.isRegular _).left.mul
  have hφ := D.phi_bijective (n + 1)
  intro x y h
  obtain ⟨x, rfl⟩ := hφ.surjective x
  obtain ⟨y, rfl⟩ := hφ.surjective y
  dsimp only at h
  rw [← map_mul, ← map_mul] at h
  rw [D.regular (hφ.injective h)]

private lemma factor_sat (n : ℕ) (x : P.ring) (h : D.factor n ∣ (p : P.ring) * x) :
    D.factor n ∣ x := by
  rw [← Ideal.mem_span_singleton, D.factor_span] at h ⊢
  let f := phiPower p P (n + 1)
  have hf := D.phi_bijective (n + 1)
  obtain ⟨y, rfl⟩ := hf.surjective x
  obtain ⟨z, hz, he⟩ := (Ideal.mem_map_iff_of_surjective _ hf.surjective).mp h
  rw [← map_natCast f p, ← map_mul] at he
  rw [hf.injective he] at hz
  apply Ideal.mem_map_of_mem
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hz ⊢
  rw [map_mul, map_natCast] at hz
  exact D.torsion (hz.trans (mul_zero _).symm)

private def product : ℕ → P.ring
  | 0 => D.factor 0
  | n + 1 => product n * D.factor (n + 1)

private lemma product_span (n : ℕ) : periodIdeal p P n = Ideal.span {D.product n} := by
  induction n with
  | zero => exact (D.factor_span 0).symm
  | succ n ih =>
    rw [periodIdeal, product, ih, ← D.factor_span (n + 1), Ideal.span_singleton_mul_span_singleton]

private lemma product_regular (n : ℕ) : IsLeftRegular (D.product n) := by
  induction n with
  | zero => exact D.factor_regular 0
  | succ n ih => exact ih.mul (D.factor_regular _)

private lemma product_sat (n : ℕ) (x : P.ring) (h : D.product n ∣ (p : P.ring) * x) :
    D.product n ∣ x := by
  induction n generalizing x with
  | zero => exact D.factor_sat 0 x h
  | succ n ih =>
    rw [product] at h ⊢
    obtain ⟨a, rfl⟩ := ih x (dvd_trans (dvd_mul_right _ _) h)
    obtain ⟨b, hb⟩ := h
    rw [mul_left_comm, mul_assoc] at hb
    exact mul_dvd_mul_left _ (D.factor_sat _ _ ⟨b, D.product_regular n hb⟩)

private lemma product_residue (n : ℕ) :
    Ideal.Quotient.mk P.ideal (D.product n) = (p : P.Residue) ^ (n + 1) := by
  have hf (i : ℕ) : Ideal.Quotient.mk P.ideal (D.factor i) = (p : P.Residue) := by
    rw [← map_natCast (Ideal.Quotient.mk P.ideal) p, Ideal.Quotient.eq]
    exact Ideal.mul_le_left (D.factor_sub i)
  induction n with
  | zero => simpa [product] using hf 0
  | succ n ih => rw [product, map_mul, ih, hf, pow_succ _ (n + 1)]

private lemma product_mem (n : ℕ) : D.product n ∈ periodIdeal p P n := by
  rw [D.product_span]
  exact Ideal.subset_span (Set.mem_singleton _)

-- Scalar coordinates of a conormal vector, with kernel exactly the period ideal.
private def scalar (n : ℕ) : P.ring →ₗ[P.ring] (periodIdeal p P n).Cotangent :=
  LinearMap.toSpanSingleton _ _ ((periodIdeal p P n).toCotangent ⟨D.product n, D.product_mem n⟩)

private lemma scalar_apply (n : ℕ) (a : P.ring) : D.scalar n a =
    (periodIdeal p P n).toCotangent ⟨a * D.product n, Ideal.mul_mem_left _ a (D.product_mem n)⟩ :=
  (map_smul (periodIdeal p P n).toCotangent a ⟨D.product n, D.product_mem n⟩).symm

private lemma product_decomp {n : ℕ} (x : periodIdeal p P n) : ∃ a, a * D.product n = x.val := by
  exact Ideal.mem_span_singleton'.mp ((D.product_span n).le x.property)

private lemma scalar_surjective (n : ℕ) : Function.Surjective (D.scalar n) := by
  intro x
  obtain ⟨y, rfl⟩ := (periodIdeal p P n).toCotangent_surjective x
  obtain ⟨a, ha⟩ := D.product_decomp y
  exact ⟨a, (D.scalar_apply _ _).trans (congrArg _ (Subtype.ext ha))⟩

private lemma scalar_zero (n : ℕ) (a : P.ring) : D.scalar n a = 0 ↔ D.product n ∣ a := by
  rw [D.scalar_apply, Ideal.toCotangent_eq_zero]
  change a * D.product n ∈ periodIdeal p P n ^ 2 ↔ _
  rw [D.product_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq, mul_comm a]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, D.product_regular n (hc.trans (mul_assoc _ _ _))⟩,
    fun h ↦ mul_dvd_mul_left _ h⟩

private def transition (n : ℕ) :
    (periodIdeal p P (n + 1)).Cotangent →ₗ[P.ring] (periodIdeal p P n).Cotangent :=
  LinearMap.liftOfSurjective (D.scalar_surjective (n + 1)) ⟨D.scalar n, by
    intro a ha
    rw [LinearMap.mem_ker, D.scalar_zero, product] at ha
    exact (D.scalar_zero n a).mpr (dvd_trans (dvd_mul_right _ _) ha)⟩

private lemma transition_scalar (n : ℕ) (a : P.ring) :
    D.transition n (D.scalar (n + 1) a) = D.scalar n a := by
  unfold transition
  apply LinearMap.equivOfSurjective_apply

private def tower : DividedConormalTower p P where
  transition := D.transition
  normalization n x := by
    obtain ⟨a, rfl⟩ := D.scalar_surjective _ x
    have he : ordinaryTransition p P n (D.scalar (n + 1) a) =
        D.scalar n (D.factor (n + 1) * a) := by
      rw [D.scalar_apply, D.scalar_apply]
      refine (Ideal.mapCotangent_toCotangent (periodIdeal p P (n + 1)) (periodIdeal p P n)
        (AlgHom.id P.ring P.ring) (periodIdeal_step_le p P n) _).trans ?_
      refine congrArg _ (Subtype.ext ?_)
      change a * D.product (n + 1) = D.factor (n + 1) * a * D.product n
      rw [product]; ring
    rw [D.transition_scalar, he, ← map_smul, smul_eq_mul, eq_comm, ← sub_eq_zero, ← map_sub,
      D.scalar_zero, ← sub_mul]
    apply dvd_mul_of_dvd_left
    rw [← Ideal.mem_span_singleton, ← D.product_span]
    exact Ideal.mul_le_right (D.factor_sub (n + 1))
  p_regular n := by
    intro x y he
    obtain ⟨a, rfl⟩ := D.scalar_surjective _ x
    obtain ⟨b, rfl⟩ := D.scalar_surjective _ y
    dsimp only at he
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, ← sub_eq_zero, ← map_sub,
      D.scalar_zero, ← mul_sub] at he
    rw [← sub_eq_zero, ← map_sub, D.scalar_zero]
    exact D.product_sat _ _ he

private def frame : P.ring →ₗ[P.ring] D.tower.SeedModule :=
  (LinearMap.pi D.scalar).codRestrict D.tower.compatible (fun a n ↦ D.transition_scalar n a)

private lemma diff_bijective : Function.Bijective (fun z : ℕ → P.ring ↦
    fun n ↦ z n - D.factor (n + 1) * z (n + 1)) := by
  have hd : D.d ∈ P.ideal := D.ideal.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hp : (p : P.ring) ∈ Ideal.span {(p : P.ring)} := Ideal.subset_span (Set.mem_singleton _)
  apply variable_telescope (P.complete _ (Submodule.mem_sup_right hd))
    (P.complete _ (Submodule.mem_sup_left hp))
  intro n
  rw [← Ideal.mem_span_singleton, ← D.ideal]
  exact Ideal.mul_le_left (D.factor_sub _)

private lemma frame_bijective : Function.Bijective D.frame := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have h (n : ℕ) : D.product n ∣ a := (D.scalar_zero _ _).mp
      (congrArg (fun x : D.tower.SeedModule ↦ x.val n) ha)
    choose z hz using h
    have he : z = 0 := by
      apply D.diff_bijective.injective
      funext n
      have hn := (hz n).symm.trans (hz (n + 1))
      rw [product, mul_assoc] at hn
      simp only [Pi.zero_apply, mul_zero, sub_zero, sub_eq_zero, D.product_regular n hn]
    simpa [he] using hz 0
  · intro x
    choose a ha using fun n ↦ D.scalar_surjective n (x.val n)
    have h (n : ℕ) : D.product n ∣ a n - a (n + 1) := by
      rw [← D.scalar_zero, map_sub, sub_eq_zero, ha, ← D.transition_scalar, ha]
      exact (x.property n).symm
    choose t ht using h
    obtain ⟨z, hz⟩ := D.diff_bijective.surjective t
    let r (n : ℕ) := a n - D.product n * z n
    have hr (n : ℕ) : r 0 = r n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [ih]
        have hn := ht n
        rw [← show z n - D.factor (n + 1) * z (n + 1) = t n from congrFun hz n] at hn
        dsimp only [r]
        rw [product]
        linear_combination hn
    refine ⟨r 0, Subtype.ext (funext fun n ↦ ?_)⟩
    change D.scalar n (r 0) = x.val n
    rw [hr n, ← ha, ← sub_eq_zero, ← map_sub, D.scalar_zero]
    simp [r]

private def equiv : P.ring ≃ₗ[P.ring] D.tower.SeedModule :=
  LinearEquiv.ofBijective D.frame D.frame_bijective

open DividedConormalTower

private abbrev modulus (p : ℕ) [Fact p.Prime] (P : Prism.{0} p) (n : ℕ) : Ideal P.Residue :=
  residueIdeal (p := p) (P := P) ^ (n + 1)

private def coefficient (n : ℕ) : (periodIdeal p P n).Cotangent →ₗ[P.ring]
    (P.Residue ⧸ modulus p P n) :=
  LinearMap.liftOfSurjective (D.scalar_surjective n)
    ⟨((Ideal.Quotient.mkₐ P.ring (modulus p P n)).toLinearMap.comp
      (Ideal.Quotient.mkₐ P.ring P.ideal).toLinearMap), by
      intro a ha
      obtain ⟨c, rfl⟩ := (D.scalar_zero n a).mp ha
      change Ideal.Quotient.mk (modulus p P n) (Ideal.Quotient.mk P.ideal (D.product n * c)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, D.product_residue, modulus, residueIdeal,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _⟩

private lemma coefficient_scalar (n : ℕ) (a : P.ring) : D.coefficient n (D.scalar n a) =
    Ideal.Quotient.mk (modulus p P n) (Ideal.Quotient.mk P.ideal a) := by
  unfold coefficient
  exact LinearMap.equivOfSurjective_apply _ _

private def reduction : D.tower.ReductionData where
  coefficient := D.coefficient
  divisible n x := by
    obtain ⟨a, ha⟩ := D.product_decomp x
    exact ⟨Ideal.Quotient.mk P.ideal a, by rw [← ha, map_mul, D.product_residue, mul_comm]⟩
  coefficient_generator n x y hy := by
    obtain ⟨a, ha⟩ := D.product_decomp x
    rw [← ha, map_mul, D.product_residue, mul_comm _ ((p : P.Residue) ^ _)] at hy
    have hx : (periodIdeal p P n).toCotangent x = D.scalar n a := by
      rw [D.scalar_apply]
      exact congrArg _ (Subtype.ext ha.symm)
    rw [hx, D.coefficient_scalar, (D.torsion.pow (n + 1)) hy]
  compatibility n x := by
    obtain ⟨a, rfl⟩ := D.scalar_surjective (n + 1) x
    change D.coefficient n (D.transition n _) = _
    rw [D.transition_scalar, D.coefficient_scalar, D.coefficient_scalar]
    rfl
  reduction := (Ideal.Quotient.mkₐ P.ring P.ideal).toLinearMap.comp D.equiv.symm.toLinearMap
  reduction_projection n x := by
    obtain ⟨a, rfl⟩ := D.equiv.surjective x
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk P.ideal (D.equiv.symm (D.equiv a))) =
      D.coefficient n (D.scalar n a)
    rw [LinearEquiv.symm_apply_apply, D.coefficient_scalar]

private lemma reduction_isIso : IsIso D.reduction.linearized := by
  let f := Ideal.Quotient.mk P.ideal
  let iso := (ModuleCat.extendScalars f).mapIso D.equiv.symm.toModuleIso ≪≫
    (TensorProduct.AlgebraTensorModule.rid P.ring P.Residue P.Residue).toModuleIso
  have he : D.reduction.linearized = iso.hom := by
    unfold ReductionData.linearized
    apply (Equiv.symm_apply_eq _).mpr
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change Ideal.Quotient.mk P.ideal (D.equiv.symm x) = D.equiv.symm x • (1 : P.Residue)
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [he]
  infer_instance

private def seed : ClassicalSeed p P where
  tower := D.tower
  reduction := D.reduction
  free := Module.Free.of_equiv D.equiv
  finite := Module.Finite.equiv D.equiv
  invertible := Module.Invertible.congr D.equiv
  reduction_isIso := D.reduction_isIso

end Parameters

end MathlibExt.AlgebraicGeometry.PrismaticBreuilKisinSeeds

namespace WantedExt.AlgebraicGeometry.PrismaticNygaardTwists

/-- Let $p$ be a prime and $(P, I)$ a perfect prism whose reduction $P/I$ is $p$-torsion-free. A
classical Breuil–Kisin seed (`ClassicalSeed`): maps between the conormal modules of the ideals
$I_n = \varphi(I)\varphi^2(I) \cdots \varphi^{n+1}(I)$ whose $p$-multiples are the natural maps,
with $p$ injective on each conormal module, such that the inverse limit $L$ is a free, finitely
generated, invertible $P$-module; together with compatible reductions of these conormal modules to
$(P/I)/p^{n+1}$, dividing the residue of an element by $p^{n+1}$, and a $P$-linear map $L \to P/I$
through them whose linearization $P/I \otimes_P L \to P/I$ is an isomorphism. -/
public def classicalBreuilKisinSeed
    (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
    (hPerfect : Function.Bijective (DeltaRing.frobenius p P.ring))
    (hTorsionFree : Function.Injective (fun x : P.Residue ↦ (p : P.Residue) * x)) :
    ClassicalSeed p P :=
  let h := exists_distinguished_generator P hPerfect
  Parameters.seed ⟨hPerfect, hTorsionFree, h.choose, h.choose_spec.1, h.choose_spec.2.1,
    h.choose_spec.2.2⟩

end WantedExt.AlgebraicGeometry.PrismaticNygaardTwists
