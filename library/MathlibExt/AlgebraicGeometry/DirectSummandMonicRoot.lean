/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
import MathlibExt.AlgebraicGeometry.DirectSummandFlatOfModP
import MathlibExt.AlgebraicGeometry.DirectSummandRamifiedTower
import MathlibExt.LinearAlgebra.TensorProduct.Basic
import MathlibExt.RingTheory.PowerSeries.RegularLocalRing
import MathlibExt.RingTheory.MvPowerSeries.AdicComplete

/-!
# Roots of monic polynomials in faithfully flat perfectoid algebras

Let `R` be a complete regular local ring of characteristic zero with perfect residue field, and `p`
a prime in its maximal ideal. For a monic polynomial `F` over `R` of positive degree and `g ∈ R`,
some perfectoid `R`-algebra that is faithfully flat over `R` contains a root of `F` scaled by `p`
and compatible `p`-power roots of `g` (`exists_perfectoid_root`).

Let `R` be an integrally closed domain of characteristic zero and `S` a domain, finite over `R`,
into which `R` maps injectively. There are a monic polynomial `F` over `R` of positive degree and a
nonzero `g ∈ R` such that every `R`-algebra `D` in which `g` is a unit and `F` has a root receives
some `R`-algebra map from `S` (`exists_monic_presentation`). Only the existence of such a map is
claimed; nothing is said about it being injective, surjective or an isomorphism.

Source: cf. L. Ma, *A short proof of the direct summand theorem via the flatness lemma*,
https://www.math.purdue.edu/~ma326/DSC.pdf (Theorem 0.1 and Claim 0.2).

Source: cf. B. Bhatt and P. Scholze, *Prisms and prismatic cohomology* (arXiv:1905.08229v4,
2022, Theorem 7.14).
-/

open IsLocalRing
open LinearMap (lTensor_rTensor_comm)
open scoped TensorProduct nonZeroDivisors

namespace DirectSummandAux.Internal

universe u v w

namespace MonicRoot

section Quotient

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

private theorem dvd_of_le {f : ℕ → A} (hf : ∀ e, f (e + 1) ∣ f e) {i j : ℕ} (h : i ≤ j) :
    f j ∣ f i :=
  Nat.rel_of_forall_rel_succ_of_le (r := fun a b => f b ∣ f a) hf h

private theorem mem_span_range {f : ℕ → A} (hf : ∀ e, f (e + 1) ∣ f e) {x : A}
    (hx : x ∈ Ideal.span (Set.range f)) : ∃ e, f e ∣ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    exact ⟨e, dvd_rfl⟩
  | zero => exact ⟨0, dvd_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨max i j, dvd_add ((dvd_of_le hf (le_max_left i j)).trans hi)
      ((dvd_of_le hf (le_max_right i j)).trans hj)⟩
  | smul r x _ hx =>
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, hi.mul_left r⟩

/-- Let `A` be flat over `R`, let each `f (e + 1)` divide `f e`, and let each `f e` act injectively
on every `A ⊗ N`. Then the quotient of `A` by all `f e` is flat over `R`. -/
private theorem flat_quotient [Module.Flat R A] (f : ℕ → A) (hf : ∀ e, f (e + 1) ∣ f e)
    (hinj : ∀ (e : ℕ) (N : Type u) [AddCommGroup N] [Module R N],
      Function.Injective ((LinearMap.mulLeft R (f e)).rTensor N)) :
    Module.Flat R (A ⧸ Ideal.span (Set.range f)) := by
  set I := Ideal.span (Set.range f)
  let π : A →ₗ[R] A ⧸ I := (Ideal.Quotient.mkₐ R I).toLinearMap
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : ∀ (N : Type u) [AddCommGroup N] [Module R N] (x : A ⊗[R] N), π.rTensor N x = 0 →
      ∃ e y, x = (LinearMap.mulLeft R (f e)).rTensor N y := by
    intro N _ _ x hx
    have hex : Function.Exact (I.restrictScalars R).subtype π := fun y => by
      change Ideal.Quotient.mk I y = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2⟩
    obtain ⟨w, rfl⟩ := (rTensor_exact N hex hπs x).mp hx
    clear hx
    induction w using TensorProduct.inductionOn with
    | tmul i n =>
      obtain ⟨e, c, hc⟩ := mem_span_range hf (show (i : A) ∈ I from i.2)
      refine ⟨e, c ⊗ₜ n, ?_⟩
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← hc]
      rfl
    | add w₁ w₂ h₁ h₂ =>
      obtain ⟨i, y₁, h₁⟩ := h₁
      obtain ⟨j, y₂, h₂⟩ := h₂
      obtain ⟨c, hc⟩ := dvd_of_le hf (le_max_left i j)
      obtain ⟨d, hd⟩ := dvd_of_le hf (le_max_right i j)
      refine ⟨max i j, (LinearMap.mulLeft R c).rTensor N y₁ +
        (LinearMap.mulLeft R d).rTensor N y₂, ?_⟩
      rw [map_add, h₁, h₂, map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.mulLeft_mul,
        ← LinearMap.mulLeft_mul, ← hc, ← hd]
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N₁ N₂ _ _ _ _ i hi
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective N₁ hπs y
  rw [lTensor_rTensor_comm] at hy
  obtain ⟨e, z, hz⟩ := hker N₂ _ hy
  have ex := lTensor_exact A (LinearMap.exact_map_mkQ_range i) (LinearMap.range i).mkQ_surjective
  have hz0 : (LinearMap.range i).mkQ.lTensor A z = 0 := by
    apply hinj e
    rw [map_zero, ← lTensor_rTensor_comm, ← hz]
    exact (ex _).mpr ⟨x, rfl⟩
  obtain ⟨z', rfl⟩ := (ex _).mp hz0
  rw [← lTensor_rTensor_comm] at hz
  rw [Module.Flat.lTensor_preserves_injective_linearMap i hi hz, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, show π ∘ₗ LinearMap.mulLeft R (f e) = 0 from LinearMap.ext fun b =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_range_self e))), LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- If multiplication by `F` on `V` has an `R`-linear retraction and `A` is flat over `V`, then `F`
acts injectively on `A ⊗ N` for every `R`-module `N`. -/
private theorem mul_injective {V : Type u} [CommRing V] [Algebra R V] [Algebra V A]
    [IsScalarTower R V A] [Module.Flat V A] (F : V) (r : V →ₗ[R] V) (hr : ∀ v, r (F * v) = v)
    (N : Type u) [AddCommGroup N] [Module R N] :
    Function.Injective ((LinearMap.mulLeft R (algebraMap V A F)).rTensor N) := by
  have h₁ : Function.Injective (LinearMap.lsmul V (V ⊗[R] N) F) := by
    refine Function.LeftInverse.injective (g := r.rTensor N) fun x => ?_
    have e : LinearMap.lsmul V (V ⊗[R] N) F x = (LinearMap.mulLeft R F).rTensor N x := by
      induction x using TensorProduct.inductionOn with
      | tmul v n => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [e, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show r ∘ₗ LinearMap.mulLeft R F = LinearMap.id from LinearMap.ext hr, LinearMap.rTensor_id,
      LinearMap.id_apply]
  have h₂ := Module.Flat.lTensor_preserves_injective_linearMap (M := A) _ h₁
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R V V A N
  have h₃ : ∀ x, e ((LinearMap.lsmul V (V ⊗[R] N) F).lTensor A x) =
      (LinearMap.mulLeft R (algebraMap V A F)).rTensor N (e x) := by
    intro x
    have h₄ : (LinearMap.lsmul V (V ⊗[R] N) F).lTensor A x = F • x := by
      induction x using TensorProduct.inductionOn with
      | tmul a t =>
        rw [LinearMap.lTensor_tmul, LinearMap.lsmul_apply, TensorProduct.tmul_smul]
      | add x y hx hy => rw [map_add, smul_add, hx, hy]
    rw [h₄, map_smul]
    generalize e x = y
    induction y using TensorProduct.inductionOn with
    | tmul a n =>
      rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
        Algebra.smul_def]
    | add x y hx hy => rw [map_add, smul_add, hx, hy]
  intro x y hxy
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← h₃, ← h₃] at hxy
  rw [h₂ (e.injective hxy)]

/-- The conditions on Frobenius modulo `p` pass to the quotient by all members of a compatible
system of `p`-power roots. -/
private theorem frobenius_quotient (p : ℕ) (hp : p.Prime) (a : ℕ → A) (hA : Perfectoid p a)
    (f : ℕ → A) (hf : ∀ e, f (e + 1) ^ p = f e) :
    let B := A ⧸ Ideal.span (Set.range f)
    (∀ x : B, ∃ y : B, (p : B) ∣ x - y ^ p) ∧
      ∀ x : B, (p : B) ∣ x ^ p → (Ideal.Quotient.mk _ (a 1) : B) ∣ x := by
  intro B
  have hdiv : ∀ e, f (e + 1) ∣ f e := fun e => by
    rw [← hf e]
    exact dvd_pow_self _ hp.ne_zero
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, z, hz⟩ := hA.surj x
    exact ⟨Ideal.Quotient.mk _ y, Ideal.Quotient.mk _ z, by
      rw [← map_pow, ← map_sub, hz, map_mul, map_natCast]⟩
  · rintro x ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [← map_pow, ← map_natCast (Ideal.Quotient.mk (Ideal.span (Set.range f))), ← map_mul,
      Ideal.Quotient.eq] at hu
    obtain ⟨e, c, hc⟩ := mem_span_range hdiv hu
    obtain ⟨c', d, hd⟩ := hA.surj c
    obtain ⟨s, hs⟩ := exists_add_pow_prime_eq hp (x - f (e + 1) * c') (f (e + 1) * c')
    rw [sub_add_cancel] at hs
    have h1 : (p : A) ∣ (x - f (e + 1) * c') ^ p :=
      ⟨u + f e * d - (x - f (e + 1) * c') * (f (e + 1) * c') * s, by
        have h2 : (f (e + 1) * c') ^ p = f e * c' ^ p := by rw [mul_pow, hf]
        linear_combination hc - hs + f e * hd - h2⟩
    obtain ⟨w, hw⟩ := hA.ker _ h1
    refine ⟨Ideal.Quotient.mk _ w, ?_⟩
    rw [← map_mul, ← hw, map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self (e + 1))), zero_mul, sub_zero]

/-- Dividing by a system of `p`-power roots of an element of the maximal ideal keeps the quotient
nonzero modulo that ideal. -/
private theorem map_sup_ne_top {V : Type u} [CommRing V] [IsLocalRing V] [Algebra V A]
    [Module.FaithfullyFlat V A] (p : ℕ) (F : V) (hF : F ∈ maximalIdeal V) (f : ℕ → A)
    (hdiv : ∀ e, f (e + 1) ∣ f e) (hpow : ∀ e, f e ^ p ^ e = algebraMap V A F) :
    (maximalIdeal V).map (algebraMap V A) ⊔ Ideal.span (Set.range f) ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  obtain ⟨e, c, rfl⟩ := mem_span_range hdiv hy
  apply (maximalIdeal.isMaximal V).ne_top
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := A) (maximalIdeal V),
    Ideal.eq_top_iff_one, Ideal.mem_comap, map_one]
  let q := Ideal.Quotient.mk ((maximalIdeal V).map (algebraMap V A))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h1 : q (f e * c) = 1 := by
    rw [← map_one q, ← hxy, map_add, show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      zero_add]
  have h2 : q (f e * c) ^ p ^ e = 0 := by
    rw [← map_pow, mul_pow, hpow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hF))
  rw [h1, one_pow] at h2
  rw [map_one]
  exact h2

end Quotient

/-- Let `V` be a Noetherian local ring flat over `R`, and `F` an element of its maximal ideal such
that multiplication by `F` has an `R`-linear retraction. If `P` is a perfectoid ring faithfully flat
over `V`, then `V` maps over `R` to a perfectoid ring faithfully flat over `R` in which `F` becomes
zero. -/
private theorem exists_cover_killing (R V P : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] [CharZero R] [CommRing V] [IsNoetherianRing V] [IsLocalRing V]
    [Algebra R V] [Module.Flat R V] (hloc : (maximalIdeal R).map (algebraMap R V) ≤ maximalIdeal V)
    (p : ℕ) (hp : p.Prime) (hm : (p : R) ∈ maximalIdeal R) (F : V) (hF : F ∈ maximalIdeal V)
    (r : V →ₗ[R] V) (hr : ∀ v, r (F * v) = v) [CommRing P] [Algebra V P]
    [Module.FaithfullyFlat V P] (a : ℕ → P) (hP : Perfectoid p a) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (a' : ℕ → T) (θ : V →ₐ[R] T),
      Perfectoid p a' ∧ Module.FaithfullyFlat R T ∧ θ F = 0 := by
  obtain ⟨A, _, _, f, hA, hf, hflat, hfaith⟩ :=
    exists_flatModPow_roots P p hp a hP (algebraMap V P F)
  let : Algebra V A := ((algebraMap P A).comp (algebraMap V P)).toAlgebra
  have : IsScalarTower V P A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.FaithfullyFlat V A :=
    faithfullyFlat_of_flatModPow V P A p hP.complete hA.complete hflat hfaith
  let : Algebra R A := ((algebraMap V A).comp (algebraMap R V)).toAlgebra
  have : IsScalarTower R V A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Flat R A := Module.Flat.trans R V A
  have hpow : ∀ e, f e ^ p ^ e = algebraMap V A F := by
    intro e
    induction e with
    | zero => rw [pow_zero, pow_one, hf.zero]; rfl
    | succ e ih => rw [pow_succ', pow_mul, hf.succ, ih]
  have hdiv : ∀ e, f (e + 1) ∣ f e := fun e => by
    rw [← hf.succ e]
    exact dvd_pow_self _ hp.ne_zero
  have hinj : ∀ (e : ℕ) (N : Type u) [AddCommGroup N] [Module R N],
      Function.Injective ((LinearMap.mulLeft R (f e)).rTensor N) := by
    intro e N _ _
    obtain ⟨c, hc⟩ : f e ∣ algebraMap V A F := by
      rw [← hpow e]
      exact dvd_pow_self _ (pow_ne_zero e hp.ne_zero)
    have h := mul_injective F r hr N (A := A)
    rw [hc, mul_comm, LinearMap.mulLeft_mul, LinearMap.rTensor_comp] at h
    exact Function.Injective.of_comp (f := (LinearMap.mulLeft R c).rTensor N) h
  let I := Ideal.span (Set.range f)
  have hBflat : Module.Flat R (A ⧸ I) := flat_quotient f hdiv hinj
  have hB : Module.FaithfullyFlat R (A ⧸ I) := by
    refine ⟨fun m hm' htop => map_sup_ne_top p F hF f hdiv hpow ?_⟩
    rw [IsLocalRing.eq_maximalIdeal hm', Ideal.smul_top_eq_map] at htop
    have h1 : (maximalIdeal R).map (algebraMap R (A ⧸ I)) = ⊤ :=
      (Submodule.restrictScalars_eq_top_iff R _ _).mp htop
    rw [Ideal.eq_top_iff_one, IsScalarTower.algebraMap_eq R A (A ⧸ I), ← Ideal.map_map,
      Ideal.Quotient.algebraMap_eq, ← map_one (Ideal.Quotient.mk I),
      Ideal.mem_quotient_iff_mem_sup] at h1
    refine (Ideal.eq_top_iff_one _).mpr (sup_le_sup_right ?_ I h1)
    rw [IsScalarTower.algebraMap_eq R V A, ← Ideal.map_map]
    exact Ideal.map_mono hloc
  obtain ⟨hs, hk⟩ := frobenius_quotient p hp (algebraMap P A ∘ a) hA f hf.succ
  have hroots : ∀ i, Ideal.Quotient.mk I (algebraMap P A (a (i + 1))) ^ p =
      Ideal.Quotient.mk I (algebraMap P A (a i)) := fun i => by
    rw [← map_pow]
    exact congrArg _ (hA.roots.succ i)
  have h0 : Ideal.Quotient.mk I (algebraMap P A (a 0)) = p := by
    rw [show algebraMap P A (a 0) = p from hA.roots.zero, map_natCast]
  obtain ⟨hreg, hc, hs', hk'⟩ := complete_frobenius R (A ⧸ I) p hp
    (Ideal.Quotient.mk I (algebraMap P A (a 1))) (by rw [hroots 0, h0]) hs hk
  let T := AdicCompletion (Ideal.span {(p : A ⧸ I)}) (A ⧸ I)
  let θ : V →ₐ[R] T := ((Algebra.ofId (A ⧸ I) T).restrictScalars R).comp
    ((Ideal.Quotient.mkₐ R I).comp (IsScalarTower.toAlgHom R V A))
  refine ⟨T, inferInstance, inferInstance,
    fun i => algebraMap (A ⧸ I) T (Ideal.Quotient.mk I (algebraMap P A (a i))), θ,
    ⟨⟨?_, fun i => ?_⟩, hreg, hc, hs', hk'⟩, complete_faithfullyFlat R (A ⧸ I) p hm, ?_⟩
  · rw [h0, map_natCast]
  · rw [← map_pow, hroots]
  · change algebraMap (A ⧸ I) T (Ideal.Quotient.mk I (algebraMap V A F)) = 0
    rw [show algebraMap V A F = f 0 from hf.zero.symm, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self 0)), map_zero]

/-- A perfectoid ring faithfully flat over the power series ring in one variable over a complete
regular local ring with perfect residue field of characteristic `p`. -/
private theorem exists_tower_powerSeries (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [CharZero R] [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)] (p : ℕ)
    (hp : p.Prime) (hm : (p : R) ∈ maximalIdeal R) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra (PowerSeries R) P) (a : ℕ → P),
      Perfectoid p a ∧ Module.FaithfullyFlat (PowerSeries R) P := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsRegularLocalRing (PowerSeries R) := PowerSeries.isRegularLocalRing_powerSeries R
  have : IsAdicComplete (maximalIdeal (PowerSeries R)) (PowerSeries R) :=
    MvPowerSeries.isAdicComplete_maximalIdeal (σ := Unit) (R := R)
  have : CharZero (PowerSeries R) :=
    charZero_of_injective_ringHom (f := PowerSeries.C (R := R)) PowerSeries.C_injective
  have hmem : ∀ f : PowerSeries R, f ∈ maximalIdeal (PowerSeries R) ↔
      PowerSeries.constantCoeff f ∈ maximalIdeal R :=
    fun f => PowerSeriesRegularAux.mem_maximalIdeal_iff
  have hpm : (p : PowerSeries R) ∈ maximalIdeal (PowerSeries R) := by
    rw [hmem, map_natCast]
    exact hm
  have hchar : ∀ (B : Type u) [CommRing B] [IsLocalRing B], (p : B) ∈ maximalIdeal B →
      CharP (ResidueField B) p := by
    intro B _ _ h
    refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
    rw [← map_natCast (residue B), residue_eq_zero_iff]
    exact h
  have := hchar R hm
  have := hchar (PowerSeries R) hpm
  have : PerfectRing (ResidueField R) p := PerfectField.toPerfectRing p
  have : PerfectRing (ResidueField (PowerSeries R)) p := by
    refine PerfectRing.ofSurjective _ p fun x => ?_
    obtain ⟨f, rfl⟩ := residue_surjective x
    obtain ⟨z, hz⟩ := (bijective_frobenius (ResidueField R) p).2
      (residue R (PowerSeries.constantCoeff f))
    obtain ⟨z, rfl⟩ := residue_surjective z
    refine ⟨residue _ (PowerSeries.C z), ?_⟩
    rw [frobenius_def, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at hz ⊢
    rw [hmem, map_sub, map_pow, PowerSeries.constantCoeff_C]
    exact hz
  have : PerfectField (ResidueField (PowerSeries R)) := PerfectRing.toPerfectField _ p
  exact ramified_tower (PowerSeries R) p hp hpm

/-- Power series over a Noetherian ring form a flat module. -/
private theorem flat_powerSeries (R : Type u) [CommRing R] [IsNoetherianRing R] :
    Module.Flat R (PowerSeries R) := by
  change Module.Flat R (MvPowerSeries Unit R)
  let : Module.Flat (MvPolynomial Unit R) (MvPowerSeries Unit R) :=
    Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv Unit R).toLinearEquiv
  exact Module.Flat.trans R (MvPolynomial Unit R) (MvPowerSeries Unit R)

/-- For `R` as in `ramified_tower`, a nonconstant scaled monic has a root in a perfectoid cover. -/
public theorem exists_perfectoid_root (R : Type u) [CommRing R] [IsRegularLocalRing R] [CharZero R]
    [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)] (p : ℕ) (hp : p.Prime)
    (hm : (p : R) ∈ maximalIdeal R) (F : Polynomial R) (hF : F.Monic) (hdeg : 0 < F.natDegree)
    (g : R) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (a b : ℕ → A) (y : A), Perfectoid p a ∧
      Roots p (algebraMap R A g) b ∧ Module.FaithfullyFlat R A ∧
        Polynomial.aeval y (F.scaleRoots (p : R)) = 0 := by
  have := IsRegularLocalRing.isDomain R
  have : IsRegularLocalRing (PowerSeries R) := PowerSeries.isRegularLocalRing_powerSeries R
  have : Module.Flat R (PowerSeries R) := flat_powerSeries R
  let G := F.scaleRoots (p : R)
  have hG' : G.natDegree = F.natDegree := Polynomial.natDegree_scaleRoots F _
  have hG : G.IsDistinguishedAt (maximalIdeal R) := by
    refine ⟨⟨fun {n} hn => ?_⟩, (Polynomial.monic_scaleRoots_iff _).mpr hF⟩
    rw [hG'] at hn
    rw [Polynomial.coeff_scaleRoots]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hm _ (Nat.sub_pos_of_lt hn))
  have H := hG.isWeierstrassDivisorAt'
  let r : PowerSeries R →ₗ[R] PowerSeries R :=
    { toFun := fun v => H.div v
      map_add' := fun v w => H.div_add v w
      map_smul' := fun c v => H.div_smul c v }
  have hr : ∀ v, r ((G : PowerSeries R) * v) = v := by
    intro v
    change H.div ((G : PowerSeries R) * v) = v
    have h := H.isWeierstrassDivisionAt_div_mod ((G : PowerSeries R) * v)
    exact (H.eq_of_mul_add_eq_mul_add (q' := v) (r' := 0) h.degree_lt
      (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)
      (by rw [← h.eq_mul_add, Polynomial.coe_zero, add_zero])).1
  have hF' : (G : PowerSeries R) ∈ maximalIdeal (PowerSeries R) := by
    rw [PowerSeriesRegularAux.mem_maximalIdeal_iff, Polynomial.constantCoeff_coe]
    exact hG.mem (by rw [hG']; exact hdeg)
  have hloc : (maximalIdeal R).map (algebraMap R (PowerSeries R)) ≤
      maximalIdeal (PowerSeries R) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => PowerSeriesRegularAux.C_mem_maximalIdeal hx
  obtain ⟨P, _, _, a, hP, _⟩ := exists_tower_powerSeries R p hp hm
  obtain ⟨T, _, _, a', θ, hT, _, hθ⟩ :=
    exists_cover_killing R (PowerSeries R) P hloc p hp hm _ hF' r hr a hP
  obtain ⟨A, _, _, b, hA, hb, hflat, hfaith⟩ :=
    exists_flatModPow_roots T p hp a' hT (algebraMap R T g)
  let : Algebra R A := ((algebraMap T A).comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨A, inferInstance, inferInstance, algebraMap T A ∘ a', b,
    algebraMap T A (θ PowerSeries.X), hA, hb,
    faithfullyFlat_of_flatModPow R T A p hT.complete hA.complete hflat hfaith, ?_⟩
  have h : Polynomial.aeval (PowerSeries.X : PowerSeries R) G = (G : PowerSeries R) := by
    rw [← Polynomial.eval₂_C_X_eq_coe]
    rfl
  change Polynomial.aeval _ G = 0
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algHom_apply, h, hθ, map_zero]

/-- For some monic `F` and `g ≠ 0`, `S` maps to every algebra with `g` a unit and a root of `F`. -/
public theorem exists_monic_presentation (R : Type u) (S : Type v) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [FaithfulSMul R S] :
    ∃ (F : Polynomial R) (g : R), F.Monic ∧ 0 < F.natDegree ∧ g ≠ 0 ∧
      ∀ (D : Type w) [CommRing D] [Algebra R D] (y : D), IsUnit (algebraMap R D g) →
        Polynomial.aeval y F = 0 → Nonempty (S →ₐ[R] D) := by
  classical
  let K := FractionRing R
  let L := FractionRing S
  have : FaithfulSMul R L := FaithfulSMul.trans R S L
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing R S K L
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have hK : ∀ {r : R}, r ≠ 0 → algebraMap R K r ≠ 0 := fun hr =>
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr
  have hfrac : ∀ x : L, ∃ (r : R) (s : S), r ≠ 0 ∧
      x = (algebraMap R K r)⁻¹ • algebraMap S L s := by
    intro x
    obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
    have hne := Ideal.under_ne_bot_of_integral_mem (I := Ideal.span {t}) ht0
      (Ideal.mem_span_singleton_self t) (Algebra.IsIntegral.isIntegral (R := R) t)
    obtain ⟨r, hr, hr0⟩ := (Ideal.span {t} |>.under R).ne_bot_iff.mp hne
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hr)
    refine ⟨r, s * c, hr0, ?_⟩
    have ht' : algebraMap S L t ≠ 0 := (map_ne_zero_iff _ hinj).mpr ht0
    have h : algebraMap R K r • (algebraMap S L s / algebraMap S L t) =
        algebraMap S L (s * c) := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R K L,
        IsScalarTower.algebraMap_apply R S L, hc, map_mul, map_mul]
      field_simp
    rw [← h, smul_smul, inv_mul_cancel₀ (hK hr0), one_smul]
  obtain ⟨t, ht⟩ := Module.finite_def.mp (inferInstance : Module.Finite R S)
  have hspan : ∀ s : S, s ∈ Submodule.span R (t : Set S) := fun s => ht ▸ Submodule.mem_top
  have : Module.Finite K L := by
    refine ⟨⟨t.image (algebraMap S L), ?_⟩⟩
    rw [eq_top_iff]
    rintro x -
    obtain ⟨r, s, hr, rfl⟩ := hfrac x
    refine Submodule.smul_mem _ _ ?_
    induction hspan s using Submodule.span_induction with
    | mem s hs => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add s₁ s₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c s _ h =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S L,
        IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ h
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨c, θ, hc, rfl⟩ := hfrac α
  have hθ : IsIntegral R θ := Algebra.IsIntegral.isIntegral θ
  have htop : IntermediateField.adjoin K {algebraMap S L θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self K _)
  let N : Submodule R S := LinearMap.range (Polynomial.aeval (R := R) θ).toLinearMap
  have hN : ∀ s : S, ∃ b : R, b ≠ 0 ∧ b • s ∈ N := by
    intro s
    have h1 : algebraMap S L s ∈ Algebra.adjoin K {algebraMap S L θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _), htop]
      exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨Q, hQ⟩ := h1
    obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec R⁰ Q
    refine ⟨b, nonZeroDivisors.ne_zero hb0, IsLocalization.integerNormalization R⁰ Q, hinj ?_⟩
    change algebraMap S L (Polynomial.aeval θ _) = _
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap K, hb,
      ← algebraMap_smul K b Q, map_smul]
    change _ • (Polynomial.aeval (algebraMap S L θ)).toRingHom Q = _
    rw [hQ, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R K L,
      ← IsScalarTower.algebraMap_apply R S L]
  choose b hb0 hb using hN
  let g := ∏ s ∈ t, b s
  have hgN : ∀ s, g • s ∈ N := by
    intro s
    induction hspan s using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem b hs
      rw [show g = b s * c from hc, mul_comm, mul_smul]
      exact N.smul_mem _ (hb s)
    | zero => rw [smul_zero]; exact N.zero_mem
    | add s₁ s₂ _ _ h₁ h₂ => rw [smul_add]; exact N.add_mem h₁ h₂
    | smul c s _ h => rw [smul_comm]; exact N.smul_mem _ h
  refine ⟨minpoly R θ, g, minpoly.monic hθ, minpoly.natDegree_pos hθ,
    Finset.prod_ne_zero_iff.mpr fun s _ => hb0 s, fun D _ _ y hu hy => ?_⟩
  choose q hq using hgN
  have hq' : ∀ s, Polynomial.aeval θ (q s) = g • s := hq
  have hwd : ∀ q₁ q₂ : Polynomial R, Polynomial.aeval θ q₁ = Polynomial.aeval θ q₂ →
      Polynomial.aeval y q₁ = Polynomial.aeval y q₂ := by
    intro q₁ q₂ h
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    obtain ⟨c, hc⟩ := (minpoly.isIntegrallyClosed_dvd_iff hθ _).mp h
    rw [hc, map_mul, hy, zero_mul]
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hcomm : ∀ r : R, Polynomial.aeval y (q (algebraMap R S r)) * v = algebraMap R D r := by
    intro r
    rw [hwd _ (Polynomial.C (g * r)) (by rw [hq', Polynomial.aeval_C, Algebra.smul_def, map_mul]),
      Polynomial.aeval_C, map_mul]
    linear_combination algebraMap R D r * hv
  exact ⟨{
    toFun := fun s => Polynomial.aeval y (q s) * v
    map_one' := by
      have h := hcomm 1
      rwa [map_one, map_one] at h
    map_mul' := fun s₁ s₂ => by
      have h := hwd (Polynomial.C g * q (s₁ * s₂)) (q s₁ * q s₂) (by
        rw [map_mul, map_mul, hq', hq', hq', Polynomial.aeval_C]
        simp only [Algebra.smul_def]
        ring)
      rw [map_mul, map_mul, Polynomial.aeval_C] at h
      linear_combination v ^ 2 * h - Polynomial.aeval y (q (s₁ * s₂)) * v * hv
    map_zero' := by
      have h := hcomm 0
      rwa [map_zero, map_zero] at h
    map_add' := fun s₁ s₂ => by
      rw [hwd (q (s₁ + s₂)) (q s₁ + q s₂) (by rw [map_add, hq', hq', hq', smul_add]), map_add,
        add_mul]
    commutes' := hcomm }⟩

end MonicRoot

end DirectSummandAux.Internal
