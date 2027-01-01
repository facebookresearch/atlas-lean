/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
import MathlibExt.AlgebraicGeometry.DirectSummandCharP
import MathlibExt.AlgebraicGeometry.DirectSummandChartBounds
import MathlibExt.RingTheory.AdicCompletion.KrullDimension

/-!
# Splittings in mixed characteristic from perfectoid charts

Let `A` be a perfectoid ring with compatible `p`-power roots `a` of `p` and `b` of an element `g`.
For all `k` and `m` there is a perfectoid `A`-algebra `C` in which `g` divides a power of `p`,
with an `A`-linear map from `C` to `A ⧸ p ^ m` sending `1` to the class of `a k ^ 2 * b k`
(`riemann_extension`).

Let `R` be a regular local ring of characteristic zero with `p` in its maximal ideal, `S` a finite
`R`-algebra, and `A` an `R`-algebra with roots `a` of `p` and `b` of a nonzero `g ∈ R`, such that
each `a k` multiplies `A` into a subalgebra faithfully flat over `R`. If for all `k` and `m` some
`R`-linear map from `S` to `A ⧸ p ^ m` sends `1` to the class of `a k ^ 3 * b k`, then `R → S` has
an `R`-linear retraction (`almost_descent`). For finite algebras over regular local rings of mixed
characteristic on which the base acts faithfully, such retractions exist as soon as they exist for
finite domains over complete base rings (`completion_reduction`).

Source: cf. B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, Theorem 4.2, Lemma 5.3 and the proof of Theorem 5.4).
-/

open IsLocalRing
open scoped TensorProduct nonZeroDivisors

namespace DirectSummandAux.Internal

universe u v

private theorem scaled_lift (A C D : Type*) [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Algebra A D] (t : C →ₐ[A] D) (p m : ℕ) (c : A)
    (hk : ∀ x : A, algebraMap A (modP D p m) x = 0 → red p m (c * x) = 0)
    (hc : ∀ y : C, ∃ x : A, c • red p m (t y) = algebraMap A (modP D p m) x) :
    ∃ ρ : C →ₗ[A] modP A p m, ρ 1 = red p m (c ^ 2) := by
  choose s hs using hc
  let j := algebraMap A (modP D p m)
  let f := (Ideal.Quotient.mkₐ A (Ideal.span {(p : D) ^ m})).comp t
  have hval (y : C) : c • f y = j (s y) := hs y
  have h (y : C) (x : A) (e : c • f y = j x) : red p m (c * s y) = red p m (c * x) := by
    have hx : j (s y - x) = 0 := by rw [map_sub, ← hval, e, sub_self]
    simpa only [mul_sub, map_sub, sub_eq_zero] using hk _ hx
  let ρ : C →ₗ[A] modP A p m :=
    { toFun := fun y => red p m (c * s y)
      map_add' := fun y z => by
        have e : c • f (y + z) = j (s y + s z) := by rw [map_add, smul_add, hval, hval, map_add]
        rw [h _ _ e, mul_add, map_add]
      map_smul' := fun r y => by
        have e : c • f (r • y) = j (r * s y) := by
          rw [map_smul, smul_comm, hval, map_mul, Algebra.smul_def]
        change red p m (c * s (r • y)) = r • red p m (c * s y)
        rw [h _ _ e, mul_left_comm, map_mul, Algebra.smul_def]
        rfl }
  refine ⟨ρ, ?_⟩
  rw [pow_two]
  exact h 1 c (by rw [map_one, Algebra.smul_def, mul_one])

/-- A perfectoid `C` where `g ∣ p ^ n`, and a map `C → A ⧸ p ^ m` with `1 ↦ a k ^ 2 * b k`. -/
public theorem riemann_extension (A : Type u) [CommRing A] (p : ℕ) (hp : p.Prime)
    (a b : ℕ → A) (hA : Perfectoid p a) (g : A) (hg : Roots p g b) (k m : ℕ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C),
      Perfectoid p (algebraMap A C ∘ a) ∧ (∃ n : ℕ, algebraMap A C g ∣ (p : C) ^ n) ∧
      ∃ ρ : C →ₗ[A] modP A p m, ρ 1 = red p m (a k ^ 2 * b k) := by
  obtain ⟨C, D, _, _, _, _, t, hC, hd, hk, hc⟩ := chart_bounds A p hp a b hA g hg (k + 1) m
  let c := a (k + 1) * b (k + 1)
  obtain ⟨ρ, hρ⟩ := scaled_lift A C D t p m c hk hc
  have hpow : c ^ p = a k * b k := by
    unfold c
    rw [mul_pow, hA.roots.succ, hg.succ]
  have hdiv : c ^ 2 ∣ a k ^ 2 * b k := by
    rw [pow_two (a k), mul_assoc (a k) (a k) (b k), ← hpow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow c hp.two_le) _
  obtain ⟨d, hd'⟩ := hdiv
  refine ⟨C, inferInstance, inferInstance, hC, hd, d • ρ, ?_⟩
  rw [LinearMap.smul_apply, hρ, Algebra.smul_def, hd', map_mul, mul_comm]
  rfl

private theorem split_of_approximations (R S : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : ℕ) (hm : (p : R) ∈ maximalIdeal R)
    (H : ∀ m : ℕ, 0 < m → ∃ φ : S →ₗ[R] modP R p m, φ 1 = 1) :
    ∃ π : S →ₗ[R] R, π 1 = 1 := by
  classical
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R S
  obtain ⟨x, hx⟩ := hf 1
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker f)
  let z : Option s → Fin n → R := fun i => i.elim x Subtype.val
  let w : Option s → R := fun i => i.elim 1 (fun _ => 0)
  let e : ((Fin n → R) →ₗ[R] R) →ₗ[R] (Option s → R) :=
    LinearMap.pi fun i => LinearMap.applyₗ (R := R) (M₂ := R) (z i)
  let q := (LinearMap.range e).mkQ
  have hw : q w ∈ ⨅ m : ℕ, (maximalIdeal R ^ m) •
      (⊤ : Submodule R ((Option s → R) ⧸ LinearMap.range e)) := by
    refine (Submodule.mem_iInf _).mpr fun m => ?_
    obtain ⟨φ, hφ⟩ := H (m + 1) (Nat.succ_pos m)
    obtain ⟨l, hl⟩ := Module.projective_lifting_property
      (Ideal.Quotient.mkₐ R (Ideal.span {(p : R) ^ (m + 1)})).toLinearMap
      (φ ∘ₗ f) (Ideal.Quotient.mkₐ_surjective R _)
    have hd : ∀ i, (p : R) ^ (m + 1) ∣ (w - e l) i := by
      intro i
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change red p (m + 1) (w i - l (z i)) = 0
      have h := LinearMap.congr_fun hl (z i)
      change red p (m + 1) (l (z i)) = φ (f (z i)) at h
      rw [map_sub, h]
      cases i with
      | none => simp [w, z, hx, hφ]
      | some i =>
        have hi : f i = 0 := LinearMap.mem_ker.mp (hs ▸ Submodule.subset_span i.property)
        simp [w, z, hi]
    choose d hd using hd
    have he : w - e l = (p : R) ^ (m + 1) • d := funext hd
    have hq : q (e l) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨l, rfl⟩
    have h := congrArg q he
    rw [map_sub, hq, sub_zero, map_smul] at h
    rw [h]
    exact Submodule.smul_mem_smul
      (Ideal.pow_le_pow_right (Nat.le_succ m) (Ideal.pow_mem_pow hm _)) Submodule.mem_top
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
    Submodule.mem_bot] at hw
  obtain ⟨l, hl⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range e)).mp hw
  have hker : LinearMap.ker f ≤ LinearMap.ker l := by
    rw [← hs, Submodule.span_le]
    intro i hi
    exact LinearMap.mem_ker.mpr (congrFun hl (some ⟨i, hi⟩))
  refine ⟨f.liftOfSurjective hf ⟨l, hker⟩, ?_⟩
  rw [← hx, LinearMap.equivOfSurjective_apply]
  exact congrFun hl none

private theorem small_root_outside (R T : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing T] [Algebra R T] [Module.FaithfullyFlat R T]
    (p : ℕ) (hp : p.Prime) (x : R) (hx : x ≠ 0) (y : ℕ → T)
    (hy : ∀ k, y k ^ (p ^ k) = algebraMap R T x) :
    ∃ k, y k ∉ (maximalIdeal R).map (algebraMap R T) := by
  by_contra! h
  apply hx
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top]
  refine Ideal.mem_iInf.mpr fun n => ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt n hp.one_lt
  apply Ideal.pow_le_pow_right hk.le
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := T) (maximalIdeal R ^ (p ^ k)),
    Ideal.mem_comap, Ideal.map_pow, ← hy k]
  exact Ideal.pow_mem_pow (h k) _

private theorem split_mod_ideal (R S T : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [CommRing T] [Algebra R T] [Module.Flat R T]
    (I : Ideal R) (hI : I ≤ maximalIdeal R) (y : T) (hy : y ∉ (maximalIdeal R).map (algebraMap R T))
    (φ : S →ₗ[R] T ⧸ I.map (algebraMap R T))
    (hφ : φ 1 = Ideal.Quotient.mk _ y) : ∃ π : S →ₗ[R] R ⧸ I, π 1 = 1 := by
  let Q := R ⧸ I
  let J := I.map (algebraMap R T)
  let U := T ⧸ J
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
  have : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have : Module.Flat Q U := Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).toLinearEquiv
  let ψ := φ.liftBaseChange Q
  have hψ : ψ 1 ∉ (maximalIdeal Q).map (algebraMap Q U) := by
    change ψ ((1 : Q) ⊗ₜ[R] (1 : S)) ∉ _
    rw [show ψ ((1 : Q) ⊗ₜ[R] (1 : S)) = φ 1 by
      rw [show ψ = φ.liftBaseChange Q from rfl, LinearMap.liftBaseChange_tmul, one_smul], hφ,
      ← map_maximalIdeal_of_surjective (algebraMap R Q) Ideal.Quotient.mk_surjective,
      Ideal.map_map, ← IsScalarTower.algebraMap_eq R Q U, IsScalarTower.algebraMap_eq R T U,
      ← Ideal.map_map]
    exact fun h => hy ((Ideal.mem_quotient_iff_mem (Ideal.map_mono hI)).mp h)
  obtain ⟨l, hl⟩ := split_of_flat_target (algebraMap Q U)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) ψ.toAddMonoidHom
    (fun r s => (map_smul ψ r s).trans (Algebra.smul_def r (ψ s))) hψ
  let i : S →ₐ[R] Q ⊗[R] S := Algebra.TensorProduct.includeRight
  exact ⟨l.restrictScalars R ∘ₗ i.toLinearMap, by change l (i 1) = 1; rw [map_one, hl]⟩

/-- For `a k A ⊆ B` faithfully flat, maps with `1 ↦ a k ^ 3 * b k` for all `k, m` split `R → S`. -/
public theorem almost_descent (R S A : Type*) [CommRing R] [IsRegularLocalRing R] [CharZero R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [CommRing A] [Algebra R A]
    (p : ℕ) (hp : p.Prime) (hm : (p : R) ∈ maximalIdeal R) (g : R) (hg : g ≠ 0)
    (a b : ℕ → A) (ha : Roots p (p : A) a) (hb : Roots p (algebraMap R A g) b)
    (B : Subalgebra R A) (hf : Module.FaithfullyFlat R B) (hB : ∀ k (x : A), a k * x ∈ B)
    (H : ∀ k m, ∃ φ : S →ₗ[R] modP A p m, φ 1 = red p m (a k ^ 3 * b k)) :
    ∃ π : S →ₗ[R] R, π 1 = 1 := by
  have := IsRegularLocalRing.isDomain R
  let y : ℕ → B := fun k => ⟨a k * (a k ^ 3 * b k), hB k _⟩
  have hy (k : ℕ) : y k ^ (p ^ k) = algebraMap R B ((p : R) ^ 4 * g) := by
    apply Subtype.ext
    change (a k * (a k ^ 3 * b k)) ^ (p ^ k) = algebraMap R A ((p : R) ^ 4 * g)
    rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, roots_pow ha, roots_pow hb,
      map_mul, map_pow, map_natCast]
    ring
  obtain ⟨k, hk⟩ := small_root_outside R B p hp _
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) hg) y hy
  apply split_of_approximations R S p hm
  intro m hpos
  let I := Ideal.span {(p : R) ^ m}
  let J := I.map (algebraMap R B)
  have hI : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.pow_mem_of_mem _ hm _ hpos)
  let l : A →ₗ[R] B := (LinearMap.mulLeft R (a k)).codRestrict B.toSubmodule (hB k)
  let j := (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ l
  let q := (Ideal.Quotient.mkₐ R (Ideal.span {(p : A) ^ m})).toLinearMap
  have hker : LinearMap.ker q ≤ LinearMap.ker j := by
    intro x hx
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hx))
    have he : x = (p : R) ^ m • d := by rw [hd, Algebra.smul_def, map_pow, map_natCast]
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk J (l x) = 0
    rw [he, map_smul, Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  obtain ⟨φ, hφ⟩ := H k m
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective R _
  let l' := q.liftOfSurjective hq ⟨j, hker⟩
  apply split_mod_ideal R S B I hI (y k) hk (l' ∘ₗ φ)
  rw [LinearMap.comp_apply, hφ]
  exact LinearMap.equivOfSurjective_apply (f := q) hq (m := a k ^ 3 * b k) hker

/-- Reduces the mixed-characteristic splitting to finite domains over complete base rings. -/
public theorem completion_reduction (R : Type u) (S : Type v) [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) [MixedCharZero R p] [CommRing S] [Algebra R S] [Module.Finite R S] [FaithfulSMul R S]
    (H : ∀ (C : Type u) (D : Type (max u v)) [CommRing C] [IsRegularLocalRing C] [CharZero C]
      [IsAdicComplete (maximalIdeal C) C] [CommRing D] [IsDomain D] [Algebra C D]
      [Module.Finite C D] [FaithfulSMul C D], (p : C) ∈ maximalIdeal C →
      ∃ π : D →ₗ[C] C, π 1 = 1) : ∃ π : S →ₗ[R] R, π 1 = 1 := by
  let C := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing C := AdicCompletion.isNoetherianRing_of_isNoetherianRing _
  have : IsRegularLocalRing C := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    change ((maximalIdeal (AdicCompletion (maximalIdeal R) R)).spanFinrank : WithBot ℕ∞) ≤ _
    rw [AdicCompletion.maximalIdeal_eq_map, ringKrullDim_adicCompletion_maximalIdeal_eq,
      ← IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact_mod_cast Ideal.spanFinrank_map_le_of_fg (algebraMap R C) (IsNoetherian.noetherian _)
  have := IsRegularLocalRing.isDomain C
  have : Module.FaithfullyFlat R C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsAdicComplete (maximalIdeal C) C := by
    unfold C
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact AdicCompletion.isAdicComplete_self _ (IsNoetherian.noetherian _)
  have := MixedCharZero.toCharZero (R := R) p
  have : CharZero C := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R C)
  obtain ⟨I, hI, hchar⟩ := MixedCharZero.charP_quotient (R := R) (p := p)
  have hm : (p : C) ∈ maximalIdeal C := by
    have hpI : (p : R) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_natCast, CharP.cast_eq_zero (R ⧸ I) p])
    simpa using map_maximalIdeal_le (algebraMap R C)
      (Ideal.mem_map_of_mem _ (le_maximalIdeal hI hpI))
  let E := C ⊗[R] S
  have hi : Function.Injective (algebraMap C E) :=
    Algebra.TensorProduct.includeLeft_injective (S := C) (A := C)
      (FaithfulSMul.algebraMap_injective R S)
  obtain ⟨P, -, _, hP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal C)
    (⊥ : Ideal E) (by rw [Ideal.under, Ideal.comap_bot_of_injective _ hi])
  let D := E ⧸ P
  have : Module.Finite C D := Module.Finite.of_surjective (Ideal.Quotient.mkₐ C P).toLinearMap
    (Ideal.Quotient.mkₐ_surjective C P)
  have : FaithfulSMul C D := (faithfulSMul_iff_algebraMap_injective _ _).mpr <| by
    refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
    change Ideal.Quotient.mk P (algebraMap C E r) = 0 at hr
    have hr' : r ∈ P.under C := Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hr)
    simpa [hP] using hr'
  obtain ⟨π, hπ⟩ := H C D hm
  let f : S →ₐ[R] D := (Ideal.Quotient.mkₐ R P).comp Algebra.TensorProduct.includeRight
  let ψ := π.restrictScalars R ∘ₗ f.toLinearMap
  apply split_of_flat_target (algebraMap R C) (RingHom.flat_algebraMap_iff.mpr inferInstance)
    ψ.toAddMonoidHom
  · intro r s
    exact (map_smul ψ r s).trans (Algebra.smul_def r (ψ s))
  · change π (f 1) ∉ _
    rw [map_one, hπ]
    exact fun h => (maximalIdeal.isMaximal C).ne_top
      ((Ideal.eq_top_iff_one _).mpr (map_maximalIdeal_le _ h))

end DirectSummandAux.Internal
