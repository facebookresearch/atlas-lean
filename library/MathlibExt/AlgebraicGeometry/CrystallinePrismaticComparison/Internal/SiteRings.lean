/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.Descent

/-!
# Étale extensions of complete rings with a Frobenius lift

For prime `p`, every étale algebra over the reduction modulo `p` of a `FrobRing` lifts, up to
isomorphism, to a morphism of `FrobRing`s (`FrobRing.exists_etale_extension`).
-/

@[expose] public noncomputable section

open MathlibExt.AlgebraicGeometry.FrobeniusGeometry

namespace MathlibExt.CrystallineComparison.Internal

namespace FrobRing

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Étale extensions.** For prime `p` and `B : FrobRing p`, every étale `B / p`-algebra is
isomorphic as a `B / p`-algebra to the reduction modulo `p` of a `FrobRing` receiving a morphism
from `B`. -/
theorem exists_etale_extension (B : FrobRing p) (R : Type) [CommRing R]
    [Algebra (Bar p B) R] [Algebra.Etale (Bar p B) R] :
    ∃ (A : FrobRing p) (f : Hom B A) (e : R ≃+* Bar p A),
      ∀ x : Bar p B, e (algebraMap (Bar p B) R x) = f.bar x := by
  obtain ⟨P, _, _, π, het, hπs, hπ, hker⟩ :=
    exists_etale_lift (R := R) B.red Ideal.Quotient.mk_surjective
  let _ : Algebra ℤ_[p] P := ((algebraMap B P).comp (algebraMap ℤ_[p] B)).toAlgebra
  rw [Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast] at hker
  have hkerπ (x : P) : π x = 0 ↔ (p : P) ∣ x := by
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton]
  have htor (x : P) (hx : (p : P) * x = 0) : x = 0 := by
    have h1 : IsSMulRegular B (p : B) := by
      intro a b hab
      exact (isLeftRegular_of_non_zero_divisor (p : B) B.torsionFree) hab
    have h2 : IsSMulRegular P (algebraMap B P (p : B)) := h1.of_flat
    refine h2 ?_
    change algebraMap B P (p : B) * x = algebraMap B P (p : B) * 0
    rw [mul_zero, map_natCast, hx]
  let E := Compl p P
  let φ₀ : B →+* E := (toCompl p P).toRingHom.comp ((algebraMap B P).comp B.φ.toRingHom)
  have hE0 : (p : E ⧸ Ideal.span {(p : E)}) = 0 := natCast_bar
  let F : E ⧸ Ideal.span {(p : E)} →+* E ⧸ Ideal.span {(p : E)} := primePowerEndomorphism _ p hE0
  have hF (x : E ⧸ Ideal.span {(p : E)}) : F x = x ^ p := primePowerEndomorphism_apply _ _ _ _
  let f₀ : P →+* E ⧸ Ideal.span {(p : E)} :=
    F.comp ((Ideal.Quotient.mk _).comp (toCompl p P).toRingHom)
  have hf₀ (x : P) : f₀ x = Ideal.Quotient.mk _ (toCompl p P x) ^ p := hF _
  have hcompat (a : B) : f₀ (algebraMap B P a) = Ideal.Quotient.mk _ (φ₀ a) := by
    rw [hf₀, ← map_pow, eq_comm, bar_eq]
    have h1 := map_dvd ((toCompl p P).toRingHom.comp (algebraMap B P)) (B.φ_sub_pow a)
    rw [map_natCast, map_sub, map_pow] at h1
    exact h1
  obtain ⟨φ₁, ⟨hφ₁, hφ₁'⟩, -⟩ := existsUnique_etale_lift (Ideal.span {(p : E)}) φ₀ f₀ hcompat
  let φ : P →ₐ[ℤ_[p]] E := { φ₁ with
    commutes' := fun r => by
      change φ₁ (algebraMap B P (algebraMap ℤ_[p] B r)) = _
      rw [hφ₁]
      change toCompl p P (algebraMap B P (B.φ (algebraMap ℤ_[p] B r))) = _
      rw [B.φ.commutes]
      exact (toCompl p P).commutes r }
  have hφ₂ (x : P) : (p : E) ∣ φ x - toCompl p P x ^ p := by
    rw [← bar_eq, map_pow]
    exact (hφ₁' x).trans (hf₀ x)
  have hT (n : ℕ) (x : P) (hx : (p : P) ^ (n + 1) ∣ p * x) : (p : P) ^ n ∣ x := by
    rw [pow_succ'] at hx
    exact (isLeftRegular_of_non_zero_divisor (p : P) htor).dvd_cancel_left.mp hx
  let A : FrobRing p := completion φ hφ₂ hT
  let ι : P →ₐ[ℤ_[p]] A := completionOf φ hφ₂ hT
  let φ₂ : P →+* A := φ₁
  have hAφ (x : P) : A.φ (ι x) = φ₂ x := completion_φ φ hφ₂ _ x
  let e₀ : P →+* Bar p A := A.red.comp ι.toRingHom
  have he₀ (x : P) (hx : π x = 0) : e₀ x = 0 := by
    obtain ⟨y, rfl⟩ := (hkerπ x).mp hx
    rw [map_mul, map_natCast, natCast_bar, zero_mul]
  let e₁ : R →+* Bar p A := RingHom.liftOfSurjective π hπs ⟨e₀, fun x hx => he₀ x hx⟩
  have he₁ (x : P) : e₁ (π x) = A.red (ι x) :=
    RingHom.liftOfRightInverse_comp_apply π _ _ ⟨e₀, fun x hx => he₀ x hx⟩ x
  have he₁b : Function.Bijective e₁ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro r hr
      obtain ⟨x, rfl⟩ := hπs r
      rw [he₁, Ideal.Quotient.eq_zero_iff_dvd] at hr
      rw [hkerπ]
      have h1 := dvd_of_completionOf φ hφ₂ hT 1 (c := x)
        (by rw [pow_one]; exact hr)
      rwa [pow_one] at h1
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, hx⟩ := exists_completionOf φ hφ₂ hT 1 y
      refine ⟨π x, ?_⟩
      rw [he₁, eq_comm, bar_eq]
      rwa [pow_one] at hx
  let f : Hom B A := Hom.ofRingHom (ι.toRingHom.comp (algebraMap B P)) fun x =>
    (hAφ _).trans (hφ₁ x)
  refine ⟨A, f, RingEquiv.ofBijective e₁ he₁b, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change e₁ (algebraMap (Bar p B) R (B.red x)) = A.red (ι (algebraMap B P x))
  rw [← hπ, he₁]

end FrobRing

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Flatness modulo powers of a prime

Let `f : A → B` be a map of rings such that `B` has no `p`-torsion. If `A / p → B / p` is flat, then
`A / p ^ n → B / p ^ n` is flat for every `n` (`flat_mod_pow`). For `n > 0`, the same implication
holds for faithful flatness (`faithfullyFlat_mod_pow`).
-/

@[expose] public section

open Finset

namespace MathlibExt.CrystallineComparison.Internal

/-- **Relations modulo powers of `p`.** For a ring map into a `p`-torsion-free ring, triviality of
all finite relations modulo `p` implies triviality modulo every power of `p`. -/
private theorem relation_lift {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : ℕ)
    (htor : ∀ x : B, (p : B) * x = 0 → x = 0)
    (h1 : ∀ (ι : Type) [Fintype ι] (a : ι → A) (x : ι → B), (p : B) ∣ ∑ i, f (a i) * x i →
      ∃ (κ : Type) (_ : Fintype κ) (b : ι → κ → A) (y : κ → B),
        (∀ i, (p : B) ∣ x i - ∑ j, f (b i j) * y j) ∧ ∀ j, (p : A) ∣ ∑ i, a i * b i j) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (a : ι → A) (x : ι → B), (p : B) ^ n ∣ ∑ i, f (a i) * x i →
      ∃ (κ : Type) (_ : Fintype κ) (b : ι → κ → A) (y : κ → B),
        (∀ i, (p : B) ^ n ∣ x i - ∑ j, f (b i j) * y j) ∧ ∀ j, (p : A) ^ n ∣ ∑ i, a i * b i j := by
  induction n with
  | zero =>
    intro ι _ a x _
    exact ⟨Empty, inferInstance, fun _ e => e.elim, fun e => e.elim,
      fun i => by rw [pow_zero]; exact one_dvd _, fun e => e.elim⟩
  | succ n ih =>
    intro ι _ a x hx
    obtain ⟨J, _, b, y, hb, hab⟩ := h1 ι a x ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans hx)
    choose x' hx' using hb
    choose c hc using hab
    have hx'' (i : ι) : x i = ∑ j, f (b i j) * y j + p * x' i := by rw [← hx']; ring
    have e1 : ∑ i, f (a i) * x i = p * (∑ j, f (c j) * y j + ∑ i, f (a i) * x' i) := by
      have e2 : ∑ i, f (a i) * ∑ j, f (b i j) * y j = ∑ j, f (∑ i, a i * b i j) * y j := by
        simp_rw [map_sum, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      simp_rw [hx'', mul_add, sum_add_distrib, e2, hc, map_mul, map_natCast, mul_sum]
      congr 1
      · exact sum_congr rfl fun j _ => by ring
      · exact sum_congr rfl fun i _ => by ring
    have e3 : (p : B) ^ n ∣ ∑ t : J ⊕ ι, f (Sum.elim c a t) * Sum.elim y x' t := by
      rw [Fintype.sum_sum_type]
      obtain ⟨w, hw⟩ := hx
      refine ⟨w, sub_eq_zero.mp (htor _ ?_)⟩
      have e4 := e1.symm.trans hw
      rw [pow_succ', mul_assoc] at e4
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [mul_sub, e4, sub_self]
    obtain ⟨K, _, d, w, hd, hdc⟩ := ih (J ⊕ ι) (Sum.elim c a) (Sum.elim y x') e3
    choose r hr using hd
    refine ⟨K ⊕ J, inferInstance, fun i => Sum.elim
      (fun k => ∑ j, b i j * d (Sum.inl j) k + p * d (Sum.inr i) k) fun j => (p : A) ^ n * b i j,
      Sum.elim w fun j => r (Sum.inl j), fun i => ⟨r (Sum.inr i), ?_⟩, fun t => ?_⟩
    · have hy (j : J) : y j = ∑ k, f (d (Sum.inl j) k) * w k + (p : B) ^ n * r (Sum.inl j) := by
        rw [← hr]; simp
      have hx1 : x' i = ∑ k, f (d (Sum.inr i) k) * w k + (p : B) ^ n * r (Sum.inr i) := by
        rw [← hr]; simp
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_mul, map_sum, map_pow, map_natCast]
      have e5 : ∑ j, f (b i j) * y j = ∑ k, (∑ j, f (b i j) * f (d (Sum.inl j) k)) * w k +
          ∑ j, (p : B) ^ n * f (b i j) * r (Sum.inl j) := by
        simp_rw [hy, mul_add, sum_add_distrib, mul_sum, sum_mul]
        rw [sum_comm]
        congr 1
        · exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
        · exact sum_congr rfl fun j _ => by ring
      have e6 : ∑ k, (∑ j, f (b i j) * f (d (Sum.inl j) k) + p * f (d (Sum.inr i) k)) * w k =
          ∑ k, (∑ j, f (b i j) * f (d (Sum.inl j) k)) * w k +
            p * ∑ k, f (d (Sum.inr i) k) * w k := by
        simp_rw [add_mul, sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun k _ => by ring
      rw [e6, hx'' i, e5, hx1, pow_succ]
      ring
    · cases t with
      | inl k =>
        have e7 := hdc k
        rw [Fintype.sum_sum_type] at e7
        obtain ⟨s, hs⟩ := e7
        refine ⟨s, ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr] at hs ⊢
        have e8 : ∑ i, a i * (∑ j, b i j * d (Sum.inl j) k + p * d (Sum.inr i) k) =
            ∑ j, (∑ i, a i * b i j) * d (Sum.inl j) k + p * ∑ i, a i * d (Sum.inr i) k := by
          simp_rw [mul_add, sum_add_distrib, mul_sum, sum_mul]
          rw [sum_comm]
          congr 1
          · exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
          · exact sum_congr rfl fun i _ => by ring
        have e9 : ∑ j, (∑ i, a i * b i j) * d (Sum.inl j) k = p * ∑ j, c j * d (Sum.inl j) k := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [hc]; ring
        rw [e8, e9, ← mul_add, hs, pow_succ]
        ring
      | inr j =>
        refine ⟨c j, ?_⟩
        simp only [Sum.elim_inr]
        have e8 : ∑ i, a i * ((p : A) ^ n * b i j) = (p : A) ^ n * ∑ i, a i * b i j := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
        rw [e8, hc, pow_succ]
        ring

section

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : ℕ)
  (htor : ∀ x : B, (p : B) * x = 0 → x = 0)
  (g : A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)})
  (hg : ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a))

include htor hg

private theorem flat_mod_pow (hflat : g.Flat) (n : ℕ)
    (g' : A ⧸ Ideal.span {(p : A) ^ n} →+* B ⧸ Ideal.span {(p : B) ^ n})
    (hg' : ∀ a, g' (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a)) : g'.Flat := by
  have h1 : ∀ (ι : Type) [Fintype ι] (a : ι → A) (x : ι → B), (p : B) ∣ ∑ i, f (a i) * x i →
      ∃ (κ : Type) (_ : Fintype κ) (b : ι → κ → A) (y : κ → B),
        (∀ i, (p : B) ∣ x i - ∑ j, f (b i j) * y j) ∧ ∀ j, (p : A) ∣ ∑ i, a i * b i j := by
    intro ι _ a x hx
    let _ := g.toAlgebra
    have : Module.Flat (A ⧸ Ideal.span {(p : A)}) (B ⧸ Ideal.span {(p : B)}) := hflat
    have h2 : ∑ i, (Ideal.Quotient.mk (Ideal.span {(p : A)}) (a i)) •
        (Ideal.Quotient.mk (Ideal.span {(p : B)}) (x i)) = 0 := by
      have h3 : ∑ i, (Ideal.Quotient.mk (Ideal.span {(p : A)}) (a i)) •
          (Ideal.Quotient.mk (Ideal.span {(p : B)}) (x i)) =
            Ideal.Quotient.mk (Ideal.span {(p : B)}) (∑ i, f (a i) * x i) := by
        rw [map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul]
        exact congrArg (· * _) (hg _)
      rw [h3, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hx
    obtain ⟨k, b, y, hb, hab⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h2
    choose b' hb' using fun i j => Ideal.Quotient.mk_surjective (b i j)
    choose y' hy' using fun j => Ideal.Quotient.mk_surjective (y j)
    refine ⟨Fin k, inferInstance, b', y', fun i => ?_, fun j => ?_⟩
    · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
        map_sum]
      refine (hb i).trans (sum_congr rfl fun j _ => ?_)
      rw [Algebra.smul_def, map_mul, hy', ← hb', ← hg]
      rfl
    · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hab j]
      exact sum_congr rfl fun i _ => by rw [map_mul, hb']
  have h2 := relation_lift f p htor h1 n
  let _ := g'.toAlgebra
  change Module.Flat (A ⧸ Ideal.span {(p : A) ^ n}) (B ⧸ Ideal.span {(p : B) ^ n})
  refine Module.Flat.of_forall_isTrivialRelation fun {l a x} hax => ?_
  choose a' ha' using fun i => Ideal.Quotient.mk_surjective (a i)
  choose x' hx' using fun i => Ideal.Quotient.mk_surjective (x i)
  obtain ⟨κ, _, b, y, hb, hab⟩ := h2 (Fin l) a' x' (by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hax]
    refine sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hx', ← ha', ← hg']
    rfl)
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun i j => Ideal.Quotient.mk _ (b i (e.symm j)),
    fun j => Ideal.Quotient.mk _ (y (e.symm j)), fun i => ?_, fun j => ?_⟩
  · have h3 := hb i
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hx',
      map_sum] at h3
    rw [h3, ← e.symm.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, ← hg']
    rfl
  · have h3 := hab (e.symm j)
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h3
    rw [← h3]
    exact sum_congr rfl fun i _ => by rw [map_mul, ha']

private theorem faithfullyFlat_mod_pow (hflat : g.FaithfullyFlat) (n : ℕ) (hn : 0 < n)
    (g' : A ⧸ Ideal.span {(p : A) ^ n} →+* B ⧸ Ideal.span {(p : B) ^ n})
    (hg' : ∀ a, g' (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a)) : g'.FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective] at hflat ⊢
  refine ⟨flat_mod_pow f p htor g hg hflat.1 n g' hg', fun q => ?_⟩
  have hle {R : Type} [CommRing R] : Ideal.span {(p : R) ^ n} ≤ Ideal.span {(p : R)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self _ hn.ne'
  let πA := Ideal.Quotient.factor (hle (R := A))
  let πB := Ideal.Quotient.factor (hle (R := B))
  have hq : q ∈ Set.range (PrimeSpectrum.comap πA) := by
    rw [range_comap_of_surjective _ _ (Ideal.Quotient.factor_surjective hle)]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk (Ideal.span {(p : A)}) x = 0 := hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    obtain ⟨y, rfl⟩ := h1
    refine q.2.mem_of_pow_mem n ?_
    have h2 : Ideal.Quotient.mk (Ideal.span {(p : A) ^ n}) (p * y) ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_pow]
      exact dvd_mul_right _ _
    rw [h2]
    exact zero_mem _
  obtain ⟨q₁, rfl⟩ := hq
  obtain ⟨q₂, rfl⟩ := hflat.2 q₁
  refine ⟨PrimeSpectrum.comap πB q₂, ?_⟩
  have h1 : πB.comp g' = g.comp πA := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
    change πB (g' (Ideal.Quotient.mk _ a)) = g (πA (Ideal.Quotient.mk _ a))
    rw [hg', Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, hg]
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, h1]

end

/-! ### Base change of quotients -/

section BaseChange

open TensorProduct

variable {A A₁ A₂ : Type} [CommRing A] [CommRing A₁] [CommRing A₂] [Algebra A A₁] [Algebra A A₂]
  (I : Ideal A) (g₁ : A ⧸ I →+* A₁ ⧸ I.map (algebraMap A A₁))
  (hg₁ : ∀ a, g₁ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A A₁ a))
  (g : A₂ ⧸ I.map (algebraMap A A₂) →+*
    (A₂ ⊗[A] A₁) ⧸ I.map (algebraMap A (A₂ ⊗[A] A₁)))
  (hg : ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a ⊗ₜ 1))

include hg₁ hg

/-- A presentation of the reduced tensor product preserving flatness and faithful flatness of the
reduced map, with descent of membership in the faithfully flat case. -/
private theorem exists_baseChange_quotient : ∃ (T : Type) (_ : CommRing T)
    (i : A₂ ⧸ I.map (algebraMap A A₂) →+* T)
    (θ : T →+* (A₂ ⊗[A] A₁) ⧸ I.map (algebraMap A (A₂ ⊗[A] A₁))), Function.Bijective θ ∧
      θ.comp i = g ∧ (g₁.Flat → i.Flat) ∧ (g₁.FaithfullyFlat → i.FaithfullyFlat) ∧
      (g₁.FaithfullyFlat → ∀ W : AddSubgroup (A₂ ⧸ I.map (algebraMap A A₂)),
        (∀ a, ∀ w ∈ W, Ideal.Quotient.mk _ (algebraMap A A₂ a) * w ∈ W) → ∀ x,
          g x ∈ AddSubgroup.closure {y | ∃ w ∈ W, ∃ s, y = g w * Ideal.Quotient.mk _ (1 ⊗ₜ s)} →
            x ∈ W) := by
  let Ā := A ⧸ I
  let g₂ : A ⧸ I →+* A₂ ⧸ I.map (algebraMap A A₂) := Ideal.quotientMap _ (algebraMap A A₂)
    Ideal.le_comap_map
  let _ : Algebra (A ⧸ I) (A₁ ⧸ I.map (algebraMap A A₁)) := g₁.toAlgebra
  let _ : Algebra (A ⧸ I) (A₂ ⧸ I.map (algebraMap A A₂)) := g₂.toAlgebra
  let J := I.map (algebraMap A (A₂ ⊗[A] A₁))
  let g₀ : A ⧸ I →+* (A₂ ⊗[A] A₁) ⧸ J := Ideal.quotientMap _ (algebraMap A (A₂ ⊗[A] A₁))
    Ideal.le_comap_map
  let _ : Algebra (A ⧸ I) ((A₂ ⊗[A] A₁) ⧸ J) := g₀.toAlgebra
  let T := (A₂ ⧸ I.map (algebraMap A A₂)) ⊗[A ⧸ I] (A₁ ⧸ I.map (algebraMap A A₁))
  have hJ₁ : (I.map (algebraMap A A₁)).map
      (Algebra.TensorProduct.includeRight : A₁ →ₐ[A] A₂ ⊗[A] A₁).toRingHom ≤ J := by
    rw [Ideal.map_map]
    exact (congrArg (fun q => Ideal.map q I)
      (RingHom.ext fun a =>
        (Algebra.TensorProduct.includeRight : A₁ →ₐ[A] A₂ ⊗[A] A₁).commutes a)).le
  let u₂ : A₂ ⧸ I.map (algebraMap A A₂) →ₐ[A ⧸ I] (A₂ ⊗[A] A₁) ⧸ J :=
    { g with
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change g (Ideal.Quotient.mk _ (algebraMap A A₂ a)) = Ideal.Quotient.mk _ (algebraMap A _ a)
        rw [hg]
        rfl }
  let u₁ : A₁ ⧸ I.map (algebraMap A A₁) →ₐ[A ⧸ I] (A₂ ⊗[A] A₁) ⧸ J :=
    { Ideal.quotientMap J (Algebra.TensorProduct.includeRight : A₁ →ₐ[A] A₂ ⊗[A] A₁).toRingHom
        (Ideal.map_le_iff_le_comap.mp hJ₁) with
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.quotientMap J _ _ (g₁ (Ideal.Quotient.mk _ a)) =
          Ideal.Quotient.mk _ (algebraMap A _ a)
        rw [hg₁, Ideal.quotientMap_mk]
        exact congrArg _ ((Algebra.TensorProduct.includeRight : A₁ →ₐ[A] A₂ ⊗[A] A₁).commutes a) }
  let θ : T →ₐ[A ⧸ I] (A₂ ⊗[A] A₁) ⧸ J := Algebra.TensorProduct.productMap u₂ u₁
  have hθ (a₂ : A₂) (a₁ : A₁) : θ (Ideal.Quotient.mk _ a₂ ⊗ₜ Ideal.Quotient.mk _ a₁) =
      Ideal.Quotient.mk _ (a₂ ⊗ₜ a₁) := by
    refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
    change g (Ideal.Quotient.mk _ a₂) * Ideal.Quotient.mk _ (1 ⊗ₜ a₁) = _
    rw [hg, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let _ : Algebra A T := ((algebraMap (A ⧸ I) T).comp (Ideal.Quotient.mk I)).toAlgebra
  let w₂ : A₂ →ₐ[A] T :=
    { (Algebra.TensorProduct.includeLeftRingHom : _ →+* T).comp (Ideal.Quotient.mk _) with
      commutes' := fun a => (Algebra.TensorProduct.includeLeft : _ →ₐ[A ⧸ I] T).commutes
        (Ideal.Quotient.mk I a) }
  let w₁ : A₁ →ₐ[A] T :=
    { (Algebra.TensorProduct.includeRight : _ →ₐ[A ⧸ I] T).toRingHom.comp (Ideal.Quotient.mk _) with
      commutes' := fun a => by
        change (Algebra.TensorProduct.includeRight : _ →ₐ[A ⧸ I] T)
          (Ideal.Quotient.mk _ (algebraMap A A₁ a)) = _
        rw [← hg₁]
        exact (Algebra.TensorProduct.includeRight : _ →ₐ[A ⧸ I] T).commutes
          (Ideal.Quotient.mk I a) }
  let ψ₀ : A₂ ⊗[A] A₁ →ₐ[A] T := Algebra.TensorProduct.productMap w₂ w₁
  have hψ₀ (a₂ : A₂) (a₁ : A₁) : ψ₀ (a₂ ⊗ₜ a₁) =
      Ideal.Quotient.mk _ a₂ ⊗ₜ Ideal.Quotient.mk _ a₁ := by
    refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
    change (Ideal.Quotient.mk _ a₂ ⊗ₜ 1 : T) * (1 ⊗ₜ Ideal.Quotient.mk _ a₁ : T) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hψJ : ∀ x ∈ J, ψ₀ x = 0 := by
    have h : J ≤ RingHom.ker ψ₀ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change ψ₀ (algebraMap A _ a) = 0
      rw [ψ₀.commutes]
      change algebraMap (A ⧸ I) T (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    exact h
  have hinv (x : A₂ ⊗[A] A₁) : θ (ψ₀ x) = Ideal.Quotient.mk _ x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [hψ₀, hθ]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hsurj (t : T) : ∃ x, ψ₀ x = t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨a ⊗ₜ b, hψ₀ a b⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨x, rfl⟩ := hsurj t
    have h1 : Ideal.Quotient.mk J x = 0 := (hinv x).symm.trans ht
    exact hψJ x (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  refine ⟨T, inferInstance, algebraMap _ T, θ.toRingHom, ⟨hinj, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨ψ₀ x, hinv x⟩
  · refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
    change θ (Ideal.Quotient.mk _ a ⊗ₜ 1) = g (Ideal.Quotient.mk _ a)
    rw [hg, ← map_one (Ideal.Quotient.mk _), hθ]
  · intro h
    have : Module.Flat (A ⧸ I) (A₁ ⧸ I.map (algebraMap A A₁)) := h
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  · intro h
    have : Module.FaithfullyFlat (A ⧸ I) (A₁ ⧸ I.map (algebraMap A A₁)) := h
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  · intro h W hW x hx
    have : Module.FaithfullyFlat (A ⧸ I) (A₁ ⧸ I.map (algebraMap A A₁)) := h
    let W' : Submodule (A ⧸ I) (A₂ ⧸ I.map (algebraMap A A₂)) :=
      { W with
        smul_mem' := fun a w hw => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          exact hW a w hw }
    have hgθ (w : A₂ ⧸ I.map (algebraMap A A₂)) (s : A₁) :
        g w * Ideal.Quotient.mk _ (1 ⊗ₜ s) = θ (w ⊗ₜ Ideal.Quotient.mk _ s) := by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [hθ, hg, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hxθ : g x = θ (x ⊗ₜ 1) := by
      have h1 := hgθ x 1
      rwa [← Algebra.TensorProduct.one_def, map_one, mul_one, map_one] at h1
    have key : ∀ y ∈ AddSubgroup.closure
        {y | ∃ w ∈ W, ∃ s, y = g w * Ideal.Quotient.mk _ (1 ⊗ₜ s)},
          ∃ t : T, θ t = y ∧ (W'.mkQ.rTensor (A₁ ⧸ I.map (algebraMap A A₁))) t = 0 := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨w, hw, s, rfl⟩ := hy
        refine ⟨_, (hgθ w s).symm, ?_⟩
        rw [LinearMap.rTensor_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W').mpr hw,
          zero_tmul]
      | zero => exact ⟨0, map_zero _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨t, rfl, ht⟩ := hy
        obtain ⟨u, rfl, hu⟩ := hz
        exact ⟨t + u, map_add _ _ _, by rw [map_add, ht, hu, add_zero]⟩
      | neg y _ hy =>
        obtain ⟨t, rfl, ht⟩ := hy
        exact ⟨-t, map_neg _ _, by rw [map_neg, ht, neg_zero]⟩
    obtain ⟨t, ht, ht0⟩ := key _ hx
    have h1 : t = x ⊗ₜ 1 := hinj (ht.trans hxθ)
    rw [h1, LinearMap.rTensor_tmul] at ht0
    have h2 := congrArg (TensorProduct.comm (A ⧸ I) _ _) ht0
    rw [TensorProduct.comm_tmul, map_zero] at h2
    have h3 := Module.FaithfullyFlat.tensorProduct_mk_injective (A := A ⧸ I)
      (B := A₁ ⧸ I.map (algebraMap A A₁)) ((A₂ ⧸ I.map (algebraMap A A₂)) ⧸ W')
      (h2.trans (tmul_zero _ _).symm)
    exact (Submodule.Quotient.mk_eq_zero W').mp h3

/-- Flatness of the reduction is stable under base change. -/
private theorem flat_baseChange_quotient (h : g₁.Flat) : g.Flat := by
  obtain ⟨T, _, i, θ, hθ, rfl, h1, -, -⟩ := exists_baseChange_quotient I g₁ hg₁ g hg
  exact (h1 h).comp (RingHom.Flat.of_bijective hθ)

/-- Faithful flatness of the reduction is stable under base change. -/
private theorem faithfullyFlat_baseChange_quotient (h : g₁.FaithfullyFlat) : g.FaithfullyFlat := by
  obtain ⟨T, _, i, θ, hθ, rfl, -, h1, -⟩ := exists_baseChange_quotient I g₁ hg₁ g hg
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ (h1 h)
    (RingHom.FaithfullyFlat.of_bijective hθ)

/-- **Descent of membership.** If `g₁` is faithfully flat, an element of the reduction of `A₂`
belongs to an `A`-submodule `W` if its image lies in the additive subgroup generated by the products
of images of elements of `W` with the classes of `1 ⊗ s`. -/
private theorem mem_of_baseChange_quotient (h : g₁.FaithfullyFlat)
    (W : AddSubgroup (A₂ ⧸ I.map (algebraMap A A₂)))
    (hW : ∀ a, ∀ w ∈ W, Ideal.Quotient.mk _ (algebraMap A A₂ a) * w ∈ W) (x)
    (hx : g x ∈ AddSubgroup.closure {y | ∃ w ∈ W, ∃ s, y = g w * Ideal.Quotient.mk _ (1 ⊗ₜ s)}) :
    x ∈ W := by
  obtain ⟨T, _, i, θ, hθ, hi, -, -, h1⟩ := exists_baseChange_quotient I g₁ hg₁ g hg
  exact h1 h W hW x hx

variable (n : ℕ)

omit hg₁ hg in
private theorem span_natCast_map {A' A'' : Type} [CommRing A'] [CommRing A''] (q : A' →+* A'') :
    (Ideal.span {(n : A')}).map q = Ideal.span {(n : A'')} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

end BaseChange

section BaseChangeNat

open TensorProduct

variable {A A₁ A₂ : Type} [CommRing A] [CommRing A₁] [CommRing A₂] [Algebra A A₁] [Algebra A A₂]
  (n : ℕ) (g₁ : A ⧸ Ideal.span {(n : A)} →+* A₁ ⧸ Ideal.span {(n : A₁)})
  (hg₁ : ∀ a, g₁ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A A₁ a))
  (g : A₂ ⧸ Ideal.span {(n : A₂)} →+* (A₂ ⊗[A] A₁) ⧸ Ideal.span {(n : A₂ ⊗[A] A₁)})
  (hg : ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a ⊗ₜ 1))

include hg₁ hg

private theorem flat_baseChange_nat (h : g₁.Flat) : g.Flat := by
  revert g₁ g
  rw [← span_natCast_map n (algebraMap A A₁), ← span_natCast_map n (algebraMap A A₂),
    ← span_natCast_map n (algebraMap A (A₂ ⊗[A] A₁))]
  exact fun g₁ hg₁ g hg h => flat_baseChange_quotient _ g₁ hg₁ g hg h

private theorem faithfullyFlat_baseChange_nat (h : g₁.FaithfullyFlat) : g.FaithfullyFlat := by
  revert g₁ g
  rw [← span_natCast_map n (algebraMap A A₁), ← span_natCast_map n (algebraMap A A₂),
    ← span_natCast_map n (algebraMap A (A₂ ⊗[A] A₁))]
  exact fun g₁ hg₁ g hg h => faithfullyFlat_baseChange_quotient _ g₁ hg₁ g hg h

private theorem mem_of_baseChange_nat (h : g₁.FaithfullyFlat)
    (W : AddSubgroup (A₂ ⧸ Ideal.span {(n : A₂)}))
    (hW : ∀ a, ∀ w ∈ W, Ideal.Quotient.mk _ (algebraMap A A₂ a) * w ∈ W) (x)
    (hx : g x ∈ AddSubgroup.closure {y | ∃ w ∈ W, ∃ s, y = g w * Ideal.Quotient.mk _ (1 ⊗ₜ s)}) :
    x ∈ W := by
  revert g₁ g
  revert W x
  rw [← span_natCast_map n (algebraMap A A₁), ← span_natCast_map n (algebraMap A A₂),
    ← span_natCast_map n (algebraMap A (A₂ ⊗[A] A₁))]
  exact fun W hW x g₁ hg₁ g hg h hx => mem_of_baseChange_quotient _ g₁ hg₁ g hg h W hW x hx

end BaseChangeNat

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Pushouts of complete rings with a Frobenius lift

For prime `p`, two maps `B → B₁` and `B → B₂` of `FrobRing`s, the first faithfully flat modulo `p`,
have a pushout in which the map out of `B₂` is faithfully flat modulo `p`
(`FrobRing.exists_pushout`).
-/

@[expose] public noncomputable section

open TensorProduct

namespace MathlibExt.CrystallineComparison.Internal

namespace FrobRing

variable {p : ℕ} [hp : Fact p.Prime]

/-- For a ring map with `p`-torsion-free source and flat reduction modulo `p ^ (n + 1)`,
divisibility of `p * x` by `p ^ (n + 1)` implies divisibility of `x` by `p ^ n`. -/
private theorem dvd_of_flat {B₂ C : Type} [CommRing B₂] [CommRing C] (f : B₂ →+* C) (p : ℕ)
    (ht : ∀ x : B₂, (p : B₂) * x = 0 → x = 0) (n : ℕ)
    (g : B₂ ⧸ Ideal.span {((p ^ (n + 1) : ℕ) : B₂)} →+* C ⧸ Ideal.span {((p ^ (n + 1) : ℕ) : C)})
    (hg : ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a)) (hf : g.Flat) (x : C)
    (hx : (p : C) ^ (n + 1) ∣ p * x) : (p : C) ^ n ∣ x := by
  let _ := g.toAlgebra
  have : Module.Flat (B₂ ⧸ Ideal.span {((p ^ (n + 1) : ℕ) : B₂)})
    (C ⧸ Ideal.span {((p ^ (n + 1) : ℕ) : C)}) := hf
  have h1 : ∑ _i : Unit, (Ideal.Quotient.mk (Ideal.span {((p ^ (n + 1) : ℕ) : B₂)}) (p : B₂)) •
      (Ideal.Quotient.mk (Ideal.span {((p ^ (n + 1) : ℕ) : C)}) x) = 0 := by
    rw [Fintype.sum_unique, Algebra.smul_def]
    change g (Ideal.Quotient.mk _ (p : B₂)) * _ = 0
    rw [hg, map_natCast, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      Nat.cast_pow]
    exact hx
  obtain ⟨k, b, y, hb, hab⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h1
  choose b' hb' using fun j => Ideal.Quotient.mk_surjective (b () j)
  choose y' hy' using fun j => Ideal.Quotient.mk_surjective (y j)
  have h2 (j : Fin k) : (p : B₂) ^ n ∣ b' j := by
    have h3 := hab j
    rw [Fintype.sum_unique] at h3
    change Ideal.Quotient.mk _ (p : B₂) * b () j = 0 at h3
    rw [← hb', ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      Nat.cast_pow] at h3
    obtain ⟨c, hc⟩ := h3
    refine ⟨c, sub_eq_zero.mp (ht _ ?_)⟩
    rw [mul_sub, hc, pow_succ']
    ring
  have h3 : (p : C) ^ (n + 1) ∣ x - ∑ j, f (b' j) * y' j := by
    rw [← Nat.cast_pow, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      sub_eq_zero, map_sum]
    refine (hb ()).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Algebra.smul_def, map_mul, hy', ← hb']
    exact congrArg (· * _) (hg _)
  have h4 : (p : C) ^ n ∣ ∑ j, f (b' j) * y' j := Finset.dvd_sum fun j _ => by
    have h5 := map_dvd f (h2 j)
    rw [map_pow, map_natCast] at h5
    exact dvd_mul_of_dvd_left h5 _
  have h5 : x = (x - ∑ j, f (b' j) * y' j) + ∑ j, f (b' j) * y' j := by ring
  rw [h5]
  exact dvd_add ((pow_dvd_pow _ (Nat.le_succ n)).trans h3) h4

/-- **Pushouts of `FrobRing`s with one leg faithfully flat modulo `p`.** -/
private theorem exists_pushout {B B₁ B₂ : FrobRing p} (f₁ : Hom B B₁) (f₂ : Hom B B₂)
    (hf : f₁.bar.FaithfullyFlat) : ∃ (D : FrobRing p) (j₁ : Hom B₁ D) (j₂ : Hom B₂ D),
      (∀ x, j₁ (f₁ x) = j₂ (f₂ x)) ∧
      (∀ (E : FrobRing p) (k₁ : Hom B₁ E) (k₂ : Hom B₂ E), (∀ x, k₁ (f₁ x) = k₂ (f₂ x)) →
        ∃ k : Hom D E, (∀ x, k (j₁ x) = k₁ x) ∧ ∀ x, k (j₂ x) = k₂ x) ∧
      (∀ (E : FrobRing p) (k k' : Hom D E), (∀ x, k (j₁ x) = k' (j₁ x)) →
        (∀ x, k (j₂ x) = k' (j₂ x)) → k = k') ∧
      j₂.bar.FaithfullyFlat ∧
      (∀ y : Bar p D, y ∈ AddSubgroup.closure {y | ∃ a b, y = j₂.bar a * j₁.bar b}) ∧
      ∀ W : AddSubgroup (Bar p B₂), (∀ a, ∀ w ∈ W, f₂.bar a * w ∈ W) → ∀ x,
        j₂.bar x ∈ AddSubgroup.closure {y | ∃ w ∈ W, ∃ s, y = j₂.bar w * j₁.bar s} → x ∈ W := by
  let _ : Algebra B B₁ := f₁.toAlg.toRingHom.toAlgebra
  let _ : Algebra B B₂ := f₂.toAlg.toRingHom.toAlgebra
  let C := B₂ ⊗[B] B₁
  let _ : Algebra ℤ_[p] C := ((algebraMap B C).comp (algebraMap ℤ_[p] B)).toAlgebra
  let E := Compl p C
  let i₂ : B₂ →+* C := Algebra.TensorProduct.includeLeftRingHom
  let i₁ : B₁ →+* C := (Algebra.TensorProduct.includeRight : B₁ →ₐ[B] C).toRingHom
  have hi (b : B) : i₂ (f₂ b) = i₁ (f₁ b) := by
    have h1 : i₂ (f₂ b) = algebraMap B C b :=
      (Algebra.TensorProduct.includeLeft : B₂ →ₐ[B] C).commutes b
    exact h1.trans ((Algebra.TensorProduct.includeRight : B₁ →ₐ[B] C).commutes b).symm
  have hi' (a : B₂) (b : B₁) : (a ⊗ₜ b : C) = i₂ a * i₁ b := by
    change _ = (a ⊗ₜ 1 : C) * (1 ⊗ₜ b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  -- maps out of the tensor product
  have hlift {T : Type} [CommRing T] (k₁ : B₁ →+* T) (k₂ : B₂ →+* T)
      (h : ∀ b, k₁ (f₁ b) = k₂ (f₂ b)) :
      ∃ k : C →+* T, (∀ x, k (i₁ x) = k₁ x) ∧ ∀ x, k (i₂ x) = k₂ x := by
    let _ : Algebra B T := (k₂.comp f₂.toAlg.toRingHom).toAlgebra
    let k₂' : B₂ →ₐ[B] T := { k₂ with commutes' := fun _ => rfl }
    let k₁' : B₁ →ₐ[B] T := { k₁ with commutes' := h }
    refine ⟨(Algebra.TensorProduct.productMap k₂' k₁').toRingHom, fun x => ?_, fun x => ?_⟩
    · exact AlgHom.congr_fun (Algebra.TensorProduct.productMap_right k₂' k₁') x
    · exact AlgHom.congr_fun (Algebra.TensorProduct.productMap_left k₂' k₁') x
  have hext {T : Type} [CommRing T] (k k' : C →+* T) (h1 : ∀ x, k (i₁ x) = k' (i₁ x))
      (h2 : ∀ x, k (i₂ x) = k' (i₂ x)) : k = k' := by
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [hi', map_mul, map_mul, h1, h2]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  -- the Frobenius lift
  obtain ⟨φ₀, hφ₁, hφ₂⟩ := hlift ((toCompl p C).toRingHom.comp (i₁.comp B₁.φ.toRingHom))
    ((toCompl p C).toRingHom.comp (i₂.comp B₂.φ.toRingHom)) fun b => by
      change toCompl p C (i₁ (B₁.φ (f₁ b))) = toCompl p C (i₂ (B₂.φ (f₂ b)))
      rw [Hom.φ_apply, Hom.φ_apply, hi]
  have hZp (r : ℤ_[p]) : algebraMap ℤ_[p] C r = i₂ (algebraMap ℤ_[p] B₂ r) := by
    rw [← ringHom_algebraMap f₂.toAlg.toRingHom r]
    exact ((Algebra.TensorProduct.includeLeft : B₂ →ₐ[B] C).commutes _).symm
  let φ : C →ₐ[ℤ_[p]] E := { φ₀ with
    commutes' := fun r => by
      change φ₀ (algebraMap ℤ_[p] C r) = _
      rw [hZp, hφ₂]
      change toCompl p C (i₂ (B₂.φ (algebraMap ℤ_[p] B₂ r))) = _
      rw [B₂.φ.commutes, ← hZp]
      exact (toCompl p C).commutes r }
  have hφ (x : C) : (p : E) ∣ φ x - toCompl p C x ^ p := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have h1 : φ (a ⊗ₜ b) = toCompl p C (i₂ (B₂.φ a) * i₁ (B₁.φ b)) := by
        rw [hi', map_mul, map_mul]
        exact congrArg₂ (· * ·) (hφ₂ a) (hφ₁ b)
      rw [h1, hi', ← map_pow, ← map_sub, mul_pow, ← map_pow, ← map_pow]
      have h2 : (p : C) ∣ i₂ (B₂.φ a) * i₁ (B₁.φ b) - i₂ (a ^ p) * i₁ (b ^ p) := by
        have h3 := map_dvd i₂ (B₂.φ_sub_pow a)
        have h4 := map_dvd i₁ (B₁.φ_sub_pow b)
        rw [map_natCast, map_sub] at h3 h4
        have h5 : i₂ (B₂.φ a) * i₁ (B₁.φ b) - i₂ (a ^ p) * i₁ (b ^ p) =
            (i₂ (B₂.φ a) - i₂ (a ^ p)) * i₁ (B₁.φ b) +
              i₂ (a ^ p) * (i₁ (B₁.φ b) - i₁ (b ^ p)) := by ring
        rw [h5]
        exact dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_right h4 _)
      have h3 := map_dvd (toCompl p C) h2
      rwa [map_natCast] at h3
    | add x y hx hy =>
      have h1 := dvd_add_pow_sub (p := p) (toCompl p C x) (toCompl p C y)
      have h2 : φ (x + y) - toCompl p C (x + y) ^ p =
          (φ x - toCompl p C x ^ p) + (φ y - toCompl p C y ^ p) -
            ((toCompl p C x + toCompl p C y) ^ p - (toCompl p C x ^ p + toCompl p C y ^ p)) := by
        rw [map_add, map_add]
        ring
      rw [h2]
      exact dvd_sub (dvd_add hx hy) h1
  -- torsion
  have hcast {R : Type} [CommRing R] (n : ℕ) :
      Ideal.span {((p ^ n : ℕ) : R)} = Ideal.span {(p : R) ^ n} := by rw [Nat.cast_pow]
  have hmap {R T : Type} [CommRing R] [CommRing T] (q : R →+* T) (n : ℕ) :
      Ideal.span {((n : ℕ) : R)} ≤ (Ideal.span {((n : ℕ) : T)}).comap q := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change q (n : R) ∈ Ideal.span {((n : ℕ) : T)}
    rw [map_natCast]
    exact Ideal.mem_span_singleton_self _
  have hT (n : ℕ) (x : C) (hx : (p : C) ^ (n + 1) ∣ p * x) : (p : C) ^ n ∣ x := by
    refine dvd_of_flat i₂ p B₂.torsionFree n (Ideal.quotientMap _ i₂ (hmap i₂ _)) (fun _ => rfl) ?_
      x hx
    refine flat_baseChange_nat (A := B) (A₁ := B₁) (A₂ := B₂) (p ^ (n + 1))
      (Ideal.quotientMap _ f₁.toAlg.toRingHom (hmap f₁.toAlg.toRingHom _)) (fun _ => rfl) _
        (fun _ => rfl) ?_
    have h1 := flat_mod_pow f₁.toAlg.toRingHom p B₁.torsionFree f₁.bar (fun _ => rfl) hf.flat
      (n + 1)
    revert h1
    rw [← hcast, ← hcast]
    exact fun h1 => h1 _ fun _ => rfl
  let D : FrobRing p := completion φ hφ hT
  let ι : C →ₐ[ℤ_[p]] D := completionOf φ hφ hT
  have hιφ (x : C) : D.φ (ι x) = φ₀ x := completion_φ φ hφ hT x
  let j₁ : Hom B₁ D := Hom.ofRingHom (ι.toRingHom.comp i₁) fun x => (hιφ _).trans (hφ₁ x)
  let j₂ : Hom B₂ D := Hom.ofRingHom (ι.toRingHom.comp i₂) fun x => (hιφ _).trans (hφ₂ x)
  have hj₁ (x : B₁) : j₁ x = ι (i₁ x) := rfl
  have hj₂ (x : B₂) : j₂ x = ι (i₂ x) := rfl
  -- the reduction of the completion
  let β₀ : C ⧸ Ideal.span {(p : C)} →+* Bar p D := Ideal.quotientMap _ ι.toRingHom
    (hmap ι.toRingHom p)
  have hβ (x : C) : β₀ (Ideal.Quotient.mk _ x) = D.red (ι x) := rfl
  have hβb : Function.Bijective β₀ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hβ, Ideal.Quotient.eq_zero_iff_dvd] at hx
      have h1 := dvd_of_completionOf φ hφ hT 1 (c := x) (by rw [pow_one]; exact hx)
      rwa [pow_one, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at h1
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, hx⟩ := exists_completionOf φ hφ hT 1 y
      refine ⟨Ideal.Quotient.mk _ x, ?_⟩
      rw [hβ, eq_comm, bar_eq]
      rwa [pow_one] at hx
  let g₂ : Bar p B₂ →+* C ⧸ Ideal.span {(p : C)} := Ideal.quotientMap _ i₂ (hmap i₂ p)
  have hg₂ (x : Bar p B₂) : β₀ (g₂ x) = j₂.bar x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  refine ⟨D, j₁, j₂, fun x => ?_, fun T k₁ k₂ h => ?_, fun T k k' h1 h2 => ?_, ?_, fun y => ?_,
    fun W hW x hx => ?_⟩
  · rw [hj₁, hj₂, hi]
  · obtain ⟨k₀, hk₁, hk₂⟩ := hlift k₁.toAlg.toRingHom k₂.toAlg.toRingHom h
    let k₀' : C →ₐ[ℤ_[p]] T := { k₀ with
      commutes' := fun r => by
        change k₀ (algebraMap ℤ_[p] C r) = _
        rw [hZp, hk₂]
        exact k₂.toAlg.commutes r }
    let k : D →ₐ[ℤ_[p]] T := completionLift φ hφ hT T k₀'
    have hk (x : C) : k (ι x) = k₀ x := completionLift_of φ hφ hT T k₀' x
    have hkφ (x : C) : T.φ (k (ι x)) = k (D.φ (ι x)) := by
      have h1 : (T.φ.toRingHom.comp k.toRingHom).comp ι.toRingHom =
          (k.toRingHom.comp D.φ.toRingHom).comp ι.toRingHom := by
        refine hext _ _ (fun x => ?_) fun x => ?_
        · change T.φ (k (ι (i₁ x))) = k (D.φ (ι (i₁ x)))
          rw [hk, hk₁, ← hj₁, Hom.φ_apply, hj₁, hk, hk₁]
          exact k₁.φ_apply x
        · change T.φ (k (ι (i₂ x))) = k (D.φ (ι (i₂ x)))
          rw [hk, hk₂, ← hj₂, Hom.φ_apply, hj₂, hk, hk₂]
          exact k₂.φ_apply x
      exact RingHom.congr_fun h1 x
    have hkφ' : T.φ.toRingHom.comp k.toRingHom = k.toRingHom.comp D.φ.toRingHom :=
      completion_hom_ext φ hφ hT T hkφ
    exact ⟨⟨k, fun x => RingHom.congr_fun hkφ' x⟩, fun x => (hk _).trans (hk₁ x),
      fun x => (hk _).trans (hk₂ x)⟩
  · have h3 : k.toAlg.toRingHom.comp ι.toRingHom = k'.toAlg.toRingHom.comp ι.toRingHom :=
      hext _ _ h1 h2
    have h4 : k.toAlg.toRingHom = k'.toAlg.toRingHom :=
      completion_hom_ext φ hφ hT T fun c => RingHom.congr_fun h3 c
    exact DFunLike.ext _ _ fun x => RingHom.congr_fun h4 x
  · have h1 : j₂.bar = β₀.comp g₂ := RingHom.ext fun x => (hg₂ x).symm
    rw [h1]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _
      (faithfullyFlat_baseChange_nat (A := B) (A₁ := B₁) (A₂ := B₂) p f₁.bar (fun _ => rfl) g₂
        (fun _ => rfl) hf) (RingHom.FaithfullyFlat.of_bijective hβb)
  · obtain ⟨y, rfl⟩ := hβb.2 y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      refine AddSubgroup.subset_closure ⟨B₂.red a, B₁.red b, ?_⟩
      rw [hi', map_mul, map_mul]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
  · refine mem_of_baseChange_nat (A := B) (A₁ := B₁) (A₂ := B₂) p f₁.bar (fun _ => rfl) g₂
      (fun _ => rfl) hf W (fun a w hw => hW (B.red a) w hw) x ?_
    have key : ∀ y ∈ AddSubgroup.closure {y | ∃ w ∈ W, ∃ s, y = j₂.bar w * j₁.bar s},
        ∃ z ∈ AddSubgroup.closure {y | ∃ w ∈ W, ∃ s : B₁, y = g₂ w * Ideal.Quotient.mk _ (1 ⊗ₜ s)},
          β₀ z = y := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨w, hw, s, rfl⟩ := hy
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
        refine ⟨_, AddSubgroup.subset_closure ⟨w, hw, s, rfl⟩, ?_⟩
        rw [map_mul, hg₂]
        rfl
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨u, hu, rfl⟩ := hz
        exact ⟨t + u, add_mem ht hu, map_add _ _ _⟩
      | neg y _ hy =>
        obtain ⟨t, ht, rfl⟩ := hy
        exact ⟨-t, neg_mem ht, map_neg _ _⟩
    obtain ⟨z, hz, hz'⟩ := key _ hx
    rw [← hg₂] at hz'
    exact hβb.1 hz' ▸ hz

end FrobRing

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Objects of the crystalline prismatic site as rings with a Frobenius lift

For prime `p` and a scheme `X` over `F_p`, an object `P` of the crystalline prismatic site has a
`FrobRing` `rg P` and a point `pt P : Spec (rg P / p) ⟶ X`. A morphism `P ⟶ Q` corresponds to a
Frobenius-compatible ring map `rg Q → rg P` whose reduction pulls `pt Q` back to `pt P` (`mor`,
`homMk`). Conversely, a `FrobRing` `A` with a map `Spec (A / p) ⟶ X` defines an object (`mk`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MathlibExt.RingTheory
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite

namespace MathlibExt.CrystallineComparison.Internal.SiteRings

open FrobRing

variable {p : ℕ} [hp : Fact p.Prime] {X : PrimeFieldScheme p}

/-- The ring with a Frobenius lift underlying an object. -/
def rg (P : Obj p X) : FrobRing p where
  carrier := P.ring
  φ := { DeltaRing.frobenius p P.ring with commutes' := P.frobenius_base }
  φ_sub_pow := DeltaRing.natCast_dvd_frobenius_sub_pow
  torsionFree x hx := P.regular.left (hx.trans (mul_zero _).symm)
  complete := by
    have h := P.complete
    rwa [powerIdeal, pow_one] at h

/-- The Frobenius-compatible ring map `rg Q → rg P` underlying `P ⟶ Q`. -/
def mor {P Q : Obj p X} (f : P ⟶ Q) : FrobRing.Hom (rg Q) (rg P) where
  toAlg := f.map
  comm := by
    have h (x : Q.ring) : DeltaRing.frobenius p P.ring (f.map x) =
        f.map (DeltaRing.frobenius p Q.ring x) := by
      rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_mul, map_pow,
        map_natCast, f.delta_compat]
    exact h

/-- The ring map of a composite of site morphisms is the composite in reverse order. -/
theorem mor_comp {P Q T : Obj p X} (f : P ⟶ Q) (g : Q ⟶ T) (x : rg T) :
    mor (f ≫ g) x = mor f (mor g x) := rfl

/-! ### Points -/

section Pull

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {W : Scheme.{0}}

/-- The restriction of a point along a ring map. -/
def pull (f : R →+* S) (h : Spec (CommRingCat.of R) ⟶ W) : Spec (CommRingCat.of S) ⟶ W :=
  Spec.map (CommRingCat.ofHom f) ≫ h

/-- Pulling an affine point along two successive ring maps equals pulling it along their
composite. -/
theorem pull_pull (f : S →+* T) (g : R →+* S) (h : Spec (CommRingCat.of R) ⟶ W) :
    pull f (pull g h) = pull (f.comp g) h := by
  rw [pull, pull, pull, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

private theorem pull_id (h : Spec (CommRingCat.of R) ⟶ W) : pull (RingHom.id R) h = h := by
  rw [pull, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- Pullback along a ring equivalence takes one affine point to another exactly when pullback along
the inverse takes the second to the first. -/
theorem pull_equiv (e : R ≃+* S) (h : Spec (CommRingCat.of R) ⟶ W)
    (h' : Spec (CommRingCat.of S) ⟶ W) :
    pull e.toRingHom h = h' ↔ h = pull e.symm.toRingHom h' := by
  have h1 : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := RingHom.ext e.symm_apply_apply
  have h2 : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := RingHom.ext e.apply_symm_apply
  constructor
  · rintro rfl
    rw [pull_pull, h1, pull_id]
  · rintro rfl
    rw [pull_pull, h2, pull_id]

end Pull

omit hp in
/-- The two forms of the reduction modulo `p`. -/
def quot1 (B : Type) [CommRing B] : Bar p B ≃+* Reduction p B 1 :=
  Ideal.quotEquivOfEq (by rw [powerIdeal, pow_one])

/-- The two forms of the reduction modulo `p` for an object. -/
def red1 (P : Obj p X) : Bar p (rg P) ≃+* Reduction p P.ring 1 := quot1 P.ring

/-- The point of an object. -/
def pt (P : Obj p X) : Spec (CommRingCat.of (Bar p (rg P))) ⟶ X.left :=
  pull (red1 P).symm.toRingHom P.point

/-- Compatibility with points, in terms of `pt`. -/
theorem point_compat_iff {P Q : Obj p X} (F : FrobRing.Hom (rg Q) (rg P))
    (f : Q.ring →ₐ[ℤ_[p]] P.ring) (hf : ∀ x : Q.ring, f x = F x) :
    pull (reductionMap p f 1) Q.point = P.point ↔ pull F.bar (pt Q) = pt P := by
  have h1 : (reductionMap p f 1) =
      ((red1 P).toRingHom.comp F.bar).comp (red1 Q).symm.toRingHom := by
    refine RingHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk (powerIdeal p P.ring 1)) (hf x)
  rw [h1, ← pull_pull, ← pull_pull, pull_equiv]
  rfl

private theorem mor_pt {P Q : Obj p X} (f : P ⟶ Q) : pull (mor f).bar (pt Q) = pt P :=
  (point_compat_iff (mor f) f.map fun _ => rfl).mp f.point_compat

/-- An algebra map between the rings of two site objects which agrees with a morphism of `FrobRing`s
preserves the delta operations. -/
theorem delta_compat_of {P Q : Obj p X} (F : FrobRing.Hom (rg Q) (rg P))
    (f : Q.ring →ₐ[ℤ_[p]] P.ring) (hf : ∀ x : Q.ring, f x = F.toAlg x) (a : Q.ring) :
    f (DeltaRing.delta p a) = DeltaRing.delta p (f a) := by
  apply P.regular.left
  have h1 : DeltaRing.frobenius p P.ring (f a) = f (DeltaRing.frobenius p Q.ring a) := by
    rw [hf, hf]
    exact F.comm a
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_mul, map_pow,
    map_natCast] at h1
  exact (add_left_cancel h1).symm

/-- A map of objects from a Frobenius-compatible ring map respecting the points. -/
def homMk {P Q : Obj p X} (F : FrobRing.Hom (rg Q) (rg P)) (h : pull F.bar (pt Q) = pt P) :
    P ⟶ Q :=
  (⟨F.toAlg, delta_compat_of F F.toAlg fun _ => rfl,
    (point_compat_iff F F.toAlg fun _ => rfl).mpr h⟩ : Hom P Q)

private theorem hom_ext {P Q : Obj p X} {f g : P ⟶ Q} (h : ∀ x : rg Q, mor f x = mor g x) :
    f = g := by
  have h' : ∀ x : Q.ring, f.map x = g.map x := h
  exact MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite.Hom.ext (AlgHom.ext h')

/-- For prime `p`, the element `p` is regular in every `FrobRing p`. -/
theorem isRegular_natCast (A : FrobRing p) : IsRegular (p : A) := by
  have h : IsLeftRegular (p : A) := isLeftRegular_of_non_zero_divisor (p : A) A.torsionFree
  exact ⟨h, fun x y hxy => h (by simpa [mul_comm] using hxy)⟩

omit hp in
/-- Any two morphisms from an affine scheme to `Spec (ZMod p)` are equal. -/
theorem spec_zmod_ext {R : CommRingCat.{0}}
    (f g : Spec R ⟶ Spec (CommRingCat.of (ZMod p))) : f = g := by
  rw [← Spec.map_preimage f, ← Spec.map_preimage g]
  congr 1
  exact CommRingCat.hom_ext (Subsingleton.elim _ _)

/-- The object given by `A : FrobRing p` and a morphism `Spec (A / p) ⟶ X`. -/
def mk (A : FrobRing p) (g : Spec (CommRingCat.of (Bar p A)) ⟶ X.left) : Obj p X :=
  letI : DeltaRing p A := DeltaRing.ofFrobeniusLift (isRegular_natCast A) A.φ.toRingHom A.φ_sub_pow
  { ring := CommRingCat.of A
    algebra := A.alg
    delta := inferInstanceAs (DeltaRing p A)
    regular := isRegular_natCast A
    complete := by
      have h := A.complete
      change IsAdicComplete (powerIdeal p A 1) A
      rwa [powerIdeal, pow_one]
    frobenius_base := fun a => by
      change DeltaRing.frobenius p A (algebraMap ℤ_[p] A a) = _
      rw [DeltaRing.frobenius_ofFrobeniusLift]
      exact A.φ.commutes a
    point := pull (quot1 A).toRingHom g
    point_base := spec_zmod_ext _ _ }

/-- The Frobenius lift on the ring of `mk A g` acts as the given Frobenius lift on `A`. -/
theorem mk_φ (A : FrobRing p) (g : Spec (CommRingCat.of (Bar p A)) ⟶ X.left) (x : A) :
    (rg (mk A g)).φ x = A.φ x := by
  let _ : DeltaRing p A :=
    DeltaRing.ofFrobeniusLift (isRegular_natCast A) A.φ.toRingHom A.φ_sub_pow
  change DeltaRing.frobenius p A x = _
  rw [DeltaRing.frobenius_ofFrobeniusLift]
  rfl

/-- The identity map from the ring of `mk A g` to `A`, compatible with Frobenius. -/
def ofMk (A : FrobRing p) (g : Spec (CommRingCat.of (Bar p A)) ⟶ X.left) :
    FrobRing.Hom (rg (mk A g)) A := ⟨AlgHom.id _ _, fun x => (mk_φ A g x).symm⟩

/-- The identity map from `A` to the ring of `mk A g`, compatible with Frobenius. -/
def toMk (A : FrobRing p) (g : Spec (CommRingCat.of (Bar p A)) ⟶ X.left) :
    FrobRing.Hom A (rg (mk A g)) := ⟨AlgHom.id _ _, fun x => mk_φ A g x⟩

/-- The point of `mk A g` is the pullback of `g` along the reduction of `toMk A g`. -/
theorem pt_mk (A : FrobRing p) (g : Spec (CommRingCat.of (Bar p A)) ⟶ X.left) :
    pt (mk A g) = pull (toMk A g).bar g := by
  have h : (red1 (mk A g)).symm.toRingHom.comp (quot1 A).toRingHom = (toMk A g).bar :=
    RingHom.ext fun x => (quot1 (p := p) A).symm_apply_apply x |>.trans (by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)
  exact (pull_pull _ _ g).trans (congrArg (fun q => pull q g) h)

/-- Maps to `mk A g`. -/
def toMkHom {P : Obj p X} (A : FrobRing p) (g : Spec (CommRingCat.of (Bar p A)) ⟶ X.left)
    (F : FrobRing.Hom A (rg P)) (h : pull F.bar g = pt P) : P ⟶ mk A g :=
  homMk (F.comp (ofMk A g)) (by
    rw [pt_mk, pull_pull, ← h]
    congr 1
    refine RingHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl)

/-- Morphisms into `mk A g` are equal if their ring maps agree on the images of all elements of `A`
under `toMk A g`. -/
theorem mk_hom_ext {P : Obj p X} (A : FrobRing p)
    (g : Spec (CommRingCat.of (Bar p A)) ⟶ X.left) {f f' : P ⟶ mk A g}
    (h : ∀ x : A, mor f (toMk A g x) = mor f' (toMk A g x)) : f = f' :=
  hom_ext h

/-- The point of the source of a map to `mk A g`. -/
theorem pull_mor_mk {P : Obj p X} (A : FrobRing p)
    (g : Spec (CommRingCat.of (Bar p A)) ⟶ X.left) (f : P ⟶ mk A g) :
    pull ((mor f).comp (toMk A g)).bar g = pt P := by
  rw [← mor_pt f, pt_mk, pull_pull]
  congr 1
  refine RingHom.ext fun x => ?_
  rw [Hom.bar_comp]
  rfl

end MathlibExt.CrystallineComparison.Internal.SiteRings

end

/-!
## Covers of the crystalline prismatic site

For prime `p` and a scheme over `F_p`, a site morphism is a cover if its ring map is faithfully
flat modulo `p`. Covers have fibre products with arbitrary maps (`exists_fibProd`), and the
covering sieves are those containing a cover (`coverData`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite

namespace MathlibExt.CrystallineComparison.Internal.SiteRings

open FrobRing

variable {p : ℕ} [hp : Fact p.Prime] {X : PrimeFieldScheme p}

/-- Covers: maps which are faithfully flat modulo `p`. -/
def Cov {V U : Obj p X} (v : V ⟶ U) : Prop := (mor v).bar.FaithfullyFlat

/-- The composite of two covers is a cover. -/
theorem Cov.comp {V U W : Obj p X} {w : W ⟶ V} {v : V ⟶ U} (hw : Cov w) (hv : Cov v) :
    Cov (w ≫ v) := by
  have h : (mor (w ≫ v)).bar = (mor w).bar.comp (mor v).bar := RingHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [Cov, h]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ hv hw

/-- The identity of each site object is a cover. -/
theorem cov_id (U : Obj p X) : Cov (𝟙 U) := by
  have h : (mor (𝟙 U)).bar = RingHom.id _ := RingHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [Cov, h]
  exact RingHom.FaithfullyFlat.of_bijective Function.bijective_id

/-- Covers are covers in the sense of the topology. -/
theorem Cov.isCover {V U : Obj p X} {v : V ⟶ U} (hv : Cov v) : IsCover p X v := fun n hn =>
  faithfullyFlat_mod_pow (A := U.ring) (B := V.ring) v.map.toRingHom p (rg V).torsionFree
    (mor v).bar (fun _ => rfl) hv n hn (reductionMap p v.map n) fun _ => rfl

/-- A morphism satisfying `IsCover` induces a faithfully flat ring map modulo `p`. -/
theorem cov_of_isCover {V U : Obj p X} {v : V ⟶ U} (hv : IsCover p X v) : Cov v := by
  have h1 : (reductionMap p v.map 1).FaithfullyFlat := hv 1 Nat.one_pos
  have h2 : (mor v).bar = ((red1 V).symm.toRingHom.comp (reductionMap p v.map 1)).comp
      (red1 U).toRingHom := by
    refine RingHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [Cov, h2]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.FaithfullyFlat.of_bijective (red1 U).bijective)
      (RingHom.FaithfullyFlat.stableUnderComposition _ _ h1
        (RingHom.FaithfullyFlat.of_bijective (red1 V).symm.bijective))

/-! ### Fibre products -/

/-- The properties of the fibre product of a cover which are used for descent. -/
structure IsFlatProd {V Y U : Obj p X} {v : V ⟶ U} {f : Y ⟶ U} (W : FibProd v f) :
    Prop where
  /-- The second projection is a cover. -/
  cov : Cov W.w₂
  /-- Products of the images of the two reduced ring maps generate the reduced fibre-product ring
  additively. -/
  gen : ∀ y : Bar p (rg W.W), y ∈ AddSubgroup.closure
    {y | ∃ a b, y = (mor W.w₂).bar a * (mor W.w₁).bar b}
  /-- For a subgroup stable under base scalars, membership descends from the additive span of its
  image times the image from the other factor modulo `p`. -/
  desc : ∀ M : AddSubgroup (Bar p (rg Y)), (∀ a, ∀ w ∈ M, (mor f).bar a * w ∈ M) → ∀ x,
    (mor W.w₂).bar x ∈ AddSubgroup.closure
      {y | ∃ w ∈ M, ∃ s, y = (mor W.w₂).bar w * (mor W.w₁).bar s} → x ∈ M

/-- **Fibre products with covers.** -/
theorem exists_fibProd {V Y U : Obj p X} (v : V ⟶ U) (hv : Cov v) (f : Y ⟶ U) :
    ∃ W : FibProd v f, IsFlatProd W := by
  obtain ⟨D, j₁, j₂, hc, hl, hu, hf, hg, hd⟩ := exists_pushout (mor v) (mor f) hv
  let g : Spec (CommRingCat.of (Bar p D)) ⟶ X.left := pull j₂.bar (pt Y)
  have hbar {A B C : FrobRing p} (F : FrobRing.Hom B C) (G : FrobRing.Hom A B) :
      F.bar.comp G.bar = (F.comp G).bar := RingHom.ext fun x => (Hom.bar_comp F G x).symm
  have hg₁ : g = pull j₁.bar (pt V) := by
    change pull j₂.bar (pt Y) = _
    rw [← mor_pt v, ← mor_pt f, pull_pull, pull_pull, hbar, hbar]
    congr 2
    exact DFunLike.ext _ _ fun x => (hc x).symm
  let W : Obj p X := mk D g
  let w₂ : W ⟶ Y := homMk ((toMk D g).comp j₂) (by rw [pt_mk, ← hbar, ← pull_pull])
  let w₁ : W ⟶ V := homMk ((toMk D g).comp j₁) (by
    rw [pt_mk, ← hbar, ← pull_pull]
    exact congrArg (pull (toMk D g).bar) hg₁.symm)
  choose k hk₁ hk₂ using hl
  have hbar₂ (x) : (mor w₂).bar x = (toMk D g).bar (j₂.bar x) := Hom.bar_comp _ _ x
  have hbar₁ (x) : (mor w₁).bar x = (toMk D g).bar (j₁.bar x) := Hom.bar_comp _ _ x
  have ht : Function.Bijective (toMk D g).bar := by
    constructor
    · intro x y h
      have h1 := congrArg (ofMk D g).bar h
      rw [← Hom.bar_comp, ← Hom.bar_comp] at h1
      have h2 : (ofMk D g).comp (toMk D g) = Hom.id D := DFunLike.ext _ _ fun x => rfl
      rwa [h2, Hom.bar_id, Hom.bar_id] at h1
    · intro y
      refine ⟨(ofMk D g).bar y, ?_⟩
      rw [← Hom.bar_comp]
      have h2 : (toMk D g).comp (ofMk D g) = Hom.id _ := DFunLike.ext _ _ fun x => rfl
      rw [h2, Hom.bar_id]
  let P : FibProd v f :=
    { W := W
      w₁ := w₁
      w₂ := w₂
      comm := hom_ext fun x => hc x
      lift := fun {S} a b h => toMkHom D g (k (rg S) (mor a) (mor b) fun x =>
        congrArg (fun q => mor q x) h) (by
          rw [pull_pull, hbar, ← mor_pt b]
          congr 2
          exact DFunLike.ext _ _ fun x => hk₂ _ _ _ _ x)
      lift_w₁ := fun {S} a b h => hom_ext fun x => hk₁ (rg S) (mor a) (mor b) _ x
      lift_w₂ := fun {S} a b h => hom_ext fun x => hk₂ (rg S) (mor a) (mor b) _ x
      hom_ext := fun {S} a b h₁ h₂ => by
        have h3 : (mor a).comp (toMk D g) = (mor b).comp (toMk D g) := by
          refine hu (rg S) _ _ (fun x => ?_) fun x => ?_
          · exact congrArg (fun q => mor q x) h₁
          · exact congrArg (fun q => mor q x) h₂
        exact mk_hom_ext D g fun x => DFunLike.congr_fun h3 x }
  have hcl (T : Set (Bar p (rg Y))) (y : Bar p D)
      (hy : (toMk D g).bar y ∈ AddSubgroup.closure
        {y | ∃ w ∈ T, ∃ s, y = (mor w₂).bar w * (mor w₁).bar s}) :
      y ∈ AddSubgroup.closure {y | ∃ w ∈ T, ∃ s, y = j₂.bar w * j₁.bar s} := by
    have key : ∀ z ∈ AddSubgroup.closure
        {y | ∃ w ∈ T, ∃ s, y = (mor w₂).bar w * (mor w₁).bar s},
        ∃ y ∈ AddSubgroup.closure {y | ∃ w ∈ T, ∃ s, y = j₂.bar w * j₁.bar s},
          (toMk D g).bar y = z := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨w, hw, s, rfl⟩ := hz
        exact ⟨_, AddSubgroup.subset_closure ⟨w, hw, s, rfl⟩, by rw [map_mul, hbar₂, hbar₁]⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨u, hu, rfl⟩ := hz
        exact ⟨t + u, add_mem ht hu, map_add _ _ _⟩
      | neg y _ hy =>
        obtain ⟨t, ht, rfl⟩ := hy
        exact ⟨-t, neg_mem ht, map_neg _ _⟩
    obtain ⟨y', hy', h⟩ := key _ hy
    exact ht.1 h ▸ hy'
  refine ⟨P, ?_, fun y => ?_, fun M hM x hx => ?_⟩
  · have h1 : (mor w₂).bar = (toMk D g).bar.comp j₂.bar := RingHom.ext hbar₂
    change (mor w₂).bar.FaithfullyFlat
    rw [h1]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _ hf
      (RingHom.FaithfullyFlat.of_bijective ht)
  · obtain ⟨y, rfl⟩ := ht.2 y
    have h1 := hg y
    induction h1 using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, b, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨a, b, by rw [map_mul, ← hbar₂, ← hbar₁]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | neg y _ hy => rw [map_neg]; exact neg_mem hy
  · refine hd M hM x (hcl M _ ?_)
    rw [← hbar₂]
    exact hx

/-- The chosen fibre product. -/
def fibProd {V U : Obj p X} (v : V ⟶ U) (hv : Cov v) {Y : Obj p X} (f : Y ⟶ U) :
    FibProd v f :=
  (exists_fibProd v hv f).choose

/-- The chosen fibre product of a cover with any map to its base satisfies `IsFlatProd`. -/
theorem isFlatProd_fibProd {V U : Obj p X} (v : V ⟶ U) (hv : Cov v) {Y : Obj p X}
    (f : Y ⟶ U) : IsFlatProd (fibProd v hv f) := (exists_fibProd v hv f).choose_spec

/-- The topology whose covering sieves contain a cover. -/
def covTopology (p : ℕ) [Fact p.Prime] (X : PrimeFieldScheme p) :
    GrothendieckTopology (Obj p X) where
  sieves U := {R | ∃ (V : Obj p X) (v : V ⟶ U), Cov v ∧ R v}
  top_mem' U := ⟨U, 𝟙 U, cov_id U, trivial⟩
  pullback_stable' U Y R f hR := by
    obtain ⟨V, v, hv, hRv⟩ := hR
    let W := fibProd v hv f
    refine ⟨W.W, W.w₂, (isFlatProd_fibProd v hv f).cov, ?_⟩
    change R (W.w₂ ≫ f)
    rw [← W.comm]
    exact R.downward_closed hRv W.w₁
  transitive' U R hR S hS := by
    obtain ⟨V, v, hv, hRv⟩ := hR
    obtain ⟨W, w, hw, hSw⟩ := hS hRv
    exact ⟨W, w ≫ v, hw.comp hv, hSw⟩

/-- **The covers of the crystalline prismatic site.** -/
def coverData (p : ℕ) [Fact p.Prime] (X : PrimeFieldScheme p) :
    CoverData (topology p X) where
  Cov := Cov
  mem {V U} v hv R hR := by
    refine (topology p X).superset_covering ?_ (cover_mem p X v hv.isCover)
    rintro W _ ⟨_, g, _, ⟨-⟩, rfl⟩
    exact R.downward_closed hR g
  exists_cov {U} R hR := by
    have h : topology p X ≤ covTopology p X := by
      refine sInf_le ?_
      intro P Q f hf
      exact ⟨P, f, cov_of_isCover hf, Sieve.ofArrows_mk _ _ ()⟩
    exact h _ hR
  nerve v hv := Nerve.ofFibProd v (fibProd v hv)
  nerve_β _ _ _ _ _ := Iff.rfl

end MathlibExt.CrystallineComparison.Internal.SiteRings

end
