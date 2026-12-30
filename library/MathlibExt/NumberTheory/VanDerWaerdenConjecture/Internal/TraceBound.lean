/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.Elimination
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Van der Waerden's conjecture: discriminants and indices

For a degree-`n` field of discriminant `D` and an integral generator with minimal polynomial `p`,
`|D| ≤ (n!)^n ∏_{ℓ∣D} ℓ^(idx p ℓ)`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter
open MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture (E)

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf
section TraceBound

open Module

private lemma power_sum_nilpotence {ι A : Type} [Fintype ι] [CommRing A] [IsDomain A] [CharZero A]
    {d : A} (v : ι → A) (hn : Fintype.card ι = n)
    (h : ∀ k : ℕ, 0 < k → d * (n.factorial : A) ∣ ∑ i, v i ^ k) (i : ι) : d ∣ v i ^ n := by
  classical
  let t := Finset.univ.val.map v
  have hsymm (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : d ∣ t.esymm k := by
    have hh : d * (n.factorial : A) ∣ (k : A) * t.esymm k := by
      have he := congrArg (MvPolynomial.aeval v : MvPolynomial ι ℤ →ₐ[ℤ] A)
        (MvPolynomial.mul_esymm_eq_sum ι ℤ k)
      rw [map_mul, map_natCast, MvPolynomial.aeval_esymm_eq_multiset_esymm, map_mul, map_sum] at he
      unfold t
      rw [he]
      apply dvd_mul_of_dvd_right
      refine Finset.dvd_sum fun a ha ↦ ?_
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      rw [Finset.mem_antidiagonal] at ha
      rw [map_mul]
      apply dvd_mul_of_dvd_right
      simpa [MvPolynomial.psum] using h a.2 (by omega)
    have hk' : (k : A) ∣ n.factorial := by
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hk hkn
      exact ⟨m, by rw [hm, Nat.cast_mul]⟩
    have hv := (mul_dvd_mul (dvd_refl d) hk').trans hh
    rw [mul_comm d,
      mul_dvd_mul_iff_left (by exact_mod_cast (show k ≠ 0 by omega) : (k : A) ≠ 0)] at hv
    exact hv
  let f : A[X] := ∏ j, (X - C (v j))
  have hd : f.natDegree = n := by rw [show f = _ from rfl,
    natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, hn]
  have hm : f.Monic := monic_prod_X_sub_C _ _
  have hf : f.eval (v i) = 0 := by
    unfold f
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hc : f.coeff n = 1 := hd ▸ hm.coeff_natDegree
  rw [eval_eq_sum_range, hd, Finset.sum_range_succ, hc, one_mul] at hf
  rw [← neg_eq_of_add_eq_zero_left (add_comm _ _ |>.trans hf), dvd_neg]
  refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left ?_ _
  have ht : t.card = n := by simp [t, hn]
  have he : f = (t.map fun x ↦ X - C x).prod := by
    simp only [f, t, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [he, t.prod_X_sub_C_coeff (by rw [ht]; exact (Finset.mem_range.mp hj).le), ht]
  exact dvd_mul_of_dvd_right (hsymm _ (by have := Finset.mem_range.mp hj; omega) (by omega)) _

private lemma ideal_bridge {A : Type} [CommRing A] [IsDedekindDomain A]
    {x p : A} (h : ¬p ∣ x) (n : ℕ) :
    ∃ b u : A, x * b = p * u ∧ ¬p ∣ u ^ n := by
  let J := Ideal.span {x} ⊔ Ideal.span {p}
  have hdiv : J ∣ Ideal.span {p} := Ideal.dvd_iff_le.mpr le_sup_right
  obtain ⟨I, hI⟩ := hdiv
  unfold J at hI
  rw [Ideal.sup_mul] at hI
  have hmem : p ∈ Ideal.span {x} * I ⊔ Ideal.span {p} * I := by
    rw [← hI]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨_, ha, _, hc, he⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
  obtain ⟨c, hc', rfl⟩ := Ideal.mem_span_singleton_mul.mp hc
  have hxc : p ∣ x * c := by
    rw [← Ideal.mem_span_singleton, hI]
    exact (show Ideal.span {x} * I ≤ Ideal.span {x} * I ⊔ Ideal.span {p} * I from le_sup_left)
      (Ideal.mem_span_singleton_mul.mpr ⟨c, hc', rfl⟩)
  refine ⟨a, 1 - c, by rw [mul_sub, mul_one, eq_sub_iff_add_eq]; exact he, ?_⟩
  intro hd
  have hg : c ∣ (1 - (1 - c) ^ n) := by
    simpa using sub_dvd_pow_sub_pow (1 : A) (1 - c) n
  have hl := hxc.trans (mul_dvd_mul (dvd_refl x) hg)
  apply h
  simpa [← mul_add] using dvd_add hl (dvd_mul_of_dvd_right hd x)

variable {F : Type} [Field F] [NumberField F]

private abbrev dual (F : Type) [Field F] [NumberField F] :=
  Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F)

private lemma trace_integral {z : F} (hz : z ∈ dual F) (v : 𝓞 F) :
    ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ F (z * (v : F)) := by
  have hi := (Submodule.mem_traceDual_iff_isIntegral.mp hz) (v : F) (Submodule.mem_one.mpr ⟨v, rfl⟩)
  simpa [Algebra.traceForm_apply] using IsIntegrallyClosed.isIntegral_iff.mp hi

private lemma nilpotent_of_trace {d : ℕ} (hd : d ≠ 0) (u : 𝓞 F)
    (ht : ∀ k : ℕ, 0 < k → ∃ t : ℤ, Algebra.trace ℚ F ((u : F) ^ k) =
      d * ((finrank ℚ F).factorial : ℚ) * t) : (d : 𝓞 F) ∣ u ^ finrank ℚ F := by
  classical
  let e : F →ₐ[ℚ] K := IsAlgClosed.lift
  let v (σ : F →ₐ[ℚ] K) : 𝓞 K := ⟨σ (u : F), u.isIntegral_coe.map σ⟩
  have hp (k : ℕ) (hk : 0 < k) :
      (d : 𝓞 K) * (finrank ℚ F).factorial ∣ ∑ σ : F →ₐ[ℚ] K, v σ ^ k := by
    obtain ⟨t, he⟩ := ht k hk
    refine ⟨t, ?_⟩
    apply RingOfIntegers.ext
    have h := trace_eq_sum_embeddings K (K := ℚ) (x := (u : F) ^ k)
    rw [he] at h
    have hv (σ : F →ₐ[ℚ] K) : algebraMap (𝓞 K) K (v σ) = σ (u : F) := rfl
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_pow, hv, map_mul,
      map_natCast, map_intCast] using h.symm
  obtain ⟨b, hb⟩ := power_sum_nilpotence v (AlgHom.card ℚ F K) hp e
  have he : (e (u : F)) ^ finrank ℚ F = (d : K) * (b : K) := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    rw [map_pow, map_mul, map_natCast] at h
    exact h
  let y := (u : F) ^ finrank ℚ F / (d : F)
  have hy : e y = b := by
    rw [show y = _ from rfl, map_div₀, map_pow, map_natCast, he, mul_div_cancel_left₀ _
      (by exact_mod_cast hd)]
  have hi : IsIntegral ℤ y := by
    let φ : F →ₐ[ℤ] K := e.restrictScalars ℤ
    apply (isIntegral_algHom_iff φ φ.injective).mp
    change IsIntegral ℤ (e y)
    rw [hy]
    exact b.isIntegral_coe
  let b' : 𝓞 F := ⟨y, hi⟩
  refine ⟨b', RingOfIntegers.ext ?_⟩
  change algebraMap (𝓞 F) F (u ^ finrank ℚ F) = algebraMap (𝓞 F) F ((d : 𝓞 F) * b')
  rw [map_pow, map_mul, map_natCast]
  exact (mul_div_cancel₀ _ (by exact_mod_cast hd : (d : F) ≠ 0)).symm

private lemma dual_nilpotent {z : F} (hz : z ∈ dual F) (b u : 𝓞 F) {d : ℕ} (hd : d ≠ 0)
    (hu : (u : F) = (d : F) * (finrank ℚ F).factorial * z * b) :
    (d : 𝓞 F) ∣ u ^ finrank ℚ F := by
  apply nilpotent_of_trace hd u
  intro k hk
  obtain ⟨t, ht⟩ := trace_integral hz (b * u ^ (k - 1))
  refine ⟨t, ?_⟩
  rw [ht, ← smul_eq_mul, ← map_smul]
  congr 1
  rw [Algebra.smul_def, map_mul, map_natCast, map_natCast]
  have hb : ((b * u ^ (k - 1) : 𝓞 F) : F) = (b : F) * (u : F) ^ (k - 1) := by simp
  rw [hb]
  calc
    _ = (u : F) * (u : F) ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    _ = _ := by rw [hu]; ring

private lemma discr_clears {z : F} (hz : z ∈ dual F) :
    IsIntegral ℤ (((NumberField.discr F).natAbs : F) * z) := by
  classical
  have hi := isIntegral_discr_mul_of_mem_traceDual (1 : Submodule (𝓞 F) F)
    (b := integralBasis F)
      (fun i ↦ by rw [integralBasis_apply]; exact RingOfIntegers.isIntegral_coe _)
    (a := 1) (Submodule.mem_one.mpr ⟨1, map_one _⟩) hz
  rw [← NumberField.coe_discr, Algebra.smul_def, map_intCast, mul_one] at hi
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 (NumberField.discr F) with h|h
  · rw [abs_of_nonneg h]; exact hi
  · rw [abs_of_nonpos h, Int.cast_neg, neg_mul]; exact hi.neg

/-- The product of the primes dividing the discriminant of `F`. -/
def radD (F : Type) [Field F] [NumberField F] :=
  modulus (NumberField.discr F).natAbs.primeFactors

/-- `radD F` is the radical of the absolute value of the discriminant of `F`. -/
private lemma radD_eq_radical (F : Type) [Field F] [NumberField F] :
    radD F = UniqueFactorizationMonoid.radical (NumberField.discr F).natAbs := by
  rw [radD, modulus, DisjointUnitSums.label, Nat.radical_eq_prod_primeFactors]

/-- `radD F` is positive. -/
lemma radD_pos (F : Type) [Field F] [NumberField F] : 0 < radD F := by
  rw [radD_eq_radical]; exact Nat.radical_pos _

private lemma squarefree_denominator {z : F} (hz : z ∈ dual F) :
    ∃ d : ℕ, Squarefree d ∧ d ∣ (NumberField.discr F).natAbs ∧
      IsIntegral ℤ ((d : F) * (finrank ℚ F).factorial * z) := by
  let D := (NumberField.discr F).natAbs
  have hd0 : D ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  have hgen (d : ℕ) (hd : d ∣ D) (hi : IsIntegral ℤ ((d : F) * (finrank ℚ F).factorial * z)) :
      ∃ e : ℕ, Squarefree e ∧ e ∣ D ∧ IsIntegral ℤ ((e : F) * (finrank ℚ F).factorial * z) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hs : Squarefree d
      · exact ⟨d, hs, hd, hi⟩
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p, hp, a, ha⟩ := hs
      have hdp : d = p * (p * a) := by rw [ha, mul_assoc]
      have hpd : p * a ∣ d := ⟨p, by rw [hdp, mul_comm]⟩
      have hpos : 0 < p * a := Nat.pos_of_dvd_of_pos (hpd.trans hd) (Nat.pos_of_ne_zero hd0)
      have hlt : p * a < d := by rw [hdp]; exact lt_mul_of_one_lt_left hpos hp.one_lt
      apply ih (p * a) hlt (hpd.trans hd)
      let y : 𝓞 F := ⟨_, hi⟩
      have hy : (y : F) = (d : F) * (finrank ℚ F).factorial * z := rfl
      have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hpdiv : (p : 𝓞 F) ∣ y := by
        by_contra hno
        obtain ⟨b, u, hbu, hnu⟩ := ideal_bridge hno (finrank ℚ F)
        apply hnu
        apply dual_nilpotent hz ((a : 𝓞 F) * b) u hp.ne_zero
        have he := congrArg (algebraMap (𝓞 F) F) hbu
        rw [map_mul, map_mul, map_natCast] at he
        change (y : F) * (b : F) = p * (u : F) at he
        rw [hy, ha, Nat.cast_mul, Nat.cast_mul] at he
        apply mul_left_cancel₀ hp0
        rw [← he]
        have hcast : ((↑a * b : 𝓞 F) : F) = (a : F) * (b : F) := by simp
        rw [hcast]; ring
      obtain ⟨b, hb⟩ := hpdiv
      have he : (b : F) = ((p * a : ℕ):F) * (finrank ℚ F).factorial * z := by
        apply mul_left_cancel₀ hp0
        rw [hb] at hy
        have hcast : (((p : 𝓞 F) * b : 𝓞 F):F) = p * (b : F) := by simp
        rw [hcast, hdp, Nat.cast_mul] at hy
        rw [hy]; ring
      rw [← he]; exact b.isIntegral_coe
  apply hgen D (dvd_refl _)
  rw [mul_right_comm, mul_comm _ ((finrank ℚ F).factorial:F)]
  exact (isIntegral_natCast _).mul (discr_clears hz)

private lemma radD_clears {z : F} (hz : z ∈ dual F) :
    ∃ u : 𝓞 F, (u : F) = (radD F:F) * (finrank ℚ F).factorial * z ∧
      (radD F : 𝓞 F) ∣ u ^ finrank ℚ F := by
  obtain ⟨d, hs, hd, hi⟩ := squarefree_denominator hz
  have hd' : d ∣ radD F := by
    rw [radD, modulus, DisjointUnitSums.label, ← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ id
      (Nat.primeFactors_mono hd (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)))
  have hint : IsIntegral ℤ ((radD F:F) * (finrank ℚ F).factorial * z) := by
    obtain ⟨a, ha⟩ := hd'
    rw [ha, Nat.cast_mul, mul_comm (d : F), mul_assoc, mul_assoc]
    exact (isIntegral_natCast a).mul (by rwa [← mul_assoc])
  let u : 𝓞 F := ⟨_, hint⟩
  refine ⟨u, rfl, dual_nilpotent hz 1 u (radD_pos F).ne' ?_⟩
  have he : ((1 : 𝓞 F) : F) = 1 := by simp
  rw [he, mul_one]
  rfl

open scoped nonZeroDivisors

/-- The radical of the ideal generated by `radD F` in the ring of integers of `F`. -/
def redIdeal (F : Type) [Field F] [NumberField F] :=
  (Ideal.span {(radD F : 𝓞 F)}).radical

/-- The different ideal of `F` times `redIdeal F` divides the ideal generated by `radD F [F : ℚ]!`.
-/
lemma different_radical (F : Type) [Field F] [NumberField F] :
    differentIdeal ℤ (𝓞 F) * redIdeal F ∣
      Ideal.span {((radD F * (finrank ℚ F).factorial : ℕ) : 𝓞 F)} := by
  let I := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have hI : I ≠ 0 := FractionalIdeal.dual_ne_zero _ _ one_ne_zero
  let a := ((radD F * (finrank ℚ F).factorial : ℕ) : 𝓞 F)
  let A : FractionalIdeal (𝓞 F)⁰ F := ↑(Ideal.span {a})
  have h : A * I ≤ (redIdeal F : FractionalIdeal (𝓞 F)⁰ F) := by
    unfold A
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_le_iff]
    intro z hz
    have hz' : z ∈ dual F := by
      change z ∈ (I : Submodule (𝓞 F) F) at hz
      unfold I at hz
      rw [FractionalIdeal.coeToSubmodule_dual_one] at hz
      exact hz
    obtain ⟨u, hu, hud⟩ := radD_clears hz'
    refine (FractionalIdeal.mem_coeIdeal _).mpr ⟨u, ?_, ?_⟩
    · exact ⟨finrank ℚ F, Ideal.mem_span_singleton.mpr hud⟩
    · unfold a
      rw [map_natCast, Nat.cast_mul]
      exact hu
  rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal F, FractionalIdeal.coeIdeal_mul,
    coeIdeal_differentIdeal ℤ ℚ F]
  have hm := mul_le_mul_left h I⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hI, mul_one, mul_comm _ I⁻¹] at hm
  exact hm

private lemma discr_bound (F : Type) [Field F] [NumberField F] :
    (NumberField.discr F).natAbs * Ideal.absNorm (redIdeal F) ≤
      (radD F * (finrank ℚ F).factorial) ^ finrank ℚ F := by
  have hd := map_dvd Ideal.absNorm (different_radical F)
  rw [map_mul, NumberField.absNorm_differentIdeal F, Ideal.absNorm_span_singleton,
    Algebra.norm_natCast, RingOfIntegers.rank, ← Nat.cast_pow, Int.natAbs_natCast] at hd
  exact Nat.le_of_dvd (pow_pos (Nat.mul_pos (radD_pos F) (Nat.factorial_pos _)) _) hd

private lemma f_dvd_deriv_mul {K' : Type} [Field K'] {f g : K'[X]} {m : ℕ} (h : f ∣ g ^ m) :
    f ∣ derivative f * g := by
  induction m generalizing f with
  | zero => rw [pow_zero] at h; exact h.trans (one_dvd _)
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    rw [derivative_mul, add_mul, mul_right_comm (derivative a) b g, mul_assoc a (derivative b) g]
    exact dvd_add (mul_dvd_mul (ih ha) (dvd_refl _))
      (mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right hb _))

private lemma deg_of_dividing_power {K' : Type} [Field K'] [DecidableEq K'] {f g : K'[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) {m : ℕ} (h : f ∣ g ^ m) :
    f.natDegree ≤ (EuclideanDomain.gcd f (derivative f)).natDegree + g.natDegree := by
  have hd : f ∣ EuclideanDomain.gcd f (derivative f) * g := by
    rw [EuclideanDomain.gcd_eq_gcd_ab, add_mul, mul_right_comm (derivative f) _ g]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (f_dvd_deriv_mul h) _)
  exact (natDegree_le_of_dvd hd (mul_ne_zero
    (ne_zero_of_dvd_ne_zero hf (EuclideanDomain.gcd_dvd_left _ _)) hg)).trans natDegree_mul_le

private lemma power_dvd_of_nilpotent (x : 𝓞 F) {ℓ : ℕ} [Fact ℓ.Prime]
    (hmin : p = minpoly ℤ x) (g : ℤ[X]) {m : ℕ} (h : (ℓ : 𝓞 F) ∣ ((aeval x) g) ^ m) :
    ∃ k : ℕ, reduce p ℓ ∣ (reduce g ℓ) ^ k := by
  obtain ⟨y, hy⟩ := h
  let f := minpoly ℤ y
  have hiy : IsIntegral ℤ y := Algebra.IsIntegral.isIntegral _
  have hf : f.Monic := minpoly.monic hiy
  have he : (aeval x) ((f.scaleRoots (ℓ : ℤ)).comp (g ^ m)) = 0 := by
    rw [aeval_comp, map_pow, hy]
    simpa [f] using scaleRoots_aeval_eq_zero (r := (ℓ : ℤ)) (minpoly.aeval ℤ y)
  have hd : p ∣ (f.scaleRoots (ℓ : ℤ)).comp (g ^ m) := by
    rw [hmin]
    exact minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral _) he
  have hm := Polynomial.map_dvd (algebraMap ℤ (ZMod ℓ)) hd
  rw [map_comp, Polynomial.map_pow, map_scaleRoots _ _ _ (by simp [hf.leadingCoeff]),
    eq_intCast, Int.cast_natCast, CharP.cast_eq_zero, scaleRoots_zero, (hf.map _).leadingCoeff,
    one_smul, X_pow_comp, ← pow_mul] at hm
  exact ⟨_, hm⟩

/-- For prime `ℓ`, the `natDegree` of the gcd of `p` and its derivative modulo `ℓ`. -/
def localIndex (p : ℤ[X]) (ℓ : ℕ) [Fact ℓ.Prime] :=
  (EuclideanDomain.gcd (reduce p ℓ) (derivative (reduce p ℓ))).natDegree

private def localRad (F : Type) [Field F] [NumberField F] (ℓ : ℕ) :=
  (Ideal.span {(ℓ : 𝓞 F)}).radical

private lemma localRad_card {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp : p ∈ box n H)
    (x : 𝓞 F) (hmin : p = minpoly ℤ x) :
    ℓ ^ (n - localIndex p ℓ) ≤ Ideal.absNorm (localRad F ℓ) := by
  classical
  let r := n - localIndex p ℓ
  let I := localRad F ℓ
  have : Finite (𝓞 F ⧸ I) := by
    apply (Ideal.absNorm_ne_zero_iff I).mp
    have hd : I ∣ Ideal.span {(ℓ : 𝓞 F)} := Ideal.dvd_iff_le.mpr Ideal.le_radical
    have hv := map_dvd Ideal.absNorm hd
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, ← Nat.cast_pow,
      Int.natAbs_natCast] at hv
    exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ hℓ.out.ne_zero) hv
  let g := fun v : Fin r → ZMod ℓ ↦ ∑ i, C ((v i).val : ℤ) * (X : ℤ[X]) ^ i.val
  have hcoeff (v : Fin r → ZMod ℓ) (i : Fin r) : (reduce (g v) ℓ).coeff i.val = v i := by
    rw [reduce, coeff_map]
    unfold g
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, eq_intCast, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · intro j _ hj
      rw [coeff_C_mul, coeff_X_pow,
        ite_eq_right (show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)), mul_zero]
    · simp
  let code := fun v : Fin r → ZMod ℓ ↦ Ideal.Quotient.mk I ((aeval x) (g v))
  have hi : Injective code := by
    intro v w he
    funext i
    have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
    have hdeg (v : Fin r → ZMod ℓ) : (g v).natDegree ≤ r - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
    have hmem : (aeval x) (g v - g w) ∈ I := by rw [map_sub]; exact Ideal.Quotient.eq.mp he
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hmem
    obtain ⟨k, hk⟩ := power_dvd_of_nilpotent x hmin (g v - g w) (m := m) (ℓ := ℓ)
      (Ideal.mem_span_singleton.mp hm)
    have hz : reduce (g v - g w) ℓ = 0 := by
      by_contra hne
      have h := deg_of_dividing_power (hp.1.map _).ne_zero hne hk
      have hdeg' : (reduce (g v - g w) ℓ).natDegree ≤ r - 1 :=
        natDegree_map_le.trans ((natDegree_sub_le _ _).trans (max_le (hdeg v) (hdeg w)))
      change (reduce p ℓ).natDegree ≤ localIndex p ℓ + _ at h
      have heq : (reduce p ℓ).natDegree = n := (hp.1.natDegree_map _).trans
        (natDegree_eq_of_degree_eq_some hp.2.1)
      unfold r at *
      omega
    have hred : reduce (g v) ℓ = reduce (g w) ℓ := sub_eq_zero.mp (by
      unfold reduce at hz ⊢; rwa [Polynomial.map_sub] at hz)
    exact (hcoeff v i).symm.trans ((congrArg (fun q : (ZMod ℓ)[X] ↦ q.coeff i) hred).trans
      (hcoeff w i))
  have hc := Nat.card_le_card_of_injective code hi
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod ℓ), ZMod.card] at hc
  rw [Ideal.absNorm_apply]
  exact hc

/-- If `p ∈ box n H` is the minimal polynomial of an algebraic integer of `F` and the prime `ℓ`
divides `radD F`, then `ℓ ^ (n - localIndex p ℓ)` divides the norm of `redIdeal F`. -/
lemma local_rad_divides {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp : p ∈ box n H)
    (x : 𝓞 F) (hmin : p = minpoly ℤ x) (hd : ℓ ∣ radD F) :
    ℓ ^ (n - localIndex p ℓ) ∣ Ideal.absNorm (redIdeal F) := by
  have hm : localRad F ℓ ∣ Ideal.span {(ℓ : 𝓞 F)} := Ideal.dvd_iff_le.mpr Ideal.le_radical
  have hv := map_dvd Ideal.absNorm hm
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, ← Nat.cast_pow, Int.natAbs_natCast] at hv
  obtain ⟨m, _, he⟩ := (Nat.dvd_prime_pow hℓ.out).mp hv
  have hb := localRad_card (ℓ := ℓ) hp x hmin
  rw [he] at hb
  have hrad : localRad F ℓ ∣ redIdeal F := by
    apply Ideal.dvd_iff_le.mpr
    apply Ideal.radical_mono
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨d, hd⟩ := hd
    exact ⟨d, by rw [hd, Nat.cast_mul]⟩
  refine dvd_trans ?_ (map_dvd Ideal.absNorm hrad)
  rw [he]
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hℓ.out.one_lt).mp hb)

/-- `localIndex p ℓ` if `ℓ` is prime, and `0` otherwise. -/
def idx (p : ℤ[X]) (ℓ : ℕ) : ℕ :=
  if h : ℓ.Prime then @localIndex p ℓ ⟨h⟩ else 0

/-- For a prime `ℓ`, `idx p ℓ = localIndex p ℓ`. -/
lemma idx_eq (p : ℤ[X]) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : idx p ℓ = localIndex p ℓ := by
  rw [idx, dite_eq_left hℓ.out]

/-- For `p ∈ box n H` and a prime `ℓ`, `idx p ℓ ≤ n`. -/
lemma idx_le (hp : p ∈ box n H) {ℓ : ℕ} (h : ℓ.Prime) : idx p ℓ ≤ n := by
  have : Fact ℓ.Prime := ⟨h⟩
  rw [idx_eq, localIndex]
  refine (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
    ((hp.1.map (algebraMap ℤ (ZMod ℓ))).ne_zero)).trans_eq ?_
  rw [hp.1.natDegree_map]
  exact natDegree_eq_of_degree_eq_some hp.2.1

private lemma coprime_prod_dvd {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime) (e : ℕ → ℕ)
    {m : ℕ} (hd : ∀ ℓ ∈ s, ℓ ^ e ℓ ∣ m) : ∏ ℓ ∈ s, ℓ ^ e ℓ ∣ m := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hne
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact ((Nat.coprime_primes (hs i hi) (hs j hj)).mpr hne).pow_left _ |>.pow_right _
  · exact fun ℓ h ↦ Int.natCast_dvd_natCast.mpr (hd ℓ h)

/-- The primes dividing the discriminant of `F`. -/
def discPrimes (F : Type) [Field F] [NumberField F] := (NumberField.discr F).natAbs.primeFactors

/-- If `p ∈ box n H` is the minimal polynomial of an algebraic integer of `F` and `[F : ℚ] = n`,
then `|D_F| ≤ (n!) ^ n ∏ ℓ ^ idx p ℓ` over the primes `ℓ` dividing `D_F`. -/
theorem discr_index_bound (hp : p ∈ box n H) (hd : finrank ℚ F = n)
    (x : 𝓞 F) (hmin : p = minpoly ℤ x) : (NumberField.discr F).natAbs ≤
      (n.factorial) ^ n * ∏ ℓ ∈ discPrimes F, ℓ ^ (idx p ℓ) := by
  let s := discPrimes F
  let a := ∏ ℓ ∈ s, ℓ ^ (n - idx p ℓ)
  have hpr : ∀ ℓ ∈ s, ℓ.Prime := fun _ h ↦ Nat.prime_of_mem_primeFactors h
  have hpos : 0 < a := Finset.prod_pos fun ℓ h ↦ pow_pos (hpr ℓ h).pos _
  have hl : a ∣ Ideal.absNorm (redIdeal F) := by
    apply coprime_prod_dvd hpr
    intro ℓ hℓ
    have : Fact ℓ.Prime := ⟨hpr ℓ hℓ⟩
    rw [idx_eq]
    exact local_rad_divides hp x hmin (Finset.dvd_prod_of_mem id hℓ)
  have hred : Ideal.absNorm (redIdeal F) ≠ 0 := by
    have hm := map_dvd Ideal.absNorm (different_radical F)
    rw [map_mul, Ideal.absNorm_span_singleton, Algebra.norm_natCast, ← Nat.cast_pow,
      Int.natAbs_natCast] at hm
    intro hz
    rw [hz, mul_zero, zero_dvd_iff] at hm
    exact (pow_ne_zero _ (Nat.mul_pos (radD_pos F) (Nat.factorial_pos _)).ne') hm
  have hb := discr_bound F
  rw [hd] at hb
  apply le_of_mul_le_mul_right _ hpos
  refine (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hred) hl)).trans
    (hb.trans_eq ?_)
  rw [mul_pow, mul_comm ((radD F) ^ n), mul_assoc]
  congr 1
  change (∏ ℓ ∈ s, ℓ) ^ n = (∏ ℓ ∈ s, ℓ ^ idx p ℓ) * ∏ ℓ ∈ s, ℓ ^ (n - idx p ℓ)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  rw [← pow_add, Nat.add_sub_of_le (idx_le hp (hpr ℓ hℓ))]

private lemma fromField_discr (hd : finrank ℚ F = n) (hp : p ∈ fromField F n H) :
    (NumberField.discr F).natAbs ≤ (n.factorial) ^ n *
      ∏ ℓ ∈ discPrimes F, ℓ ^ idx p ℓ := by
  obtain ⟨he, x, hx, _⟩ := hp
  have hmi := minpoly.eq_of_irreducible_of_monic he.2.1 hx (he.1.1.map _)
  have hi : IsIntegral ℤ x := by
    refine ⟨p, he.1.1, ?_⟩
    rw [qpoly, aeval_map_algebraMap, aeval_def] at hx
    exact hx
  let u : 𝓞 F := ⟨x, hi⟩
  apply discr_index_bound he.1 hd u
  rw [← minpoly.algebraMap_eq (show Injective (algebraMap (𝓞 F) F) from
    fun _ _ h ↦ RingOfIntegers.ext h) u]
  change p = minpoly ℤ x
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
  exact hmi

section IndexCount

variable {ℓ : ℕ} [hl : Fact ℓ.Prime]

/-- An algebraic closure of `ZMod ℓ` for prime `ℓ`. -/
abbrev Cl (ℓ : ℕ) [Fact ℓ.Prime] := AlgebraicClosure (ZMod ℓ)

/-- For prime `ℓ`, the multiset of roots of `f` in `Cl ℓ`. -/
abbrev rr (f : (ZMod ℓ)[X]) := f.aroots (Cl ℓ)

/-- For prime `ℓ`, a monic polynomial over `ZMod ℓ` has as many roots in `Cl ℓ`, counted with
multiplicity, as its degree. -/
lemma rr_card {f : (ZMod ℓ)[X]} (hf : f.Monic) : (rr f).card = f.natDegree :=
  IsAlgClosed.card_aroots_eq_natDegree_of_isUnit_leadingCoeff (hf.leadingCoeff ▸ isUnit_one)

/-- For prime `ℓ`, two monic polynomials over `ZMod ℓ` with the same multiset of roots in `Cl ℓ` are
equal. -/
lemma rr_inj {f g : (ZMod ℓ)[X]} (hf : f.Monic) (hg : g.Monic) (he : rr f = rr g) : f = g := by
  apply Polynomial.map_injective (algebraMap (ZMod ℓ) (Cl ℓ)) (RingHom.injective _)
  exact eq_of_monic_of_associated (hf.map _) (hg.map _)
    ((IsAlgClosed.associated_iff_roots_eq_roots (hf.map _).ne_zero (hg.map _).ne_zero).mpr he)

/-- For `n ≥ 3` and prime `ℓ > n`, if `f = g q` over `ZMod ℓ` is monic of degree `n` and `g` divides
its derivative, then `rr f ≤ n • rr q`. -/
lemma squarefree_part_roots (hn : 3 ≤ n) (hℓ : n < ℓ)
    {f g q : (ZMod ℓ)[X]} (hf : f.Monic) (hd : f.natDegree = n)
    (he : f = g * q) (hg : g ∣ derivative f) : rr f ≤ n • rr q := by
  classical
  let φ := algebraMap (ZMod ℓ) (Cl ℓ)
  have hm := hf.map φ
  have hdn : (f.map φ).natDegree = n := (hf.natDegree_map _).trans hd
  have hder : derivative (f.map φ) ≠ 0 := by
    intro h
    have hx := congrArg (fun v : (Cl ℓ)[X] ↦ v.coeff (n - 1)) h
    have hcf := hm.coeff_natDegree
    rw [hdn] at hcf
    change (derivative (f.map φ)).coeff (n - 1) = _ at hx
    rw [coeff_derivative, ← Nat.cast_succ, Nat.sub_add_cancel (by omega), hcf,
      one_mul, coeff_zero, show (n - 1).succ = n by omega] at hx
    exact Nat.not_dvd_of_pos_of_lt (by omega) hℓ ((CharP.cast_eq_zero_iff (Cl ℓ) ℓ n).mp hx)
  apply Multiset.le_iff_count.mpr
  intro x
  rw [Multiset.count_nsmul]
  by_cases hx : x ∈ rr f
  · have hpos : 0 < (f.map φ).rootMultiplicity x := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hx
    have hle : (f.map φ).rootMultiplicity x ≤ n := by
      rw [← count_roots, ← hd, ← rr_card hf]
      exact Multiset.count_le_card _ _
    have hh : ((f.map φ).rootMultiplicity x : Cl ℓ) ≠ 0 := fun h ↦
      (Nat.not_dvd_of_pos_of_lt hpos (hle.trans_lt hℓ)) ((CharP.cast_eq_zero_iff (Cl ℓ) ℓ _).mp h)
    have hrt := (mem_roots hm.ne_zero).mp hx
    have hmul := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hrt
      (mem_nonZeroDivisors_of_ne_zero hh)
    have hg' : g.map φ ∣ derivative (f.map φ) := by
      rw [derivative_map]; exact Polynomial.map_dvd _ hg
    have hgle := rootMultiplicity_le_rootMultiplicity_of_dvd hder hg' x
    have he' : f.map φ = g.map φ * q.map φ := by rw [he, Polynomial.map_mul]
    have hu :=
      rootMultiplicity_mul (x := x) (show g.map φ * q.map φ ≠ 0 by rw [← he']; exact hm.ne_zero)
    rw [← he'] at hu
    have hq : 1 ≤ (q.map φ).rootMultiplicity x := by omega
    simp only [rr, aroots_def]
    rw [count_roots, count_roots]
    exact hle.trans (Nat.le_mul_of_pos_right _ hq)
  · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _

/-- For prime `ℓ` and `f` over `ZMod ℓ`, the `natDegree` of the gcd of `f` and its derivative. -/
def gi (f : (ZMod ℓ)[X]) : ℕ := (EuclideanDomain.gcd f (derivative f)).natDegree

private def atIndex (n ℓ k : ℕ) [Fact ℓ.Prime] := {f ∈ monicSet (ZMod ℓ) n | gi f = k}

private lemma atIndex_card (hn : 3 ≤ n) (hℓ : n < ℓ) (k : ℕ) :
    (atIndex n ℓ k).ncard ≤ ℓ ^ (n - k) * 2 ^ (n * n) := by
  classical
  let S := (monicSet_finite (ZMod ℓ) (n - k)).toFinset
  let T (q : (ZMod ℓ)[X]) := (n • rr q).powerset.toFinset
  let U := S.biUnion T
  have hsub : ∀ f ∈ atIndex n ℓ k, rr f ∈ (U : Set (Multiset (Cl ℓ))) := by
    rintro f ⟨⟨hf, hd⟩, hk⟩
    let g := normalize (EuclideanDomain.gcd f (derivative f))
    have hdiv : g ∣ f := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
    have hm : g.Monic := monic_normalize (ne_zero_of_dvd_ne_zero hf.ne_zero
      (EuclideanDomain.gcd_dvd_left _ _))
    obtain ⟨q, he⟩ := hdiv
    have hq := hm.of_mul_monic_left (he ▸ hf)
    have hg : g ∣ derivative f := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
    have hd' := hd
    rw [he, hm.natDegree_mul hq] at hd'
    have hdeg : g.natDegree = k := natDegree_normalize.trans hk
    exact Finset.mem_biUnion.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr ⟨hq, by omega⟩,
      Multiset.mem_toFinset.mpr
        (Multiset.mem_powerset.mpr (squarefree_part_roots hn hℓ hf hd he hg))⟩
  have hi : Set.InjOn rr (atIndex n ℓ k) := fun _ hf _ hg he ↦ rr_inj hf.1.1 hg.1.1 he
  have hb := Set.ncard_le_ncard_of_injOn _ hsub hi U.finite_toSet
  rw [Set.ncard_coe_finset] at hb
  refine hb.trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _q ∈ S, 2 ^ (n * n) := by
      refine Finset.sum_le_sum fun q hq ↦ (Multiset.toFinset_card_le _).trans ?_
      have h : q ∈ monicSet (ZMod ℓ) (n - k) := (Set.Finite.mem_toFinset _).mp hq
      rw [Multiset.card_powerset, Multiset.card_nsmul, rr_card h.1, h.2]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = _ := by
      have hs : S.card = (monicSet (ZMod ℓ) (n - k)).ncard := (Set.ncard_eq_toFinset_card _ _).symm
      rw [Finset.sum_const, smul_eq_mul, hs, monicSet_card, Nat.card_eq_fintype_card, ZMod.card]

private def decor (n ℓ : ℕ) [Fact ℓ.Prime] :=
  {v : (ZMod ℓ)[X] × ℕ | v.1 ∈ monicSet (ZMod ℓ) n ∧ v.2 < ℓ ^ (gi v.1)}

/-- The number `(n + 1) 2 ^ (n n)`. -/
def price (n : ℕ) := (n + 1) * 2 ^ (n * n)

private lemma decor_estimate (hn : 3 ≤ n) (hℓ : n < ℓ) :
    (decor n ℓ).Finite ∧ (decor n ℓ).ncard ≤ price n * ℓ ^ n := by
  classical
  let S := fun k : ℕ ↦ atIndex n ℓ k ×ˢ (↑(Finset.range (ℓ ^ k)) : Set ℕ)
  let I := Finset.range (n + 1)
  have hsub : decor n ℓ ⊆ ⋃ k ∈ I, S k := by
    rintro ⟨f, i⟩ ⟨hf, hi⟩
    have hle : gi f ≤ n := (natDegree_le_of_dvd
      (EuclideanDomain.gcd_dvd_left f (derivative f)) hf.1.ne_zero).trans_eq hf.2
    exact Set.mem_iUnion₂.mpr ⟨gi f, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
      ⟨hf, rfl⟩, Finset.mem_range.mpr hi⟩
  have hfin : (⋃ k ∈ I, S k).Finite := by
    refine I.finite_toSet.biUnion fun k _ ↦ Set.Finite.prod ?_ (Finset.finite_toSet _)
    exact (monicSet_finite _ _).subset fun _ h ↦ h.1
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans
    ((I.set_ncard_biUnion_le S).trans ?_)⟩
  calc
    _ ≤ ∑ _k ∈ I, 2 ^ (n * n) * ℓ ^ n := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      unfold S
      rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]
      refine (Nat.mul_le_mul_right _ (atIndex_card hn hℓ k)).trans_eq ?_
      rw [mul_comm (ℓ ^ _), mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
    _ = _ := by simp [I, price, Nat.mul_assoc]

private lemma local_decor_estimate (hn : 3 ≤ n) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (decor n ℓ).Finite ∧ (decor n ℓ).ncard ≤ (price n + n ^ n) * ℓ ^ n := by
  rcases lt_or_ge n ℓ with h|h
  · obtain ⟨hf, hc⟩ := decor_estimate hn h
    exact ⟨hf, hc.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  have hsub : decor n ℓ ⊆ monicSet (ZMod ℓ) n ×ˢ (↑(Finset.range (n ^ n)) : Set ℕ) := by
    rintro ⟨f, i⟩ ⟨hf, hi⟩
    have hle : gi f ≤ n := (natDegree_le_of_dvd
      (EuclideanDomain.gcd_dvd_left f (derivative f)) hf.1.ne_zero).trans_eq hf.2
    exact ⟨hf, Finset.mem_range.mpr (hi.trans_le ((Nat.pow_le_pow_right hℓ.out.pos hle).trans
      (Nat.pow_le_pow_left h _)))⟩
  have hf := (monicSet_finite (ZMod ℓ) n).prod (Finset.range (n ^ n)).finite_toSet
  refine ⟨hf.subset hsub, (Set.ncard_le_ncard hsub hf).trans ?_⟩
  rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range, monicSet_card,
    Nat.card_eq_fintype_card, ZMod.card, mul_comm (ℓ ^ n)]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end IndexCount

/-- For `n ≥ 3` and `p ∈ fromField F n H`, the discriminant of `F` divides that of the splitting
field of `p`. -/
lemma split_discr (hn : 3 ≤ n) (hp : p ∈ fromField F n H) :
    NumberField.discr F ∣ NumberField.discr (L p) := by
  obtain ⟨he, x, hx, hgen⟩ := hp
  have hmi := minpoly.eq_of_irreducible_of_monic he.2.1 hx (he.1.1.map _)
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsSeparable.isIntegral ℚ x) hgen
  obtain ⟨r⟩ : Nonempty (R p) := Fintype.card_pos_iff.mp (by rw [root_card he]; omega)
  let y := (Gal.rootsEquivRootsAux (qpoly p) K).symm r
  have hy : (aeval y.val) (minpoly ℚ pb.gen) = 0 := by
    change (aeval y.val) (minpoly ℚ x) = 0
    rw [← hmi]; exact (mem_rootSet.mp y.property).2
  let : Algebra F (L p) := (pb.lift y.val hy).toRingHom.toAlgebra
  exact NumberField.discr_dvd_discr _ _

/-- The product of `ℓ ^ idx p ℓ` over the elements `ℓ` of `s`. -/
def indexWeight (s : Finset ℕ) (p : ℤ[X]) := ∏ ℓ ∈ s, ℓ ^ idx p ℓ

/-- The number `price n + n ^ n`. -/
def overhead (n : ℕ) := price n + n ^ n

private lemma weighted_box_count (hn : 3 ≤ n) (H : ℕ) (s : Finset ℕ) (hs : ∀ ℓ ∈ s, ℓ.Prime) :
    ∑ p ∈ (box_finite n H).toFinset, indexWeight s p ≤
      (2 * H / modulus s + 1) ^ n * (overhead n ^ s.card * (modulus s) ^ n) := by
  classical
  let m := modulus s
  have hm : 0 < (m : ℤ) := by exact_mod_cast modulus_pos hs
  let inst (ℓ : s) : Fact ℓ.val.Prime := ⟨hs ℓ.val ℓ.property⟩
  let A := (box_finite n H).toFinset
  let T (ℓ : s) := decor n ℓ.val
  have hf (ℓ : s) : Finite ↥(T ℓ) := (local_decor_estimate hn ℓ.val).1
  let values (p : ℤ[X]) := ∀ ℓ : s, Fin (ℓ.val ^ idx p ℓ.val)
  let S := Σ p : A, values p.val
  have hbox (p : A) : p.val ∈ box n H := (Set.Finite.mem_toFinset _).mp p.property
  let code₁ : A → Fin n → Fin (2 * H / m + 1) := fun p i ↦
    ⟨((p.val.coeff i + H) / (m : ℤ)).toNat, by
      have hc := (abs_le.mp ((hbox p).2.2 i.val i.isLt)).2
      have hu : (p.val.coeff i + H) / (m : ℤ) ≤ ((2 * H / m : ℕ) : ℤ) := by
        rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
        exact Int.ediv_le_ediv hm (by omega)
      exact Nat.lt_succ_of_le (Int.toNat_le.mpr hu)⟩
  let code₂ : S → (∀ ℓ : s, ↥(T ℓ)) := fun p ℓ ↦
    ⟨(reduce p.1.val ℓ.val, (p.2 ℓ).val), by
      have hp := hbox p.1
      refine ⟨⟨hp.1.map _, (hp.1.natDegree_map _).trans (natDegree_eq_of_degree_eq_some hp.2.1)⟩,
        ?_⟩
      exact lt_of_lt_of_eq (p.2 ℓ).isLt (congrArg (fun k ↦ ℓ.val ^ k) (idx_eq p.1.val ℓ.val))⟩
  let code (p : S) := (code₁ p.1, code₂ p)
  have inj : Injective code := by
    rintro ⟨p, u⟩ ⟨q, v⟩ he
    have hp := hbox p
    have hq := hbox q
    have heq : p = q := by
      apply Subtype.ext
      rw [← model_eq hp.1 (natDegree_eq_of_degree_eq_some hp.2.1),
        ← model_eq hq.1 (natDegree_eq_of_degree_eq_some hq.2.1)]
      apply congrArg model
      funext i
      refine div_code_inj (H := H) hs (fun ℓ hℓ ↦ ?_) ?_
      · have hh : reduce p.val ℓ = reduce q.val ℓ := congrArg (fun z ↦ (z.2 ⟨ℓ, hℓ⟩).val.1) he
        simpa [reduce, coeff_map] using congrArg (fun r : (ZMod ℓ)[X] ↦ r.coeff i) hh
      · have he' : ((p.val.coeff i + H) / (m : ℤ)).toNat =
            ((q.val.coeff i + H) / (m : ℤ)).toNat := congrArg (fun z ↦ (z.1 i).val) he
        have h₁ := (abs_le.mp (hp.2.2 i i.isLt)).1
        have h₂ := (abs_le.mp (hq.2.2 i i.isLt)).1
        have u₁ := Int.ediv_nonneg (show 0 ≤ p.val.coeff i + H by omega) hm.le
        have v₁ := Int.ediv_nonneg (show 0 ≤ q.val.coeff i + H by omega) hm.le
        change (p.val.coeff i + H) / (m : ℤ) = (q.val.coeff i + H) / (m : ℤ)
        omega
    subst q
    have huv : u = v := by
      funext ℓ
      exact Fin.ext (congrArg (fun z ↦ (z.2 ℓ).val.2) he)
    rw [huv]
  have hcard : Nat.card (∀ ℓ : s, ↥(T ℓ)) ≤ (overhead n) ^ s.card * (modulus s) ^ n := by
    rw [Nat.card_pi]
    refine (Finset.prod_le_prod
      (fun ℓ _ ↦ show Nat.card ↥(T ℓ) ≤ overhead n * ℓ.val ^ n from ?_)).trans_eq ?_
    · rw [Nat.card_coe_set_eq]; exact (local_decor_estimate hn ℓ.val).2
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.prod_pow, modulus, DisjointUnitSums.label]
      exact congrArg (fun t : ℕ ↦ (overhead n) ^ s.card * t ^ n) (Finset.prod_attach s id)
  have hl := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin] at hl
  have hsize : Nat.card S = ∑ p ∈ A, indexWeight s p := by
    unfold S values
    rw [Nat.card_sigma, ← Finset.sum_attach A (indexWeight s)]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.card_pi]
    simp only [Nat.card_fin]
    exact Finset.prod_attach s (fun ℓ ↦ ℓ ^ idx p.val ℓ)
  rw [hsize] at hl
  exact hl.trans (Nat.mul_le_mul_left _ hcard)

private lemma fromField_weight (hn : 3 ≤ n) (hd : finrank ℚ F = n) (hp : p ∈ fromField F n H) :
    (NumberField.discr F).natAbs ≤ (n.factorial) ^ n * indexWeight (discPrimes F) p ∧
    ∀ ℓ ∈ discPrimes F, ℓ.Prime ∧ (ℓ : ℤ) ∣ NumberField.discr (L p) := by
  refine ⟨fromField_discr hd hp, fun ℓ hℓ ↦ ⟨Nat.prime_of_mem_primeFactors hℓ, ?_⟩⟩
  exact (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hℓ))).trans
    (split_discr hn hp)

/-- The number `n! |W n (X ^ n + X)|`. -/
def badPart (n : ℕ) := n.factorial * (W n (X ^ n + X : ℤ[X])).natAbs

/-- The primes dividing the discriminant of `F` that do not divide `badPart n`. -/
def goodDisc (n : ℕ) (F : Type) [Field F] [NumberField F] :=
  (discPrimes F).filter fun ℓ ↦ ¬ ℓ ∣ badPart n

/-- For `n ≥ 3`, `badPart n` is positive. -/
lemma badPart_pos (hn : 3 ≤ n) : 0 < badPart n :=
  Nat.mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.mpr (W_sample hn))

/-- Every element of `goodDisc n F` is prime. -/
lemma goodDisc_prime (n : ℕ) (F : Type) [Field F] [NumberField F] :
    ∀ ℓ ∈ goodDisc n F, ℓ.Prime :=
  fun _ h ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1

/-- Every element `ℓ` of `goodDisc n F` is eligible and satisfies `n < ℓ`. -/
lemma goodDisc_eligible (n : ℕ) (F : Type) [Field F] [NumberField F] :
    ∀ ℓ ∈ goodDisc n F, eligible n ℓ ∧ n < ℓ := by
  intro ℓ h
  have hℓ := goodDisc_prime n F ℓ h
  obtain ⟨_, hnd⟩ := Finset.mem_filter.mp h
  refine ⟨⟨hℓ, fun hu ↦ hnd (dvd_mul_of_dvd_right ?_ _)⟩, ?_⟩
  · exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hu)
  · by_contra! hle
    exact hnd (dvd_mul_of_dvd_left (Nat.dvd_factorial hℓ.pos hle) _)

/-- If `n ≥ 3`, `[F : ℚ] = n` and `p ∈ fromField F n H`, then `|D_F| ≤ (n! badPart n) ^ n
indexWeight (goodDisc n F) p`. -/
lemma goodDisc_weight (hn : 3 ≤ n) (hd : finrank ℚ F = n) (hp : p ∈ fromField F n H) :
    (NumberField.discr F).natAbs ≤ (n.factorial * badPart n) ^ n * indexWeight
      (goodDisc n F) p := by
  let S := discPrimes F \ goodDisc n F
  have hs : goodDisc n F ⊆ discPrimes F := Finset.filter_subset _ _
  have hsub : S ⊆ (badPart n).primeFactors := by
    intro ℓ hℓ
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hℓ
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h₁, ?_, (badPart_pos hn).ne'⟩
    by_contra h
    exact h₂ (Finset.mem_filter.mpr ⟨h₁, h⟩)
  have hmod : modulus S ≤ badPart n := Nat.le_of_dvd (badPart_pos hn)
    ((Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _))
  have hw : indexWeight S p ≤ badPart n ^ n := by
    refine le_trans ?_ (Nat.pow_le_pow_left hmod n)
    rw [modulus, DisjointUnitSums.label, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun ℓ hℓ ↦ ?_
    have h := Nat.prime_of_mem_primeFactors (hsub hℓ)
    exact Nat.pow_le_pow_right h.pos (idx_le hp.1.1 h)
  have he : indexWeight (discPrimes F) p = indexWeight S p * indexWeight (goodDisc n F) p :=
    (Finset.prod_sdiff hs).symm
  refine (fromField_weight hn hd hp).1.trans ?_
  rw [he, mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw)

open Real

/-- The number `H ^ (1 / m)`. -/
def pad (H m : ℕ) := (H : ℝ) ^ ((m : ℝ)⁻¹)

/-- For `H ≥ 1`, `1 ≤ pad H m`. -/
lemma pad_one (hH : 1 ≤ H) (m : ℕ) : 1 ≤ pad H m :=
  Real.one_le_rpow (by exact_mod_cast hH) (by positivity)

/-- For `m ≥ 1`, `pad H m ^ m = H`. -/
lemma pad_pow (H : ℕ) {m : ℕ} (hm : 1 ≤ m) : (pad H m) ^ m = (H : ℝ) :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

/-- If `n ≥ 3`, `H ≥ 1`, `p ∈ residual n H N k D j m` and `p ∈ fromField F n H`, then the product of
`goodDisc n F` is at most `2 H pad H m`. -/
lemma goodDisc_bound {N k D j m : ℕ} (hn : 3 ≤ n) (hH : 1 ≤ H)
    (hp : p ∈ residual n H N k D j m) (he : p ∈ fromField F n H) :
    (modulus (goodDisc n F) : ℝ) ≤ 2 * H * pad H m := by
  have hs : ∀ ℓ ∈ goodDisc n F, eligible n ℓ ∧ n < ℓ ∧ (ℓ : ℤ) ∣ NumberField.discr (L p) := by
    intro ℓ hℓ
    obtain ⟨heℓ, hln⟩ := goodDisc_eligible n F ℓ hℓ
    have h := (Finset.mem_filter.mp hℓ).1
    exact ⟨heℓ, hln, (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors h))).trans (split_discr hn he)⟩
  have hpos := modulus_pos (goodDisc_prime n F)
  have hpad := pad_one hH m
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity : (2 : ℝ) * H ≠ 0) (by positivity)]
  refine (support_bound hp hs).trans_eq ?_
  unfold pad threshold
  rw [Real.log_rpow (by positivity)]
  ring

/-- The number `100 n ^ 2 (n + 3)`. -/
def highPower (n : ℕ) := 100 * n ^ 2 * (n + 3)

private lemma highPower_pos (hn : 7 ≤ n) : 1 ≤ highPower n := by
  unfold highPower
  have : 0 < n := by omega
  exact Nat.one_le_of_lt (by positivity)

/-- For `n ≥ 3` and `H ≥ 1`, `H ^ 2 pad H (highPower n) ^ (n + 3) ≤ (lightScale n H ^ (n - 1)) ^ 2`.
-/
lemma root_threshold (hn : 3 ≤ n) (hH : 1 ≤ H) :
    (H : ℝ) ^ 2 * (pad H (highPower n)) ^ (n + 3) ≤ ((lightScale n H : ℝ) ^ (n - 1)) ^ 2 := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h₇ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  have hpos' : 0 < (n : ℝ) := by linarith
  unfold pad lightScale highPower
  rw [NNReal.coe_rpow, NNReal.coe_natCast,
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast (H : ℝ) 2,
    ← Real.rpow_add (by positivity : 0 < (H : ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le hH'
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  have he₁ : (100 * (n : ℝ) ^ 2 * (n + 3))⁻¹ * (n + 3) = 1 / (100 * (n : ℝ) ^ 2) := by field_simp
  rw [he₁, add_mul, div_mul_cancel₀ _ hpos.ne']
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith)
    (show 0 ≤ 1 / (100 * (n : ℝ) ^ 2) by positivity)]

open scoped NNReal in
private lemma high_weight (hn : 7 ≤ n) (hH : 1 ≤ H) {N k D j : ℕ}
    (hp : p ∈ residual n H N k D j (highPower n)) {E : NF} (hd : finrank ℚ E.val = n)
    (he : p ∈ fromField E.val n H) : (H : ℝ) ^ 2 * (pad H (highPower n)) ^ (n + 3) ≤
      (2 : ℝ) ^ (2 * n) * ((n.factorial * badPart n : ℕ) : ℝ) ^ n * indexWeight
        (goodDisc n E.val) p := by
  have hh := large_discr_of_tail hn hp.1.1 hd he
  have hh' : ((lightScale n H : ℝ) ^ (n - 1)) ^ 2 ≤
      ((NumberField.discr E.val).natAbs : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hsq := pow_le_pow_left₀ (show (0 : ℝ≥0) ≤ _ by exact bot_le) hh 2
    rw [mul_pow, NNReal.sq_sqrt, ← pow_mul (2 : ℝ≥0) n 2, Nat.mul_comm n 2] at hsq
    rw [← NNReal.coe_le_coe] at hsq
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    simpa [NNReal.coe_pow, coe_nnNorm, Int.norm_eq_abs, ← Int.cast_abs] using hsq
  refine (root_threshold (by omega : 3 ≤ n) hH).trans (hh'.trans ?_)
  rw [mul_comm _ ((2 : ℝ) ^ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast goodDisc_weight (by omega) hd he)
    (by positivity)

/-- The number `overhead n ^ (overhead n ^ m)`. -/
def penalty (n m : ℕ) := (overhead n) ^ ((overhead n) ^ m)

/-- For a set `s` of primes, `(overhead n ^ |s|) ^ m ≤ penalty n m ^ m modulus s`. -/
lemma overhead_pow (n m : ℕ) (s : Finset ℕ) (hs : ∀ ℓ ∈ s, ℓ.Prime) :
    ((overhead n) ^ s.card) ^ m ≤ (penalty n m) ^ m * modulus s := by
  let a := (overhead n) ^ m
  let T := s.filter fun ℓ ↦ ℓ ≤ a
  have ht : T ⊆ s := Finset.filter_subset _ _
  have hb : T ⊆ Finset.Icc 1 a := fun ℓ h ↦ Finset.mem_Icc.mpr
    ⟨(hs ℓ (ht h)).pos, (Finset.mem_filter.mp h).2⟩
  have hc : T.card ≤ a := (Finset.card_le_card hb).trans (by simp [Nat.card_Icc])
  have ha : 0 < a := by unfold a overhead price; positivity
  rw [penalty, ← pow_mul (overhead n) s.card m, Nat.mul_comm s.card m,
    pow_mul (overhead n) m s.card, ← pow_mul (overhead n) ((overhead n) ^ m) m,
    Nat.mul_comm ((overhead n) ^ m) m, pow_mul (overhead n) m]
  change a ^ s.card ≤ a ^ a * modulus s
  rw [← Finset.prod_const, ← Finset.prod_sdiff ht, mul_comm]
  refine Nat.mul_le_mul ?_ ?_
  · rw [Finset.prod_const]; exact Nat.pow_le_pow_right ha hc
  · calc
      _ ≤ ∏ ℓ ∈ s \ T, ℓ := by
        refine Finset.prod_le_prod fun ℓ h ↦ ?_
        obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp h
        exact le_of_not_ge fun h ↦ h₂ (Finset.mem_filter.mpr ⟨h₁, h⟩)
      _ ≤ modulus s := Finset.prod_le_prod_of_subset_of_one_le (Finset.sdiff_subset)
        (fun ℓ h _ ↦ (hs ℓ h).pos)

private lemma overhead_bound (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (hH : 1 ≤ H)
    (s : Finset ℕ) (hs : ∀ ℓ ∈ s, ℓ.Prime) (hM : (modulus s : ℝ) ≤ 2 * H * pad H m) :
    ((overhead n : ℝ) ^ s.card) ≤ (penalty n m : ℝ) * (2 * (pad H m) ^ 2) := by
  have hu := pad_one hH m
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  apply le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity)
  rw [mul_pow, mul_pow (2 : ℝ), ← pow_mul (pad H m) 2 m, Nat.mul_comm 2 m,
    pow_mul (pad H m) m 2, pad_pow _ hm]
  have hle : pad H m ≤ H := by
    exact (le_self_pow₀ hu (by omega : m ≠ 0)).trans_eq (pad_pow _ hm)
  have h2 : (2 : ℝ) ≤ 2 ^ m := le_self_pow₀ (by norm_num) (by omega)
  have hmod : (modulus s : ℝ) ≤ 2 ^ m * (H : ℝ) ^ 2 := by
    refine hM.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmod (pow_nonneg (Nat.cast_nonneg (penalty n m)) m))
  exact_mod_cast overhead_pow n m s hs

private lemma weight_sum_bound (hn : 3 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hH : 1 ≤ H) (s : Finset ℕ)
    (hs : ∀ ℓ ∈ s, ℓ.Prime) (hM : (modulus s : ℝ) ≤ 2 * H * pad H m) :
    (∑ p ∈ (box_finite n H).toFinset, (indexWeight s p : ℝ)) ≤
      (4 * H * pad H m) ^ n * ((penalty n m : ℝ) * (2 * (pad H m) ^ 2)) := by
  have hu := pad_one hH m
  have h0 : (2 * (H : ℝ)) ≤ 2 * H * pad H m := le_mul_of_one_le_right (by positivity) hu
  have hq : ((↑(2 * H / modulus s + 1 : ℕ) : ℝ) * modulus s) ≤ 4 * H * pad H m := by
    have hq' : (2 * H / modulus s + 1) * modulus s ≤ 2 * H + modulus s := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    exact (show _ ≤ (2 : ℝ) * H + modulus s by exact_mod_cast hq').trans (by linarith)
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr (weighted_box_count hn H s hs)).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    mul_comm ((overhead n : ℝ) ^ _), ← mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hq n) (overhead_bound n hm hH s hs hM)
    (by positivity) (by positivity)

/-- The numbers `r` with `1 ≤ r ≤ ⌊2 H pad H m⌋` that are the product of their distinct prime
factors. -/
def sieveRange (H m : ℕ) := (Finset.Icc 1 ⌊2 * (H : ℝ) * pad H m⌋₊).filter fun r ↦
  modulus r.primeFactors = r

/-- For a set `s` of primes whose product is at most `2 H pad H m`, that product lies in `sieveRange
H m`. -/
lemma sieve_mem {m : ℕ} {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime)
    (hb : (modulus s : ℝ) ≤ 2 * H * pad H m) : modulus s ∈ sieveRange H m :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨modulus_pos hs, Nat.le_floor hb⟩,
    by rw [modulus_factors hs]⟩

/-- For `n ≥ 3`, `m ≥ 1` and `H ≥ 1`, the sum of `indexWeight r.primeFactors p` over `p ∈ box n H`
and `r ∈ sieveRange H m` is at most `2 H pad H m (4 H pad H m) ^ n penalty n m 2 pad H m ^ 2`. -/
lemma sieve_upper (hn : 3 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hH : 1 ≤ H) :
    (∑ p ∈ (box_finite n H).toFinset, ∑ r ∈ sieveRange H m,
      (indexWeight r.primeFactors p : ℝ)) ≤
    (2 * H * pad H m) * ((4 * H * pad H m) ^ n * ((penalty n m : ℝ) * (2 * (pad H m) ^ 2))) := by
  have hu := pad_one hH m
  rw [Finset.sum_comm]
  have hc : ((sieveRange H m).card : ℝ) ≤ 2 * H * pad H m := by
    have hle : (sieveRange H m).card ≤ ⌊2 * (H : ℝ) * pad H m⌋₊ :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hr
  apply weight_sum_bound hn hm hH _ (fun _ h ↦ Nat.prime_of_mem_primeFactors h)
  rw [h₂]
  exact (Nat.cast_le.mpr (Finset.mem_Icc.mp h₁).2).trans (Nat.floor_le (by positivity))

/-- The number `2 ^ (2 n) (n! badPart n) ^ n`. -/
def tax (n : ℕ) := (2 : ℝ) ^ (2 * n) * ((n.factorial * badPart n : ℕ) : ℝ) ^ n

/-- Every polynomial of `residual n H N k D j m` lies in `primitiveExceptions n H`. -/
lemma residual_sub {N k D j m : ℕ} (hp : p ∈ residual n H N k D j m) :
    p ∈ primitiveExceptions n H := by
  have h := hp.1.1
  unfold tailSet at h
  split at h
  · exact h.1.1
  · exact h.1

private lemma residual_weight (hn : 7 ≤ n) (hH : 1 ≤ H) {N k D j : ℕ}
    (hp : p ∈ residual n H N k D j (highPower n)) :
    (H : ℝ) ^ 2 * (pad H (highPower n)) ^ (n + 3) ≤ tax n *
      ∑ r ∈ sieveRange H (highPower n), (indexWeight r.primeFactors p : ℝ) := by
  obtain ⟨E, hd, he⟩ := rootField_exists (by omega : 3 ≤ n) (residual_sub hp).1
  have hmod := goodDisc_bound (by omega : 3 ≤ n) hH hp he
  have hs := goodDisc_prime n E.val
  refine (high_weight hn hH hp hd he).trans (mul_le_mul_of_nonneg_left ?_
    (show 0 ≤ tax n by unfold tax; positivity))
  have hb := Finset.single_le_sum (f := fun r : ℕ ↦ (indexWeight r.primeFactors p : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (sieve_mem hs hmod)
  rw [modulus_factors hs] at hb
  exact hb

/-- The number `tax n 4 4 ^ n penalty n (highPower n)`. -/
def highConstant (n : ℕ) := tax n * (4 * 4 ^ n * penalty n (highPower n))

private lemma high_residual_bound (hn : 7 ≤ n) (hH : 1 ≤ H) (N k D j : ℕ) :
    ((residual n H N k D j (highPower n)).ncard : ℝ) ≤ highConstant n * (H : ℝ) ^ (n - 1) := by
  let m := highPower n
  let R := residual n H N k D j m
  have hsub : R ⊆ box n H := fun _ hp ↦ (residual_sub hp).1.1
  have hf := (box_finite n H).subset hsub
  let S := hf.toFinset
  let w := fun q : ℤ[X] ↦ ∑ r ∈ sieveRange H m, (indexWeight r.primeFactors q : ℝ)
  have hw (q : ℤ[X]) : 0 ≤ w q := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have ht : 0 ≤ tax n := by unfold tax; positivity
  have hu := pad_one hH m
  have hcard : (residual n H N k D j (highPower n)).ncard = S.card :=
    Set.ncard_eq_toFinset_card _ hf
  have hsmall : S ⊆ (box_finite n H).toFinset := fun _ h ↦ (Set.Finite.mem_toFinset _).mpr
    (hsub ((Set.Finite.mem_toFinset _).mp h))
  rw [hcard]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H : ℝ) ^ 2 * (pad H m) ^ (n + 3))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ q ∈ S, tax n * w q := Finset.sum_le_sum fun q h ↦
      residual_weight hn hH ((Set.Finite.mem_toFinset _).mp h)
    _ ≤ tax n * ∑ q ∈ (box_finite n H).toFinset, w q := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsmall
        (fun q _ _ ↦ hw q)) ht
    _ ≤ _ := mul_le_mul_of_nonneg_left (sieve_upper (by omega : 3 ≤ n) (highPower_pos hn) hH) ht
    _ = _ := by
      have hx : (H : ℝ) ^ n = (H : ℝ) ^ (n - 1) * H := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      unfold highConstant m
      rw [mul_pow (4 * (H : ℝ)), mul_pow (4 : ℝ), hx, pow_add (pad H _) n 3]
      ring

/-- The degree ≥ 7 case. -/
theorem high_degree (n : ℕ) (hn : 7 ≤ n) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  apply of_residual n (by omega) 0 0 0 0 (highPower n) (highPower_pos hn)
  refine Asymptotics.isBigO_iff.mpr ⟨highConstant n, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact high_residual_bound hn hH 0 0 0 0

end TraceBound

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
