/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ErdosProblem92.QuadraticStep
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# A real radical field with Boolean reduction at two

Use integers congruent to one modulo eight. The halves of one plus their roots
are idempotent modulo two and preserve the oddness of the discriminant. At odd
unramified primes the roots are fixed by the second power of Frobenius.
-/

open NumberField Module Polynomial
open scoped ComplexConjugate ComplexOrder

namespace NumberField.RadicalTower

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]

/-- For every ring homomorphism from the integral closure of `ℤ` in `L` to a commutative
ring of characteristic `p`, the image is fixed by raising to `p ^ k`. -/
@[expose] public def Fixed (L : Type) [Field L] (p k : ℕ) : Prop :=
  ∀ {R : Type} [CommRing R] [CharP R p] (f : 𝓞 L →+* R) (x : 𝓞 L), f x ^ (p ^ k) = f x

/-- In a commutative ring, a unit whose square is fixed by the odd power `n` is fixed
by the power `n²`. -/
public theorem fixed_sq {R : Type*} [CommRing R] {x : R} {n : ℕ} (hx : IsUnit x) (hn : Odd n)
    (he : (x ^ 2) ^ n = x ^ 2) : x ^ (n ^ 2) = x := by
  obtain ⟨m, hm⟩ := hn
  have h : x ^ (2 * (2 * m)) = 1 := by
    apply (hx.pow 2).mul_right_inj.mp
    rw [mul_one, ← pow_add, show 2 + 2 * (2 * m) = 2 * n by omega, pow_mul, he]
  rw [show n ^ 2 = (2 * (2 * m)) * (m + 1) + 1 by rw [hm]; ring,
    pow_succ, pow_mul, h, one_pow, one_mul]

omit [NumberField L] in
private theorem integral_half [Algebra L K] (a u b : 𝓞 L) (ha : a ^ 2 - u = 4 * b)
    (x : K) (hx : x ^ 2 = algebraMap L K u) :
    IsIntegral ℤ ((algebraMap L K a + x) / 2) := by
  let f := (algebraMap L K).comp (algebraMap (𝓞 L) L)
  have ha' := congrArg f ha
  simp only [map_sub, map_pow, map_mul, map_ofNat] at ha'
  let a' : 𝓞 K := algebraMap (𝓞 L) (𝓞 K) a
  let b' : 𝓞 K := algebraMap (𝓞 L) (𝓞 K) b
  apply isIntegral_trans (A := 𝓞 K)
  refine ⟨X ^ 2 + (C b' - C a' * X), monic_X_pow_add (by compute_degree!), ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  change ((f a + x) / 2) ^ 2 + (f b - f a * ((f a + x) / 2)) = 0
  change x ^ 2 = f u at hx
  linear_combination (hx - ha') / 4

private theorem descent (u w : L) (hs : IsSquare (algebraMap L (QuadraticAlgebra L u 0) w)) :
    IsSquare w ∨ IsSquare (u * w) := by
  obtain ⟨x, hx⟩ := hs
  have hr := congrArg QuadraticAlgebra.re hx
  have hi := congrArg QuadraticAlgebra.im hx
  change w = x.re * x.re + u * x.im * x.im at hr
  change 0 = x.re * x.im + x.im * x.re + 0 * x.im * x.im at hi
  have hz : x.re * x.im = 0 := by linear_combination -hi / 2
  rcases mul_eq_zero.mp hz with h | h
  · right
    refine ⟨u * x.im, ?_⟩
    rw [hr, h]
    ring
  · left
    exact ⟨x.re, by simpa [h] using hr⟩

/-- For a nonsquare integer `u` of the number field `L` congruent to `a²` modulo four,
there is a quadratic number field extension with an integral radical `x` and integral
half `h = (a+x)/2`. The half generates the extension, every element has the form `r+s*x`,
and any base element `w` becoming a square has `w` or `u*w` already square over `L`. -/
public theorem half_extension (a u b : 𝓞 L) (ha : a ^ 2 - u = 4 * b) (hn : ¬ IsSquare (u : L)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (x h : 𝓞 K),
      finrank L K = 2 ∧ x ^ 2 = algebraMap (𝓞 L) (𝓞 K) u ∧
      2 * h = algebraMap (𝓞 L) (𝓞 K) a + x ∧ Algebra.adjoin L {(h : K)} = ⊤ ∧
      (∀ y : K, ∃ r s : L, y = algebraMap L K r + algebraMap L K s * (x : K)) ∧
      ∀ w : L, IsSquare (algebraMap L K w) → IsSquare w ∨ IsSquare (u * w) := by
  let : Fact (¬ IsSquare (u : L)) := ⟨hn⟩
  let K := QuadraticAlgebra L (u : L) 0
  let : NumberField K := NumberField.of_module_finite L K
  let z : K := QuadraticAlgebra.omega
  have hz : z ^ 2 = algebraMap L K u := by
    unfold z K
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hz' : IsIntegral ℤ z := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [hz]
    exact RingOfIntegers.isIntegral_coe (algebraMap (𝓞 L) (𝓞 K) u)
  let x : 𝓞 K := ⟨z, hz'⟩
  let h : 𝓞 K := ⟨(algebraMap L K a + z) / 2, integral_half a u b ha z hz⟩
  have h2 : 2 * (h : K) = algebraMap L K a + z := by
    change 2 * ((algebraMap L K a + z) / 2) = _
    ring
  refine ⟨K, inferInstance, inferInstance, inferInstance, x, h,
    QuadraticAlgebra.finrank_eq_two (u : L) 0, ?_, ?_, ?_, ?_, descent (u : L)⟩
  · apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact hz
  · apply RingOfIntegers.ext
    simp only [map_mul, map_ofNat, map_add]
    exact h2
  · apply top_unique
    rw [← show Algebra.adjoin L {z} = ⊤ from QuadraticAlgebra.adjoin_omega_eq_top]
    refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    rw [show z = 2 * (h : K) - algebraMap L K a by rw [h2]; ring]
    exact sub_mem (mul_mem (by norm_num) (Algebra.self_mem_adjoin_singleton L _))
      (Subalgebra.algebraMap_mem _ _)
  · intro y
    refine ⟨y.re, y.im, ?_⟩
    rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one y.re]
    exact (QuadraticAlgebra.re_smul_add_im_smul y).symm

omit [NumberField L] [NumberField K] in
/-- In a field extension `K/L`, if the integral elements satisfy `2h = a+x` and `x² = u`
with `a,u` from the base, then `(2h − a)² = u` in `K`. -/
public theorem half_sq [Algebra L K] {a u : 𝓞 L} {x h : 𝓞 K}
    (hx : x ^ 2 = algebraMap (𝓞 L) (𝓞 K) u) (hh : 2 * h = algebraMap (𝓞 L) (𝓞 K) a + x) :
    (2 * (h : K) - algebraMap L K a) ^ 2 = algebraMap L K u := by
  have he : (2 * h - algebraMap (𝓞 L) (𝓞 K) a) ^ 2 = algebraMap (𝓞 L) (𝓞 K) u := by
    rw [hh, add_sub_cancel_left, hx]
  have he' := congrArg (algebraMap (𝓞 K) K) he
  simp only [map_pow, map_sub, map_mul, map_ofNat] at he'
  exact he'

/-- At an odd prime `p` avoiding `disc L` and the norm of `u`, extend the `k`-fold
Frobenius identity from the integers of `L` to those of a quadratic extension generated by
an integral half `h = (a+x)/2`, where `a,u` are integers of `L` and `x² = u`. Assume that
the `k`-fold Frobenius fixes the image of `x` under every ring map from the extension's
integers to a commutative ring of characteristic `p`. -/
public theorem fixed_half [Algebra L K] {a u : 𝓞 L} {x h : 𝓞 K} (hd : finrank L K = 2)
    (hx : x ^ 2 = algebraMap (𝓞 L) (𝓞 K) u) (hh : 2 * h = algebraMap (𝓞 L) (𝓞 K) a + x)
    (hg : Algebra.adjoin L {(h : K)} = ⊤) {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hm : ¬ (p : ℤ) ∣ discr L ^ 2 * Algebra.norm ℤ u) (hl : Fixed L p k)
    (he : ∀ {R : Type} [CommRing R] [CharP R p] (f : 𝓞 K →+* R), f x ^ (p ^ k) = f x) :
    Fixed K p k := by
  intro R _ _ f y
  let : Fact p.Prime := ⟨hp⟩
  let g := (iterateFrobenius R p k).comp f
  have hL : ∀ z : 𝓞 L, g (algebraMap (𝓞 L) (𝓞 K) z) = f (algebraMap (𝓞 L) (𝓞 K) z) :=
    hl (f.comp (algebraMap (𝓞 L) (𝓞 K)))
  have hf : g = f := by
    apply (quadratic_discr_and_ext hd h hg a u (half_sq hx hh)).2 hp hm g f hL
    have h2 : IsUnit (2 : R) := by
      have hnd : ¬ p ∣ 2 := fun h ↦ ho ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm
      simpa using (CharP.isUnit_natCast_iff (R := R) hp).mpr hnd
    apply h2.mul_right_inj.mp
    simpa only [map_mul, map_ofNat] using (show g (2 * h) = f (2 * h) by
      rw [hh, map_add, map_add, hL, show g x = f x from he f])
  exact DFunLike.congr_fun hf y

omit [NumberField L] in
private theorem real_step [Algebra L K] [IsTotallyReal L] {x : 𝓞 K} {n : ℕ}
    (hx : x ^ 2 = (n : 𝓞 K))
    (hr : ∀ y : K, ∃ r s : L, y = algebraMap L K r + algebraMap L K s * (x : K)) :
    IsTotallyReal K := by
  refine ⟨fun v ↦ InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr ?_)⟩
  let σ := v.embedding
  have hl : ∀ a : L, conj (σ (algebraMap L K a)) = σ (algebraMap L K a) := by
    intro a
    exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (σ.comp (algebraMap L K)))) a
  have hx' : (σ x) ^ 2 = n := by
    have he := congrArg (σ.comp (algebraMap (𝓞 K) K)) hx
    rw [map_pow, map_natCast] at he
    exact he
  have hrx : conj (σ x) = σ x := Complex.conj_eq_iff_im.mpr
    (Complex.sq_nonneg_iff.mp (by rw [hx']; exact Nat.cast_nonneg _))
  apply RingHom.ext
  intro y
  change conj (σ y) = σ y
  obtain ⟨r, s, rfl⟩ := hr y
  rw [map_add, map_mul, map_add, map_mul, hl, hl, hrx]

private theorem rat_fixed {p k : ℕ} (hp : p.Prime) : Fixed ℚ p k := by
  intro R _ _ f x
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : 𝓞 ℚ) = x :=
    ⟨Rat.ringOfIntegersEquiv x,
      Rat.ringOfIntegersEquiv.injective (by rw [map_intCast, Int.cast_id])⟩
  rw [← iterateFrobenius_def, map_intCast, map_intCast]

private theorem dyadic_step [Algebra L K] {n : ℕ} (hn : ∃ t, n = 1 + 8 * t)
    {x h : 𝓞 K} (hd : finrank L K = 2) (hx : x ^ 2 = algebraMap (𝓞 L) (𝓞 K) (n : 𝓞 L))
    (hh : 2 * h = algebraMap (𝓞 L) (𝓞 K) 1 + x) (hg : Algebra.adjoin L {(h : K)} = ⊤)
    (hm : ¬ (2 : ℤ) ∣ discr L ^ 2 * Algebra.norm ℤ (n : 𝓞 L)) (hl : Fixed L 2 1) :
    Fixed K 2 1 := by
  intro R _ _ f y
  have hg' := (quadratic_discr_and_ext hd h hg 1 n (half_sq hx hh)).2 Nat.prime_two hm
    ((frobenius R 2).comp f) f
  suffices he : (frobenius R 2).comp f = f by
    rw [pow_one]
    exact DFunLike.congr_fun he y
  refine hg' ?_ ?_
  · intro z
    have ht := hl (f.comp (algebraMap (𝓞 L) (𝓞 K))) z
    rw [pow_one] at ht
    exact ht
  · obtain ⟨t, rfl⟩ := hn
    rw [map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hx
    rw [map_one] at hh
    have hrel : h ^ 2 - h = 2 * t := by
      apply mul_left_cancel₀ (by norm_num : (4 : 𝓞 K) ≠ 0)
      linear_combination hx + (2 * h - 1 + x) * hh
    apply sub_eq_zero.mp
    change f h ^ 2 - f h = 0
    have hzero : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
    rw [← map_pow, ← map_sub, hrel, map_mul, map_ofNat, hzero, zero_mul]

private theorem odd_step [Algebra L K] {n : ℕ} {x h : 𝓞 K} (hd : finrank L K = 2)
    (hx : x ^ 2 = algebraMap (𝓞 L) (𝓞 K) (n : 𝓞 L))
    (hh : 2 * h = algebraMap (𝓞 L) (𝓞 K) 1 + x) (hg : Algebra.adjoin L {(h : K)} = ⊤)
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : ¬ p ∣ n)
    (hm : ¬ (p : ℤ) ∣ discr L ^ 2 * Algebra.norm ℤ (n : 𝓞 L)) (hl : Fixed L p 2) :
    Fixed K p 2 := by
  apply fixed_half hd hx hh hg hp ho hm hl
  intro R _ _ f
  let : Fact p.Prime := ⟨hp⟩
  have hs : f x ^ 2 = (n : R) := by rw [← map_pow, hx, map_natCast, map_natCast]
  have hu : IsUnit (f x) := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (hs.symm ▸ (CharP.isUnit_natCast_iff hp).mpr hn)
  apply fixed_sq hu (hp.odd_of_ne_two ho)
  rw [hs, ← frobenius_def, map_natCast]

private theorem extend_base {B n : ℕ} (hn : ∃ t, n = 1 + 8 * t) (hodd : ¬ 2 ∣ B)
    (hB : n ∣ B) (hnonsq : ¬ IsSquare (n : L)) [IsTotallyReal L]
    {D : ℕ} (hd : (discr L).natAbs ∣ D ^ finrank ℚ L) (hD : D ∣ B)
    (h2 : Fixed L 2 1) (hq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ B → Fixed L p 2) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsTotallyReal K ∧
      finrank ℚ K = finrank ℚ L * 2 ∧ (discr K).natAbs ∣ (n * D) ^ finrank ℚ K ∧
      Fixed K 2 1 ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ B → Fixed K p 2) ∧
      ∀ w : ℕ, IsSquare (w : K) → IsSquare (w : L) ∨ IsSquare ((n * w : ℕ) : L) := by
  obtain ⟨t, ht⟩ := hn
  have ha : (1 : 𝓞 L) ^ 2 - n = 4 * (-(2 * t : 𝓞 L)) := by
    rw [ht]
    push_cast
    ring
  have hns : ¬ IsSquare ((n : 𝓞 L) : L) := by simpa using hnonsq
  obtain ⟨K, hK, hK', hLK, x, h, hdK, hx, hh, hg, hr, hs⟩ :=
    half_extension 1 n _ ha hns
  have hrank : finrank ℚ K = finrank ℚ L * 2 := by
    rw [← finrank_mul_finrank ℚ L K, hdK]
  have norm : (discr L ^ 2 * Algebra.norm ℤ (n : 𝓞 L)).natAbs =
      (discr L).natAbs ^ 2 * n ^ finrank ℚ L := by
    rw [Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_pow, Int.natAbs_natCast]
  have good {p : ℕ} (hp : p.Prime) (hpB : ¬ p ∣ B) :
      ¬ (p : ℤ) ∣ discr L ^ 2 * Algebra.norm ℤ (n : 𝓞 L) := by
    rw [Int.natCast_dvd, norm, hp.dvd_mul]
    exact fun he ↦ hpB (he.elim (fun hd' ↦ (hp.dvd_of_dvd_pow
      ((hp.dvd_of_dvd_pow hd').trans hd)).trans hD) (fun hh' ↦ (hp.dvd_of_dvd_pow hh').trans hB))
  refine ⟨K, hK, hK', real_step (n := n) (by simpa using hx) hr, hrank, ?_,
    dyadic_step ⟨t, ht⟩ hdK hx hh hg (good Nat.prime_two hodd) h2, ?_, ?_⟩
  · have hl := Int.natAbs_dvd_natAbs.mpr (quadratic_discr_and_ext.{0, 0, 0} hdK h hg 1 n
      (half_sq hx hh)).1
    rw [norm] at hl
    rw [hrank, mul_pow, mul_comm (n ^ _), pow_mul D]
    exact hl.trans (mul_dvd_mul (pow_dvd_pow_of_dvd hd _)
      (pow_dvd_pow n (by omega)))
  · intro p hp ho hpB
    exact odd_step hdK hx hh hg hp ho (fun h ↦ hpB (h.trans hB)) (good hp hpB) (hq p hp ho hpB)
  · intro w hw
    have hws : IsSquare (algebraMap L K (w : L)) := by simpa using hw
    simpa using hs w hws

private theorem build_base {ι : Type} (b : ι → ℕ) (s : Finset ι) {B : ℕ}
    (hb : ∀ i ∈ s, ∃ t, b i = 1 + 8 * t) (hodd : ¬ 2 ∣ B) (hB : (∏ i ∈ s, b i) ∣ B)
    (hind : ∀ t ⊆ s, t.Nonempty → ¬ IsSquare (∏ i ∈ t, b i)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsTotallyReal K ∧
      finrank ℚ K = 2 ^ s.card ∧ (discr K).natAbs ∣ (∏ i ∈ s, b i) ^ finrank ℚ K ∧
      Fixed K 2 1 ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ B → Fixed K p 2) ∧
      ∀ w : ℕ, IsSquare (w : K) → ∃ t ⊆ s, IsSquare (w * ∏ i ∈ t, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ℚ, inferInstance, inferInstance, inferInstance, by simp, by simp,
      rat_fixed Nat.prime_two, fun _ hp _ _ ↦ rat_fixed hp, fun w hw ↦ ⟨∅, by simp, ?_⟩⟩
    simpa using Rat.isSquare_natCast_iff.mp hw
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hB ⊢
    have hsub := Finset.subset_insert i s
    have hD := (dvd_mul_left (∏ j ∈ s, b j) (b i)).trans hB
    obtain ⟨L, _, _, hreal, hd, hd', h₂, hq, hs⟩ := ih (fun j hj ↦ hb j (hsub hj)) hD
      (fun t ht ↦ hind t (ht.trans hsub))
    have hn : ¬ IsSquare (b i : L) := by
      intro he
      obtain ⟨t, ht, hw⟩ := hs (b i) he
      apply hind (insert i t) (Finset.insert_subset_insert i ht) (Finset.insert_nonempty _ _)
      rwa [Finset.prod_insert (show i ∉ t from fun h ↦ hi (ht h))]
    obtain ⟨K, _, _, hr, hrank, hdisc, h2, hq', he⟩ := extend_base
      (hb i (Finset.mem_insert_self _ _)) hodd ((dvd_mul_right _ _).trans hB) hn hd' hD h₂ hq
    refine ⟨K, inferInstance, inferInstance, hr, ?_, hdisc, h2, hq', ?_⟩
    · rw [hrank, hd, Finset.card_insert_of_notMem hi, pow_succ]
    · intro w hw
      rcases he w hw with hw' | hw'
      · obtain ⟨t, ht, hr⟩ := hs w hw'
        exact ⟨t, ht.trans hsub, hr⟩
      · obtain ⟨t, ht, hr⟩ := hs (b i * w) hw'
        refine ⟨insert i t, Finset.insert_subset_insert i ht, ?_⟩
        rw [Finset.prod_insert (show i ∉ t from fun h ↦ hi (ht h)), ← mul_assoc, mul_comm w]
        exact hr

/-- A finite family of naturals equal to one modulo eight with no nonempty subproduct
a square gives a totally real number field of degree two to the cardinality of the family.
Its absolute discriminant divides the product to the degree. On the integers, reduction
at two is Boolean and the second Frobenius fixes all images at odd primes off the product. -/
public theorem real_base {ι : Type} (b : ι → ℕ) (s : Finset ι)
    (hb : ∀ i ∈ s, ∃ t, b i = 1 + 8 * t)
    (hind : ∀ t ⊆ s, t.Nonempty → ¬ IsSquare (∏ i ∈ t, b i)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsTotallyReal K ∧
      finrank ℚ K = 2 ^ s.card ∧ (discr K).natAbs ∣ (∏ i ∈ s, b i) ^ finrank ℚ K ∧
      Fixed K 2 1 ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ ∏ i ∈ s, b i → Fixed K p 2) := by
  have ho : ¬ 2 ∣ ∏ i ∈ s, b i := by
    intro h
    obtain ⟨i, hi, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff b).mp h
    obtain ⟨t, ht⟩ := hb i hi
    omega
  obtain ⟨K, hK, hK', hr, hd, hD, h₂, hq, _⟩ := build_base b s hb ho dvd_rfl hind
  exact ⟨K, hK, hK', hr, hd, hD, h₂, hq⟩

end NumberField.RadicalTower
