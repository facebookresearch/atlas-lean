/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ErdosProblem92.UnitClasses
import Mathlib.Tactic.LinearCombination

/-!
# The unit radical layer

After adjoining a square root of minus one, every unit from the real base admits
an integral half shift. No positivity at the other embeddings is needed: a square
root of a real number is carried by conjugation to itself or to its negative.
-/

open Module NumberField
open scoped ComplexConjugate

namespace NumberField.RadicalTower

variable {F L K : Type} [Field F] [Field L] [Field K]

private def Stable (L : Type) [Field L] : Prop :=
  ∀ σ : L →+* ℂ, ∀ y : L, ∃ z : L, σ z = conj (σ y)

private theorem real_image [IsTotallyReal F] (σ : F →+* ℂ) (x : F) :
    conj (σ x) = σ x := by
  exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
    (IsTotallyReal.complexEmbedding_isReal σ)) x

private theorem stable_step [Algebra L K] (hl : Stable L) (x : K)
    (hr : ∀ y : K, ∃ r s : L, y = algebraMap L K r + algebraMap L K s * x)
    (hx : ∀ σ : K →+* ℂ, conj (σ x ^ 2) = σ x ^ 2) : Stable K := by
  intro σ y
  obtain ⟨r, s, rfl⟩ := hr y
  obtain ⟨r', hr'⟩ := hl (σ.comp (algebraMap L K)) r
  obtain ⟨s', hs'⟩ := hl (σ.comp (algebraMap L K)) s
  simp only [RingHom.comp_apply] at hr' hs'
  have h : conj (σ x) ^ 2 = σ x ^ 2 := by rw [← map_pow, hx]
  have he : ∃ z, σ z = conj (σ x) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e | e
    · exact ⟨x, e.symm⟩
    · exact ⟨-x, (map_neg _ _).trans e.symm⟩
  obtain ⟨z, hz⟩ := he
  refine ⟨algebraMap L K r' + algebraMap L K s' * z, ?_⟩
  simp only [map_add, map_mul, hr', hs', hz]

private theorem lift_conj (hs : Stable K) (σ : K →+* ℂ) :
    ∃ c : K ≃+* K, ∀ x, σ (c x) = conj (σ x) := by
  choose f hf using hs σ
  have hi : Function.Involutive f := fun x ↦ σ.injective (by rw [hf, hf, starRingEnd_self_apply])
  let c : K ≃+* K :=
    { toFun := f
      invFun := f
      left_inv := hi
      right_inv := hi
      map_mul' := fun x y ↦ σ.injective (by simp only [map_mul, hf])
      map_add' := fun x y ↦ σ.injective (by simp only [map_add, hf]) }
  exact ⟨c, hf⟩

private theorem unit_mod_four (j : F →+* L) (h : Fixed F 2 1) (u : (𝓞 F)ˣ)
    (i : 𝓞 L) (hi : i ^ 2 = -1) :
    ∃ a b : 𝓞 L, a ^ 2 - RingOfIntegers.mapRingHom j u = 4 * b := by
  obtain ⟨z, t, hu, ht⟩ := unit_shift h u
  let f := RingOfIntegers.mapRingHom j
  have ht' := congrArg f ht
  simp only [map_sub, map_pow, map_mul, map_ofNat] at ht'
  refine ⟨1 + (i - 1) * f z, -f z - i * f t, ?_⟩
  change _ - f (u : 𝓞 F) = _
  rw [hu, map_add, map_one, map_mul, map_ofNat]
  linear_combination (f z) ^ 2 * hi - 2 * i * ht'

private theorem fourth {p : ℕ} (h : Fixed F p 2) : Fixed F p 4 := by
  intro R _ _ f x
  rw [show 4 = 2 + 2 from rfl, pow_add, pow_mul, h f x, h f x]

variable [NumberField F] [NumberField L] [NumberField K]

private theorem minus_four [IsTotallyReal F] : ¬ IsSquare (-4 : F) := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  let f := (IsTotallyReal.complexEmbedding_isReal σ).embedding
  intro he
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp he
  have hf := congrArg f hx
  rw [map_neg, map_ofNat, map_pow] at hf
  linarith [sq_nonneg (f x)]

private theorem sign_descent (w : F) (h : IsSquare ((-4 : F) * w)) : IsSquare (-w) := by
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp h
  refine (isSquare_iff_exists_sq _).mpr ⟨x / 2, ?_⟩
  linear_combination hx / 4

private theorem start [IsTotallyReal F] {D : ℕ}
    (hd : (discr F).natAbs ∣ D ^ finrank ℚ F)
    (hq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ D → Fixed F p 2) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : F →+* K) (i : 𝓞 K),
      i ^ 2 = -1 ∧ Stable K ∧ finrank ℚ K = finrank ℚ F * 2 ∧
      (discr K).natAbs ∣ (4 * D) ^ finrank ℚ K ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ 4 * D → Fixed K p 4) ∧
      ∀ w : F, IsSquare (j w) → IsSquare w ∨ IsSquare (-w) := by
  obtain ⟨K, _, _, _, x, i, hk, hx, hi, hg, hr, hw⟩ := half_extension (0 : 𝓞 F) (-4) 1
    (by ring) (by rw [RingOfIntegers.coe_eq_algebraMap, map_neg, map_ofNat]; exact minus_four)
  have hn : finrank ℚ K = finrank ℚ F * 2 := by rw [← finrank_mul_finrank ℚ F K, hk]
  have hx' : x ^ 2 = -4 := by rw [hx, map_neg, map_ofNat]
  have hi' : i ^ 2 = -1 := by
    rw [map_zero, zero_add] at hi
    apply mul_left_cancel₀ (by norm_num : (4 : 𝓞 K) ≠ 0)
    rw [← hi] at hx'
    linear_combination hx'
  have hs : Stable K := by
    apply stable_step (L := F) (fun σ y ↦ ⟨y, (real_image σ y).symm⟩) (x : K) hr
    intro σ
    have he := congrArg (σ.comp (algebraMap (𝓞 K) K)) hx'
    rw [map_pow, map_neg, map_ofNat] at he
    rw [show σ x ^ 2 = -4 from he, map_neg, map_ofNat]
  have hb : (discr F ^ 2 * Algebra.norm ℤ (-4 : 𝓞 F)).natAbs ∣ (4 * D) ^ finrank ℚ K := by
    have he : Algebra.norm ℤ (-4 : 𝓞 F) = (-4 : ℤ) ^ finrank ℚ F := by
      have he := Algebra.norm_algebraMap (S := 𝓞 F) (-4 : ℤ)
      rwa [map_neg, map_ofNat, RingOfIntegers.rank] at he
    rw [Int.natAbs_mul, Int.natAbs_pow, he, Int.natAbs_pow, hn, mul_pow,
      mul_comm (4 ^ _), pow_mul D]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow 4 (by omega))
  have hdisc := Int.natAbs_dvd_natAbs.mpr (quadratic_discr_and_ext.{0, 0, 0}
    hk i hg 0 (-4) (half_sq hx hi)).1
  refine ⟨K, inferInstance, inferInstance, algebraMap F K, i, hi', hs, hn, hdisc.trans hb, ?_, ?_⟩
  · intro p hp hpd
    have ho : p ≠ 2 := by rintro rfl; exact hpd (dvd_mul_of_dvd_left (by decide) _)
    have hD : ¬ p ∣ D := fun he ↦ hpd (dvd_mul_of_dvd_right he _)
    have hnd : ¬ (p : ℤ) ∣ discr F ^ 2 * Algebra.norm ℤ (-4 : 𝓞 F) := by
      rw [Int.natCast_dvd]
      exact fun he ↦ hpd (hp.dvd_of_dvd_pow (he.trans hb))
    apply fixed_half hk hx hi hg hp ho hnd (fourth (hq p hp ho hD))
    intro R _ _ f
    let : Fact p.Prime := ⟨hp⟩
    have h4 : f x ^ 2 = -4 := by rw [← map_pow, hx', map_neg, map_ofNat]
    have hu : IsUnit (f x) := by
      apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
      rw [h4]
      apply IsUnit.neg
      simpa using (CharP.isUnit_natCast_iff (R := R) hp).mpr
        (show ¬ p ∣ 4 from fun h ↦ hpd (dvd_mul_of_dvd_left h _))
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    apply fixed_sq hu (hp.odd_of_ne_two ho).pow
    rw [h4, ← iterateFrobenius_def, map_neg, map_ofNat]
  · intro w h
    refine (hw w h).imp id fun e ↦ sign_descent w ?_
    rwa [RingOfIntegers.coe_eq_algebraMap, map_neg, map_ofNat] at e

omit [NumberField F] in
private theorem next_unit [IsTotallyReal F] {D : ℕ} (h2 : Fixed F 2 1)
    (hq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ D → Fixed F p 2)
    (j : F →+* L) (i : 𝓞 L) (hi : i ^ 2 = -1) (hs : Stable L)
    (hd : (discr L).natAbs ∣ (4 * D) ^ finrank ℚ L)
    (hf : ∀ p : ℕ, p.Prime → ¬ p ∣ 4 * D → Fixed L p 4)
    (u : (𝓞 F)ˣ) (hn : ¬ IsSquare (j u)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j' : F →+* K) (i' : 𝓞 K),
      i' ^ 2 = -1 ∧ Stable K ∧ finrank ℚ K = finrank ℚ L * 2 ∧
      (discr K).natAbs ∣ (4 * D) ^ finrank ℚ K ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ 4 * D → Fixed K p 4) ∧
      ∀ w : F, IsSquare (j' w) → IsSquare (j w) ∨ IsSquare (j (u * w)) := by
  obtain ⟨a, b, ha⟩ := unit_mod_four j h2 u i hi
  let v := RingOfIntegers.mapRingHom j u
  have hu : IsUnit v := u.isUnit.map (RingOfIntegers.mapRingHom j)
  obtain ⟨K, _, _, _, x, h, hk, hx, hh, hg, hr, hw⟩ := half_extension a v b ha hn
  have hn' : finrank ℚ K = finrank ℚ L * 2 := by rw [← finrank_mul_finrank ℚ L K, hk]
  have hc : Stable K := by
    apply stable_step hs (x : K) hr
    intro σ
    have he := congrArg (σ.comp (algebraMap (𝓞 K) K)) hx
    rw [map_pow] at he
    rw [show σ x ^ 2 = σ (algebraMap L K (j u)) from he]
    exact real_image ((σ.comp (algebraMap L K)).comp j) (u : F)
  have hb : (discr L ^ 2 * Algebra.norm ℤ v).natAbs ∣ (4 * D) ^ finrank ℚ K := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.isUnit_iff_natAbs_eq.mp (hu.map (Algebra.norm ℤ)),
      mul_one, hn', pow_mul]
    exact pow_dvd_pow_of_dvd hd _
  have hdisc := Int.natAbs_dvd_natAbs.mpr (quadratic_discr_and_ext.{0, 0, 0}
    hk h hg a v (half_sq hx hh)).1
  refine ⟨K, inferInstance, inferInstance, (algebraMap L K).comp j,
    algebraMap (𝓞 L) (𝓞 K) i, ?_, hc, hn', hdisc.trans hb, ?_, ?_⟩
  · rw [← map_pow, hi, map_neg, map_one]
  · intro p hp hpd
    have ho : p ≠ 2 := by rintro rfl; exact hpd (dvd_mul_of_dvd_left (by decide) _)
    have hD : ¬ p ∣ D := fun he ↦ hpd (dvd_mul_of_dvd_right he _)
    have hnd : ¬ (p : ℤ) ∣ discr L ^ 2 * Algebra.norm ℤ v := by
      rw [Int.natCast_dvd]
      exact fun he ↦ hpd (hp.dvd_of_dvd_pow (he.trans hb))
    apply fixed_half hk hx hh hg hp ho hnd (hf p hp hpd)
    intro R _ _ f
    have hu' : IsUnit (f x) := by
      apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
      rw [← map_pow, hx]
      exact (hu.map _).map f
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    apply fixed_sq hu' (hp.odd_of_ne_two ho).pow
    rw [← map_pow, hx]
    exact hq p hp ho hD ((f.comp (algebraMap (𝓞 L) (𝓞 K))).comp
      (RingOfIntegers.mapRingHom j)) u
  · intro w hs'
    rw [map_mul]
    exact hw (j w) hs'

private theorem layer [IsTotallyReal F] {D : ℕ} (h2 : Fixed F 2 1)
    (hd : (discr F).natAbs ∣ D ^ finrank ℚ F)
    (hq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ D → Fixed F p 2)
    (s : Finset (Fin (Units.rank F))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : F →+* K) (i : 𝓞 K),
      i ^ 2 = -1 ∧ Stable K ∧ finrank ℚ K = finrank ℚ F * 2 ^ (s.card + 1) ∧
      (discr K).natAbs ∣ (4 * D) ^ finrank ℚ K ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ 4 * D → Fixed K p 4) ∧
      ∀ t : Finset (Fin (Units.rank F)), t.Nonempty → Disjoint t s →
        ¬ IsSquare (j ((∏ k ∈ t, Units.fundSystem F k : (𝓞 F)ˣ) : F)) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨K, _, _, j, i, hi, hs, hr, hdisc, hf, hw⟩ := start hd hq
    refine ⟨K, inferInstance, inferInstance, j, i, hi, hs, by simpa using hr, hdisc, hf, ?_⟩
    intro t ht _ he
    have hn := fundamental_nonsquare (F := F) t ht
    exact (hw _ he).elim hn.1 hn.2
  | @insert k s hk ih =>
    obtain ⟨L, _, _, j, i, hi, hs, hr, hdisc, hf, hw⟩ := ih
    have hn : ¬ IsSquare (j (Units.fundSystem F k)) := by
      simpa using hw {k} (Finset.singleton_nonempty _) (Finset.disjoint_singleton_left.mpr hk)
    obtain ⟨K, _, _, j', i', hi', hs', hr', hdisc', hf', hw'⟩ :=
      next_unit h2 hq j i hi hs hdisc hf (Units.fundSystem F k) hn
    refine ⟨K, inferInstance, inferInstance, j', i', hi', hs', ?_, hdisc', hf', ?_⟩
    · rw [hr', hr, Finset.card_insert_of_notMem hk, pow_succ _ (s.card + 1), mul_assoc]
    · intro t ht hdis he
      obtain ⟨hkt, hts⟩ := Finset.disjoint_insert_right.mp hdis
      rcases hw' _ he with he' | he'
      · exact hw t ht hts he'
      · apply hw (insert k t) (Finset.insert_nonempty _ _)
          (Finset.disjoint_insert_left.mpr ⟨hk, hts⟩)
        rw [Finset.prod_insert hkt, Units.coe_mul]
        exact he'

/-- Given a totally real field `F` of degree `d` with absolute discriminant dividing
`D ^ d`, Boolean reduction at two and second Frobenius identity at odd primes not dividing
`D`, there is a field of degree `N = d * 2 ^ d` with absolute discriminant dividing
`(4D) ^ N`. It contains an integral square root of `−1`, admits conjugation under a complex
embedding, and satisfies the fourth Frobenius identity at primes not dividing `4D`. -/
public theorem unit_layer [IsTotallyReal F] {D : ℕ} (h2 : Fixed F 2 1)
    (hd : (discr F).natAbs ∣ D ^ finrank ℚ F)
    (hq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ D → Fixed F p 2) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (c : K ≃+* K) (i : 𝓞 K),
      (∀ x, σ (c x) = conj (σ x)) ∧ i ^ 2 = -1 ∧
      finrank ℚ K = finrank ℚ F * 2 ^ finrank ℚ F ∧
      (discr K).natAbs ∣ (4 * D) ^ finrank ℚ K ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ 4 * D → Fixed K p 4 := by
  obtain ⟨K, _, _, _, i, hi, hs, hr, hdisc, hfix, _⟩ := layer h2 hd hq Finset.univ
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨c, hc⟩ := lift_conj hs σ
  refine ⟨K, inferInstance, inferInstance, σ, c, i, hc, hi, ?_, hdisc, hfix⟩
  rw [Finset.card_univ, Fintype.card_fin, Units.rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank,
    Nat.sub_add_cancel (show 1 ≤ finrank ℚ F from Module.finrank_pos)] at hr
  exact hr

end NumberField.RadicalTower
