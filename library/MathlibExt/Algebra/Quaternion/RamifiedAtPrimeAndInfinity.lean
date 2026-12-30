/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.LeftIdeal
public import MathlibExt.Algebra.Quaternion.Order
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.FractionalIdeal.Operations
import MathlibExt.Algebra.Quaternion.BaseChange
import MathlibExt.Algebra.Quaternion.ClassSetHecke
import MathlibExt.Algebra.Quaternion.NonsplitPlaces
import MathlibExt.Algebra.Quaternion.RamifiedReducedTraceSets
import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion
import MathlibExt.NumberTheory.Rat.Meyer

/-!
# The rational quaternion algebra ramified at a prime and infinity

For each prime `p`, the definite rational quaternion algebra ramified only at `p` and `∞`
exists and is unique up to isomorphism. Fractional left ideals of its maximal orders have
maximal right order.

## References

* [D. Kohel, K. Lauter, C. Petit and J.-P. Tignol, *On the quaternion ℓ-isogeny path problem*
  (§§2.2–2.4)][kohel2014quaternion].
* [M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*
  (pp. 197–272)][deuring1941typen] (not read; unverified).
-/

open scoped Quaternion TensorProduct Pointwise
open IsDedekindDomain NumberField

namespace QuaternionAlgebra

private theorem isUnit_of_nrd_ne_zero {F : Type*} [Field F] {a b : F} {x : ℍ[F,a,b]}
    (hn : nrd x ≠ 0) : IsUnit x := by
  have hu := hn.isUnit.map (algebraMap F ℍ[F,a,b])
  rw [coe_algebraMap, ← mul_star_eq_coe_nrd] at hu
  have hc : Commute x (star x) := (mul_star_eq_coe_nrd x).trans (star_mul_eq_coe_nrd x).symm
  exact (hc.isUnit_mul_iff.mp hu).1

private theorem division_iff_of_equiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) :
    (∀ x : A, x ≠ 0 → IsUnit x) ↔ ∀ y : B, y ≠ 0 → IsUnit y := by
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (h x (fun hx => hy (by simp [hx]))).map e
  · intro h x hx
    exact (isUnit_map_iff e x).mp (h _ (fun he => hx (e.injective (by simpa using he))))

private theorem norm_neg_one_neg_prime (p : ℕ) (x : ℍ[ℚ,-1,-(p : ℚ)]) :
    (x * star x).re = x.re ^ 2 + x.imI ^ 2 + p * (x.imJ ^ 2 + x.imK ^ 2) := by
  rw [mul_star_eq_coe_nrd, re_coe, nrd]
  ring

private theorem ramified_iff_division {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (l : Nat.Primes) [Fact (l : ℕ).Prime] :
    l ∈ Rat.quaternionRamifiedPrimes a b ↔
      ∀ x : ℍ[ℚ_[l],(a : ℚ_[l]),(b : ℚ_[l])], x ≠ 0 → IsUnit x := by
  constructor
  · intro hl x hx
    have hn : nrd x ≠ 0 := by
      intro h0
      obtain ⟨h₀, h₁, h₂, h₃⟩ := Rat.normForm_eq_zero_of_mem_quaternionRamifiedPrimes
        ha hb hl (x₁ := x.re) (x₂ := x.imI) (x₃ := x.imJ) (x₄ := x.imK) h0
      exact hx (by ext <;> assumption)
    exact isUnit_of_nrd_ne_zero hn
  · intro h
    constructor
    intro e
    have hd := (division_iff_of_equiv e.toRingEquiv).mp h
    let m : Matrix (Fin 2) (Fin 2) ℚ_[l] := !![1, 0; 0, 0]
    have hm : m ≠ 0 := fun h0 => one_ne_zero (congrFun (congrFun h0 0) 0)
    simpa [m, Matrix.det_fin_two] using (m.isUnit_iff_isUnit_det.mp (hd m hm)).ne_zero

-- Identify the tensor product at a height-one prime with the quaternion algebra over ℚₗ.
private theorem ramified_at_iff {a b : ℚ} (ha : a < 0) (hb : b < 0) {p : ℕ} (hp : p.Prime) :
    IsDefiniteRamifiedExactlyAt a b p ↔ Rat.quaternionRamifiedPrimes a b = {⟨p, hp⟩} := by
  let f := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  have loc (v : HeightOneSpectrum (𝓞 ℚ)) :
      (∀ x : ℍ[ℚ,a,b] ⊗[ℚ] v.adicCompletion ℚ, x ≠ 0 → IsUnit x) ↔
        f v ∈ Rat.quaternionRamifiedPrimes a b := by
    let l := f v
    have hl : Fact (l : ℕ).Prime := ⟨l.prop⟩
    let e := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := ℚ) (A₁ := ℍ[ℚ,a,b]))
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv).trans
      (baseChangeRight (S := ℚ_[l]) (by simp : algebraMap ℚ _ a = (a : ℚ_[l]))
        (map_zero _) (by simp : algebraMap ℚ _ b = (b : ℚ_[l])))
    exact (division_iff_of_equiv e.toRingEquiv).trans (ramified_iff_division ha.ne hb.ne l).symm
  have mem (v : HeightOneSpectrum (𝓞 ℚ)) :
      (p : 𝓞 ℚ) ∈ v.asIdeal ↔ f v = ⟨p, hp⟩ := by
    refine Iff.trans ?_ ((Nat.prime_dvd_prime_iff_eq (f v).prop hp).trans
      (show (↑(f v) : ℕ) = (⟨p, hp⟩ : Nat.Primes).val ↔ _ from Nat.Primes.coe_nat_injective.eq_iff))
    change _ ↔ Rat.HeightOneSpectrum.natGenerator v ∣ p
    rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
      ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) p, Ideal.apply_mem_of_equiv_iff]
  constructor
  · intro h
    ext l
    obtain ⟨v, rfl⟩ := f.surjective l
    exact (loc v).symm.trans ((h.2.2 v).trans (mem v))
  · intro h
    refine ⟨ha, hb, fun v => (loc v).trans ?_⟩
    rw [h]
    exact (mem v).symm

-- The real symbol is −1, so the product formula forces at least one ramified finite prime.
private theorem ramified_nonempty {a b : ℚ} (ha : a < 0) (hb : b < 0) :
    (Rat.quaternionRamifiedPrimes a b).Nonempty := by
  let u := Units.mk0 a ha.ne
  let w := Units.mk0 b hb.ne
  by_contra! he
  have hs (l : Nat.Primes) :
      (have hl : Fact (l : ℕ).Prime := ⟨l.prop⟩
       padicHilbertSymbol l (Units.map (Rat.castHom ℚ_[l]).toMonoidHom u)
         (Units.map (Rat.castHom ℚ_[l]).toMonoidHom w)) = 1 := by
    have hl : Fact (l : ℕ).Prime := ⟨l.prop⟩
    apply (padicHilbertSymbol.eq_one_or_neg_one _ _).resolve_right
    intro h
    have hm := (Rat.mem_quaternionRamifiedPrimes_iff u w l).mpr h
    exact (Set.notMem_empty l) (he ▸ (show l ∈ Rat.quaternionRamifiedPrimes a b from hm))
  have hr : realHilbertSymbol (Units.map (Rat.castHom ℝ).toMonoidHom u)
      (Units.map (Rat.castHom ℝ).toMonoidHom w) = -1 :=
    realHilbertSymbol.eq_neg_one_iff_both_neg.mpr ⟨Rat.cast_lt_zero.mpr ha, Rat.cast_lt_zero.mpr hb⟩
  have h := (Rat.hilbertSymbol_product_formula u w).2
  rw [hr, finprod_eq_one_of_forall_eq_one hs] at h
  norm_num at h

private theorem two_split_of_odd {c d : ℤ} (hc : Odd c) (hd : Odd d)
    (hm : c % 4 = 1 ∨ d % 4 = 1) :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∉ Rat.quaternionRamifiedPrimes c d := by
  have zeroVal {n : ℤ} (hn : Odd n) : padicValRat 2 (n : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd
      (show ¬((2 : ℕ) : ℤ) ∣ n from (Int.not_even_iff_odd.mpr hn) ∘ even_iff_two_dvd.mpr)]
    rfl
  have part {n : ℤ} (hn : Odd n) : Rat.residueUnitPartModEight (n : ℚ) = (n : ZMod 8) := by
    simpa using Rat.residueUnitPartModEight_two_pow_mul_intCast (k := 0) hn
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by obtain ⟨k, hk⟩ := hc; omega)
  have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by obtain ⟨k, hk⟩ := hd; omega)
  intro hr
  have h := (Rat.mem_quaternionRamifiedPrimes_iff (Units.mk0 _ hc0) (Units.mk0 _ hd0) _).mp hr
  change padicHilbertSymbol 2 _ _ = -1 at h
  rw [Rat.padicHilbertSymbol_two_eq hc0 hd0, part hc, part hd, zeroVal hc, zeroVal hd] at h
  have evenE {n : ℤ} (hn : n % 4 = 1) : Even (((n : ZMod 8).val - 1) / 2) := by
    have hv := ZMod.val_intCast (n := 8) n
    rw [Nat.even_iff]
    omega
  have hEven := hm.elim (fun h => (evenE h).mul_right _) (fun h => (evenE h).mul_left _)
  simp [hEven.neg_one_pow] at h

private theorem ramified_three_mod_four {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    IsDefiniteRamifiedExactlyAt (-1) (-(p : ℚ)) p := by
  have h₁ : (-1 : ℚ) < 0 := by norm_num
  have h₂ : -(p : ℚ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hp.pos)
  have hpf : Fact p.Prime := ⟨hp⟩
  apply (ramified_at_iff h₁ h₂ hp).mpr
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ramified_nonempty h₁ h₂, ?_⟩
  intro l hl
  by_contra hne
  have hlf : Fact (l : ℕ).Prime := ⟨l.prop⟩
  by_cases h2 : (l : ℕ) = 2
  · have e : l = ⟨2, Nat.prime_two⟩ := Nat.Primes.coe_nat_injective h2
    subst l
    have hn := two_split_of_odd (c := -1) (d := -(p : ℤ)) (by decide)
      (by rw [Int.odd_iff]; omega) (Or.inr (by omega))
    push_cast at hn
    exact hn hl
  · apply Rat.not_mem_quaternionRamifiedPrimes_of_padicValRat_eq_zero h₁.ne h₂.ne l h2 _ _ hl
    · simp [padicValRat.neg]
    · rw [padicValRat.neg, padicValRat.of_nat, multiplicity_primes (show (l : ℕ) ≠ p from
        fun e => hne (Nat.Primes.coe_nat_injective e)), Nat.cast_zero]

-- Choose q ≡ 3 mod 4 in a nonsquare residue class mod p; reciprocity makes −p a square mod q.
private theorem auxiliary_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q % 4 = 3 ∧ IsSquare (-(p : ZMod q)) := by
  have hf : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have ht0 : t ≠ 0 := fun h => ht (h ▸ IsSquare.zero)
  have htco : t.val.Coprime p := (ZMod.isUnit_iff_coprime ..).mp (by simpa using ht0.isUnit)
  have h4p : Nat.Coprime p 4 := (hp.odd_of_ne_two hp2).coprime_two_right.pow_right 2
  obtain ⟨r, hrp, hr4⟩ := Nat.chineseRemainder h4p t.val 3
  have hc : r.Coprime (p * 4) := Nat.Coprime.mul_right
    (by rw [Nat.Coprime, hrp.gcd_eq]; exact htco) (by rw [Nat.Coprime, hr4.gcd_eq]; decide)
  obtain ⟨q, hpq, hq, hqr⟩ :=
    Nat.forall_exists_prime_gt_and_modEq p (mul_ne_zero hp.ne_zero (by decide)) hc
  have hq4 : q % 4 = 3 := (hqr.of_mul_left p).trans hr4
  have hq2 : q ≠ 2 := by omega
  have hqf : Fact q.Prime := ⟨hq⟩
  have he : (q : ZMod p) = t := ((ZMod.natCast_eq_natCast_iff ..).mpr
    ((hqr.of_mul_right 4).trans hrp)).trans (ZMod.natCast_zmod_val t)
  have hleg : legendreSym p q = -1 := (legendreSym.eq_neg_one_iff' _).mpr (he ▸ ht)
  refine ⟨q, hq, hpq, hq4, ?_⟩
  have hneg : legendreSym q (-(p : ℤ)) = 1 := by
    rw [legendreSym.at_neg hq2, ZMod.χ₄_nat_three_mod_four hq4,
      legendreSym.quadratic_reciprocity_one_mod_four h1 hq2, hleg]
    decide
  by_contra hn
  have hz := (legendreSym.eq_neg_one_iff q).mpr (show ¬IsSquare ((-(p : ℤ) : ℤ) : ZMod q) by simpa)
  omega

private theorem ramified_one_mod_four {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ a b : ℚ, IsDefiniteRamifiedExactlyAt a b p := by
  obtain ⟨q, hq, hpq, hq3, hsq⟩ := auxiliary_prime hp h1
  have hf : Fact p.Prime := ⟨hp⟩
  have hg : Fact q.Prime := ⟨hq⟩
  have ha : -(q : ℚ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hq.pos)
  have hb : -(p : ℚ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hp.pos)
  refine ⟨_, _, (ramified_at_iff ha hb hp).mpr (Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨ramified_nonempty ha hb, ?_⟩)⟩
  intro l hl
  by_contra hlp
  have hlf : Fact (l : ℕ).Prime := ⟨l.prop⟩
  by_cases h2 : (l : ℕ) = 2
  · obtain rfl : l = ⟨2, Nat.prime_two⟩ := Nat.Primes.coe_nat_injective h2
    have hn := two_split_of_odd (c := -(q : ℤ)) (d := -(p : ℤ))
      (by rw [Int.odd_iff]; omega) (by rw [Int.odd_iff]; omega) (Or.inl (by omega))
    push_cast at hn
    exact hn hl
  have hb₀ : padicValRat l (-(p : ℚ)) = 0 := by
    rw [padicValRat.neg, padicValRat.of_nat, multiplicity_primes (show (l : ℕ) ≠ p from
      fun e => hlp (Nat.Primes.coe_nat_injective e)), Nat.cast_zero]
  by_cases hlq : (l : ℕ) = q
  · obtain rfl : l = ⟨q, hq⟩ := Nat.Primes.coe_nat_injective hlq
    have hnd : ¬(q : ℤ) ∣ -(p : ℤ) := by
      rw [Int.dvd_neg, Int.natCast_dvd_natCast]; exact Nat.not_dvd_of_pos_of_lt hp.pos hpq
    have hu := Rat.residueUnitPart_pow_mul_intCast (p := q) (k := 0) hnd
    push_cast at hu
    simp only [pow_zero, one_mul] at hu
    have ht := (Rat.mem_quaternionRamifiedPrimes_iff_of_ne_two ha.ne hb.ne _ h2).mp hl
    change padicValRat q _ = 0 at hb₀
    simp only [hb₀, hu, hsq, not_true_eq_false, and_false, Int.not_odd_zero, false_and,
      or_self] at ht
  · exact Rat.not_mem_quaternionRamifiedPrimes_of_padicValRat_eq_zero ha.ne hb.ne _ h2
      (by rw [padicValRat.neg, padicValRat.of_nat, multiplicity_primes hlq, Nat.cast_zero]) hb₀ hl

private theorem exists_ramified {p : ℕ} (hp : p.Prime) :
    ∃ a b : ℚ, IsDefiniteRamifiedExactlyAt a b p := by
  by_cases h : p = 2
  · subst p
    have hn : (-1 : ℚ) < 0 := by norm_num
    refine ⟨_, _, (ramified_at_iff hn hn Nat.prime_two).mpr
      (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ramified_nonempty hn hn, ?_⟩)⟩
    intro l hl
    by_contra hne
    exact Rat.not_mem_quaternionRamifiedPrimes_of_padicValRat_eq_zero hn.ne hn.ne l
      (fun h => hne (Nat.Primes.coe_nat_injective h)) (by simp [padicValRat.neg])
      (by simp [padicValRat.neg]) hl
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two h
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
    · exact ramified_one_mod_four hp h1
    · exact ⟨_, _, ramified_three_mod_four hp h3⟩

private theorem pure_square_neg {a b x y z : ℚ} (ha : a < 0) (hb : b < 0)
    (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : a * x ^ 2 + b * y ^ 2 - a * b * z ^ 2 < 0 := by
  have h₁ : 0 < -a := neg_pos.mpr ha
  have h₂ : 0 < -b := neg_pos.mpr hb
  have h₃ : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  have : 0 < (-a) * x ^ 2 + (-b) * y ^ 2 + (a * b) * z ^ 2 := by
    rcases h with h | h | h <;> have h' := sq_pos_of_ne_zero h <;> positivity
  linarith

private theorem basis_equiv {a b c d : ℚ} (ha : a < 0) (hb : b < 0)
    (B : Basis ℍ[ℚ,c,d] a 0 b) : Nonempty (ℍ[ℚ,a,b] ≃ₐ[ℚ] ℍ[ℚ,c,d]) := by
  let f := B.liftHom
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx => by
    by_contra hne
    have hn : nrd x ≠ 0 := by
      by_cases hp : x.imI ≠ 0 ∨ x.imJ ≠ 0 ∨ x.imK ≠ 0
      · have hi := pure_square_neg ha hb hp
        unfold nrd
        nlinarith [sq_nonneg x.re]
      · push Not at hp
        have hr : x.re ≠ 0 := fun hz => hne (by ext <;> simp [hz, hp])
        simp [nrd, hr, hp]
    exact ((isUnit_of_nrd_ne_zero hn).map f).ne_zero hx
  exact ⟨AlgEquiv.ofBijective f ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by rw [finrank_eq_four, finrank_eq_four])).mp hinj⟩⟩

private theorem present_from_pure {a b d : ℚ} (ha : a < 0) (hb : b < 0) (hd : d < 0)
    {x y z : ℚ} (h : d = a * x ^ 2 + b * y ^ 2 - a * b * z ^ 2) :
    ∃ e : ℚ, e < 0 ∧ Nonempty (ℍ[ℚ,d,e] ≃ₐ[ℚ] ℍ[ℚ,a,b]) := by
  have ⟨s, t, hn, ho⟩ : ∃ s t : ℚ, (s ≠ 0 ∨ t ≠ 0) ∧ a * x * s + b * y * t = 0 := by
    by_cases hz : x = 0 ∧ y = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hz.1]⟩
    · refine ⟨b * y, -(a * x), ?_, by ring⟩
      simp [ha.ne, hb.ne] at hz ⊢
      tauto
  let e := a * s ^ 2 + b * t ^ 2
  have he : e < 0 := by
    simpa [e] using pure_square_neg (x := s) (y := t) (z := 0) ha hb (hn.imp_right Or.inl)
  refine ⟨e, he, basis_equiv hd he ?_⟩
  let i : ℍ[ℚ,a,b] := ⟨0, x, y, z⟩
  let j : ℍ[ℚ,a,b] := ⟨0, s, t, 0⟩
  refine { i := i, j := j, k := i * j, i_mul_j := rfl, i_mul_i := ?_, j_mul_j := ?_, j_mul_i := ?_ }
  · subst d
    ext <;> simp [i] <;> ring
  · ext <;> simp [e, j] <;> ring
  · ext <;> simp only [i, j, zero_smul, zero_sub, re_neg, imI_neg, imJ_neg, imK_neg,
      re_mul, imI_mul, imJ_mul, imK_mul] <;> first | (ring; done) | linear_combination 2 * ho

-- Meyer isotropy matches a nonzero pure square in both presentations.
private theorem common_first_parameter {a b u v : ℚ} (ha : a < 0) (hb : b < 0)
    (hu : u < 0) (hv : v < 0) :
    ∃ d e f : ℚ, d < 0 ∧ e < 0 ∧ f < 0 ∧ Nonempty (ℍ[ℚ,d,e] ≃ₐ[ℚ] ℍ[ℚ,a,b]) ∧
      Nonempty (ℍ[ℚ,d,f] ≃ₐ[ℚ] ℍ[ℚ,u,v]) := by
  let c : Fin 5 → ℚ := ![a, b, -u, -v, u * v]
  obtain ⟨w, hw, hQ⟩ := Rat.exists_diagonal_eq_zero_of_indefinite_of_five_le (by decide : 5 ≤ 5)
    c ⟨2, neg_pos.mpr hu⟩ ⟨0, ha⟩
  let d := a * (w 0) ^ 2 + b * (w 1) ^ 2
  have h : d = u * (w 2) ^ 2 + v * (w 3) ^ 2 - u * v * (w 4) ^ 2 := by
    have hsum : a * (w 0) ^ 2 + (b * (w 1) ^ 2 +
        (-(u * (w 2) ^ 2) + (-(v * (w 3) ^ 2) + u * v * (w 4) ^ 2))) = 0 := by
      simpa [c, Fin.sum_univ_succ] using hQ
    dsimp [d]
    linarith
  have hd : d < 0 := by
    by_cases h₀ : w 0 ≠ 0 ∨ w 1 ≠ 0
    · simpa [d] using pure_square_neg (z := 0) ha hb (h₀.imp_right Or.inl)
    push Not at h₀
    have h₁ : w 2 ≠ 0 ∨ w 3 ≠ 0 ∨ w 4 ≠ 0 := by
      by_contra! hz
      exact hw (by funext i; fin_cases i <;> simp [h₀, hz])
    exact h ▸ pure_square_neg hu hv h₁
  obtain ⟨e, he, hB⟩ := present_from_pure ha hb hd (x := w 0) (y := w 1) (z := 0) (by simp [d])
  obtain ⟨f, hf, hC⟩ := present_from_pure hu hv hd h
  exact ⟨d, e, f, hd, he, hf, hB, hC⟩

private theorem local_common_norm {d e f : ℚ} (hd : d < 0) (he : e < 0) (hf : f < 0)
    (hs : Rat.quaternionRamifiedPrimes d e = Rat.quaternionRamifiedPrimes d f)
    (l : ℕ) [hl : Fact l.Prime] : ∃ x y : ℚ_[l], ((e * f : ℚ) : ℚ_[l]) = x ^ 2 - d * y ^ 2 := by
  let cast := Units.map (Rat.castHom ℚ_[l]).toMonoidHom
  let D := cast (Units.mk0 d hd.ne)
  let E := cast (Units.mk0 e he.ne)
  let F := cast (Units.mk0 f hf.ne)
  have eqn : padicHilbertSymbol l D E = -1 ↔ padicHilbertSymbol l D F = -1 := by
    have h := Rat.mem_quaternionRamifiedPrimes_iff (Units.mk0 d hd.ne) (Units.mk0 e he.ne)
      ⟨l, hl.out⟩
    exact h.symm.trans ((Set.ext_iff.mp hs ⟨l, hl.out⟩).trans
      (Rat.mem_quaternionRamifiedPrimes_iff (Units.mk0 d hd.ne) (Units.mk0 f hf.ne) _))
  have hone : padicHilbertSymbol l D (E * F) = 1 := by
    rw [padicHilbertSymbol.mul_right]
    rcases padicHilbertSymbol.eq_one_or_neg_one D E with h | h <;>
      rcases padicHilbertSymbol.eq_one_or_neg_one D F with h' | h' <;> rw [h, h'] at eqn ⊢ <;>
      norm_num at *
  change hilbertSymbol ℚ_[l] D (E * F) = 1 at hone
  rw [hilbertSymbol.comm] at hone
  obtain ⟨x, y, h⟩ := (hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq two_ne_zero _ _).mp hone
  exact ⟨x, y, by simpa [D, E, F, cast] using h⟩

-- A common first parameter reduces the change of generators to a binary norm equation.
private theorem equiv_of_common_parameter {d e f : ℚ} (hd : d < 0) (he : e < 0) (hf : f < 0)
    (hs : Rat.quaternionRamifiedPrimes d e = Rat.quaternionRamifiedPrimes d f) :
    Nonempty (ℍ[ℚ,d,e] ≃ₐ[ℚ] ℍ[ℚ,d,f]) := by
  let c : Fin 2 → ℚ := ![1, -d]
  have hc : ∀ i, c i ≠ 0 := by intro i; fin_cases i <;> simp [c, hd.ne]
  have ⟨w, hw⟩ := (Rat.exists_diagonal_eq_iff_forall_local c hc (e * f)).mpr (by
    constructor
    · refine ⟨![Real.sqrt ((e * f : ℚ) : ℝ), 0], ?_⟩
      simp [c, Fin.sum_univ_two, Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos
        (Rat.cast_nonpos.mpr he.le) (Rat.cast_nonpos.mpr hf.le))]
    · intro l hl
      obtain ⟨x, y, h⟩ := local_common_norm hd he hf hs l
      exact ⟨![x, y], by simpa [c, Fin.sum_univ_two, sub_eq_add_neg] using h.symm⟩)
  have hw' : w 0 ^ 2 - d * w 1 ^ 2 = e * f := by
    simpa [c, Fin.sum_univ_two, sub_eq_add_neg] using hw
  let s := w 0 / f
  let t := w 1 / f
  have hcoef : f * s ^ 2 - d * f * t ^ 2 = e := by
    dsimp [s, t]
    field_simp [hf.ne]
    linear_combination hw'
  let i : ℍ[ℚ,d,f] := ⟨0, 1, 0, 0⟩
  let j : ℍ[ℚ,d,f] := ⟨0, 0, s, t⟩
  apply basis_equiv hd he
  refine { i := i, j := j, k := i * j, i_mul_j := rfl, i_mul_i := ?_, j_mul_j := ?_, j_mul_i := ?_ }
  · ext <;> simp [i]
  · ext <;> simp only [j, re_mul, imI_mul, imJ_mul, imK_mul, re_smul, imI_smul, imJ_smul,
      imK_smul, re_one, imI_one, imJ_one, imK_one, smul_eq_mul] <;>
      first | (ring; done) | linear_combination hcoef
  · ext <;> simp [i, j]

private theorem unique_ramified {p : ℕ} (hp : p.Prime) {a b u v : ℚ}
    (h : IsDefiniteRamifiedExactlyAt a b p) (k : IsDefiniteRamifiedExactlyAt u v p) :
    Nonempty (ℍ[ℚ,a,b] ≃ₐ[ℚ] ℍ[ℚ,u,v]) := by
  obtain ⟨d, e, f, hd, he, hf, ⟨B⟩, ⟨C⟩⟩ :=
    common_first_parameter h.neg_left h.neg_right k.neg_left k.neg_right
  have transport {a b e : ℚ} (h : IsDefiniteRamifiedExactlyAt a b p) (he : e < 0)
      (B : ℍ[ℚ,d,e] ≃ₐ[ℚ] ℍ[ℚ,a,b]) : IsDefiniteRamifiedExactlyAt d e p := by
    refine ⟨hd, he, fun v => Iff.trans ?_ (h.2.2 v)⟩
    exact division_iff_of_equiv (Algebra.TensorProduct.congr B
      (AlgEquiv.refl (R := ℚ) (A₁ := v.adicCompletion ℚ))).toRingEquiv
  obtain ⟨g⟩ := equiv_of_common_parameter hd he hf (((ramified_at_iff hd he hp).mp
    (transport h he B)).trans ((ramified_at_iff hd hf hp).mp (transport k hf C)).symm)
  exact ⟨B.symm.trans (g.trans C)⟩

section Orders

variable {a b : ℚ}
local notation "B" => ℍ[ℚ,a,b]

private theorem clear_lattice {I J : Submodule ℤ B} (hI : I.FG)
    (hJ : Submodule.span ℚ (J : Set B) = ⊤) (f : B →ₗ[ℤ] B) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y ∈ I, (n : ℤ) • f y ∈ J := by
  classical
  have h (y : B) := exists_natCast_smul_mem_of_mem_span (Λ := J) (y := f y)
    (by rw [hJ]; trivial)
  choose m hm hmJ using h
  obtain ⟨s, hs⟩ := hI
  let n := ∏ y ∈ s, m y
  refine ⟨n, Finset.prod_ne_zero_iff.mpr (fun y _ => hm y), ?_⟩
  change I ≤ J.comap ((n : ℤ) • f)
  rw [← hs, Submodule.span_le]
  intro y hy
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m hy
  change (n : ℤ) • f y ∈ J
  dsimp [n]; rw [hk, Nat.cast_mul, mul_comm, mul_smul]
  exact J.smul_mem _ (hmJ y)

private theorem rightOrder_isOrder {I : Submodule ℤ B} (hI : I.FG)
    (hspan : Submodule.span ℚ (I : Set B) = ⊤) : IsOrder (rightOrder I) := by
  refine ⟨mem_rightOrder.mpr (by simp), fun {x y} hx hy => mem_rightOrder.mpr ?_, ?_, ?_⟩
  · intro z hz
    rw [← mul_assoc]
    exact mem_rightOrder.mp hy _ (mem_rightOrder.mp hx _ hz)
  · apply top_unique
    intro x _
    obtain ⟨n, hn, h⟩ := clear_lattice hI hspan (LinearMap.mulRight ℤ x)
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hx : (n : ℚ) • x ∈ rightOrder I := mem_rightOrder.mpr fun y hy => by
      rw [mul_smul_comm, Nat.cast_smul_eq_nsmul]
      simpa using h y hy
    have := (Submodule.span ℚ (rightOrder I : Set B)).smul_mem (n : ℚ)⁻¹ (Submodule.subset_span hx)
    simpa [smul_smul, hnq] using this
  · obtain ⟨n, hn, hu⟩ := exists_natCast_smul_mem_of_mem_span (Λ := I) (y := 1)
      (by rw [hspan]; trivial)
    let f : B →ₗ[ℤ] B := (n : ℤ) • LinearMap.id
    have hmap : (rightOrder I).map f ≤ I := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [f, smul_mul_assoc] using mem_rightOrder.mp hx _ hu
    apply Submodule.fg_of_fg_map_injective f _ (hI.of_le hmap)
    intro x y h
    change (n : ℤ) • x = (n : ℤ) • y at h
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h
    exact (smul_right_injective _ (by exact_mod_cast hn)) h

-- The right order of ZΛ contains Λ, hence equals Λ. If nΛ ⊆ Z, then nZ stabilizes ZΛ.
private theorem reverse_scaled_inclusion {Λ Z : Submodule ℤ B} (hΛ : IsMaximalOrder Λ)
    (hg : Z.FG) (h1 : (1 : B) ∈ Z) (hm : ∀ x ∈ Z, ∀ y ∈ Z, x * y ∈ Z) {n : ℤ}
    (hn : ∀ x ∈ Λ, n • x ∈ Z) : ∀ z ∈ Z, n • z ∈ Λ := by
  let K := Z * Λ
  have hL : Λ ≤ K := fun x hx => by simpa using Submodule.mul_mem_mul h1 hx
  have hZ : Z ≤ K := fun x hx => by simpa using Submodule.mul_mem_mul hx hΛ.1.one_mem
  have ho := rightOrder_isOrder (hg.mul hΛ.1.fg) (top_unique
    (hΛ.1.spanTop ▸ Submodule.span_mono (show (Λ : Set B) ⊆ K from hL)))
  have hr : rightOrder K = Λ := hΛ.2 _ ho (fun x hx => mem_rightOrder.mpr fun y hy => by
    refine Submodule.mul_induction_on (C := fun y => y * x ∈ K) hy ?_ ?_
    · intro s hs t ht
      rw [mul_assoc]; exact Submodule.mul_mem_mul hs (hΛ.1.mul_mem ht hx)
    · intro s t hs ht; simpa only [add_mul] using add_mem hs ht)
  intro z hz
  rw [← hr]
  apply mem_rightOrder.mpr
  intro y hy
  refine Submodule.mul_induction_on (C := fun y => y * (n • z) ∈ K) hy ?_ ?_
  · intro s hs t ht
    rw [mul_assoc, mul_smul_comm n t z, ← smul_mul_assoc]
    exact hZ (hm _ hs _ (hm _ (hn _ ht) _ hz))
  · intro s t hs ht; simpa only [add_mul] using add_mem hs ht

-- Reflection of a lattice through the line generated by a unit.
private def reflect (u : Bˣ) (y : B) : B := star (y * ↑u⁻¹) * u

private def adjoint (u : Bˣ) (c : B) : B := ↑u⁻¹ * star c * u

private def unadjoint (u : Bˣ) : B →ₗ[ℤ] B :=
  (starAddEquiv : B ≃+ B).toIntLinearEquiv.toLinearMap.comp
    ((LinearMap.mulRight ℤ (↑u⁻¹ : B)).comp (LinearMap.mulLeft ℤ (u : B)))

private theorem reflect_twice (u : Bˣ) (y : B) : reflect u (reflect u y) = y := by
  simp [reflect, mul_assoc]

private theorem reflect_left (u : Bˣ) (c y : B) :
    reflect u (c * y) = reflect u y * adjoint u c := by
  simp [reflect, adjoint, mul_assoc, star_mul]

private theorem reflect_zsmul (u : Bˣ) (n : ℤ) (y : B) : reflect u (n • y) = n • reflect u y := by
  simp only [reflect, smul_mul_assoc, star_zsmul]

private theorem unadjoint_adjoint (u : Bˣ) (c : B) : unadjoint u (adjoint u c) = c := by
  change star (↑u * (↑u⁻¹ * star c * u) * ↑u⁻¹) = c
  simp [mul_assoc]

private theorem adjoint_unadjoint (u : Bˣ) (c : B) : adjoint u (unadjoint u c) = c := by
  change ↑u⁻¹ * star (star (↑u * c * ↑u⁻¹)) * ↑u = c
  simp [mul_assoc]

-- Reflecting twice sends left multiplication to right multiplication at the cost of n².
-- Reverse the resulting inclusion by maximality, then reflect twice more.
private theorem fourth_power_mem {Λ I Γ : Submodule ℤ B} (hΛ : IsMaximalOrder Λ)
    (hI : IsLeftIdeal Λ I) (hΓ : IsOrder Γ) (hle : rightOrder I ≤ Γ)
    (u : Bˣ) (n : ℤ) (hn : ∀ y ∈ I, n • reflect u y ∈ I) {z : B} (hz : z ∈ Γ) :
    n ^ 4 • z ∈ rightOrder I := by
  have hleft {c : B} (hc : c ∈ Λ) : n ^ 2 • adjoint u c ∈ rightOrder I := by
    apply mem_rightOrder.mpr
    intro y hy
    have h := hn _ (Submodule.mul_le.mp hI.2.2 c hc _ (hn y hy))
    rw [reflect_left, reflect_zsmul, reflect_twice, smul_mul_assoc, smul_smul] at h
    simpa only [mul_smul_comm, pow_two] using h
  let Z := Γ.map (unadjoint u)
  have h1 : (1 : B) ∈ Z := ⟨1, hΓ.one_mem, by change star ((u : B) * 1 * ↑u⁻¹) = 1; simp⟩
  have hm : ∀ x ∈ Z, ∀ y ∈ Z, x * y ∈ Z := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨y * x, hΓ.mul_mem hy hx, by
      change star (↑u * (y * x) * ↑u⁻¹) = star (↑u * x * ↑u⁻¹) * star (↑u * y * ↑u⁻¹)
      rw [← star_mul]; simp [mul_assoc]⟩
  have hnZ (c : B) (hc : c ∈ Λ) : n ^ 2 • c ∈ Z :=
    ⟨_, hle (hleft hc), by rw [map_smul, unadjoint_adjoint]⟩
  have h := hleft (reverse_scaled_inclusion hΛ (hΓ.fg.map _) h1 hm hnZ (unadjoint u z) ⟨z, hz, rfl⟩)
  have hA (m : ℤ) (x : B) : adjoint u (m • x) = m • adjoint u x := by
    simp only [adjoint, star_zsmul, mul_smul_comm, smul_mul_assoc]
  rw [hA, adjoint_unadjoint, smul_smul, ← pow_add] at h
  exact h

private theorem norm_reflect (u : Bˣ) (y : B) :
    nrd (u : B) • reflect u y =
      (nrd ((u : B) + y) - nrd (u : B) - nrd y) • (u : B) - nrd (u : B) • y := by
  have hinv : nrd (u : B) • (↑u⁻¹ : B) = star (u : B) := by
    rw [Algebra.smul_def, coe_algebraMap, ← star_mul_eq_coe_nrd, mul_assoc, Units.mul_inv, mul_one]
  rw [reflect, ← smul_mul_assoc, ← star_rat_smul, ← mul_smul_comm, hinv]
  ext <;> simp [nrd] <;> ring

private theorem norm_content_principal {I : Submodule ℤ B} (hI : I.FG) :
    (Submodule.span ℤ (nrd '' (I : Set B))).IsPrincipal := by
  let st := (starAddEquiv : B ≃+ B).toIntLinearEquiv.toLinearMap
  let r := (reₗ a 0 b).restrictScalars ℤ
  let C := Submodule.span ℤ (nrd '' (I : Set B))
  have hC : C.FG := ((hI.mul (hI.map st)).map r).of_le (Submodule.span_le.mpr (by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x * star x, Submodule.mul_mem_mul hx ⟨x, hx, rfl⟩, ?_⟩
    change (x * star x).re = nrd x
    rw [mul_star_eq_coe_nrd, re_coe]))
  let F : FractionalIdeal (nonZeroDivisors ℤ) ℚ := ⟨C, FractionalIdeal.isFractional_of_fg hC⟩
  exact FractionalIdeal.isPrincipal F

-- Polarizing the norm shows that its normalized value at u clears the reflection denominator.
private theorem integral_reflection {I : Submodule ℤ B} {g : ℚ} (hg : g ≠ 0)
    (h : ∀ y ∈ I, ∃ m : ℤ, nrd y = (m : ℚ) * g) {u : Bˣ} (hu : (u : B) ∈ I)
    {k : ℤ} (hk : nrd (u : B) = (k : ℚ) * g) : ∀ y ∈ I, k • reflect u y ∈ I := by
  intro y hy
  obtain ⟨s, hs⟩ := h ((u : B) + y) (I.add_mem hu hy)
  obtain ⟨t, ht⟩ := h y hy
  have hEq : k • reflect u y = (s - k - t) • (u : B) - k • y := by
    apply smul_right_injective B hg
    simp only [← Int.cast_smul_eq_zsmul ℚ, smul_sub, smul_smul, Int.cast_sub]
    have hR := norm_reflect u y
    rw [hs, ht, hk] at hR
    convert hR using 2 <;> first | congr 1 <;> ring | ring
  rw [hEq]
  exact I.sub_mem (I.smul_mem _ hu) (I.smul_mem _ hy)

-- The normalized norms generate the unit ideal. Their fourth powers clear the denominator
-- of any element of an overorder, so the denominator ideal has radical equal to the unit ideal.
private theorem rightOrder_maximal {Λ I : Submodule ℤ B} (hΛ : IsMaximalOrder Λ)
    (hI : IsLeftIdeal Λ I) : IsMaximalOrder (rightOrder I) := by
  refine ⟨rightOrder_isOrder hI.1 hI.2.1, fun Γ hΓ hle => le_antisymm ?_ hle⟩
  intro z hz
  let C := Submodule.span ℤ (nrd '' (I : Set B))
  have hC : C.IsPrincipal := norm_content_principal hI.1
  let g := Submodule.IsPrincipal.generator C
  have h (y : B) (hy : y ∈ I) : ∃ m : ℤ, nrd y = (m : ℚ) * g := by
    simpa [g, zsmul_eq_mul] using (Submodule.IsPrincipal.mem_iff_eq_smul_generator C).mp
      (Submodule.subset_span (Set.mem_image_of_mem nrd hy))
  have hg : g ≠ 0 := by
    obtain ⟨n, hn, hu⟩ := exists_natCast_smul_mem_of_mem_span (Λ := I) (y := 1)
      (by rw [hI.2.1]; trivial)
    obtain ⟨m, hm⟩ := h _ hu
    intro h0
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [h0, nrd, hnq] at hm
  let M : Ideal ℤ := (rightOrder I).comap (LinearMap.toSpanSingleton ℤ B z)
  have hM : C ≤ Submodule.map (LinearMap.toSpanSingleton ℤ ℚ g) M.radical := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := h x hx
    refine ⟨k, ?_, by simpa [zsmul_eq_mul] using hk.symm⟩
    by_cases hk0 : k = 0
    · simp [hk0]
    have hn : nrd x ≠ 0 := hk ▸ mul_ne_zero (Int.cast_ne_zero.mpr hk0) hg
    obtain ⟨u, rfl⟩ := isUnit_of_nrd_ne_zero hn
    exact ⟨4, fourth_power_mem hΛ hI hΓ hle u k (integral_reflection hg h hx hk) hz⟩
  obtain ⟨k, hk, he⟩ := hM (Submodule.IsPrincipal.generator_mem C)
  change k • g = g at he
  rw [zsmul_eq_mul] at he
  have hk1 : k = 1 := by exact_mod_cast (mul_eq_right₀ hg).mp he
  have htop : M = ⊤ := Ideal.radical_eq_top.mp (M.radical.eq_top_iff_one.mpr (hk1 ▸ hk))
  have hm : (1 : ℤ) ∈ M := htop ▸ Submodule.mem_top
  simpa [M] using hm

end Orders

public section

/-- **The quaternion algebra `B_{p,∞}` and its maximal orders.** Let `p` be a prime. Then:

* there is a rational quaternion algebra `ℍ[ℚ,a,b]` ramified exactly at `p` and `∞`, and it
  is unique up to `ℚ`-algebra isomorphism; this algebra is `B_{p,∞}`;
* if `p ≡ 3 (mod 4)`, then `B_{p,∞}` is `ℍ[ℚ,-1,-p]`, that is `ℚ⟨i, j⟩` with `i² = -1`,
  `j² = -p` and `ij = -ji`, and in this presentation the reduced norm is
  `nrd(x₀ + x₁i + x₂j + x₃ij) = x₀² + x₁² + p(x₂² + x₃²)`;
* for every maximal order `𝒪` of `B_{p,∞}` and every fractional left `𝒪`-ideal `I` (a full
  `ℤ`-lattice with `𝒪I ⊆ I`, not necessarily contained in `𝒪`), the right order
  `𝒪_R(I) = {x | Ix ⊆ I}` is again a maximal order. Kohel, Lauter, Petit and Tignol, §2.4,
  work with integral left ideals, `I ⊆ 𝒪`.

Source: D. Kohel, K. Lauter, C. Petit and J.-P. Tignol, *On the quaternion `ℓ`-isogeny path
problem*, LMS J. Comput. Math. 17A (2014), Section 2; M. Deuring (1941). -/
theorem ramifiedAtPrimeAndInfinity {p : ℕ} (hp : p.Prime) :
    ((∃ a b : ℚ, IsDefiniteRamifiedExactlyAt a b p) ∧
      ∀ a b a' b' : ℚ, IsDefiniteRamifiedExactlyAt a b p →
        IsDefiniteRamifiedExactlyAt a' b' p → Nonempty (ℍ[ℚ,a,b] ≃ₐ[ℚ] ℍ[ℚ,a',b'])) ∧
    (p % 4 = 3 → IsDefiniteRamifiedExactlyAt (-1) (-(p : ℚ)) p ∧
      ∀ x : ℍ[ℚ,-1,-(p : ℚ)],
        (x * star x).re = x.re ^ 2 + x.imI ^ 2 + p * (x.imJ ^ 2 + x.imK ^ 2)) ∧
    ∀ a b : ℚ, IsDefiniteRamifiedExactlyAt a b p → ∀ Λ I : Submodule ℤ ℍ[ℚ,a,b],
      IsMaximalOrder Λ → IsLeftIdeal Λ I → IsMaximalOrder (rightOrder I) := by
  refine ⟨⟨exists_ramified hp, fun _ _ _ _ => unique_ramified hp⟩,
    fun h => ⟨ramified_three_mod_four hp h, norm_neg_one_neg_prime p⟩,
    fun _ _ _ _ _ => rightOrder_maximal⟩

end

end QuaternionAlgebra
