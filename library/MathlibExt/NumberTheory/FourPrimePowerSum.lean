/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WeaklyPrimeAdditive
import MathlibExt.NumberTheory.FrobeniusDensity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Weakly prime-additive numbers of length 4

Statements from Wing Hong Leung, *On the Weakly Prime-Additive Numbers with Length 4*,
INTEGERS 24 (2024), Article A9 (definitions and assumption `(*)` read from arXiv:1903.10668v2).
Lemma 1 (Fermat–Euler) is Mathlib's `Nat.ModEq.pow_totient`, and Theorem 3 (Dirichlet) is
Mathlib's `Nat.infinite_setOfPred_prime_and_eq_mod`.
-/

namespace MetaMathlibExt

namespace FourPrimePowerSum

private abbrev RootHypothesis :=
  ∀ a f g : ℕ, 1 ≤ a → a ≤ f → Nat.Coprime a f → 4 ∣ f → g.Prime → Odd g →
    g ∣ f → jacobiSym g a = -1 →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD f] ∧ IsPrimitiveRoot (g : ZMod p) (p - 1)

private def Solutions (p q r s : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2 ∧
    p * q * r * s ∣ p ^ x.1 + q ^ x.2.1 + r ^ x.2.2.1 + s ^ x.2.2.2}

private def Completions (p q r : ℕ) : Set ℕ :=
  {s | s.Prime ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r ∧ (Solutions p q r s).Infinite}

private theorem rotate {p q r : ℕ} (h : (Completions q r p).Infinite) :
    (Completions p q r).Infinite := by
  apply h.mono
  rintro s ⟨hs, hsq, hsr, hsp, hi⟩
  let f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun (b, c, a, d) => (a, b, c, d)
  have hf : Function.Injective f := by
    rintro ⟨b, c, a, d⟩ ⟨b', c', a', d'⟩
    simp only [f, Prod.mk.injEq]
    tauto
  refine ⟨hs, hsp, hsq, hsr, (hi.image hf.injOn).mono ?_⟩
  rintro _ ⟨⟨b, c, a, d⟩, ⟨hb, hc, ha, hd, hdiv⟩, rfl⟩
  refine ⟨ha, hb, hc, hd, ?_⟩
  change p * q * r * s ∣ p ^ a + q ^ b + r ^ c + s ^ d
  simpa only [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hdiv

-- Triples not containing 3: the prime and exponent conditions for (*).
private theorem symbol {a r : ℕ} (ha : a % 8 = 3) (hr : r % 8 = 3 ∨ r % 8 = 5)
    (har : (a : ZMod r) = -2) : jacobiSym r a = -1 := by
  have he : jacobiSym a r = jacobiSym (-2) r := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa using har
  rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈'_nat_eq_if_mod_eight] at he
  rcases hr with hr | hr
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four (by omega) (by omega), he]
    simp [hr, show r % 2 = 1 by omega]
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega) (Nat.odd_iff.mpr (by omega)), he]
    simp [hr, show r % 2 = 1 by omega]

private theorem choose_prime (H : RootHypothesis) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : Odd p) (hq2 : Odd q)
    (hr : r.Prime) (hr8 : r % 8 = 3 ∨ r % 8 = 5)
    (h3 : ¬ 3 ∣ p * q * r) (B : ℕ) :
    ∃ s > B, s.Prime ∧ s % 8 = 3 ∧ (s : ZMod (p * q * r)) = -2 ∧
      IsPrimitiveRoot (r : ZMod s) (s - 1) ∧ (s / 2).Coprime ((p - 1) * (q - 1)) := by
  have hr2 : Odd r := Nat.odd_iff.mpr (by omega)
  have hD := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
  obtain ⟨k, V, hV, hDV⟩ := Nat.exists_eq_two_pow_mul_odd hD.ne'
  obtain ⟨j, U, hU, hVU⟩ := Nat.exists_eq_pow_mul_and_not_dvd hV.pos.ne' 3 (by decide)
  have hUO := hV.of_dvd_nat (show U ∣ V by rw [hVU]; exact dvd_mul_left ..)
  let L := p * q * r * U * 5 ^ (B + 3)
  have hLO : Odd L := (((hp2.mul hq2).mul hr2).mul hUO).mul (show Odd 5 by decide).pow
  have hL : B + 3 < L := (Nat.lt_pow_self (by decide : 1 < 5)).trans_le
    (Nat.le_of_dvd hLO.pos (dvd_mul_left ..))
  let M := 24
  have h8M : 8 ∣ M := by decide
  have h3L : Nat.Coprime 3 L := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr hU)).mul_right
    ((show Nat.Coprime 3 5 by decide).pow_right _)
  have hML : M.Coprime L := (hLO.coprime_two_left.pow_left 3).mul_left h3L
  let a := (Nat.chineseRemainder hML 11 (L - 2)).val
  have haM : a ≡ 11 [MOD M] := (Nat.chineseRemainder hML 11 (L - 2)).property.1
  have haL : a ≡ L - 2 [MOD L] := (Nat.chineseRemainder hML 11 (L - 2)).property.2
  have ha8 : a % 8 = 3 := haM.of_dvd h8M
  have cast_neg_two (x : ℕ) (hx : x ≡ L - 2 [MOD L]) (d : ℕ) (hd : d ∣ L) :
      (x : ZMod d) = -2 := by
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr (hx.of_dvd hd), Nat.cast_sub (by omega : 2 ≤ L),
      (ZMod.natCast_eq_zero_iff ..).mpr hd, Nat.cast_ofNat, zero_sub]
  have hac : a.Coprime (M * L) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, haM.gcd_eq]
    refine ⟨by decide, (ZMod.isUnit_iff_coprime ..).mp ?_⟩
    rw [cast_neg_two _ haL L dvd_rfl]
    exact ((ZMod.isUnit_iff_coprime 2 L).mpr hLO.coprime_two_left).neg
  have hpr : p * q * r ∣ L := (dvd_mul_right ..).mul_right _
  have hrL := (dvd_mul_left r (p * q)).trans hpr
  have hMpos : M ≠ 0 := by decide
  obtain ⟨s, hs, hsa, hroot⟩ := H a (M * L) r (by omega)
    (Nat.chineseRemainder_lt_mul hML 11 (L - 2) hMpos hLO.pos.ne' |>.le)
    hac ((dvd_trans (by decide : 4 ∣ 8) h8M).mul_right L) hr hr2 (hrL.mul_left M)
    (symbol ha8 hr8 (cast_neg_two _ haL _ hrL))
  have hsM := (hsa.of_dvd (dvd_mul_right ..)).trans haM
  have hsL := (hsa.of_dvd (dvd_mul_left ..)).trans haL
  have hs8 : s % 8 = 3 := hsM.of_dvd h8M
  have hB : s > B := by
    have ht : L - 2 ≤ s := by
      simpa [show s % L = (L - 2) % L from hsL, Nat.mod_eq_of_lt (by omega : L - 2 < L)]
        using Nat.mod_le s L
    omega
  refine ⟨s, hB, hs, hs8, cast_neg_two _ hsL _ hpr, hroot, ?_⟩
  have h3s : (s / 2).Coprime (3 ^ j) := by
    have hs3 : s % 3 = 2 := hsM.of_dvd (by decide : 3 ∣ M)
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ s / 2)).symm.pow_right _
  have hsU : (s - 1).Coprime U := by
    apply (ZMod.isUnit_iff_coprime ..).mp
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one,
      cast_neg_two _ hsL U ((dvd_mul_left ..).mul_right _), show (-2 : ZMod U) - 1 = -3 by ring]
    exact ((ZMod.isUnit_iff_coprime 3 U).mpr (Nat.prime_three.coprime_iff_not_dvd.mpr hU)).neg
  rw [hDV, hVU]
  have hsO : Odd (s / 2) := Nat.odd_iff.mpr (by omega)
  exact (hsO.coprime_two_right.pow_right k).mul_right
    (h3s.mul_right (hsU.of_dvd_left ⟨2, by omega⟩))

private theorem choose_exponent {s r D : ℕ} [Fact s.Prime] (hs : s % 8 = 3)
    (hroot : IsPrimitiveRoot (r : ZMod s) (s - 1)) (hcop : (s / 2).Coprime D) (hD : 0 < D) :
    ∃ c > 0, D ∣ c ∧ (r : ZMod s) ^ c = -2 := by
  let : NeZero (s - 1) := ⟨by omega⟩
  have hj : jacobiSym (-2) s = 1 := by
    rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [hs, show s % 2 = 1 by omega]
  have hsq : IsSquare (-2 : ZMod s) := by
    by_contra h
    have hneg : jacobiSym (-2) s = -1 := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
      (by simpa using h)
    omega
  obtain ⟨y, hy⟩ := hsq
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h2 : (2 : ZMod s) = 0 := by simpa using hy
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < s)
      ((ZMod.natCast_eq_zero_iff 2 s).mp h2)
  obtain ⟨i, _, hi⟩ := hroot.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy0)
  obtain ⟨c, hci, hcd⟩ := Nat.chineseRemainder hcop i 0
  let t := s / 2 * D
  have ht : 0 < t := Nat.mul_pos (by omega) hD
  have he : 2 * (c + t) ≡ 2 * i [MOD s - 1] := by
    rw [show s - 1 = 2 * (s / 2) by omega]
    exact Nat.ModEq.mul_left' 2 ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (s / 2) D)).add_left c
      |>.trans (by simpa using hci))
  refine ⟨2 * (c + t), by omega,
    (dvd_add (Nat.modEq_zero_iff_dvd.mp hcd) (dvd_mul_left D (s / 2))).mul_left 2, ?_⟩
  rw [pow_eq_pow_of_modEq he hroot.pow_eq_one, mul_comm 2 i, pow_mul, hi, sq, ← hy]

private theorem pow_one_mod {x m e : ℕ} (hm : m.Prime) (hx : x.Coprime m) (h : m - 1 ∣ e) :
    (x : ZMod m) ^ e = 1 := by
  rw [← Nat.totient_prime hm] at h
  obtain ⟨k, rfl⟩ := h
  simpa [pow_mul] using (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.ModEq.pow_totient hx).pow k)

private theorem solutions {p q r s c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hsp : s ≠ p) (hsq : s ≠ q) (hsr : s ≠ r)
    (hsmod : (s : ZMod (p * q * r)) = -2) (hc : 0 < c) (hcd : (p - 1) * (q - 1) ∣ c)
    (hcs : (r : ZMod s) ^ c = -2) : (Solutions p q r s).Infinite := by
  have pq := (Nat.coprime_primes hp hq).mpr hpq
  have pr := (Nat.coprime_primes hp hr).mpr hpr
  have qr := (Nat.coprime_primes hq hr).mpr hqr
  have ps := (Nat.coprime_primes hp hs).mpr hsp.symm
  have qs := (Nat.coprime_primes hq hs).mpr hsq.symm
  have rs := (Nat.coprime_primes hr hs).mpr hsr.symm
  let A := (q * r * s).totient
  let b := (p * r * s).totient
  have hA : 0 < A := Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos)
  have hb : 0 < b := Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos hp.pos hr.pos) hs.pos)
  let f : ℕ → ℕ × ℕ × ℕ × ℕ := fun i => (A * (i + 1), b, c, 1)
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hA (congrArg Prod.fst hij))
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨i, rfl⟩
  let a := A * (i + 1)
  have ha : 0 < a := Nat.mul_pos hA (by omega)
  have hpa (d : ℕ) (hd : d ∣ q * r * s) : (p : ZMod d) ^ a = 1 := by
    have h := ((Nat.ModEq.pow_totient ((pq.mul_right pr).mul_right ps)).of_dvd hd).pow (i + 1)
    simpa [a, A, pow_mul] using (ZMod.natCast_eq_natCast_iff ..).mpr h
  have hqb (d : ℕ) (hd : d ∣ p * r * s) : (q : ZMod d) ^ b = 1 := by
    simpa [b] using (ZMod.natCast_eq_natCast_iff ..).mpr
      ((Nat.ModEq.pow_totient ((pq.symm.mul_right qr).mul_right qs)).of_dvd hd)
  have hsd (d : ℕ) (hd : d ∣ p * q * r) : (s : ZMod d) = -2 := by
    simpa only [map_natCast, map_neg, map_ofNat] using congrArg (ZMod.castHom hd (ZMod d)) hsmod
  have zeroMod (d : ℕ) (h : (p : ZMod d) ^ a + (q : ZMod d) ^ b + (r : ZMod d) ^ c + s = 0) :
      d ∣ p ^ a + q ^ b + r ^ c + s ^ 1 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using h)
  refine ⟨ha, hb, hc, Nat.one_pos, ((ps.mul_left qs).mul_left rs).mul_dvd_of_dvd_of_dvd
    ((pr.mul_left qr).mul_dvd_of_dvd_of_dvd (pq.mul_dvd_of_dvd_of_dvd
      (zeroMod p ?_) (zeroMod q ?_)) (zeroMod r ?_)) (zeroMod s ?_)⟩
  · rw [ZMod.natCast_self, zero_pow ha.ne', hqb _ ((dvd_mul_right ..).mul_right s),
      pow_one_mod hp pr.symm ((dvd_mul_right ..).trans hcd), hsd _ ((dvd_mul_right ..).mul_right r)]
    ring
  · rw [ZMod.natCast_self, zero_pow hb.ne', hpa _ ((dvd_mul_right ..).mul_right s),
      pow_one_mod hq qr.symm ((dvd_mul_left ..).trans hcd), hsd _ ((dvd_mul_left ..).mul_right r)]
    ring
  · rw [ZMod.natCast_self, zero_pow hc.ne', hpa _ ((dvd_mul_left ..).mul_right s),
      hqb _ ((dvd_mul_left ..).mul_right s), hsd _ (dvd_mul_left ..)]
    ring
  · rw [ZMod.natCast_self, hpa _ (dvd_mul_left ..), hqb _ (dvd_mul_left ..), hcs]
    ring

-- Degree-one primes in Galois extensions and their normal fixed fields.
open NumberField Ideal FrobeniusDensity IntermediateField Filter Topology Asymptotics

private theorem residue_card {ℓ : ℕ} {K : Type} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (ratPrimeIdeal ℓ)] :
    Nat.card ((𝓞 K) ⧸ P) = ℓ ^ P.inertiaDeg ℤ := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  simpa only [Int.natAbs_natCast] using (Ideal.natAbs_pow_inertiaDeg (ℓ : ℤ) P).symm

private theorem maximal_over_prime {ℓ : ℕ} (hℓ : ℓ.Prime) {K : Type} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (ratPrimeIdeal ℓ)] : P.IsMaximal := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ)
  rw [show P.under ℤ = ratPrimeIdeal ℓ from Ideal.LiesOver.over.symm]
  exact Int.ideal_span_isMaximal_of_prime ℓ

private theorem frob_one {ℓ : ℕ} (hℓ : ℓ.Prime) {K : Type} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (ratPrimeIdeal ℓ)] :
    IsArithFrobAt ℤ (1 : Gal(K/ℚ)) P ↔ Nat.card ((𝓞 K) ⧸ P) = ℓ := by
  let : P.IsMaximal := maximal_over_prime hℓ P
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hP : P.under ℤ = ratPrimeIdeal ℓ := Ideal.LiesOver.over.symm
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = ℓ := by
    rw [hP, Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv, Nat.card_zmod]
  let : CharP (𝓞 K ⧸ P) ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    have hmem : (ℓ : ℤ) ∈ P.under ℤ := hP ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at hmem
    simpa using hmem)
  constructor
  · intro h
    let f := ZMod.castHom (dvd_refl ℓ) (𝓞 K ⧸ P)
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply RingHom.mem_fieldRange.mp
      rw [ZMod.fieldRange_castHom_eq_bot, Subfield.mem_bot_iff_pow_eq_self _ ℓ]
      have he := h.mk_apply y
      rw [hcard] at he
      simpa using he.symm
    exact (Nat.card_congr (Equiv.ofBijective f ⟨f.injective, hf⟩)).symm.trans (Nat.card_zmod _)
  · intro he x
    let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    rw [hcard, ← Ideal.Quotient.eq, map_pow, ← he, Nat.card_eq_fintype_card,
      FiniteField.pow_card]
    simp

open Classical in
private theorem prime_count {ℓ : ℕ} (hℓ : ℓ.Prime) {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (ratPrimeIdeal ℓ)]
    [Algebra.IsUnramifiedAt ℤ P] (σ : Gal(K/ℚ)) (hσ : IsArithFrobAt ℤ σ P) :
    degOneCount K ℓ = if σ = 1 then Module.finrank ℚ K else 0 := by
  classical
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let : (ratPrimeIdeal ℓ).IsMaximal := Int.ideal_span_isMaximal_of_prime ℓ
  let : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ K
  have he (Q : Ideal (𝓞 K)) (hQ : Q ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 K)) :
      Nat.card ((𝓞 K) ⧸ Q) = Nat.card ((𝓞 K) ⧸ P) := by
    have h₁ := hQ.1
    have h₂ := hQ.2
    rw [residue_card (ℓ := ℓ) Q, residue_card (ℓ := ℓ) P,
      ← Ideal.inertiaDegIn_eq_inertiaDeg (ratPrimeIdeal ℓ) Q Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg (ratPrimeIdeal ℓ) P Gal(K/ℚ)]
  rw [degOneCount_of_prime K hℓ]
  split
  next h =>
    subst σ
    have hcard := (frob_one hℓ P).mp hσ
    rw [Set.sep_eq_self_iff_mem_true.mpr (fun Q hQ => (he Q hQ).trans hcard)]
    rw [residue_card (ℓ := ℓ) P] at hcard
    have hdeg : P.inertiaDeg ℤ = 1 :=
      Nat.pow_right_injective hℓ.one_lt (hcard.trans (pow_one _).symm)
    have hmul := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (ratPrimeIdeal ℓ) (𝓞 K) Gal(K/ℚ)
    rw [Ideal.inertiaDegIn_eq_inertiaDeg _ P Gal(K/ℚ),
      Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(K/ℚ), P.ramificationIdx_eq_one ℤ, hdeg,
      one_mul, mul_one, IsGalois.card_aut_eq_finrank] at hmul
    exact hmul
  next h =>
    apply Set.ncard_eq_zero_iff.mpr
    left
    ext Q
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    rintro ⟨hQ, ht⟩
    have hid := (frob_one hℓ P).mpr ((he Q hQ).symm.trans ht)
    have hh := hσ.eq_of_isUnramifiedAt hid (Ideal.primeCompl_le_nonZeroDivisors P)
    apply h
    have heq : σ.toRingEquiv.toRingHom = (1 : Gal(K/ℚ)).toRingEquiv.toRingHom := by
      apply IsFractionRing.ringHom_ext (A := 𝓞 K)
      intro x
      exact congrArg (fun z : 𝓞 K => (z : K)) (DFunLike.congr_fun hh x)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun heq x

open Classical in
private theorem fixed_count {ℓ : ℕ} (hℓ : ℓ.Prime) {L : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (ratPrimeIdeal ℓ)]
    (σ : Gal(L/ℚ)) (hσ : IsArithFrobAt ℤ σ P) (H : Subgroup Gal(L/ℚ)) [H.Normal]
    (hd : ¬ (ℓ : ℤ) ∣ discr (fixedField H)) :
    degOneCount (fixedField H) ℓ = if σ ∈ H then H.index else 0 := by
  let K := fixedField H
  let Q := P.under (𝓞 K)
  let : Q.LiesOver (ratPrimeIdeal ℓ) := ⟨by
    rw [show Q = P.under (𝓞 K) from rfl, Ideal.under_under]
    exact Ideal.LiesOver.over⟩
  let : Algebra.IsUnramifiedAt ℤ Q := (not_dvd_discr_iff_forall_liesOver K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hℓ)).mp hd Q (maximal_over_prime hℓ Q) inferInstance
  have hres : IsArithFrobAt ℤ (σ.restrictNormal K) Q := by
    intro x
    change _ ∈ P.under (𝓞 K)
    rw [Ideal.under, Ideal.mem_comap, map_sub, map_pow, show Q.under ℤ = P.under ℤ from
      Ideal.under_under P]
    have hx : algebraMap (𝓞 K) (𝓞 L) ((σ.restrictNormal K) • x) =
        σ • (algebraMap (𝓞 K) (𝓞 L) x) := RingOfIntegers.ext (σ.restrictNormal_commutes K x)
    exact hx ▸ hσ (algebraMap (𝓞 K) (𝓞 L) x)
  have hfix : σ.restrictNormal K = 1 ↔ σ ∈ H := by
    have hK : K.fixingSubgroup = H := fixingSubgroup_fixedField H
    refine Iff.trans ?_ (show σ ∈ K.fixingSubgroup ↔ σ ∈ H by rw [hK])
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      simpa [h] using (AlgEquiv.restrictNormal_apply K σ ⟨x, hx⟩).symm
    · intro h
      ext x
      exact (AlgEquiv.restrictNormal_apply K σ x).trans (h _ x.property)
  rw [prime_count hℓ Q _ hres, if_congr hfix (finrank_eq_fixingSubgroup_index L K |>.trans
    (congrArg Subgroup.index (fixingSubgroup_fixedField H))) rfl]

-- Sets of Frobenius elements with leading coefficient |S| / |G| in the prime sum.
section Density

variable {G : Type} [Group G] [Finite G]

open Classical in
private noncomputable def term (σ : ℕ → G) (B : ℕ) (S : Set G) (s : ℝ) (n : ℕ) : ℝ :=
  if B < n ∧ n.Prime ∧ σ n ∈ S then (n : ℝ) ^ (-s) else 0

private def Balanced (σ : ℕ → G) (B : ℕ) (S : Set G) : Prop :=
  (∀ s : ℝ, 1 < s → Summable (term σ B S s)) ∧
    (fun s : ℝ => (Nat.card G : ℝ) * (∑' n, term σ B S s n) + S.ncard * Real.log (s - 1))
      =O[𝓝[>] 1] (fun _ => (1 : ℝ))

omit [Group G] in
private theorem Balanced.diff {σ : ℕ → G} {B : ℕ} {S T : Set G}
    (hS : Balanced σ B S) (hT : Balanced σ B T) (h : T ⊆ S) : Balanced σ B (S \ T) := by
  have eq (s : ℝ) : term σ B (S \ T) s = fun n => term σ B S s n - term σ B T s n := by
    funext n
    simp only [term, Set.mem_sdiff]
    have h' : σ n ∈ T → σ n ∈ S := fun ht => h ht
    split_ifs <;> grind
  constructor
  · intro s hs
    rw [eq]
    exact (hS.1 s hs).sub (hT.1 s hs)
  · refine (hS.2.sub hT.2).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [eq, (hS.1 s hs).tsum_sub (hT.1 s hs), Set.cast_ncard_sdiff h S.toFinite]
    ring

private theorem balanced_avoid {σ : ℕ → G} {B : ℕ}
    (h : ∀ H : Subgroup G, H.Normal → Balanced σ B (H : Set G))
    (F : Finset (Subgroup G)) (hF : ∀ K ∈ F, K.Normal) (H : Subgroup G) (hH : H.Normal) :
    Balanced σ B {g | g ∈ H ∧ ∀ K ∈ F, g ∉ K} := by
  classical
  induction F using Finset.induction_on generalizing H with
  | empty => simpa using h H hH
  | @insert K F _ ih =>
    have hK := hF K (Finset.mem_insert_self ..)
    have hF' : ∀ J ∈ F, J.Normal := fun J hJ => hF J (Finset.mem_insert_of_mem hJ)
    have hh := (ih hF' H hH).diff (ih hF' (H ⊓ K) inferInstance) (fun _ hx => ⟨hx.1.1, hx.2⟩)
    convert hh using 1
    ext g
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Subgroup.mem_inf, Finset.forall_mem_insert]
    tauto

private theorem balanced_hit {σ : ℕ → G} {B : ℕ}
    (h : ∀ H : Subgroup G, H.Normal → Balanced σ B (H : Set G)) (τ : G) :
    ∃ n > B, n.Prime ∧ ∀ H : Subgroup G, H.Normal → (σ n ∈ H ↔ τ ∈ H) := by
  classical
  let H := Subgroup.normalClosure ({τ} : Set G)
  let F := {K : Subgroup G | K.Normal ∧ τ ∉ K}.toFinite.toFinset
  let S : Set G := {g | g ∈ H ∧ ∀ K ∈ F, g ∉ K}
  have hS : Balanced σ B S := balanced_avoid h F (by simp [F]; tauto) H inferInstance
  have ht : τ ∈ S := ⟨Subgroup.subset_normalClosure (Set.mem_singleton _), by simp [F]⟩
  suffices hex : ∃ n > B, n.Prime ∧ σ n ∈ S by
    obtain ⟨n, hn, hp, hm, hnot⟩ := hex
    refine ⟨n, hn, hp, fun K hK => ⟨fun hk => ?_, fun htK => ?_⟩⟩
    · by_contra h'
      exact hnot K (by simp [F, hK, h']) hk
    · exact (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr htK)) hm
  by_contra hnone
  have hz (s : ℝ) : term σ B S s = 0 := by
    funext n
    exact ite_eq_right (fun hn => hnone ⟨n, hn⟩)
  obtain ⟨C, hC, hc⟩ := hS.2.exists_pos
  have hlim : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    exact ⟨by simpa using hi.sub_const (1 : ℝ),
      by filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.mpr hs⟩
  obtain ⟨s, hbound, hlog⟩ := (hc.bound.and ((Real.tendsto_log_nhdsGT_zero.comp hlim).eventually
    (eventually_lt_atBot (-C)))).exists
  simp only [hz, Pi.zero_apply, tsum_zero, mul_zero, zero_add, norm_one, mul_one, Real.norm_eq_abs,
    Function.comp_apply] at hbound hlog
  have hpos : (1 : ℝ) ≤ S.ncard := by
    exact_mod_cast Nat.succ_le_of_lt ((Set.ncard_pos S.toFinite).mpr ⟨τ, ht⟩)
  nlinarith [neg_le_abs ((S.ncard : ℝ) * Real.log (s - 1))]

private theorem frobenius_exists (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ℓ : ℕ) (hℓ : ℓ.Prime) : ∃ σ : Gal(L/ℚ), ∃ P : Ideal (𝓞 L),
      P.IsMaximal ∧ P.LiesOver (ratPrimeIdeal ℓ) ∧ IsArithFrobAt ℤ σ P := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let : (ratPrimeIdeal ℓ).IsMaximal := Int.ideal_span_isMaximal_of_prime ℓ
  let : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  obtain ⟨P, hP, hPP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 L) (ratPrimeIdeal ℓ)
  let : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) P
  exact ⟨σ, P, hP, hPP, hσ⟩

-- Arbitrarily large primes matching a prescribed normal-subgroup membership pattern.
private theorem normal_pattern {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (τ : Gal(L/ℚ)) (b : ℕ) : ∃ ℓ > b, ℓ.Prime ∧ ∃ σ : Gal(L/ℚ),
      (∀ H : Subgroup Gal(L/ℚ), H.Normal → (σ ∈ H ↔ τ ∈ H)) ∧
      ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ P.LiesOver (ratPrimeIdeal ℓ) ∧ IsArithFrobAt ℤ σ P := by
  classical
  let B := b + (discr L).natAbs
  let σ (n : ℕ) := if hn : n.Prime then (frobenius_exists L n hn).choose else 1
  have hbal (H : Subgroup Gal(L/ℚ)) (hH : H.Normal) : Balanced σ B (H : Set Gal(L/ℚ)) := by
    let K := fixedField H
    let T := Finset.range (B + 1)
    have he (s : ℝ) : (fun n : ℕ => (if n ∈ T then 0 else (degOneCount K n : ℝ)) *
        (n : ℝ) ^ (-s)) = fun n => (H.index : ℝ) * term σ B (H : Set Gal(L/ℚ)) s n := by
      funext n
      by_cases hn : B < n
      · have ht : n ∉ T := by simp [T]; omega
        by_cases hp : n.Prime
        · obtain ⟨P, hP, hPP, hf⟩ := (frobenius_exists L n hp).choose_spec
          have hf' : IsArithFrobAt ℤ (σ n) P := by simpa [σ, hp] using hf
          have hd : ¬ (n : ℤ) ∣ discr K := by
            intro hd
            have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L))
              (Int.natAbs_dvd_natAbs.mpr (hd.trans (discr_dvd_discr K L)))
            simp only [Int.natAbs_natCast] at hle
            omega
          rw [fixed_count hp P _ hf' H hd]
          by_cases hm : σ n ∈ H <;> simp [term, ht, hn, hp, hm]
        · simp [term, ht, hp, degOneCount_of_not_prime K hp]
      · have ht : n ∈ T := by simp [T]; omega
        simp [term, hn, ht]
    have ht := FrobeniusDensity.degOneSum_add_log_isBigO K T
    have hi : (H.index : ℝ) ≠ 0 := by exact_mod_cast H.index_ne_zero_of_finite
    constructor
    · intro s hs
      have hm := FrobeniusDensity.summable_degOne_term K T hs
      rw [he s] at hm
      simpa [← mul_assoc, hi] using hm.mul_left (H.index : ℝ)⁻¹
    · refine (ht.const_mul_left (Nat.card H : ℝ)).congr' ?_ EventuallyEq.rfl
      filter_upwards with s
      rw [he, tsum_mul_left, ← H.index_mul_card, Nat.cast_mul,
        show (H : Set Gal(L/ℚ)).ncard = Nat.card H from rfl]
      ring
  obtain ⟨ℓ, hB, hp, he⟩ := balanced_hit hbal τ
  refine ⟨ℓ, by omega, hp, σ ℓ, he, ?_⟩
  simpa [σ, hp] using (frobenius_exists L ℓ hp).choose_spec

end Density

-- Cyclotomic actions and simultaneous nontrivial actions on two cubic radicals.
open Polynomial

private theorem cube_irreducible {p : ℕ} (hp : p.Prime) :
    Irreducible (X ^ 3 - C (p : ℚ)) := by
  have mon : (X ^ 3 - C (p : ℤ)).Monic := monic_X_pow_sub_C _ (by decide)
  have h : (X ^ 3 - C (p : ℤ)).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
    refine ⟨by rw [mon.leadingCoeff, Ideal.mem_span_singleton]; exact
      (Nat.prime_iff_prime_int.mp hp).not_dvd_one, ?_, ?_⟩
    · intro n hn
      rw [natDegree_X_pow_sub_C] at hn
      interval_cases n <;> simp [coeff_X_pow]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [coeff_sub, coeff_X_pow, coeff_C_zero, sq]
      exact fun hd => (Nat.prime_iff_prime_int.mp hp).not_dvd_one
        ((mul_dvd_mul_iff_left (Nat.prime_iff_prime_int.mp hp).ne_zero).mp (by simpa using hd))
  have hi := h.irreducible
    ((Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
      (Nat.prime_iff_prime_int.mp hp)) mon.isPrimitive (by rw [natDegree_X_pow_sub_C]; decide)
  simpa using (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem lift_power {ζ : L} {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N)
    (a : ℕ) (ha : a.Coprime N) : ∃ σ : Gal(L/ℚ), σ ζ = ζ ^ a := by
  apply minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ζ)
  rw [← cyclotomic_eq_minpoly_rat hζ (NeZero.pos N),
    cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime a ha) (NeZero.pos N), minpoly.aeval]

private theorem cube_conjugates {x : L} {p : ℕ} (hp : p.Prime) (hx : x ^ 3 = p)
    {t : L} (ht : t ^ 3 = 1) : ∃ σ : Gal(L/ℚ), σ x = t * x := by
  apply minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)
  rw [← minpoly.eq_of_irreducible_of_monic (cube_irreducible hp) (by simp [hx] :
    aeval x (X ^ 3 - C (p : ℚ)) = 0) (monic_X_pow_sub_C _ (by decide))]
  simp [mul_pow, ht, hx]

omit [IsGalois ℚ L] [NumberField L] in
private theorem root_ratio {x y ω : L} (hω : IsPrimitiveRoot ω 3)
    (hx : x ≠ 0) (hy : y ^ 3 = x ^ 3) : ∃ k : ℕ, y = ω ^ k * x := by
  obtain ⟨k, _, hk⟩ := hω.eq_pow_of_pow_eq_one
    (show (y / x) ^ 3 = 1 by rw [div_pow, hy, div_self (pow_ne_zero _ hx)])
  exact ⟨k, (div_eq_iff hx).mp hk.symm⟩

private theorem kernel_moves {ζ ω x : L} {N p : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N)
    (hω : IsPrimitiveRoot ω 3) (hp : p.Prime) (hx : x ^ 3 = p) :
    ∃ σ : Gal(L/ℚ), hζ.autToPow ℚ σ = 1 ∧ σ x ≠ x := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hx
    exact hp.ne_zero (by exact_mod_cast hx.symm)
  let χ := hζ.autToPow ℚ
  by_contra! h
  have comm (a b : Gal(L/ℚ)) : a (b x) = b (a x) := by
    have hk : χ ((b * a)⁻¹ * (a * b)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, mul_comm (χ a), inv_mul_cancel]
    have he := congrArg (b * a) (h _ hk)
    simpa only [← AlgEquiv.mul_apply, mul_inv_cancel_left] using he
  obtain ⟨a, ha⟩ := cube_conjugates hp hx hω.pow_eq_one
  obtain ⟨b, hb⟩ := cube_conjugates hp hx ((hω.pow_of_coprime 2 (by decide)).pow_eq_one)
  have haω : a ω = ω := by
    obtain ⟨i, hi, he⟩ := hω.eq_pow_of_pow_eq_one
      (show (a ω) ^ 3 = 1 by rw [← map_pow, hω.pow_eq_one, map_one])
    have hn (f : Gal(L/ℚ)) : f ω ≠ 1 := (map_ne_one_iff f f.injective).mpr (hω.ne_one (by decide))
    interval_cases i
    · exact (hn a (he.symm.trans (pow_zero _))).elim
    · simpa using he.symm
    · have ht := comm a b
      rw [hb, ha, map_mul, map_pow, ← he, ha, map_mul b, hb, ← mul_assoc, ← mul_assoc] at ht
      have h' := mul_right_cancel₀ hx0 ht
      rw [← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by decide, pow_succ, hω.pow_eq_one,
        one_mul, ← sq] at h'
      exact (hn b ((mul_right_cancel₀ (pow_ne_zero 2 (hω.ne_zero (by decide))))
        (h'.symm.trans (one_mul _).symm))).elim
  obtain ⟨c, hc⟩ := lift_power hω 2 (by decide)
  obtain ⟨k, hk⟩ := root_ratio (y := c x) hω hx0 (by rw [← map_pow, hx, map_natCast])
  have he := comm a c
  rw [hk, ha, map_mul, map_pow, haω, ha, map_mul c, hc, hk, mul_left_comm (ω ^ k)] at he
  have ht := mul_right_cancel₀ (c.map_ne_zero_iff.mpr hx0) (show ω * c x = ω ^ 2 * c x by
    rw [hk]; exact he)
  exact (by decide : (1 : ℕ) ≠ 2) (hω.pow_inj (by decide) (by decide) ((pow_one ω).trans ht))

private theorem moving_lift {ζ ω x y : L} {N p q : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N)
    (hω : IsPrimitiveRoot ω 3) (hωN : ω ^ N = 1) (hp : p.Prime) (hq : q.Prime)
    (hx : x ^ 3 = p) (hy : y ^ 3 = q) (a : ℕ) (ha : a.Coprime N) :
    ∃ τ : Gal(L/ℚ), τ ζ = ζ ^ a ∧ τ x ≠ x ∧ τ y ≠ y := by
  have fixed (b : Gal(L/ℚ)) (hb : hζ.autToPow ℚ b = 1) (z : L) (hz : z ^ N = 1) : b z = z := by
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    have he : b ζ = ζ := by
      rw [← hζ.autToPow_spec ℚ b, hb, Units.val_one]
      exact (pow_eq_pow_of_modEq (show (1 : ZMod N).val ≡ 1 [MOD N] from by
        exact (ZMod.natCast_eq_natCast_iff ..).mp (by rw [ZMod.natCast_zmod_val, Nat.cast_one]))
        hζ.pow_eq_one).trans (pow_one _)
    rw [map_pow, he]
  obtain ⟨τ, hτ, htx⟩ : ∃ τ : Gal(L/ℚ), τ ζ = ζ ^ a ∧ τ x ≠ x := by
    obtain ⟨τ, ht⟩ := lift_power hζ a ha
    by_cases h : τ x = x
    · obtain ⟨b, hb, hbx⟩ := kernel_moves hζ hω hp hx
      exact ⟨b * τ, by rw [AlgEquiv.mul_apply, ht, map_pow, fixed b hb ζ hζ.pow_eq_one],
        by rw [AlgEquiv.mul_apply, h]; exact hbx⟩
    · exact ⟨τ, ht, h⟩
  by_cases hty : τ y = y
  · obtain ⟨b, hb, hby⟩ := kernel_moves hζ hω hq hy
    have hbζ := fixed b hb ζ hζ.pow_eq_one
    by_cases h : b (τ x) = x
    · refine ⟨b⁻¹ * τ, ?_, ?_, ?_⟩
      · rw [AlgEquiv.mul_apply, hτ, map_pow, show b⁻¹ ζ = ζ from b.injective (by
          simp only [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hbζ])]
      · intro h'
        have hx0 : x ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by decide)] at hx
          exact hp.ne_zero (by exact_mod_cast hx.symm)
        have hbx : b x = τ x := by
          conv_lhs => rw [← h']
          simp only [← AlgEquiv.mul_apply, mul_inv_cancel_left]
        obtain ⟨k, hk⟩ := root_ratio (y := τ x) hω hx0 (by rw [← map_pow, hx, map_natCast])
        rw [hk, map_mul, map_pow, fixed b hb _ hωN, hbx, hk, ← mul_assoc] at h
        have he : ω ^ k * ω ^ k = 1 := mul_right_cancel₀ hx0 (h.trans (one_mul _).symm)
        have h1 : ω ^ k = 1 := by
          calc ω ^ k = (ω ^ k * ω ^ k) * ω ^ k := by rw [he, one_mul]
               _ = (ω ^ k) ^ 3 := by ring
               _ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
        exact htx (by rw [hk, h1, one_mul])
      · intro h'
        apply hby
        have h'' := congrArg b h'
        simpa only [← AlgEquiv.mul_apply, mul_inv_cancel_left, hty] using h''.symm
    · exact ⟨b * τ, by rw [AlgEquiv.mul_apply, hτ, map_pow, hbζ], h,
        by rw [AlgEquiv.mul_apply, hty]; exact hby⟩
  · exact ⟨τ, hτ, htx, hty⟩

omit [IsGalois ℚ L] in
private theorem transfer_power {ζ : L} {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N)
    {σ τ : Gal(L/ℚ)} {a b : ℕ} (ha : τ ζ = ζ ^ a) (hb : σ ζ = ζ ^ b)
    (h : ∀ H : Subgroup Gal(L/ℚ), H.Normal → (σ ∈ H ↔ τ ∈ H)) :
    ∃ d > 0, b ^ d ≡ a [MOD N] := by
  let χ := hζ.autToPow ℚ
  have hc (f : Gal(L/ℚ)) (j : ℕ) (hf : f ζ = ζ ^ j) : (χ f : ZMod N) = j := by
    have hval := hζ.pow_inj (ZMod.val_lt (χ f : ZMod N)) (Nat.mod_lt j (NeZero.pos N))
      (((hζ.autToPow_spec ℚ f).trans hf).trans
        (pow_eq_pow_of_modEq (Nat.mod_modEq j N).symm hζ.pow_eq_one))
    exact ZMod.val_injective N (hval.trans (ZMod.val_natCast N j).symm)
  let H := (Subgroup.zpowers (χ σ)).comap χ
  have hm : χ τ ∈ Subgroup.zpowers (χ σ) := (h H inferInstance).mp (Subgroup.mem_zpowers _)
  obtain ⟨d, hd⟩ := (isOfFinOrder_of_finite (χ σ)).mem_powers_iff_mem_zpowers.mpr hm
  change χ σ ^ d = χ τ at hd
  have ht : 0 < orderOf (χ σ) := orderOf_pos (χ σ)
  refine ⟨d + orderOf (χ σ), by omega, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_pow, ← hc σ b hb, ← hc τ a ha, ← Units.val_pow_eq_pow_val,
    pow_add, pow_orderOf_eq_one, mul_one, hd]

omit [IsGalois ℚ L] in
private theorem moves_some_root {σ τ : Gal(L/ℚ)} {p : ℕ} {x : L} (hx : x ^ 3 = p)
    (ht : τ x ≠ x) (h : ∀ H : Subgroup Gal(L/ℚ), H.Normal → (σ ∈ H ↔ τ ∈ H)) :
    ∃ y : L, y ^ 3 = p ∧ σ y ≠ y := by
  let H := fixingSubgroup Gal(L/ℚ) {y : L | y ^ 3 = p}
  have hh : H.Normal := by
    constructor
    intro a ha b
    rintro ⟨y, hy⟩
    change y ^ 3 = (p : L) at hy
    have hb : (b⁻¹ y) ^ 3 = p := by rw [← map_pow, hy, map_natCast]
    have ha' : a (b⁻¹ y) = b⁻¹ y := ha ⟨_, hb⟩
    change b (a (b⁻¹ y)) = y
    rw [ha']
    simp only [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  by_contra! he
  have hm : σ ∈ H := fun y => he y y.property
  exact ht (((h H hh).mp hm) ⟨x, hx⟩)

end

private theorem in_number_field (p q N : ℕ) [NeZero N] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (ζ x y : L),
      IsPrimitiveRoot ζ N ∧ x ^ 3 = p ∧ y ^ 3 = q := by
  let A := AlgebraicClosure ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A N
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : A) (show 0 < 3 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (q : A) (show 0 < 3 by decide)
  let S : Set A := {ζ, x, y}
  let E := IntermediateField.adjoin ℚ S
  let : Finite S := (show S.Finite by simp [S]).to_subtype
  let : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral z)
  let L := normalClosure ℚ E A
  let : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ E A
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := { to_normal := normalClosure.normal ℚ E A }
  have hS : S ⊆ L := (IntermediateField.subset_adjoin ℚ S).trans (le_normalClosure E)
  refine ⟨L, inferInstance, inferInstance, inferInstance, ⟨ζ, hS (by simp [S])⟩,
    ⟨x, hS (by simp [S])⟩, ⟨y, hS (by simp [S])⟩,
    IsPrimitiveRoot.of_map_of_injective (f := L.val) hζ L.val.injective, ?_, ?_⟩
  · apply L.val.injective
    rw [map_pow, map_natCast]; exact hx
  · apply L.val.injective
    rw [map_pow, map_natCast]; exact hy

open Ideal FrobeniusDensity

section
variable {L : Type} [Field L] [NumberField L] {s : ℕ}
  {P : Ideal (𝓞 L)} [P.IsMaximal] [P.LiesOver (ratPrimeIdeal s)]

omit [NumberField L] in
private theorem over_nat (P : Ideal (𝓞 L)) [P.LiesOver (ratPrimeIdeal s)] (n : ℕ) :
    (n : 𝓞 L) ∈ P ↔ s ∣ n := by
  have he : P.under ℤ = ratPrimeIdeal s := Ideal.LiesOver.over.symm
  have hh : (n : ℤ) ∈ P.under ℤ ↔ s ∣ n := by
    rw [he, ratPrimeIdeal, Ideal.mem_span_singleton]
    norm_cast
  simpa [Ideal.under, Ideal.mem_comap] using hh

omit [NumberField L] in
private theorem frob_card (P : Ideal (𝓞 L)) [P.LiesOver (ratPrimeIdeal s)] :
    Nat.card (ℤ ⧸ P.under ℤ) = s := by
  rw [show P.under ℤ = ratPrimeIdeal s from Ideal.LiesOver.over.symm,
    Nat.card_congr (Int.quotientSpanNatEquivZMod s).toEquiv, Nat.card_zmod]

omit [P.IsMaximal] in
private theorem frob_power {σ : Gal(L/ℚ)} (hf : IsArithFrobAt ℤ σ P)
    {ζ : L} {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N) (hN : N < s) : σ ζ = ζ ^ s := by
  let z : 𝓞 L := ⟨ζ, hζ.isIntegral (NeZero.pos N)⟩
  have he : z ^ N = 1 := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow, map_one]; exact hζ.pow_eq_one
  have ht := hf.apply_of_pow_eq_one he (fun h => Nat.not_dvd_of_pos_of_lt (NeZero.pos N) hN
    ((over_nat (s := s) P _).mp h))
  rw [frob_card (s := s) P] at ht
  have ht' := congrArg (algebraMap (𝓞 L) L) ht
  rw [map_pow] at ht'
  exact ht'

private theorem frob_noncube {σ : Gal(L/ℚ)} (hf : IsArithFrobAt ℤ σ P) {p : ℕ} (hp : p.Prime)
    (hps : p < s) (hs : 3 < s) (hs3 : 3 ∣ s - 1) {x : L} (hx : x ^ 3 = p) (hm : σ x ≠ x) :
    (p : ZMod s) ^ ((s - 1) / 3) ≠ 1 := by
  intro h
  let z : 𝓞 L := ⟨x, IsIntegral.of_pow (show 0 < 3 by decide)
    (by rw [hx]; exact isIntegral_natCast p)⟩
  let w : 𝓞 L := σ • z
  have hz : z ^ 3 = p := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow, map_natCast]; exact hx
  have hw : w ^ 3 = p := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow, map_natCast]
    change (σ x) ^ 3 = p
    rw [← map_pow, hx, map_natCast]
  have hne : w - z ≠ 0 := sub_ne_zero.mpr fun h => hm (congrArg (fun t : 𝓞 L => (t : L)) h)
  have he : w ^ 2 + w * z + z ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show (w - z) * (w ^ 2 + w * z + z ^ 2) = 0 by
      linear_combination hw - hz)).resolve_left hne
  let π := Ideal.Quotient.mk P
  have hchar : CharP (𝓞 L ⧸ P) s := by
    exact ⟨fun n => by rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem, over_nat (s := s)]⟩
  have ht : π w = π z := by
    have hf' := hf.mk_apply z
    rw [frob_card (s := s) P] at hf'
    have hpow : (p : 𝓞 L ⧸ P) ^ ((s - 1) / 3) = 1 := by
      simpa only [map_pow, map_natCast, map_one] using
        congrArg (ZMod.castHom (dvd_refl s) (𝓞 L ⧸ P)) h
    calc π w = π z ^ s := hf'
         _ = π z ^ (3 * ((s - 1) / 3) + 1) := by
           rw [Nat.mul_div_cancel' hs3, Nat.sub_add_cancel (by omega : 1 ≤ s)]
         _ = π z := by rw [pow_succ, pow_mul, ← map_pow, hz, map_natCast, hpow, one_mul]
  have h3 : (3 : 𝓞 L ⧸ P) ≠ 0 := by
    exact_mod_cast (show ((3 : ℕ) : 𝓞 L ⧸ P) ≠ 0 from fun h =>
      Nat.not_dvd_of_pos_of_lt (by decide) hs ((CharP.cast_eq_zero_iff _ s _).mp h))
  have hz0 : π z ≠ 0 := by
    intro hzero
    have hp0 : (p : 𝓞 L ⧸ P) = 0 := by rw [← map_natCast π, ← hz, map_pow, hzero]; simp
    exact Nat.not_dvd_of_pos_of_lt hp.pos hps ((CharP.cast_eq_zero_iff _ s _).mp hp0)
  have he' := congrArg π he
  rw [map_add, map_add, map_pow, map_mul, map_pow, map_zero, ht] at he'
  exact mul_ne_zero h3 (pow_ne_zero 2 hz0) (by linear_combination he')

end

-- Triples containing 3: simultaneous noncubes in a prescribed set of residue classes.
private theorem auxiliary_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpo : Odd p)
    (hqo : Odd q) (hp3 : p ≠ 3) (hq3 : q ≠ 3) (j B : ℕ) :
    ∃ s > B + p + q + 3, s.Prime ∧ 3 ^ (j + 1) ∣ s - 1 ∧
      (p : ZMod s) ^ ((s - 1) / 3) ≠ 1 ∧ (q : ZMod s) ^ ((s - 1) / 3) ≠ 1 ∧
      ∃ d > 0, (s : ZMod (p * q)) ^ d = -2 := by
  let M := 3 ^ (j + 1)
  let N := M * (p * q)
  let : NeZero N :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)⟩
  have h3M : 3 ∣ M := dvd_pow_self _ (Nat.succ_ne_zero j)
  have h3N : 3 ∣ N := h3M.mul_right _
  have hM : M.Coprime (p * q) := (((Nat.coprime_primes hp Nat.prime_three).mpr hp3).symm.mul_right
    ((Nat.coprime_primes hq Nat.prime_three).mpr hq3).symm).pow_left _
  have hpq : 2 ≤ p * q := hp.two_le.trans
    (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (dvd_mul_right ..))
  obtain ⟨a, haM, haP⟩ := Nat.chineseRemainder hM 1 (p * q - 2)
  have ha2 : (a : ZMod (p * q)) = -2 := by
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr haP, Nat.cast_sub hpq, ZMod.natCast_self,
      Nat.cast_ofNat, zero_sub]
  have ha : a.Coprime N := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, haM.gcd_eq]
    refine ⟨Nat.coprime_one_left _, (ZMod.isUnit_iff_coprime ..).mp ?_⟩
    rw [ha2]
    exact ((ZMod.isUnit_iff_coprime 2 _).mpr (hpo.mul hqo).coprime_two_left).neg
  obtain ⟨L, fL, nL, gL, ζ, x, y, hζ, hx, hy⟩ := in_number_field p q N
  obtain ⟨m, hm⟩ := h3N
  have hω := hζ.pow (NeZero.pos N) (show N = m * 3 by rw [mul_comm]; exact hm)
  obtain ⟨τ, ht, htx, hty⟩ := moving_lift hζ hω ((hω.pow_eq_one_iff_dvd N).mpr ⟨m, hm⟩)
    hp hq hx hy a ha
  obtain ⟨s, hB, hs, σ, h, P, hP, hPP, hf⟩ := normal_pattern τ (B + p + q + 3 + N)
  have hσ := frob_power (s := s) hf hζ (by omega)
  obtain ⟨d, hd, hda⟩ := transfer_power hζ ht hσ h
  obtain ⟨e, _, hes⟩ := transfer_power hζ hσ ht (fun H hH => (h H hH).symm)
  have hsm : s ≡ 1 [MOD M] := (hes.of_dvd (dvd_mul_right ..)).symm.trans (by
    simpa using haM.pow e)
  have hms := (Nat.modEq_iff_dvd' (show 1 ≤ s by omega)).mp hsm.symm
  have hs3 := h3M.trans hms
  obtain ⟨x', hx', hmx⟩ := moves_some_root hx htx h
  obtain ⟨y', hy', hmy⟩ := moves_some_root hy hty h
  refine ⟨s, by omega, hs, hms, frob_noncube hf hp (by omega) (by omega) hs3 hx' hmx,
    frob_noncube hf hq (by omega) (by omega) hs3 hy' hmy, d, hd, ?_⟩
  rw [← Nat.cast_pow, (ZMod.natCast_eq_natCast_iff ..).mpr (hda.of_dvd (dvd_mul_left ..)), ha2]

private theorem cube_exponents {s p q D j U : ℕ} [Fact s.Prime]
    (hp : p.Prime) (hq : q.Prime) (hps : p < s) (hqs : q < s) (hs : 3 < s)
    (hD : D = 3 ^ j * U) (hU : ¬ 3 ∣ U) (hms : 3 ^ (j + 1) ∣ s - 1)
    (hnp : (p : ZMod s) ^ ((s - 1) / 3) ≠ 1) (hnq : (q : ZMod s) ^ ((s - 1) / 3) ≠ 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ D ∣ a ∧ D ∣ b ∧
      (p : ZMod s) ^ a + (q : ZMod s) ^ b + 1 = 0 := by
  let t := (s - 1) / 3
  let a := t * U
  have ht : 3 ∣ s - 1 := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hms
  have hta : 3 ^ j ∣ t := Nat.dvd_div_of_mul_dvd (by rw [← pow_succ']; exact hms)
  have hDa : D ∣ a := by rw [hD]; exact mul_dvd_mul_right hta _
  have ha : 0 < a := Nat.mul_pos (by dsimp [t]; omega)
    (Nat.pos_of_ne_zero (fun h => hU (h ▸ dvd_zero 3)))
  have prim (x : ℕ) (hx : x.Prime) (hxs : x < s) (h : (x : ZMod s) ^ t ≠ 1) :
      IsPrimitiveRoot ((x : ZMod s) ^ a) 3 := by
    have hx0 : (x : ZMod s) ≠ 0 := fun he => Nat.not_dvd_of_pos_of_lt hx.pos hxs
      ((ZMod.natCast_eq_zero_iff ..).mp he)
    have hr : IsPrimitiveRoot ((x : ZMod s) ^ t) 3 := by
      apply IsPrimitiveRoot.iff_orderOf.mpr
      apply orderOf_eq_prime _ h
      rw [← pow_mul, Nat.div_mul_cancel ht, ZMod.pow_card_sub_one_eq_one hx0]
    rw [show a = t * U from rfl, pow_mul]
    exact hr.pow_of_coprime U (Nat.prime_three.coprime_iff_not_dvd.mpr hU).symm
  have hpa := prim p hp hps hnp
  have hqa := prim q hq hqs hnq
  obtain ⟨i, _, hi⟩ := hqa.eq_pow_of_pow_eq_one (hpa.pow_of_coprime 2 (by decide)).pow_eq_one
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact (hpa.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide)) (hi.symm.trans (pow_zero _))
  refine ⟨a, a * i, ha, Nat.mul_pos ha (Nat.pos_of_ne_zero hi0), hDa, hDa.mul_right i, ?_⟩
  rw [pow_mul (q : ZMod s) a i, hi]
  simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using
    hpa.geom_sum_eq_zero (by decide)

private theorem with_three {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpq : p ≠ q) (hp3 : p ≠ 3) (hq3 : q ≠ 3) : (Completions p q 3).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  let D := 2 * (p - 1) * (q - 1)
  have hD0 : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hp.one_lt))
    (Nat.sub_pos_of_lt hq.one_lt)
  obtain ⟨j, U, hU, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD0.ne' 3 (by decide)
  obtain ⟨s, hB, hs, hms, hnp, hnq, d, hd, hsd⟩ := auxiliary_prime hp hq hpo hqo hp3 hq3 j B
  let : Fact s.Prime := ⟨hs⟩
  obtain ⟨a, b, ha, hb, hDa, hDb, hsum⟩ :=
    cube_exponents hp hq (by omega) (by omega) (by omega) hD hU hms hnp hnq
  refine ⟨s, ⟨hs, by omega, by omega, by omega, ?_⟩, by omega⟩
  have pq := (Nat.coprime_primes hp hq).mpr hpq
  have p3 := (Nat.coprime_primes hp Nat.prime_three).mpr hp3
  have q3 := (Nat.coprime_primes hq Nat.prime_three).mpr hq3
  have ps := (Nat.coprime_primes hp hs).mpr (by omega)
  have qs := (Nat.coprime_primes hq hs).mpr (by omega)
  have ts := (Nat.coprime_primes Nat.prime_three hs).mpr (by omega)
  have hsd' (m : ℕ) (hm : m ∣ p * q) : (s : ZMod m) ^ d = -2 := by
    simpa only [map_pow, map_natCast, map_neg, map_ofNat] using
      congrArg (ZMod.castHom hm (ZMod m)) hsd
  let C := (p * q * s).totient
  have hC : 0 < C := Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hs.pos)
  let f : ℕ → ℕ × ℕ × ℕ × ℕ := fun i => (a, b, C * (i + 1), d)
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hC (congrArg (fun x => x.2.2.1) hij))
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨i, rfl⟩
  let c := C * (i + 1)
  have hc : 0 < c := Nat.mul_pos hC (by omega)
  have h3c (m : ℕ) (hm : m ∣ p * q * s) : (3 : ZMod m) ^ c = 1 := by
    have h := Nat.ModEq.pow_totient ((p3.symm.mul_right q3.symm).mul_right ts)
    simpa [c, C, pow_mul] using (ZMod.natCast_eq_natCast_iff ..).mpr ((h.of_dvd hm).pow (i + 1))
  have zeroMod (m : ℕ) (h : (p : ZMod m) ^ a + (q : ZMod m) ^ b + (3 : ZMod m) ^ c +
      (s : ZMod m) ^ d = 0) : m ∣ p ^ a + q ^ b + 3 ^ c + s ^ d :=
    (ZMod.natCast_eq_zero_iff ..).mp (by simpa using h)
  refine ⟨ha, hb, hc, hd, ((ps.mul_left qs).mul_left ts).mul_dvd_of_dvd_of_dvd
    ((p3.mul_left q3).mul_dvd_of_dvd_of_dvd (pq.mul_dvd_of_dvd_of_dvd
      (zeroMod p ?_) (zeroMod q ?_)) (zeroMod 3 ?_)) (zeroMod s ?_)⟩
  · rw [ZMod.natCast_self, zero_pow ha.ne', pow_one_mod hp pq.symm
      (((dvd_mul_left ..).mul_right _).trans hDb), h3c _ ((dvd_mul_right ..).mul_right _),
      hsd' _ (dvd_mul_right ..)]
    ring
  · rw [ZMod.natCast_self, zero_pow hb.ne', pow_one_mod hq pq ((dvd_mul_left ..).trans hDa),
      h3c _ ((dvd_mul_left ..).mul_right _), hsd' _ (dvd_mul_left ..)]
    ring
  · have ht : 3 ∣ s - 1 := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hms
    have he : (s : ZMod 3) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff ..).mpr
        ((Nat.modEq_iff_dvd' (by omega : 1 ≤ s)).mpr ht).symm
    have h2 : 3 - 1 ∣ D := (dvd_mul_right ..).mul_right _
    rw [pow_one_mod Nat.prime_three p3 (h2.trans hDa),
      pow_one_mod Nat.prime_three q3 (h2.trans hDb), he, one_pow,
      show (3 : ZMod 3) = 0 by decide, zero_pow hc.ne']
    decide
  · rw [ZMod.natCast_self, zero_pow hd.ne', h3c _ (dvd_mul_left ..), hsum, add_zero]

private theorem exceptional {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : Odd p) (hq2 : Odd q) (hr2 : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h3 : 3 ∣ p * q * r) : (Completions p q r).Infinite := by
  rcases Nat.prime_three.dvd_mul.mp h3 with h | h
  · rcases Nat.prime_three.dvd_mul.mp h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      exact rotate (with_three hq hr hq2 hr2 hqr hpq.symm hpr.symm)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
      exact rotate (rotate (with_three hr hp hr2 hp2 hpr.symm hqr.symm hpq))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h
    exact with_three hp hq hp2 hq2 hpq hpr hqr

private theorem complete (H : RootHypothesis) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : Odd p) (hq2 : Odd q) (hr2 : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr8 : r % 8 = 3 ∨ r % 8 = 5) : (Completions p q r).Infinite := by
  by_cases h3 : 3 ∣ p * q * r
  · exact exceptional hp hq hr hp2 hq2 hr2 hpq hpr hqr h3
  · apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨s, hB, hs, hs8, hsmod, hroot, hcop⟩ :=
      choose_prime H hp hq hp2 hq2 hr hr8 h3 (B + p + q + r)
    have hD := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
    let : Fact s.Prime := ⟨hs⟩
    obtain ⟨c, hc, hcd, hcs⟩ := choose_exponent hs8 hroot hcop hD
    exact ⟨s, ⟨hs, by omega, by omega, by omega, solutions hp hq hr hs hpq hpr hqr
      (by omega) (by omega) (by omega) hsmod hc hcd hcs⟩, by omega⟩

end FourPrimePowerSum

@[expose] public section

open FourPrimePowerSum

/-- **Primes completing a four-term prime-power divisibility.** Assume $(\ast)$: for all natural
numbers $a$, $f$, $g$ with $1 \le a \le f$, $\gcd(a, f) = 1$ and $4 \mid f$, and $g$ an odd prime
dividing $f$ with Jacobi symbol $\left(\frac{g}{a}\right) = -1$, there is a prime
$\ell \equiv a \pmod f$ such that $g$ is a primitive root modulo $\ell$. Let $p$, $q$, $r$ be
distinct odd primes, at least one of which is congruent to $3$ or $5$ modulo $8$. Then there are
infinitely many primes $s$, distinct from $p$, $q$ and $r$, for each of which there are
infinitely many quadruples $(e_1, e_2, e_3, e_4)$ of positive integers with
$pqrs \mid p^{e_1} + q^{e_2} + r^{e_3} + s^{e_4}$.

Source: Wing Hong Leung, *On the Weakly Prime-Additive Numbers with Length 4*, INTEGERS 24
(2024), Article A9, Theorem 2. -/
public theorem infinite_primes_dvd_four_prime_power_sum
    (hstar : ∀ a f g : ℕ, 1 ≤ a → a ≤ f → Nat.Coprime a f → 4 ∣ f → g.Prime → Odd g →
      g ∣ f → jacobiSym g a = -1 →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD f] ∧ IsPrimitiveRoot (g : ZMod p) (p - 1))
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : Odd p) (hq2 : Odd q) (hr2 : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hmod : p % 8 = 3 ∨ p % 8 = 5 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ r % 8 = 3 ∨ r % 8 = 5) :
    {s : ℕ | s.Prime ∧ s ≠ p ∧ s ≠ q ∧ s ≠ r ∧
      {x : ℕ × ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2 ∧
        p * q * r * s ∣ p ^ x.1 + q ^ x.2.1 + r ^ x.2.2.1 + s ^ x.2.2.2}.Infinite}.Infinite := by
  change (Completions p q r).Infinite
  rcases show (p % 8 = 3 ∨ p % 8 = 5) ∨ (q % 8 = 3 ∨ q % 8 = 5) ∨ r % 8 = 3 ∨ r % 8 = 5
    from by tauto with h | h | h
  · exact rotate (complete hstar hq hr hp hq2 hr2 hp2 hqr hpq.symm hpr.symm h)
  · exact rotate (rotate (complete hstar hr hp hq hr2 hp2 hq2 hpr.symm hqr.symm hpq h))
  · exact complete hstar hp hq hr hp2 hq2 hr2 hpq hpr hqr h

end

end MetaMathlibExt
