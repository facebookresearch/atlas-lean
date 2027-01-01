/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Kernel
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.BrauerRestriction
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.ColumnTrace
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.TranslationAverage
import MathlibExt.RepresentationTheory.CharacterInvEqConj

/-!
# Ordinary principal characters on sections of elements of order dividing four

The local principal matrix is constant on translations by an odd normal subgroup. Its
residue-field restriction controls a complementary summand of the global regular module.
Exact trace cancellation on this summand yields equality of the ordinary character values.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb Matrix

private theorem unit_of_odd {n : ℕ} (I : Ideal (integralClosure ℤ ℂ)) [I.IsPrime]
    [I.LiesOver (Ideal.span ({2} : Set ℤ))] (ho : Odd n) : IsUnit (n : Localization.AtPrime I) := by
  have hn : (n : integralClosure ℤ ℂ) ∉ I := by
    intro h
    have hd : (2 : ℤ) ∣ n := Ideal.mem_span_singleton.mp
      ((Ideal.mem_of_liesOver I (Ideal.span ({2} : Set ℤ)) _).mpr (by simpa using h))
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (by exact_mod_cast hd))
  simpa only [Subtype.coe_mk, map_natCast] using IsLocalization.map_units (Localization.AtPrime I)
    (⟨(n : integralClosure ℤ ℂ), hn⟩ : I.primeCompl)

private theorem principal_shift_pairing {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (w : G) (hw : w ^ 4 = 1) (N : Subgroup (Subgroup.centralizer ({w} : Set G))) [N.Normal]
    (ho : Odd (Nat.card N)) (p : N) (q : G) (hq : Commute w q) (hq' : Odd (orderOf q)) :
    let u : G := ((p : Subgroup.centralizer ({w} : Set G)) : G)
    ∑ c ∈ principalCongruenceClass G I, Irr.charFun G c (w * u) * Irr.charFun G c (w⁻¹ * q) =
      ∑ c ∈ principalCongruenceClass G I, Irr.charFun G c w * Irr.charFun G c (w⁻¹ * q) := by
  classical
  intro u
  let H := Subgroup.centralizer ({w} : Set G)
  let f := H.subtype.comp N.subtype
  let O := integralClosure ℤ ℂ
  let R := Localization.AtPrime I
  obtain ⟨j, r, hji, _, E, F, hE, _, he, hf, hcomp⟩ := principal_centralizer_restriction I w hw
  have htwo : (2 : O) ∈ I := by
    simpa using (Ideal.mem_of_liesOver I (Ideal.span ({2} : Set ℤ)) 2).mp
      (Ideal.mem_span_singleton_self (2 : ℤ))
  have ch : CharP (O ⧸ I) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa only [Nat.cast_ofNat, map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr htwo))
  have cz : CharZero R := ⟨fun m n e ↦ Nat.cast_injective (R := ℂ)
    (by simpa only [map_natCast] using congrArg j e)⟩
  have hentry (x y : H) : r (E (x : G) y) = r (F x y) := congrFun (congrFun hcomp x) y
  have hrow (n : N) (x : G) (hx : x ∈ H) (y : G) (hy : y ∈ H) :
      r (E (f n * x) y) = r (E x y) := by
    let a : H := ⟨x, hx⟩
    let b : H := ⟨y, hy⟩
    have heq : F ((n : H) * a) b = F a b := by
      apply hji
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := H)))
      rw [hf, hf]
      apply Finset.sum_congr rfl fun c hc ↦ ?_
      rw [mul_assoc, charFun_mul_of_odd_normal I N ho hc n]
    exact (hentry ((n : H) * a) b).trans ((congrArg r heq).trans (hentry a b).symm)
  have hp : Odd (orderOf (f p)) := by
    apply Odd.of_dvd_nat ho
    exact (orderOf_map_dvd f p).trans (orderOf_dvd_natCard p)
  have hz : IsUnit (Fintype.card N : R) := unit_of_odd I (by simpa using ho)
  have htrace := trace_shift_odd_factor r E hE w q hw hq hq' f
    (fun n ↦ (Subgroup.mem_centralizer_singleton_iff.mp (n : H).property).symm) p hp hz
    (commute_of_projector_entries j hji E _ he) hrow
  have h1 := trace_left_right_columns j E _ he (w * f p) (w⁻¹ * q)
  have h2 := trace_left_right_columns j E _ he (w * 1) (w⁻¹ * q)
  exact h1.symm.trans ((congrArg j htrace).trans (by simpa only [mul_one] using h2))

private theorem vanishing_gram {X : Type*} (B : Finset X) (a b : X → ℂ)
    (ha : (∑ c ∈ B, (a c - b c) * (starRingEnd ℂ) (a c)) = 0)
    (hb : (∑ c ∈ B, (a c - b c) * (starRingEnd ℂ) (b c)) = 0) :
    ∀ c ∈ B, a c = b c := by
  have he : (∑ c ∈ B, (Complex.normSq (a c - b c) : ℂ)) = 0 := by
    simp only [← Complex.mul_conj, map_sub, mul_sub, Finset.sum_sub_distrib, ha, hb, sub_self]
  have hreal : (∑ c ∈ B, Complex.normSq (a c - b c)) = 0 := by exact_mod_cast he
  intro c hc
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ Complex.normSq_nonneg _)).mp hreal c hc))

/-- **Ordinary principal character values on a fourth-power section.** Let $w^4=1$ in a finite
group $G$, and let $N$ be any normal subgroup of odd order in $C_G(w)$. For every ordinary
irreducible character $\chi$ in the principal two-block of $G$ and every $p\in N$, one has
$\chi(wp)=\chi(w)$ over $\mathbb C$. Neither $w$ nor $p$ needs to be nonidentity.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Theorems 13.11 and 13.27; §14, the order-four section)][dade1971simple]. -/
public theorem principal_char_fourth_power_odd_factor {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (w : G) (hw : w ^ 4 = 1) (N : Subgroup (Subgroup.centralizer ({w} : Set G))) [N.Normal]
    (ho : Odd (Nat.card N)) (p : N) {c : Irr G} (hc : c ∈ principalCongruenceClass G I) :
    Irr.charFun G c (w * ((p.val : Subgroup.centralizer ({w} : Set G)) : G)) =
      Irr.charFun G c w := by
  classical
  let u : G := ((p : Subgroup.centralizer ({w} : Set G)) : G)
  let χ := Irr.charFun G
  let B := principalCongruenceClass G I
  have hcon (i : Irr G) (x : G) : χ i x⁻¹ = (starRingEnd ℂ) (χ i x) := by
    simp only [χ, Irr.charFun_eq_repBundle_char, CharacterTheory.char_inv_eq_conj]
  have hwu : Commute w u := (Subgroup.mem_centralizer_singleton_iff.mp p.val.property).symm
  have hodd : Odd (orderOf u) := by
    exact Odd.of_dvd_nat ho (by simpa only [u, Subgroup.orderOf_coe] using orderOf_dvd_natCard p)
  have hh (q : G) (hq : Commute w q) (hqo : Odd (orderOf q)) :
      ∑ i ∈ B, (χ i (w * u) - χ i w) * χ i (w⁻¹ * q) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact principal_shift_pairing I w hw N ho p q hq hqo
  refine vanishing_gram B (fun i ↦ χ i (w * u)) (fun i ↦ χ i w) ?_ ?_ c hc
  · have h := hh u⁻¹ hwu.inv_right (by rwa [orderOf_inv])
    have hi : w⁻¹ * u⁻¹ = (w * u)⁻¹ := by rw [_root_.mul_inv_rev, hwu.inv_left.inv_right.eq]
    simpa only [hi, hcon] using h
  · simpa only [mul_one, hcon] using hh 1 (.one_right _) (by simp)

/-- **Ordinary principal character values over an involution.** Let $w$ be an involution of a
finite group $G$, and $N$ any normal subgroup of odd order in $C_G(w)$. For every ordinary
irreducible character $\chi$ in the principal two-block of $G$ and every $p\in N$, one has
$\chi(wp)=\chi(w)$ over $\mathbb C$. The subgroup need not be normal in $G$; $p=1$ is allowed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§§13, 15, Theorems 13.11 and 13.27 as used in Lemma 15.11, p. 326)][dade1971simple]. -/
public theorem principal_char_involution_odd_factor {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (w : G) (hw : orderOf w = 2) (N : Subgroup (Subgroup.centralizer ({w} : Set G))) [N.Normal]
    (ho : Odd (Nat.card N)) (p : N) {c : Irr G} (hc : c ∈ principalCongruenceClass G I) :
    Irr.charFun G c (w * ((p.val : Subgroup.centralizer ({w} : Set G)) : G)) =
      Irr.charFun G c w :=
  principal_char_fourth_power_odd_factor I w (orderOf_dvd_iff_pow_eq_one.mp (hw ▸ (by decide)))
    N ho p hc

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
