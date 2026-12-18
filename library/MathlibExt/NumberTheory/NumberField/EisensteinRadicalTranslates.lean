/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Which translates of a prime-power radical are Eisenstein?

The middle coefficients are automatically divisible by the prime. Modulo its square,
the last application of the $p$-power map depends only on the residue of its argument
modulo $p$. Thus choosing a different representative for the shift cannot repair a
Wieferich congruence.

## References

* K. Conrad, *The ring of integers in a radical extension*, proof of Theorem 3.2 and
  Remark 3.3, pp. 2–3, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/integersradical.pdf>.
-/

namespace Polynomial

open Ideal

private lemma lift_prime_power {x y : ℤ} {p : ℕ} (h : x ≡ y [ZMOD (p : ℤ)]) :
    x ^ p ≡ y ^ p [ZMOD (p : ℤ) ^ 2] := by
  apply Int.modEq_iff_dvd.mpr
  rw [← geom_sum₂_mul y x p, sq]
  exact mul_dvd_mul (dvd_geom_sum₂_self h.dvd) h.dvd

private lemma frob {p : ℕ} [Fact p.Prime] (x : ℤ) (r : ℕ) : x ^ p ^ r ≡ x [ZMOD (p : ℤ)] :=
  (ZMod.intCast_eq_intCast_iff ..).mp (by rw [Int.cast_pow, ZMod.pow_card_pow])

/-- **Eisenstein shift criterion for radical polynomials of prime-power degree.** Let $p$ be
prime and $p\nmid a$. For $r\ge1$, the translate $(X+c)^{p^r}-a$ is Eisenstein at $p$ if and
only if $c\equiv a\pmod p$ and $a^{p-1}\not\equiv1\pmod{p^2}$.

Source: K. Conrad, *The ring of integers in a radical extension*, proof of Theorem 3.2 and
Remark 3.3, pp. 2–3, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/integersradical.pdf>.
The formulation classifying all shifts is derived here. -/
public theorem eisenstein_radical_translate_iff {p : ℕ} (hp : p.Prime) (r : ℕ) (a c : ℤ)
    (ha : ¬(p : ℤ) ∣ a) : ((X + C c) ^ (p ^ (r + 1)) - C a).IsEisensteinAt (span {(p : ℤ)}) ↔
      c ≡ a [ZMOD (p : ℤ)] ∧ ¬a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  let n := p ^ (r + 1)
  let f := (X + C c) ^ n - C a
  have hn : 0 < n := pow_pos hp.pos _
  have hd : f.natDegree = n := by
    dsimp only [f]
    rw [natDegree_sub_C, (monic_X_add_C c).natDegree_pow, natDegree_X_add_C, mul_one]
  have hm : f.Monic := ((monic_X_add_C c).pow n).sub_of_left (degree_C_le.trans_lt <|
    natDegree_pos_iff_degree_pos.mp (by
      rwa [(monic_X_add_C c).natDegree_pow, natDegree_X_add_C, mul_one]))
  have hc₀ : f.coeff 0 = c ^ n - a := by
    dsimp only [f]; rw [coeff_sub, coeff_X_add_C_pow]; simp
  have hin (i : ℕ) (hi : i < n) (hi₀ : i ≠ 0) : f.coeff i ∈ span {(p : ℤ)} := by
    dsimp only [f]
    rw [coeff_sub, coeff_X_add_C_pow, coeff_C_of_ne_zero hi₀, sub_zero, mem_span_singleton]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_pow hi₀ hi.ne)) _
  have hconst : f.coeff 0 ∈ span {(p : ℤ)} ↔ c ≡ a [ZMOD (p : ℤ)] := by
    rw [hc₀, mem_span_singleton, ← Int.modEq_iff_dvd]
    exact ⟨fun h ↦ ((frob c _).symm.trans h.symm), fun h ↦ ((frob c _).trans h).symm⟩
  have hsq (hc : c ≡ a [ZMOD (p : ℤ)]) : f.coeff 0 ∈ (span {(p : ℤ)}) ^ 2 ↔
      a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    have he := lift_prime_power ((frob c r).trans hc)
    rw [← pow_mul, ← pow_succ] at he
    rw [hc₀, Ideal.span_singleton_pow, mem_span_singleton, ← Int.modEq_iff_dvd]
    have hpc : IsCoprime ((p : ℤ)^2) a :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left
    have hdiff : a ^ p - a = a * (a ^ (p-1) - 1) := by
      calc
        _ = a ^ ((p - 1) + 1) - a := by rw [Nat.sub_add_cancel hp.one_le]
        _ = _ := by rw [pow_succ]; ring
    constructor
    · intro h; apply Int.ModEq.symm; apply Int.modEq_iff_dvd.mpr
      apply hpc.dvd_of_dvd_mul_left; rw [← hdiff]; exact (h.trans he).dvd
    · intro h; apply Int.ModEq.trans _ he.symm
      apply Int.modEq_iff_dvd.mpr; rw [hdiff]; exact dvd_mul_of_dvd_right h.symm.dvd _
  change f.IsEisensteinAt _ ↔ _
  constructor
  · intro h; have hc := hconst.mp (h.mem (hd ▸ hn)); exact ⟨hc, mt (hsq hc).mpr h.notMem⟩
  · rintro ⟨hc, hw⟩
    refine ⟨?_, fun {i} hi ↦ ?_, mt (hsq hc).mp hw⟩
    · rw [hm.leadingCoeff, mem_span_singleton]; exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    · by_cases hz : i = 0
      · subst i; exact hconst.mpr hc
      · exact hin _ (hd ▸ hi) hz

end Polynomial
