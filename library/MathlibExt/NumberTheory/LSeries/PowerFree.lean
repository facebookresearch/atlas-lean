/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PowerFree
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Dirichlet series of power-free integers

## References

* R. J. Mathar, *Survey of Dirichlet series of multiplicative arithmetic functions*, §3.1.
-/

namespace Nat
open Complex Finset

private lemma free_mul {m n k : ℕ} (hc : m.Coprime n) (hk : 2 ≤ k) :
    (m*n).IsPowerFree k ↔ m.IsPowerFree k ∧ n.IsPowerFree k := by
  refine ⟨fun h => ⟨h.of_dvd (dvd_mul_right ..), h.of_dvd (dvd_mul_left ..)⟩, ?_⟩
  rintro ⟨hm, hn⟩
  refine ⟨hk, Nat.mul_pos hm.pos hn.pos, fun p hp hd => ?_⟩
  by_cases hpm : p ∣ m
  · have hpn := ((hp.coprime_iff_not_dvd).mpr (fun h => hp.not_dvd_one
      (hc.gcd_eq_one ▸ Nat.dvd_gcd hpm h))).pow_left k
    exact hm.not_dvd hp (hpn.dvd_of_dvd_mul_right hd)
  · exact hn.not_dvd hp (((hp.coprime_iff_not_dvd.mpr hpm).pow_left k).dvd_of_dvd_mul_left hd)

private lemma free_prime_pow {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (e : ℕ) :
    (p^e).IsPowerFree k ↔ e < k := by
  constructor
  · intro h; by_contra! he
    exact h.not_dvd hp (pow_dvd_pow _ he)
  · intro he
    refine ⟨hk, pow_pos hp.pos _, fun q hq hd => ?_⟩
    have hqp := hq.dvd_of_dvd_pow ((dvd_pow_self q (by omega : k ≠ 0)).trans hd)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    exact (Nat.not_le_of_gt he) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd)

open scoped Classical in
/-- **Dirichlet series of power-free integers.** For $k\ge2$ and $\Re(s)>1$, the Dirichlet
series of the indicator of the $k$-free positive integers converges absolutely to
$\zeta(s)/\zeta(ks)$.

Source: R. J. Mathar, [*Survey of Dirichlet series of multiplicative arithmetic functions*](https://arxiv.org/pdf/1106.4038v2), §3.1, (3.4)–(3.5), p. 7. -/
public theorem LSeriesHasSum_powerFree {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => if n.IsPowerFree k then 1 else 0) s
      (riemannZeta s / riemannZeta (k * s)) := by
  let f (n : ℕ) : ℂ := if n.IsPowerFree k then 1 else 0
  let z := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  have ht (n : ℕ) : LSeries.term f s n = f n * z n := by
    rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs), div_eq_mul_inv]
    simp [z, riemannZetaSummandHom, cpow_neg]
  have hsum : LSeriesSummable f s := LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
    (fun n _ => by dsimp [f]; split_ifs <;> simp) hs
  have hone : (1 : ℕ).IsPowerFree k := by
    simpa using (free_prime_pow hk Nat.prime_two 0).mpr (by omega)
  have hE := EulerProduct.eulerProduct_hasProd (f := LSeries.term f s)
    (show LSeries.term f s 1 = 1 by simp [f, hone])
    (fun {m n} h => by simp only [ht, f, free_mul h hk, map_mul]; split_ifs <;> simp_all)
    (summable_norm_iff.mpr hsum) (LSeries.term_zero _ _)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hks : 1 < ((k : ℂ)*s).re := by simp [Complex.mul_re]; nlinarith
  have H := hE.mul (riemannZeta_eulerProduct_hasProd hks)
  refine LSeriesHasSum_iff.mpr ⟨hsum, (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hks)).mpr ?_⟩
  apply H.unique
  apply (riemannZeta_eulerProduct_hasProd hs).congr_fun
  intro p
  let x := z p
  have hx : ‖x‖ < 1 := by
    change ‖((p : ℕ) : ℂ)^(-s)‖ < 1
    rw [norm_natCast_cpow_of_pos p.prop.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hn : x ≠ 1 := fun he => by simp [he] at hx
  have hn' : x^k ≠ 1 := fun he => by
    have hh := (norm_pow x k) ▸ (pow_lt_one₀ (norm_nonneg x) hx (by omega : k ≠ 0))
    simp [he] at hh
  have hlocal : (∑' e : ℕ, LSeries.term f s ((p : ℕ)^e)) = ∑ e ∈ range k, x^e := by
    rw [tsum_eq_sum (s := range k)]
    · apply sum_congr rfl; intro e he
      simp [ht, f, free_prime_pow hk p.prop e, mem_range.mp he, x]
    · intro e he; simp [ht, f, free_prime_pow hk p.prop e, show ¬e<k by simpa using he]
  simp only [hlocal]
  rw [← mul_neg, cpow_nat_mul]
  change _ * (1-x^k)⁻¹ = (1-x)⁻¹
  have hg := geom_sum_mul x k
  field_simp [sub_ne_zero.mpr hn.symm, sub_ne_zero.mpr hn'.symm]
  linear_combination -hg

/-- **Dirichlet series of the absolute Möbius function.** For $\Re(s)>1$, it converges
absolutely to $\zeta(s)/\zeta(2s)$.

Source: R. J. Mathar, [*Survey of Dirichlet series of multiplicative arithmetic functions*](https://arxiv.org/pdf/1106.4038v2), §3.1, (3.5) and Remark 10, p. 7. -/
public theorem LSeriesHasSum_abs_moebius {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (|ArithmeticFunction.moebius n| : ℤ)) s
      (riemannZeta s / riemannZeta (2 * s)) := by
  simpa only [isPowerFree_two, ArithmeticFunction.abs_moebius, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Nat.cast_ofNat] using LSeriesHasSum_powerFree (by decide : 2 ≤ 2) hs

end Nat
