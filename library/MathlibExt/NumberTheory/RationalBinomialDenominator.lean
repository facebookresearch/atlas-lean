/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

/-!
# Denominators of rational binomial coefficients

Inside the p-adic integers the binomial polynomial is integer-valued. Outside them,
subtracting a nonnegative integer leaves the p-adic norm unchanged, giving an exact norm.

## References

* Keith Conrad, *Binomial coefficients and p-adic limits*, Theorems 1 and 3, pp. 1–2,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/binomialcoeffpadic.pdf>.
-/

namespace MathlibExt.NumberTheory

private lemma den (p : ℕ) [Fact p.Prime] (r : ℚ) : p ∣ r.den ↔ 1 < padicNorm p r := by
  have hp : p.Prime := Fact.out
  have eq : padicNorm p r = padicNorm p r.num / padicNorm p r.den := by
    rw [← padicNorm.div,Rat.num_div_den]
  rw [eq]; by_cases h : p ∣ r.den
  · have hn : ¬(p:ℤ) ∣ r.num := by
      intro hd
      exact hp.not_dvd_one (r.reduced ▸
        Nat.dvd_gcd (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd) h)
    rw [(padicNorm.int_eq_one_iff _).mpr hn,one_lt_div (lt_of_le_of_ne
      (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero (by exact_mod_cast r.den_ne_zero))))]
    simpa using (padicNorm.nat_lt_one_iff (p := p) r.den).symm
  · rw [(padicNorm.nat_eq_one_iff (p := p) _).mpr h,div_one]
    exact iff_of_false h (not_lt.mpr (padicNorm.of_int _))
private lemma good (p : ℕ) [Fact p.Prime] (r : ℚ) (k : ℕ) (hh : ¬p ∣ r.den) :
    padicNorm p (Ring.choose r k) ≤ 1 := by
  let z : ℤ_[p] := ⟨(r:ℚ_[p]),Padic.norm_rat_le_one hh⟩
  have eq : ((Ring.choose r k : ℚ):ℚ_[p]) = (Ring.choose z k:ℤ_[p]) := by
    exact (Ring.map_choose (Rat.castHom ℚ_[p]) r k).trans
      (Ring.map_choose (PadicInt.Coe.ringHom (p := p)) z k).symm
  have H : ‖((Ring.choose z k : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := (Ring.choose z k).property
  rw [← eq,Padic.eq_padicNorm] at H; exact_mod_cast H
private lemma exact_norm (p : ℕ) [Fact p.Prime] (r : ℚ) (hr : 1 < padicNorm p r) (k : ℕ) :
    padicNorm p (Ring.choose r k) = padicNorm p r ^ k / padicNorm p (k.factorial:ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq := Ring.choose_smul_choose r (show k ≤ k+1 by omega)
    simp only [Nat.choose_succ_self_right,nsmul_eq_mul,Nat.add_sub_cancel_left,
      Ring.choose_one_right] at eq
    have nz : (k+1:ℚ) ≠ 0 := by positivity
    have sk : padicNorm p (r-k) = padicNorm p r := by
      have lt : padicNorm p (k:ℚ) < padicNorm p r := (padicNorm.of_nat k).trans_lt hr
      rw [sub_eq_add_neg,padicNorm.add_eq_max_of_ne (by rw [padicNorm.neg]; exact lt.ne'),
        padicNorm.neg,max_eq_left lt.le]
    have h : Ring.choose r (k+1) = Ring.choose r k*(r-k)/(k+1:ℚ) := by
      apply (eq_div_iff nz).mpr; simpa [mul_comm,Nat.choose_succ_self_right] using eq
    rw [h,padicNorm.div,padicNorm.mul,sk,ih,Nat.factorial_succ,Nat.cast_mul,padicNorm.mul,
      pow_succ]; push_cast; ring

/-- **The exact denominator primes of a rational binomial coefficient.**
For a rational number $r$ and $k\ge1$, a prime $p$ divides the reduced denominator of
$\binom{r}{k}$ if and only if it divides the reduced denominator of $r$. At these primes
$|\binom{r}{k}|_p=|r|_p^k/|k!|_p$.

Source: Keith Conrad, *Binomial coefficients and p-adic limits*, Theorems 1 and 3, pp. 1–2,
including the norm computation in the proof of Theorem 3,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/binomialcoeffpadic.pdf>. -/
public theorem rational_binomial_denominator (r : ℚ) (k p : ℕ) (hk : 0 < k) [Fact p.Prime] :
    (p ∣ (Ring.choose r k).den ↔ p ∣ r.den) ∧
      (p ∣ r.den → padicNorm p (Ring.choose r k) =
        padicNorm p r ^ k / padicNorm p (k.factorial:ℚ)) := by
  refine ⟨⟨fun h ↦ by by_contra hn; exact (not_lt.mpr (good p r k hn)) ((den ..).mp h),?_⟩,
    fun h ↦ exact_norm p r ((den ..).mp h) k⟩
  intro h; have big := (den ..).mp h; rw [den,exact_norm p r big]
  have h0 := padicNorm.ne_zero (p := p)
    (by exact_mod_cast k.factorial_ne_zero : (k.factorial:ℚ) ≠ 0)
  apply (one_lt_div (lt_of_le_of_ne (padicNorm.nonneg _) h0.symm)).mpr
  exact (padicNorm.of_nat _).trans_lt (one_lt_pow₀ big hk.ne')

end MathlibExt.NumberTheory
