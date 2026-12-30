/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

open scoped BigOperators

@[expose] public section

namespace MetaMathlibExt

private lemma div_pos_of_dvd {n b : ℕ} (hn : 0 < n) (hb : b ∣ n) : 0 < n / b :=
  Nat.div_pos (Nat.le_of_dvd hn hb) (Nat.pos_of_dvd_of_pos hb hn)

private lemma log_eq_sum_Lambda {R : Type*} [CommRing R]
    (μ Λ : ArithmeticFunction R) (logW : ℕ → R)
    (hLambda : ∀ m, Λ m =
      ∑ d ∈ (Finset.range (m + 1)).filter (fun d => d ∣ m), μ d * logW (m / d))
    (hMu : ∀ m, ∑ d ∈ (Finset.range (m + 1)).filter (fun d => d ∣ m), μ d =
      if m = 1 then 1 else 0)
    (m : ℕ) (hm : 1 ≤ m) :
    logW m = ∑ c ∈ (Finset.range (m + 1)).filter (fun c => c ∣ m), Λ c := by
  -- Only positive arguments of logW occur in the convolution.
  let L : ArithmeticFunction R := ⟨fun k => if k = 0 then 0 else logW k, by simp⟩
  have hL : ∀ k, 0 < k → L k = logW k := fun k hk => ite_eq_right hk.ne'
  have hΛ : Λ = μ * L := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    rw [hLambda, Nat.filter_dvd_eq_divisors hk, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d e => μ d * L e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hL _ (div_pos_of_dvd (Nat.pos_of_ne_zero hk) (Nat.dvd_of_mem_divisors hd))]
  have hμ : (ArithmeticFunction.zeta : ArithmeticFunction R) * μ = 1 := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    rw [ArithmeticFunction.coe_zeta_mul_apply, ← Nat.filter_dvd_eq_divisors hk,
      hMu, ArithmeticFunction.one_apply]
  rw [Nat.filter_dvd_eq_divisors (Nat.ne_of_gt hm), ← ArithmeticFunction.coe_zeta_mul_apply,
    hΛ, ← mul_assoc, hμ, one_mul, hL m hm]

private lemma mem_divisor_pair {n b c : ℕ} (hn : 0 < n) :
    b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n) ∧
      c ∈ (Finset.range (n / b + 1)).filter (fun c => c ∣ n / b) ↔ b * c ∣ n := by
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨fun h => (Nat.dvd_div_iff_mul_dvd h.1.2).mp h.2.2, fun h => ?_⟩
  have hb := dvd_trans (dvd_mul_right b c) h
  have hc := (Nat.dvd_div_iff_mul_dvd hb).mpr h
  exact ⟨⟨Nat.le_of_dvd hn hb, hb⟩, Nat.le_of_dvd (div_pos_of_dvd hn hb) hc, hc⟩

private lemma filter_div_eq {b n : ℕ} (hn : 0 < n) (hb : b ∣ n)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (n / b + 1)).filter (fun c => c ∣ n / b)).filter P
    = (Finset.range (n + 1)).filter (fun c => P c ∧ b * c ∣ n) := by
  ext c
  have hb' : b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n) := by
    simp [hb, Nat.le_of_dvd hn hb]
  rw [Finset.mem_filter, Finset.mem_filter (p := fun c => P c ∧ b * c ∣ n),
    ← mem_divisor_pair hn, and_iff_right hb']
  refine ⟨fun ⟨hc, hP⟩ => ⟨?_, hP, hc⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
  exact Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self n b)) (Finset.mem_filter.mp hc).1

private lemma double_swap {R : Type*} [CommRing R] (μ Λ : ArithmeticFunction R)
    (n V : ℕ) (hn1 : 1 ≤ n) :
    (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n),
      ∑ c ∈ ((Finset.range (n / b + 1)).filter (fun c => c ∣ n / b)).filter
        (fun c => c ≤ V),
        μ b * Λ c)
    = ∑ c ∈ ((Finset.range (n + 1)).filter (fun b => b ∣ n)).filter
        (fun c => c ≤ V),
      ∑ b ∈ (Finset.range (n / c + 1)).filter (fun b => b ∣ n / c),
        μ b * Λ c := by
  refine Finset.sum_comm' fun b c => ?_
  rw [Finset.mem_filter (p := fun c => c ≤ V), Finset.mem_filter (p := fun c => c ≤ V),
    ← and_assoc, ← and_assoc, mem_divisor_pair hn1, and_comm (a := b ∈ _),
    mem_divisor_pair hn1, mul_comm b c]

private lemma sum_dvd_cutoff {R : Type*} [AddCommMonoid R] (n U : ℕ) (f : ℕ → R) :
    (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n), f b) =
      (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ b ≤ U), f b) +
      (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ U < b), f b) := by
  simpa only [Finset.filter_filter, not_le] using
    (Finset.sum_filter_add_sum_filter_not ((Finset.range (n + 1)).filter (fun b => b ∣ n))
      (fun b => b ≤ U) f).symm

/-- **Vaughan's identity in a commutative ring.** Let $R$ be a commutative ring, let $\mu$ and
$\Lambda$ be arithmetic functions with values in $R$ (so $\mu(0) = \Lambda(0) = 0$), and let
$L : \mathbb{N} \to R$ be any function. Suppose that for every natural number $m$,
$\sum_{d \mid m} \mu(d)$ is $1$ if $m = 1$ and $0$ otherwise, and
$\Lambda(m) = \sum_{d \mid m} \mu(d) \, L(m/d)$, where both sums run over the $d$ with
$0 \le d \le m$ and $d \mid m$. Then for all natural numbers $U$, $V$ and $n$ with $V < n$,

$$\Lambda(n) = \sum_{b \mid n,\ b \le U} \mu(b) \, L(n/b) -
\sum_{b \mid n,\ b \le U} \ \sum_{c \le V,\ bc \mid n} \mu(b) \, \Lambda(c) +
\sum_{b \mid n,\ b > U} \ \sum_{c > V,\ bc \mid n} \mu(b) \, \Lambda(c),$$

where $b$ and $c$ range over $0, 1, \dots, n$.

When $R = \mathbb{R}$, $\mu$ is the Möbius function, $L = \log$ and $\Lambda$ is the von Mangoldt
function, the hypotheses hold and this is the classical Vaughan identity. -/
theorem vaughan_identity_general {R : Type*} [CommRing R]
    (μ Λ : ArithmeticFunction R) (logW : ℕ → R)
    (U V n : ℕ) (hn : V < n)
    (hLambda : ∀ m, Λ m =
      ∑ d ∈ (Finset.range (m + 1)).filter (fun d => d ∣ m), μ d * logW (m / d))
    (hMu : ∀ m, ∑ d ∈ (Finset.range (m + 1)).filter (fun d => d ∣ m), μ d =
      if m = 1 then 1 else 0) :
    Λ n = (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ b ≤ U),
        μ b * logW (n / b))
      - (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ b ≤ U),
          ∑ c ∈ (Finset.range (n + 1)).filter (fun c => c ≤ V ∧ b * c ∣ n),
            μ b * Λ c)
      + (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ U < b),
          ∑ c ∈ (Finset.range (n + 1)).filter (fun c => V < c ∧ b * c ∣ n),
            μ b * Λ c) := by
  have hn1 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have h1 := (hLambda n).trans (sum_dvd_cutoff n U (fun b => μ b * logW (n / b)))
  have h2 : (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ U < b),
          μ b * logW (n / b))
      = (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ U < b),
          ∑ c ∈ (Finset.range (n + 1)).filter (fun c => c ≤ V ∧ b * c ∣ n),
            μ b * Λ c)
      + (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ U < b),
          ∑ c ∈ (Finset.range (n + 1)).filter (fun c => V < c ∧ b * c ∣ n),
            μ b * Λ c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbn := (Finset.mem_filter.mp hb).2.1
    rw [log_eq_sum_Lambda μ Λ logW hLambda hMu _ (div_pos_of_dvd hn1 hbn),
      Finset.mul_sum, ← filter_div_eq hn1 hbn (fun c => c ≤ V),
      ← filter_div_eq hn1 hbn (fun c => V < c), Finset.filter_filter, Finset.filter_filter]
    exact sum_dvd_cutoff (n / b) V (fun c => μ b * Λ c)
  -- Combine both ranges of b before changing the inner divisor set.
  have hcancel : (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n),
          ∑ c ∈ (Finset.range (n + 1)).filter (fun c => c ≤ V ∧ b * c ∣ n),
            μ b * Λ c) = 0 := by
    refine Eq.trans ?_ ((double_swap μ Λ n V hn1).trans ?_)
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [filter_div_eq hn1 (Finset.mem_filter.mp hb).2 (fun c => c ≤ V)]
    · refine Finset.sum_eq_zero fun c hc => ?_
      obtain ⟨hcD, hcV⟩ := Finset.mem_filter.mp hc
      have hcn := (lt_of_le_of_lt hcV hn).ne
      have hnc : n / c ≠ 1 := fun h =>
        hcn (Nat.eq_of_dvd_of_div_eq_one (Finset.mem_filter.mp hcD).2 h)
      rw [← Finset.sum_mul, hMu, ite_eq_right hnc, zero_mul]
  rw [sum_dvd_cutoff n U] at hcancel
  rw [h1, h2, eq_neg_of_add_eq_zero_right hcancel, ← add_assoc, sub_eq_add_neg]

set_option linter.unusedVariables false in
/-- **Vaughan's identity.** Let $R$ be a commutative ring, let $\mu$ and $\Lambda$ be arithmetic
functions with values in $R$ (so $\mu(0) = \Lambda(0) = 0$), and let $L : \mathbb{N} \to R$ be
any function. Suppose that for every natural number $m$, $\sum_{d \mid m} \mu(d)$ is $1$ if
$m = 1$ and $0$ otherwise, and $\Lambda(m) = \sum_{d \mid m} \mu(d) \, L(m/d)$, where both sums
run over the $d$ with $0 \le d \le m$ and $d \mid m$. Then for all natural numbers $U \ge 1$,
$V \ge 1$ and $n > V$,

$$\Lambda(n) = \sum_{b \mid n,\ b \le U} \mu(b) \, L(n/b) -
\sum_{b \mid n,\ b \le U} \ \sum_{c \le V,\ bc \mid n} \mu(b) \, \Lambda(c) +
\sum_{b \mid n,\ b > U} \ \sum_{c > V,\ bc \mid n} \mu(b) \, \Lambda(c),$$

where $b$ and $c$ range over $0, 1, \dots, n$.

When $R = \mathbb{R}$, $\mu$ is the Möbius function, $L = \log$ and $\Lambda$ is the von Mangoldt
function, the hypotheses hold and this is the classical Vaughan identity.

Source: https://en.wikipedia.org/wiki/Vaughan%27s_identity
It follows from `vaughan_identity_general`; the hypotheses `hU` and `hV` are unused and keep the
source's shape.
Proves `Wanted` entry `vaughan_identity`.
-/
theorem vaughan_identity {R : Type*} [CommRing R]
    (μ Λ : ArithmeticFunction R) (logW : ℕ → R)
    (U V n : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (hn : V < n)
    (hLambda : ∀ m, Λ m =
      ∑ d ∈ (Finset.range (m + 1)).filter (fun d => d ∣ m), μ d * logW (m / d))
    (hMu : ∀ m, ∑ d ∈ (Finset.range (m + 1)).filter (fun d => d ∣ m), μ d =
      if m = 1 then 1 else 0) :
    Λ n = (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ b ≤ U),
        μ b * logW (n / b))
      - (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ b ≤ U),
          ∑ c ∈ (Finset.range (n + 1)).filter (fun c => c ≤ V ∧ b * c ∣ n),
            μ b * Λ c)
      + (∑ b ∈ (Finset.range (n + 1)).filter (fun b => b ∣ n ∧ U < b),
          ∑ c ∈ (Finset.range (n + 1)).filter (fun c => V < c ∧ b * c ∣ n),
            μ b * Λ c) := by
  exact vaughan_identity_general μ Λ logW U V n hn hLambda hMu

end MetaMathlibExt

end
