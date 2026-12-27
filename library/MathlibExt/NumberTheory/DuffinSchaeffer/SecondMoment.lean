/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.PairMeasureBound

/-!
# The second moment bound

We deduce the second moment bound of D. Koukoulopoulos and J. Maynard (*On the
Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), 251–307, Proposition 5.4), stated as
`SecondMomentBound`, from Theorem 1.7 of M. Hauke-Treuer, S. Vazquez and A. Walker (*Proving the
Duffin–Schaeffer conjecture without GCD graphs*, arXiv:2404.15123v2), stated as
`SecondMoment.PairMeasureBound`, following their proof of Proposition 1.8: apply Theorem 1.7 to
$\tilde\psi = \psi/t$ on $[X, Y]$ with $C = 10$.

## Main results

* `secondMomentBound_of_nonneg`: the second moment bound for every $\psi \ge 0$.
* `secondMomentBound`: Koukoulopoulos–Maynard's form (`SecondMomentBound`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Finset Real SecondMoment

/-- $P_{\psi,\theta} \le 2p_0$, since there are at most $p_0$ primes up to $p_0$. -/
private lemma boundExponent_le_two_mul (p0 : ℕ) (V W : Finset ℕ) :
    boundExponent p0 V W ≤ 2 * p0 := by
  unfold boundExponent
  have : ((primesOf V W).filter (· ≤ p0)).card ≤ p0 := by
    calc ((primesOf V W).filter (· ≤ p0)).card ≤ (Finset.Icc 1 p0).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hp, hle⟩ := hp
          obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hp
          exact Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors ha).one_lt.le, hle⟩
      _ = p0 := by simp
  omega

/-- **Theorem 1.7 implies the second moment bound for nonnegative $\psi$** (M. Hauke-Treuer,
S. Vazquez and A. Walker, arXiv:2404.15123v2, proof of Proposition 1.8). If
`SecondMoment.PairMeasureBound` holds, there is a constant $K$ such that, for every
$\psi : \mathbb{N} \to [0, \infty)$, all integers $1 \le X \le Y$ with
$\sum_{X \le q \le Y} \psi(q)\varphi(q)/q \le 2$ and every real $t \ge 1$, the sum of
$\frac{\varphi(v)\psi(v)}{v}\cdot\frac{\varphi(w)\psi(w)}{w}$ over the pairs
$(v, w) \in [X, Y]^2$ with $\gcd(v, w) \ge M(v, w)/t$ and $L_t(v, w) \ge 10$ is at most $K/t$. -/
private theorem secondMomentBound_of_nonneg_of_pairMeasureBound (h : PairMeasureBound) :
    ∃ K : ℝ, ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q) →
      ∀ X Y : ℕ, 1 ≤ X → X ≤ Y →
        ∑ q ∈ Finset.Icc X Y, ψ q * Nat.totient q / q ≤ 2 →
        ∀ t : ℝ, 1 ≤ t →
          ∑ v ∈ Finset.Icc X Y, ∑ w ∈ Finset.Icc X Y,
            (if overlapM ψ v w / t ≤ Nat.gcd v w ∧ 10 ≤ primeSumL t v w then
              (Nat.totient v * ψ v / v) * (Nat.totient w * ψ w / w) else 0) ≤ K / t := by
  obtain ⟨p0, hp0⟩ := h
  refine ⟨4 * 1000 ^ (2 * p0), ?_⟩
  intro ψ hψ X Y hX hXY hS2 t ht
  have ht0 : 0 < t := by linarith
  set ψt : ℕ → ℝ := fun q ↦ ψ q / t with hψt
  set V := Finset.Icc X Y with hV
  set E := (V ×ˢ V).filter
    (fun e : ℕ × ℕ ↦ overlapM ψ e.1 e.2 / t ≤ Nat.gcd e.1 e.2 ∧ 10 ≤ primeSumL t e.1 e.2)
    with hE
  have h0V : 0 ∉ V := by
    intro h0
    rw [hV, Finset.mem_Icc] at h0
    omega
  have hψt0 : ∀ n, 0 ≤ ψt n := fun n ↦ div_nonneg (hψ n) ht0.le
  have hadm : Admissible ψt ψt V V t 10 E := by
    refine ⟨hψt0, hψt0, h0V, h0V, ht, Finset.filter_subset _ _, ?_, ?_⟩
    · intro e he
      rw [hE, Finset.mem_filter] at he
      have hmax : max ((e.2 : ℝ) * ψt e.1) ((e.1 : ℝ) * ψt e.2) = overlapM ψ e.1 e.2 / t := by
        simp only [hψt, overlapM, mul_div_assoc']
        exact max_div_div_right ht0.le _ _
      unfold dGcd
      rw [hmax]
      exact div_le_one_of_le₀ he.2.1 (Nat.cast_nonneg _)
    · intro e he
      rw [hE, Finset.mem_filter] at he
      exact he.2.2
  have hb := hp0 ψt ψt V V t 10 E hadm
  unfold BoundHolds at hb
  -- the weight of `V` for `ψt`
  set S := ∑ q ∈ Finset.Icc X Y, ψ q * Nat.totient q / q with hS
  set a := measV ψt V with ha
  have ha_eq : a = S / t := by
    rw [ha, measV, hS, hV, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [phiWeight, hψt]
    ring
  have ha0 : 0 ≤ a := by
    rw [ha_eq]
    exact div_nonneg (Finset.sum_nonneg fun q _ ↦ by have := hψ q; positivity) ht0.le
  have ha2 : a ≤ 2 / t := by rw [ha_eq]; exact div_le_div_of_nonneg_right hS2 ht0.le
  -- `a * a * exp (-(10 t)) = (a * exp (-(5 t)))^2 ≤ 1`
  set x := a * exp (-(5 * t)) with hx
  have hx0 : 0 ≤ x := mul_nonneg ha0 (exp_pos _).le
  have hx1 : x ≤ 1 := by
    have h5 : 5 * t + 1 ≤ exp (5 * t) := add_one_le_exp _
    have hxe : x = a / exp (5 * t) := by rw [hx, exp_neg, div_eq_mul_inv]
    rw [hxe, div_le_one (exp_pos _)]
    calc a ≤ 2 / t := ha2
      _ ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
      _ ≤ exp (5 * t) := by linarith
  have hz : a * a * exp (-(10 * t)) = x ^ 2 := by
    have : exp (-(10 * t)) = exp (-(5 * t)) * exp (-(5 * t)) := by
      rw [← exp_add]; ring_nf
    rw [this, hx]; ring
  have hpow : (a * a * exp (-(10 * t))) ^ (3 / 4 : ℝ) ≤ x := by
    rw [hz]
    calc (x ^ 2) ^ (3 / 4 : ℝ) ≤ (x ^ 2) ^ (1 / 2 : ℝ) :=
          rpow_le_rpow_of_exponent_ge' (by positivity) (pow_le_one₀ hx0 hx1) (by norm_num)
            (by norm_num)
      _ = x := by rw [← sqrt_eq_rpow, sqrt_sq hx0]
  -- the bound on `measE`
  have hB : (1000 : ℝ) ^ boundExponent p0 V V ≤ 1000 ^ (2 * p0) :=
    pow_le_pow_right₀ (by norm_num) (boundExponent_le_two_mul p0 V V)
  have hmeas : measE ψt ψt E ≤ 1000 ^ (2 * p0) * x := by
    calc measE ψt ψt E ≤ 1000 ^ boundExponent p0 V V * (a * a * exp (-(10 * t))) ^ (3 / 4 : ℝ) := hb
      _ ≤ 1000 ^ (2 * p0) * x :=
          mul_le_mul hB hpow (by positivity) (by positivity)
  -- the target sum is `t ^ 2 * measE ψt ψt E`
  have htarget : ∑ v ∈ Finset.Icc X Y, ∑ w ∈ Finset.Icc X Y,
      (if overlapM ψ v w / t ≤ Nat.gcd v w ∧ 10 ≤ primeSumL t v w then
        (Nat.totient v * ψ v / v) * (Nat.totient w * ψ w / w) else 0) =
      t ^ 2 * measE ψt ψt E := by
    rw [← hV, ← Finset.sum_product' (f := fun v w ↦
      if overlapM ψ v w / t ≤ Nat.gcd v w ∧ 10 ≤ primeSumL t v w then
        (Nat.totient v * ψ v / v) * (Nat.totient w * ψ w / w) else 0)]
    rw [← Finset.sum_filter, measE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [phiWeight, hψt]
    field_simp
  rw [htarget]
  -- conclude: `t ^ 2 * (1000 ^ (2 p0) * x) ≤ 4 * 1000 ^ (2 p0) / t`
  have hxle : x ≤ 2 / t * exp (-(5 * t)) := by
    rw [hx]; exact mul_le_mul_of_nonneg_right ha2 (exp_pos _).le
  have hkey : t ^ 2 * (2 / t * exp (-(5 * t))) ≤ 4 / t := by
    have het : t ≤ exp t := by linarith [add_one_le_exp t]
    have hsq : t ^ 2 ≤ exp (2 * t) := by
      rw [show 2 * t = t + t by ring, exp_add, sq]
      exact mul_le_mul het het ht0.le (exp_pos _).le
    have h25 : exp (2 * t) ≤ 2 * exp (5 * t) := by
      have : exp (2 * t) ≤ exp (5 * t) := exp_le_exp.2 (by linarith)
      linarith [exp_pos (5 * t)]
    have hE5 := exp_pos (5 * t)
    have heq : t ^ 2 * (2 / t * exp (-(5 * t))) = 2 * t ^ 2 / exp (5 * t) / t := by
      rw [exp_neg]
      field_simp
    rw [heq]
    apply div_le_div_of_nonneg_right _ ht0.le
    rw [div_le_iff₀ hE5]
    linarith
  have h1000 : (0 : ℝ) ≤ 1000 ^ (2 * p0) := by positivity
  calc t ^ 2 * measE ψt ψt E ≤ t ^ 2 * (1000 ^ (2 * p0) * x) :=
        mul_le_mul_of_nonneg_left hmeas (by positivity)
    _ ≤ t ^ 2 * (1000 ^ (2 * p0) * (2 / t * exp (-(5 * t)))) := by
        gcongr
    _ = 1000 ^ (2 * p0) * (t ^ 2 * (2 / t * exp (-(5 * t)))) := by ring
    _ ≤ 1000 ^ (2 * p0) * (4 / t) := mul_le_mul_of_nonneg_left hkey h1000
    _ = 4 * 1000 ^ (2 * p0) / t := by ring

/-- **The second moment bound for nonnegative $\psi$** (M. Hauke-Treuer, S. Vazquez and
A. Walker, *Proving the Duffin–Schaeffer conjecture without GCD graphs*, arXiv:2404.15123v2,
Proposition 1.8, via their Theorem 1.7). There is an absolute constant $K$ such that, for every
$\psi : \mathbb{N} \to [0, \infty)$, all integers $1 \le X \le Y$ with
$\sum_{X \le q \le Y} \psi(q)\varphi(q)/q \le 2$ and every real $t \ge 1$, the sum of
$\frac{\varphi(v)\psi(v)}{v}\cdot\frac{\varphi(w)\psi(w)}{w}$ over the pairs
$(v, w) \in [X, Y]^2$ with $\gcd(v, w) \ge M(v, w)/t$ and $L_t(v, w) \ge 10$ is at most $K/t$.
Unlike `SecondMomentBound`, it assumes neither $\psi \le 1/2$ nor
$\sum_{X \le q \le Y} \psi(q)\varphi(q)/q \ge 1$. -/
theorem secondMomentBound_of_nonneg :
    ∃ K : ℝ, ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q) →
      ∀ X Y : ℕ, 1 ≤ X → X ≤ Y →
        ∑ q ∈ Finset.Icc X Y, ψ q * Nat.totient q / q ≤ 2 →
        ∀ t : ℝ, 1 ≤ t →
          ∑ v ∈ Finset.Icc X Y, ∑ w ∈ Finset.Icc X Y,
            (if overlapM ψ v w / t ≤ Nat.gcd v w ∧ 10 ≤ primeSumL t v w then
              (Nat.totient v * ψ v / v) * (Nat.totient w * ψ w / w) else 0) ≤ K / t :=
  secondMomentBound_of_nonneg_of_pairMeasureBound SecondMoment.pairMeasureBound

/-- **The second moment bound** (D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer
conjecture*, Ann. of Math. 192 (2020), Proposition 5.4), a special case of
`secondMomentBound_of_nonneg`. There is an absolute constant $K$ such that, for every
$\psi : \mathbb{N} \to [0, 1/2]$, all integers $1 \le X \le Y$ with
$1 \le \sum_{X \le q \le Y} \psi(q)\varphi(q)/q \le 2$ and every real $t \ge 1$, the sum of
$\frac{\varphi(v)\psi(v)}{v}\cdot\frac{\varphi(w)\psi(w)}{w}$ over the pairs
$(v, w) \in [X, Y]^2$ with $\gcd(v, w) \ge M(v, w)/t$ and $L_t(v, w) \ge 10$ is at most $K/t$. -/
theorem secondMomentBound : SecondMomentBound := by
  obtain ⟨K, hK⟩ := secondMomentBound_of_nonneg
  exact ⟨K, fun ψ hψ X Y hX hXY _ hS2 t ht ↦ hK ψ (fun q ↦ (hψ q).1) X Y hX hXY hS2 t ht⟩

end MathlibExt.NumberTheory.DuffinSchaeffer
