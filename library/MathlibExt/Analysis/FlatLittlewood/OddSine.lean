/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FlatLittlewood.Defs
import MathlibExt.Analysis.FlatLittlewood.OddSine.KernelSum
import MathlibExt.Analysis.FlatLittlewood.OddSine.Taylor
import MathlibExt.Analysis.FlatLittlewood.OddSine.Coloring

/-!
# Flat Littlewood polynomials: the odd sine polynomial

The odd sine part of the theorem of Balister, Bollobás, Morris, Sahasrabudhe and Tiba
(*Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020), Theorem 2.4 and Section 5),
in the form `exists_odd_sine_part`: for every bad family of at most $\gamma n$ intervals some
signs on the odd frequencies give a sine polynomial that is $O(\sqrt n)$ everywhere and at least
$7\sqrt n$ in absolute value on the family.

The proof signs the intervals (`exists_signs_small`), forms the target coefficients
$\hat\varepsilon_j$, rounds them to signs (`exists_sign_close`) and compares the target sine
polynomial with the kernel sum (`abs_kernelSum_le`, `le_abs_kernelSum`). Bounds on
$[0, \pi/2]$ extend to all of $\mathbb R$ by the symmetries of odd sine polynomials.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Real Finset

/-- **Symmetry reduction for odd sine polynomials.** If
$|\sum_{k \text{ odd},\, k < 2n} c_k \sin(k\theta)| \le X$ for $\theta \in [0, \pi/2]$, then
the same bound holds for every real $\theta$. -/
private theorem abs_oddSine_le_of_Icc (n : ℕ) (c : ℕ → ℝ) {X : ℝ}
    (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ π / 2 → |∑ k ∈ oddRange n, c k * sin (k * θ)| ≤ X) (θ : ℝ) :
    |∑ k ∈ oddRange n, c k * sin (k * θ)| ≤ X := by
  set f : ℝ → ℝ := fun θ => ∑ k ∈ oddRange n, c k * sin (k * θ) with hf
  change |f θ| ≤ X
  have hper : ∀ (φ : ℝ) (z : ℤ), f (φ + z * (2 * π)) = f φ := fun φ z => by
    simp only [hf]
    refine sum_congr rfl fun k _ => ?_
    rw [show (k : ℝ) * (φ + z * (2 * π)) = k * φ + ((k * z : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, sin_add_int_mul_two_pi]
  have hneg : ∀ φ, f (-φ) = -f φ := fun φ => by
    simp only [hf, mul_neg, sin_neg, sum_neg_distrib]
  have hpi : ∀ φ, f (π - φ) = f φ := fun φ => by
    simp only [hf]
    refine sum_congr rfl fun k hk => ?_
    have hodd : Odd k := (mem_filter.mp hk).2
    rw [mul_sub, sin_nat_mul_pi_sub, hodd.neg_one_pow]
    ring
  have h0pi : ∀ φ, 0 ≤ φ → φ ≤ π → |f φ| ≤ X := fun φ h0 h1 => by
    rcases le_or_gt φ (π / 2) with h2 | h2
    · exact h φ h0 h2
    · rw [← hpi φ]; exact h (π - φ) (by linarith) (by linarith)
  have hmem := toIcoMod_mem_Ico two_pi_pos (-π) θ
  have hθ : f θ = f (toIcoMod two_pi_pos (-π) θ) := by
    conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul two_pi_pos (-π) θ, zsmul_eq_mul]
    exact hper _ _
  rw [hθ]
  rcases le_or_gt 0 (toIcoMod two_pi_pos (-π) θ) with h1 | h1
  · exact h0pi _ h1 (by linarith [hmem.2])
  · rw [show toIcoMod two_pi_pos (-π) θ = -(-toIcoMod two_pi_pos (-π) θ) by ring, hneg,
      abs_neg]
    exact h0pi _ (by linarith) (by linarith [hmem.1])

private theorem target_eq (n : ℕ) (F : BadFamily n) (K : ℝ) (α : Fin F.N → ℝ) (θ : ℝ) :
    K * √n * kernelSum F α θ = ∑ j : Fin n, (4 * K * √n * ∑ i, α i *
      ∫ t in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n), sin ((2 * (j : ℝ) + 1) * t)) *
        sin ((2 * (j : ℝ) + 1) * θ) := by
  have hint : ∀ i : Fin F.N,
      ∫ t in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n),
        (oddKernel n (t - θ) - oddKernel n (t + θ)) =
      4 * ∑ j : Fin n, sin ((2 * (j : ℝ) + 1) * θ) *
        ∫ t in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n), sin ((2 * (j : ℝ) + 1) * t) :=
    fun i => by
    simp_rw [← four_sum_sin_mul_sin]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun k _ => by apply Continuous.intervalIntegrable; fun_prop)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [sum_oddRange, ← Fin.sum_univ_eq_sum_range
      (fun j => sin (((2 * j + 1 : ℕ) : ℝ) * θ) *
        ∫ t in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n), sin (((2 * j + 1 : ℕ) : ℝ) * t))]
    push_cast
    rfl
  rw [kernelSum, sum_congr rfl fun i _ => by rw [hint i]]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- **Odd sine part (a form of Balister et al., Theorem 2.4; the bad-family form with the lower
bound $7\sqrt n$ is derived here).** There are $\gamma > 0$, $n_0$ and $\Delta$ such that for every
$n \ge n_0$ and every bad family (intervals $[a_i\pi/n, b_i\pi/n]$, $i < N$, with natural numbers
$100 \le a_i < b_i \le a_i + 6$, $2b_i + 200 \le n$ and $b_i + 1 \le a_j$ for $i < j$) of at most
$\gamma n$ intervals there are signs $e_k = \pm 1$ on the odd $k < 2n$ whose sine polynomial
$s(\theta) = \sum_k e_k \sin k\theta$ satisfies $|s| \le \Delta\sqrt n$ everywhere and
$|s(\theta)| \ge 7\sqrt n$ for every $\theta \in [0, \pi/2]$ in the family. -/
theorem exists_odd_sine_part :
    ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∃ Δ : ℝ, ∀ n ≥ n₀, ∀ F : BadFamily n, (F.N : ℝ) ≤ γ * n →
      ∃ e : ℕ → ℤ, (∀ k ∈ oddRange n, e k = 1 ∨ e k = -1) ∧
        (∀ θ : ℝ, |∑ k ∈ oddRange n, (e k : ℝ) * sin (k * θ)| ≤ Δ * √n) ∧
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ π / 2 → F.Mem θ →
          7 * √n ≤ |∑ k ∈ oddRange n, (e k : ℝ) * sin (k * θ)|) := by
  obtain ⟨E, hE0, hE⟩ := exists_sign_close
  set K : ℝ := 20 * (E + 7) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨γ, hγ0, hγ1, hαex⟩ := exists_signs_small (K := K)
  refine ⟨γ, hγ0, 1, 80 * K + E, fun n _hn F hN => ?_⟩
  have hN' : (F.N : ℝ) ≤ n / 1000 := by
    have := mul_le_mul_of_nonneg_right hγ1 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  obtain ⟨α, hα1, hαb⟩ := hαex n F hN
  set x₀ : Fin n → ℝ := fun j => 4 * K * √n * ∑ i, α i *
    ∫ t in ((F.a i : ℝ) * π / n)..((F.b i : ℝ) * π / n), sin ((2 * (j : ℝ) + 1) * t)
    with hx₀def
  obtain ⟨x, hx, hxb⟩ := hE n x₀ hαb
  let e : ℕ → ℤ := fun k => if h : k / 2 < n then (if x ⟨k / 2, h⟩ = 1 then 1 else -1) else 1
  have he : ∀ j : Fin n, ((e (2 * j + 1) : ℤ) : ℝ) = x j := fun j => by
    have h : (2 * (j : ℕ) + 1) / 2 < n := by omega
    have hfin : (⟨(2 * (j : ℕ) + 1) / 2, h⟩ : Fin n) = j := Fin.ext (by simp only; omega)
    simp only [e, h, ↓reduceDIte, hfin]
    rcases hx j with hj | hj <;> norm_num [hj]
  have hs : ∀ θ, ∑ k ∈ oddRange n, (e k : ℝ) * sin (k * θ) =
      ∑ j : Fin n, (x j - x₀ j) * sin ((2 * (j : ℝ) + 1) * θ) + K * √n * kernelSum F α θ :=
    fun θ => by
    rw [target_eq, ← sum_add_distrib, sum_oddRange, Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [he j]
    simp only [hx₀def]
    push_cast
    ring
  have hα' : ∀ i, |α i| ≤ 1 := fun i => by rcases hα1 i with h | h <;> simp [h]
  have hsqrt : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  refine ⟨e, fun k hk => ?_, ?_, ?_⟩
  · simp only [e]
    split_ifs <;> simp
  · apply abs_oddSine_le_of_Icc n (fun k => (e k : ℝ))
    intro θ h0 h1
    rw [hs θ]
    have hG := abs_kernelSum_le F hN' α hα' (θ₀ := θ)
    calc _ ≤ |∑ j : Fin n, (x j - x₀ j) * sin ((2 * (j : ℝ) + 1) * θ)| +
          |K * √n * kernelSum F α θ| := abs_add_le _ _
      _ ≤ E * √n + K * √n * 80 := by
          rw [abs_mul, abs_mul, abs_of_pos hK0, abs_of_nonneg hsqrt]
          exact add_le_add (hxb θ h0 h1) (mul_le_mul_of_nonneg_left hG (by positivity))
      _ = (80 * K + E) * √n := by ring
  · intro θ h0 h1 hmem
    rw [hs θ]
    have hG := le_abs_kernelSum F hN' α hα1 hmem
    have hT := hxb θ h0 h1
    have hKG : K * √n * (1 / 20) ≤ |K * √n * kernelSum F α θ| := by
      rw [abs_mul, abs_mul, abs_of_pos hK0, abs_of_nonneg hsqrt]
      exact mul_le_mul_of_nonneg_left hG (by positivity)
    have htri : |K * √n * kernelSum F α θ| ≤
        |∑ j : Fin n, (x j - x₀ j) * sin ((2 * (j : ℝ) + 1) * θ) +
          K * √n * kernelSum F α θ| +
        |∑ j : Fin n, (x j - x₀ j) * sin ((2 * (j : ℝ) + 1) * θ)| := by
      have := abs_add_le (∑ j : Fin n, (x j - x₀ j) * sin ((2 * (j : ℝ) + 1) * θ) +
          K * √n * kernelSum F α θ) (-∑ j : Fin n, (x j - x₀ j) * sin ((2 * (j : ℝ) + 1) * θ))
      rw [abs_neg, add_neg_cancel_comm] at this
      exact this
    have hK20 : K * (1 / 20) = E + 7 := by rw [hK]; ring
    nlinarith

end MathlibExt.Analysis.FlatLittlewood
