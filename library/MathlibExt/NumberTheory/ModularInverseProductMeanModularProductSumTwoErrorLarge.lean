/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Large errors in modular product sums

This module defines the modular product sum and proves that, for every sufficiently large
odd modulus n, some residue m coprime to n gives an error of size at least a constant times
n^{3/2} φ(n). The proof uses the energy of a convolution on the group of units.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 4.
-/

namespace MetaMathlibExt

@[expose] public section

open Complex Finset

/-- **The modular product sum $S_k(n, m)$.** For natural numbers $k$, $n$ and $m$, the modular
product sum $S_k(n, m)$ is the natural number
$$S_k(n, m) = \sum a_1 a_2 \cdots a_k,$$
the sum running over all $k$-tuples $(a_1, \dots, a_k) \in \{1, \dots, n\}^k$ such that every
$a_j$ is coprime to $n$ and $a_1 a_2 \cdots a_k \equiv m \pmod n$. For $k = 2$ and $m = 1$, the sum
runs over the admissible pairs $(a,b)$ with $ab \equiv 1 \pmod n$, with summand $ab$.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, equation (2). -/
public def modularProductSum (k n m : ℕ) : ℕ :=
  ∑ a ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 n) with
      (∀ j, Nat.Coprime (a j) n) ∧ (∏ j, a j) ≡ m [MOD n],
    ∏ j, a j

private lemma convolution_energy (G : Type*) [CommGroup G] [Fintype G] (f : G → ℝ) :
    (∑ a, f a ^ 2) ^ 2 ≤ ∑ m, (∑ a, f a * f (m * a⁻¹)) ^ 2 := by
  classical
  have reindex (a b : G) :
      (∑ m, (f a * f (m * a⁻¹)) * (f b * f (m * b⁻¹))) =
        ∑ x, f a * f x * f b * f (a * x * b⁻¹) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun m => (f a * f (m * a⁻¹)) * (f b * f (m * b⁻¹)))]
    change (∑ x, (f a * f ((a * x) * a⁻¹)) * (f b * f ((a * x) * b⁻¹))) = _
    congr 1
    ext x
    rw [mul_right_comm a x a⁻¹, mul_inv_cancel, one_mul]
    ring
  have reindex₂ (b : G) :
      (∑ a, ∑ x, f a * f x * f b * f (a * x * b⁻¹)) =
        ∑ t, ∑ x, f (t * b) * f x * f b * f (t * x) := by
    rw [← Equiv.sum_comp (Equiv.mulRight b) (fun a => ∑ x, f a * f x * f b * f (a * x * b⁻¹))]
    change (∑ t, ∑ x, f (t * b) * f x * f b * f (t * b * x * b⁻¹)) = _
    congr 1
    ext t
    apply sum_congr rfl
    intro x _
    rw [mul_right_comm (t * b) x b⁻¹, mul_assoc t b b⁻¹, mul_inv_cancel, mul_one]
  have energy :
      (∑ m, (∑ a, f a * f (m * a⁻¹)) ^ 2) =
        ∑ t, (∑ b, f b * f (t * b)) ^ 2 := by
    simp_rw [pow_two, Finset.sum_mul_sum]
    calc
      (∑ m, ∑ a, ∑ b, (f a * f (m * a⁻¹)) * (f b * f (m * b⁻¹))) =
          ∑ a, ∑ b, ∑ m, (f a * f (m * a⁻¹)) * (f b * f (m * b⁻¹)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        exact sum_comm
      _ = ∑ a, ∑ b, ∑ x, f a * f x * f b * f (a * x * b⁻¹) := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        exact reindex a b
      _ = ∑ b, ∑ a, ∑ x, f a * f x * f b * f (a * x * b⁻¹) := sum_comm
      _ = ∑ b, ∑ t, ∑ x, f (t * b) * f x * f b * f (t * x) := by
        apply sum_congr rfl
        intro b _
        exact reindex₂ b
      _ = ∑ t, ∑ b, ∑ x, f (t * b) * f x * f b * f (t * x) := sum_comm
      _ = _ := by
        congr 1
        ext t
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro x _
        ring
  rw [energy]
  have h := single_le_sum
    (fun t (_ : t ∈ (univ : Finset G)) => sq_nonneg (∑ b, f b * f (t * b)))
    (mem_univ (1 : G))
  simpa only [one_mul, ← pow_two] using h

private noncomputable def centered (n : ℕ) (u : (ZMod n)ˣ) : ℝ :=
  ((u : ZMod n).val : ℝ) - n / 2

private lemma centered_mean (n : ℕ) [NeZero n] (hn : 1 < n) :
    (∑ u : (ZMod n)ˣ, centered n u) = 0 := by
  classical
  let : Fact (1 < n) := ⟨hn⟩
  have hneg (u : (ZMod n)ˣ) : centered n ((-1) * u) = -centered n u := by
    let : NeZero (u : ZMod n) := ⟨Units.ne_zero u⟩
    dsimp only [centered]
    rw [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
      ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt (u : ZMod n)).le]
    ring
  have h := Equiv.sum_comp (Equiv.mulLeft (-1 : (ZMod n)ˣ)) (centered n)
  change (∑ u, centered n ((-1) * u)) = (∑ u, centered n u) at h
  simp_rw [hneg] at h
  rw [sum_neg_distrib] at h
  linarith

private lemma centered_energy (n : ℕ) [NeZero n] (hodd : Odd n) :
    (n : ℝ) ^ 2 * n.totient / 40 ≤ ∑ u : (ZMod n)ˣ, centered n u ^ 2 := by
  classical
  let d : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hodd.coprime_two_left
  have bound (u : (ZMod n)ˣ) :
      (n : ℝ) ^ 2 / 4 ≤ 8 * centered n u ^ 2 + 2 * centered n (d * u) ^ 2 := by
    have hlt := ZMod.val_lt (u : ZMod n)
    have hd : ((d * u : (ZMod n)ˣ) : ZMod n).val = (2 * (u : ZMod n).val) % n := by
      rw [Units.val_mul, ZMod.val_mul]
      change (2 : ZMod n).val * (u : ZMod n).val % n = _
      rw [← Nat.cast_two, ZMod.val_natCast, Nat.mod_mul_mod]
    have hmod : (2 * (u : ZMod n).val) % n = 2 * (u : ZMod n).val ∨
        n ≤ 2 * (u : ZMod n).val ∧
          (2 * (u : ZMod n).val) % n = 2 * (u : ZMod n).val - n := by
      by_cases h : 2 * (u : ZMod n).val < n
      · exact Or.inl (Nat.mod_eq_of_lt h)
      · right
        refine ⟨by omega, ?_⟩
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rcases hmod with h | ⟨hle, h⟩
    · dsimp only [centered]
      rw [hd, h, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [sq_nonneg (2 * (((u : ZMod n).val : ℝ) - n / 2) +
        (2 * ((u : ZMod n).val : ℝ) - n / 2))]
    · dsimp only [centered]
      rw [hd, h, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [sq_nonneg (2 * (((u : ZMod n).val : ℝ) - n / 2) +
        (2 * ((u : ZMod n).val : ℝ) - n - n / 2))]
  have hsum := sum_le_sum (fun u (_ : u ∈ (univ : Finset (ZMod n)ˣ)) => bound u)
  simp only [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
  have hperm := Equiv.sum_comp (Equiv.mulLeft d) (fun u => centered n u ^ 2)
  change (∑ u, centered n (d * u) ^ 2) = (∑ u, centered n u ^ 2) at hperm
  rw [hperm, ZMod.card_units_eq_totient] at hsum
  nlinarith

private lemma unit_bounds (n : ℕ) [NeZero n] (hn : 1 < n) (u : (ZMod n)ˣ) :
    (u : ZMod n).val ∈ Icc 1 n := by
  let : Fact (1 < n) := ⟨hn⟩
  exact mem_Icc.mpr ⟨ZMod.val_pos.mpr (Units.ne_zero u), (ZMod.val_lt _).le⟩

/-- For a unit `m`, the sum `S_2(n, m)` runs over the units `u`, pairing `u` with `m * u⁻¹`. -/
lemma modularProductSum_units (n : ℕ) [NeZero n] (hn : 1 < n)
    (m : (ZMod n)ˣ) :
    modularProductSum 2 n (m : ZMod n).val =
      ∑ u : (ZMod n)ˣ, (u : ZMod n).val * ((m * u⁻¹ : (ZMod n)ˣ) : ZMod n).val := by
  classical
  let s := (Fintype.piFinset (fun _ : Fin 2 => Icc 1 n)).filter (fun a =>
    (∀ j, Nat.Coprime (a j) n) ∧ (∏ j, a j) ≡ (m : ZMod n).val [MOD n])
  have coprime (a : Fin 2 → ℕ) (ha : a ∈ s) (j : Fin 2) : Nat.Coprime (a j) n :=
    (mem_filter.mp ha).2.1 j
  have lt (a : Fin 2 → ℕ) (ha : a ∈ s) (j : Fin 2) : a j < n := by
    have hb := mem_Icc.mp ((Fintype.mem_piFinset.mp (mem_filter.mp ha).1) j)
    have hc := coprime a ha j
    have hne : a j ≠ n := by
      intro he
      rw [he, Nat.coprime_self] at hc
      omega
    omega
  have val (a : Fin 2 → ℕ) (ha : a ∈ s) (j : Fin 2) :
      ((ZMod.unitOfCoprime (a j) (coprime a ha j) : (ZMod n)ˣ) : ZMod n).val = a j := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (lt a ha j)]
  let i (a : Fin 2 → ℕ) (ha : a ∈ s) := ZMod.unitOfCoprime (a 0) (coprime a ha 0)
  have product (a : Fin 2 → ℕ) (ha : a ∈ s) :
      i a ha * ZMod.unitOfCoprime (a 1) (coprime a ha 1) = m := by
    apply Units.ext
    change (a 0 : ZMod n) * (a 1 : ZMod n) = (m : ZMod n)
    rw [← Nat.cast_mul, ← ZMod.natCast_zmod_val (m : ZMod n)]
    apply (ZMod.natCast_eq_natCast_iff _ _ n).mpr
    simpa only [Fin.prod_univ_two] using (mem_filter.mp ha).2.2
  change (∑ a ∈ s, ∏ j, a j) = _
  refine sum_bij i (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a ha b hb he
    have he₁ : ZMod.unitOfCoprime (a 1) (coprime a ha 1) =
        ZMod.unitOfCoprime (b 1) (coprime b hb 1) := by
      apply mul_left_cancel (a := i a ha)
      rw [product a ha, he, product b hb]
    have h₀ := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n).val) he
    have h₁ := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n).val) he₁
    change ((ZMod.unitOfCoprime (a 0) _ : (ZMod n)ˣ) : ZMod n).val =
      ((ZMod.unitOfCoprime (b 0) _ : (ZMod n)ˣ) : ZMod n).val at h₀
    rw [val a ha 0, val b hb 0] at h₀
    rw [val a ha 1, val b hb 1] at h₁
    ext j
    fin_cases j <;> assumption
  · intro u _
    let v := m * u⁻¹
    let a : Fin 2 → ℕ := ![(u : ZMod n).val, (v : ZMod n).val]
    have ha : a ∈ s := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
      · intro j
        fin_cases j
        · exact unit_bounds n hn u
        · exact unit_bounds n hn v
      · intro j
        fin_cases j
        · exact ZMod.val_coe_unit_coprime u
        · exact ZMod.val_coe_unit_coprime v
      · rw [Fin.prod_univ_two]
        apply (ZMod.natCast_eq_natCast_iff _ _ n).mp
        rw [Nat.cast_mul]
        change ((u : ZMod n).val : ZMod n) * ((v : ZMod n).val : ZMod n) =
          ((m : ZMod n).val : ZMod n)
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        change (u : ZMod n) * ((m * u⁻¹ : (ZMod n)ˣ) : ZMod n) = (m : ZMod n)
        rw [← Units.val_mul]
        congr 1
        simp
    refine ⟨a, ha, ?_⟩
    apply Units.ext
    change ((u : ZMod n).val : ZMod n) = (u : ZMod n)
    exact ZMod.natCast_zmod_val _
  · intro a ha
    have hv : m * (i a ha)⁻¹ = ZMod.unitOfCoprime (a 1) (coprime a ha 1) := by
      rw [← product a ha, mul_right_comm, mul_inv_cancel, one_mul]
    rw [Fin.prod_univ_two, hv, val a ha 1]
    change a 0 * a 1 = ((ZMod.unitOfCoprime (a 0) _ : (ZMod n)ˣ) : ZMod n).val * a 1
    rw [val a ha 0]

private lemma modularProductSum_centered (n : ℕ) [NeZero n] (hn : 1 < n)
    (m : (ZMod n)ˣ) :
    (modularProductSum 2 n (m : ZMod n).val : ℝ) - (n : ℝ) ^ 2 * n.totient / 4 =
      ∑ u : (ZMod n)ˣ, centered n u * centered n (m * u⁻¹) := by
  classical
  have hmean := centered_mean n hn
  have hmean₂ : (∑ u : (ZMod n)ˣ, centered n (m * u⁻¹)) = 0 := by
    have h := Equiv.sum_comp ((Equiv.inv (ZMod n)ˣ).trans (Equiv.mulLeft m)) (centered n)
    change (∑ u, centered n (m * u⁻¹)) = (∑ u, centered n u) at h
    exact h.trans hmean
  have expand (u v : (ZMod n)ˣ) :
      ((u : ZMod n).val : ℝ) * ((v : ZMod n).val : ℝ) =
        centered n u * centered n v + (n : ℝ) / 2 * (centered n u + centered n v) +
          (n : ℝ) ^ 2 / 4 := by
    dsimp only [centered]
    ring
  rw [modularProductSum_units n hn]
  simp only [Nat.cast_sum, Nat.cast_mul]
  simp_rw [expand]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, hmean, hmean₂]
  simp only [add_zero, mul_zero, sum_const, card_univ, nsmul_eq_mul]
  rw [ZMod.card_units_eq_totient]
  ring

private lemma convolution_large (G : Type*) [CommGroup G] [Fintype G] (f : G → ℝ)
    (b : ℝ) (hb : 0 ≤ b)
    (h : b ^ 2 * Fintype.card G ≤ (∑ a, f a ^ 2) ^ 2) :
    ∃ m : G, b ≤ |∑ a, f a * f (m * a⁻¹)| := by
  classical
  have hsum : (∑ _ : G, b ^ 2) ≤ ∑ m : G, (∑ a, f a * f (m * a⁻¹)) ^ 2 := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using
      h.trans (convolution_energy G f)
  obtain ⟨m, _, hm⟩ := exists_le_of_sum_le (univ_nonempty : (univ : Finset G).Nonempty) hsum
  refine ⟨m, ?_⟩
  apply (sq_le_sq₀ hb (abs_nonneg _)).mp
  simpa only [sq_abs] using hm

private lemma error_threshold (n : ℕ) [NeZero n] (hodd : Odd n) :
    ((1 / 40 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * n.totient) ^ 2 *
        Fintype.card (ZMod n)ˣ ≤ (∑ u : (ZMod n)ˣ, centered n u ^ 2) ^ 2 := by
  classical
  have hQ := centered_energy n hodd
  have hQsq : ((n : ℝ) ^ 2 * n.totient / 40) ^ 2 ≤
      (∑ u : (ZMod n)ˣ, centered n u ^ 2) ^ 2 := by
    exact (sq_le_sq₀ (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)).mpr hQ
  have hp : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hphi : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  rw [ZMod.card_units_eq_totient]
  calc
    ((1 / 40 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * n.totient) ^ 2 * n.totient =
        ((n : ℝ) ^ 3 * (n.totient : ℝ) ^ 2 / 1600) * n.totient := by
      rw [mul_pow, mul_pow, hp]
      ring
    _ ≤ ((n : ℝ) ^ 3 * (n.totient : ℝ) ^ 2 / 1600) * n :=
      mul_le_mul_of_nonneg_left hphi (by positivity)
    _ = ((n : ℝ) ^ 2 * n.totient / 40) ^ 2 := by ring
    _ ≤ _ := hQsq

/-- **Large values of the error in the modular product sum $S_2(n, m)$.** Let $\varphi$ be Euler's
totient function and $S_2(n, m)$ the modular product sum. There are a real number $c > 0$ and a
natural number $N$ such that every odd natural number $n \ge N$ admits a natural number $m$ with
$1 \le m \le n$ and $\gcd(m, n) = 1$ for which

$$\left| S_2(n, m) - \frac{n^2 \varphi(n)}{4} \right| \ge c \, n^{3/2} \varphi(n).$$

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 4. -/
public theorem modularProductSum_two_error_large :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      ∃ m ∈ Icc 1 n, Nat.Coprime m n ∧
        c * (n : ℝ) ^ ((3 : ℝ) / 2) * n.totient ≤
          |(modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4|
    := by
  refine ⟨1 / 40, by norm_num, 3, ?_⟩
  intro n hn hodd
  let : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm⟩ := convolution_large (ZMod n)ˣ (centered n)
    ((1 / 40 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * n.totient) (by positivity)
    (error_threshold n hodd)
  refine ⟨(m : ZMod n).val, unit_bounds n (by omega) m,
    ZMod.val_coe_unit_coprime m, ?_⟩
  rw [modularProductSum_centered n (by omega)]
  exact hm

end

end MetaMathlibExt
