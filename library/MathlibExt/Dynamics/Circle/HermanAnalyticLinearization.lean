/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Analytic linearization of circle diffeomorphisms at a non-Diophantine angle

There is an irrational real number `α` that is not Diophantine such that every real-analytic
circle diffeomorphism whose lift has rotation number `α` is analytically conjugate to the rotation
by `α` (`MathlibExt.Analysis.HermanProblem290Wanted.conjecture_holds`).

Source: Hayman, Research Problems in Function Theory (2018), Problem 2.90
(M. R. Herman). Source URL: https://arxiv.org/abs/1809.07200.
-/

@[expose] public section

namespace MathlibExt.Analysis.HermanProblem290Wanted

/-- **Diophantine numbers.** A real number $\alpha$ is Diophantine when there are real numbers
$\gamma > 0$ and $\tau \ge 0$ such that $|\alpha - p/q| \ge \gamma / q^{2 + \tau}$ for every
integer $p$ and every integer $q \ge 1$.

Source: Hayman (2018), Problem 2.90; https://arxiv.org/abs/1809.07200. -/
def IsDiophantine (α : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ τ : ℝ, 0 ≤ τ ∧ ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
    γ / (q : ℝ) ^ (2 + τ) ≤ |α - (p : ℝ) / (q : ℝ)|

/-- **Real-analytic circle diffeomorphisms.** A real-analytic orientation-preserving
diffeomorphism of the circle is given by a lift $F : \mathbb{R} \to \mathbb{R}$ together with an
inverse lift $G : \mathbb{R} \to \mathbb{R}$, both real-analytic on all of $\mathbb{R}$, such that
for every real $x$ we have $F(x + 1) = F(x) + 1$, $G(x + 1) = G(x) + 1$, $G(F(x)) = x$ and
$F(G(x)) = x$, and $F$ is strictly increasing.

Source: Hayman (2018), Problem 2.90; https://arxiv.org/abs/1809.07200. -/
structure AnalyticCircleDiffeo where
  /-- The degree-one lift `ℝ → ℝ` of the circle diffeomorphism. -/
  toLift : ℝ → ℝ
  /-- The lift of the inverse diffeomorphism, a two-sided inverse of `toLift`. -/
  invLift : ℝ → ℝ
  analytic_to : AnalyticOn ℝ toLift Set.univ
  analytic_inv : AnalyticOn ℝ invLift Set.univ
  lift_periodic : ∀ x : ℝ, toLift (x + 1) = toLift x + 1
  inv_periodic : ∀ x : ℝ, invLift (x + 1) = invLift x + 1
  left_inv : ∀ x : ℝ, invLift (toLift x) = x
  right_inv : ∀ x : ℝ, toLift (invLift x) = x
  strictly_mono : StrictMono toLift

/-- **Rotation number of a lift.** Let $F : \mathbb{R} \to \mathbb{R}$ be a function, and for a
natural number $n$ write $F^n$ for the $n$-th iterate of $F$. Then $F$ has rotation number
$\alpha \in \mathbb{R}$ when, for every real $x$, $(F^n(x) - x)/n$ tends to $\alpha$ as $n$ tends
to infinity.

Source: Hayman (2018), Problem 2.90; https://arxiv.org/abs/1809.07200. -/
def HasRotationNumber (F : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => (F^[n] x - x) / (n : ℝ)) Filter.atTop (nhds α)

/-- **Analytic conjugacy to a rotation.** A function $F : \mathbb{R} \to \mathbb{R}$ is
analytically conjugate to the rotation by $\alpha \in \mathbb{R}$ when there is a real-analytic
circle diffeomorphism with lift $H$ such that $H(F(x)) = H(x) + \alpha$ for every real $x$.

Source: Hayman (2018), Problem 2.90; https://arxiv.org/abs/1809.07200. -/
def IsAnalyticallyConjugateToRotation (F : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ H : AnalyticCircleDiffeo, ∀ x : ℝ, H.toLift (F x) = H.toLift x + α

/-- **Herman's analytic linearization problem.** The statement that there is an irrational real
number $\alpha$ that is not Diophantine such that, for every real-analytic circle diffeomorphism
whose lift $F$ has rotation number $\alpha$, $F$ is analytically conjugate to the rotation by
$\alpha$.

M. R. Herman asked whether such an $\alpha$ exists; this is Problem 2.90 in Hayman's list.

Source: Hayman (2018), Problem 2.90; https://arxiv.org/abs/1809.07200. -/
def conjecture : Prop :=
  ∃ α : ℝ, Irrational α ∧ ¬ IsDiophantine α ∧
    ∀ F : AnalyticCircleDiffeo, HasRotationNumber F.toLift α →
      IsAnalyticallyConjugateToRotation F.toLift α

/-! ### The angle -/

noncomputable section

/-- The next partial quotient: `q ^ n` if `n ≥ 2` is a power of two and
`q ^ n ≤ 2 ^ ⌊1.01 ^ n⌋`, and `1` otherwise. -/
private def nextQuot (n q : ℕ) : ℕ :=
  if 2 ≤ n ∧ 2 ^ Nat.log 2 n = n ∧ q ^ n ≤ 2 ^ ⌊(1.01 : ℝ) ^ n⌋₊ then q ^ n else 1

/-- Pairs `(q (n-1), q n)`, `(p (n-1), p n)` of consecutive convergent denominators and
numerators of `[0; a₁, a₂, …]`, starting from `q₀ = 1, q₁ = 1`, `p₀ = 0, p₁ = 1`. -/
private def cfPair : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 1), (1, 0))
  | n + 1 =>
    let P := cfPair n
    let a := if n = 0 then 1 else nextQuot n P.1.2
    ((P.1.2, a * P.1.2 + P.1.1), (P.2.2, a * P.2.2 + P.2.1))

/-- Convergent denominators. -/
private def cq (n : ℕ) : ℕ := (cfPair n).1.2

/-- Convergent numerators. -/
private def cp (n : ℕ) : ℕ := (cfPair n).2.2

/-- Terms `1 / (q n * q (n + 1))` of the alternating series of the angle. -/
private noncomputable def cfTerm (n : ℕ) : ℝ := 1 / ((cq n : ℝ) * (cq (n + 1) : ℝ))

/-- The angle: the sum of the alternating series `∑ (-1) ^ n / (q n * q (n + 1))`, the limit of the
convergents `p n / q n`. -/
private noncomputable def hermanAlpha : ℝ :=
  Filter.limUnder Filter.atTop (fun N : ℕ => ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * cfTerm i)

private lemma cq_zero : cq 0 = 1 := rfl

private lemma cq_one : cq 1 = 1 := rfl

private lemma cp_zero : cp 0 = 0 := rfl

private lemma cp_one : cp 1 = 1 := rfl

private lemma cq_succ_succ (n : ℕ) :
    cq (n + 2) = nextQuot (n + 1) (cq (n + 1)) * cq (n + 1) + cq n := by
  simp [cq, cfPair]

private lemma cp_succ_succ (n : ℕ) :
    cp (n + 2) = nextQuot (n + 1) (cq (n + 1)) * cp (n + 1) + cp n := by
  simp [cp, cq, cfPair]

private lemma nextQuot_pos {n q : ℕ} (hq : 0 < q) : 0 < nextQuot n q := by
  unfold nextQuot
  split_ifs <;> positivity

private lemma cq_pos_and (n : ℕ) : 0 < cq n ∧ 0 < cq (n + 1) := by
  induction n with
  | zero => exact ⟨by simp [cq_zero], by simp [cq_one]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [cq_succ_succ]
    exact Nat.add_pos_left (Nat.mul_pos (nextQuot_pos ih.2) ih.2) _

private lemma cq_pos (n : ℕ) : 0 < cq n := (cq_pos_and n).1

private lemma cq_lt_succ_succ (n : ℕ) : cq (n + 1) < cq (n + 2) := by
  rw [cq_succ_succ]
  have h1 := nextQuot_pos (n := n + 1) (cq_pos (n + 1))
  have h2 := cq_pos n
  nlinarith

private lemma cq_le_succ (n : ℕ) : cq n ≤ cq (n + 1) := by
  rcases n with _ | n
  · simp [cq_zero, cq_one]
  · exact (cq_lt_succ_succ n).le

private lemma succ_le_cq_succ (n : ℕ) : n + 1 ≤ cq (n + 1) := by
  induction n with
  | zero => simp [cq_one]
  | succ n ih =>
    have := cq_lt_succ_succ n
    change n + 1 + 1 ≤ cq (n + 2)
    omega

private lemma cq_det (n : ℕ) :
    (cp (n + 1) : ℤ) * cq n - cp n * cq (n + 1) = (-1) ^ n := by
  induction n with
  | zero => simp [cp_one, cp_zero, cq_zero, cq_one]
  | succ n ih =>
    rw [cq_succ_succ, cp_succ_succ]
    push_cast
    linear_combination (-1 : ℤ) * ih

private lemma cfTerm_pos (n : ℕ) : 0 < cfTerm n := by
  have := cq_pos n
  have := cq_pos (n + 1)
  unfold cfTerm
  positivity

private lemma cfTerm_antitone : Antitone cfTerm := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h0 : (0 : ℝ) < cq n := by exact_mod_cast cq_pos n
  have h1 : (0 : ℝ) < cq (n + 1) := by exact_mod_cast cq_pos (n + 1)
  have h3 : (0 : ℝ) < cq (n + 2) := by exact_mod_cast cq_pos (n + 2)
  have h2 : (cq n : ℝ) ≤ cq (n + 2) := by
    exact_mod_cast (cq_le_succ n).trans (cq_lt_succ_succ n).le
  change 1 / ((cq (n + 1) : ℝ) * cq (n + 2)) ≤ 1 / ((cq n : ℝ) * cq (n + 1))
  rw [div_le_div_iff₀ (mul_pos h1 h3) (mul_pos h0 h1)]
  nlinarith

private lemma cfTerm_succ_lt (n : ℕ) : cfTerm (n + 1) < cfTerm n := by
  have h0 : (0 : ℝ) < cq n := by exact_mod_cast cq_pos n
  have h1 : (0 : ℝ) < cq (n + 1) := by exact_mod_cast cq_pos (n + 1)
  have h3 : (0 : ℝ) < cq (n + 2) := by exact_mod_cast cq_pos (n + 2)
  have h2 : (cq n : ℝ) < cq (n + 2) := by
    exact_mod_cast (cq_le_succ n).trans_lt (cq_lt_succ_succ n)
  change 1 / ((cq (n + 1) : ℝ) * cq (n + 2)) < 1 / ((cq n : ℝ) * cq (n + 1))
  rw [div_lt_div_iff₀ (mul_pos h1 h3) (mul_pos h0 h1)]
  nlinarith

private lemma cfTerm_tendsto_zero : Filter.Tendsto cfTerm Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => (cfTerm_pos n).le) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : (1 : ℝ) ≤ cq n := by exact_mod_cast cq_pos n
  have h1 : (n : ℝ) + 1 ≤ cq (n + 1) := by exact_mod_cast succ_le_cq_succ n
  unfold cfTerm
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

private lemma partialSum_eq (N : ℕ) :
    ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * cfTerm i = (cp N : ℝ) / cq N := by
  induction N with
  | zero => simp [cp_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h0 : (cq N : ℝ) ≠ 0 := by exact_mod_cast (cq_pos N).ne'
    have h1 : (cq (N + 1) : ℝ) ≠ 0 := by exact_mod_cast (cq_pos (N + 1)).ne'
    have hd : (cp (N + 1) : ℝ) * cq N - cp N * cq (N + 1) = (-1) ^ N := by
      exact_mod_cast cq_det N
    unfold cfTerm
    field_simp
    linear_combination (-1 : ℝ) * hd

private lemma tendsto_hermanAlpha :
    Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * cfTerm i) Filter.atTop
      (nhds hermanAlpha) := by
  unfold hermanAlpha
  exact tendsto_nhds_limUnder
    (cfTerm_antitone.tendsto_alternating_series_of_tendsto_zero cfTerm_tendsto_zero)

/-- At an even index `N`, the convergent `p N / q N` lies strictly below the angle, within
`cfTerm N`. -/
private lemma hermanAlpha_sub_even (k : ℕ) :
    0 < hermanAlpha - (cp (2 * k) : ℝ) / cq (2 * k) ∧
      hermanAlpha - (cp (2 * k) : ℝ) / cq (2 * k) ≤ cfTerm (2 * k) := by
  have hlo := cfTerm_antitone.alternating_series_le_tendsto tendsto_hermanAlpha (k + 1)
  have hhi := cfTerm_antitone.tendsto_le_alternating_series tendsto_hermanAlpha k
  rw [← partialSum_eq]
  have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [e1, Finset.sum_range_succ, Finset.sum_range_succ] at hlo
  rw [Finset.sum_range_succ] at hhi
  have hs : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hs' : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hs]; norm_num
  rw [hs, hs'] at hlo
  rw [hs] at hhi
  have hlt := cfTerm_succ_lt (2 * k)
  constructor <;> linarith

private lemma frequent_large_quot (m : ℕ) :
    ∃ k : ℕ, m + 2 ≤ 2 * k ∧ nextQuot (2 * k) (cq (2 * k)) = cq (2 * k) ^ (2 * k) := by
  by_contra! hf
  have hstep : ∀ n : ℕ, m + 2 ≤ n → nextQuot n (cq n) = 1 := by
    intro n hn
    unfold nextQuot
    split
    · rename_i hc
      obtain ⟨hn', hp, hh⟩ := hc
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k := by
        generalize he : Nat.log 2 n = j at hp
        cases j with
        | zero => simp at hp; omega
        | succ j => exact ⟨2 ^ j, by rw [pow_succ] at hp; omega⟩
      subst n
      exact (hf k hn (ite_eq_left ⟨hn', hp, hh⟩)).elim
    · rfl
  let C := cq (m + 2)
  have hb : ∀ n : ℕ, cq n ≤ 2 ^ (C + n) := by
    intro n
    induction n with
    | zero => rw [cq_zero]; exact Nat.one_le_two_pow
    | succ n ih =>
      by_cases hn : n < m + 2
      · have hc : cq (n + 1) ≤ C := monotone_nat_of_le_succ cq_le_succ hn
        exact hc.trans (by have := Nat.lt_two_pow_self (n := C + (n + 1)); omega)
      · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        rw [cq_succ_succ j, hstep _ (by omega), one_mul, ← add_assoc, pow_succ]
        have := cq_le_succ j
        omega
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (show 1 < (1.01 : ℝ) by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let j := N + C + m + 2
  let n := 2 ^ j
  have hnj : j < n := Nat.lt_two_pow_self
  have hj : n = 2 * 2 ^ (N + C + m + 1) := by dsimp [n, j]; rw [pow_succ]; ring
  have hm : m + 2 ≤ n := by dsimp [j] at hnj; omega
  have hC : C ≤ n := by dsimp [j] at hnj; omega
  have hp : (C + n) * n ≤ ⌊(1.01 : ℝ) ^ n⌋₊ := by
    apply Nat.le_floor
    push_cast
    have hlt : (n : ℝ) ^ 2 / 1.01 ^ n < 1 / 2 := hN n (by dsimp [j] at hnj; omega)
    have hc : (C : ℝ) ≤ n := by exact_mod_cast hC
    nlinarith [(div_lt_iff₀ (by positivity)).mp hlt]
  have he : nextQuot n (cq n) = cq n ^ n := by
    refine ite_eq_left ⟨by omega, by dsimp [n]; rw [Nat.log_pow (by norm_num)], ?_⟩
    calc _ ≤ (2 ^ (C + n)) ^ n := Nat.pow_le_pow_left (hb n) n
      _ = 2 ^ ((C + n) * n) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hp
  rw [hj] at he hm
  exact hf _ hm he

private lemma hermanAlpha_liouville : Liouville hermanAlpha := by
  intro m
  obtain ⟨k, hmN, hlarge⟩ := frequent_large_quot m
  set N := 2 * k with hN
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hpos, hle⟩ := hermanAlpha_sub_even k
  rw [← hN] at hpos hle
  have hqN2 : 2 ≤ cq N := by
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have := succ_le_cq_succ M
    have hM1 : 1 ≤ M := by
      have : 2 ≤ N := by omega
      omega
    rw [hM]; omega
  -- `q (N + 1) > q N ^ (N + 1)`
  have hnext : (cq N : ℝ) ^ (N + 1) < cq (N + 1) := by
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hq := cq_succ_succ M
    rw [← hM, hlarge] at hq
    have hpos' := cq_pos M
    have hNM : cq (N + 1) = cq (M + 2) := by rw [hM]
    have : cq N ^ (N + 1) < cq (N + 1) := by
      rw [hNM, hq, pow_succ]; omega
    exact_mod_cast this
  refine ⟨cp N, cq N, by exact_mod_cast hqN2, ?_, ?_⟩
  · intro h
    simp only [Int.cast_natCast] at h
    rw [h, sub_self] at hpos
    exact lt_irrefl 0 hpos
  · simp only [Int.cast_natCast]
    rw [abs_of_pos hpos]
    have hq2 : (2 : ℝ) ≤ cq N := by exact_mod_cast hqN2
    have hq0 : (0 : ℝ) < cq N := by linarith
    calc hermanAlpha - (cp N : ℝ) / cq N ≤ cfTerm N := hle
      _ = 1 / ((cq N : ℝ) * cq (N + 1)) := rfl
      _ < 1 / ((cq N : ℝ) * (cq N : ℝ) ^ (N + 1)) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        exact mul_lt_mul_of_pos_left hnext hq0
      _ = 1 / (cq N : ℝ) ^ (N + 2) := by ring
      _ ≤ 1 / (cq N : ℝ) ^ m := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by omega)

private lemma not_isDiophantine_of_liouville {x : ℝ} (hx : Liouville x) : ¬ IsDiophantine x := by
  rintro ⟨γ, hγ, τ, hτ, H⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hγ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨a, b, hb, -, hab⟩ := hx (⌈τ⌉₊ + 2 + k)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hq := H a b.toNat (by omega)
  have hcast : ((b.toNat : ℕ) : ℝ) = b := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast] at hq
  have h1 : γ / (b : ℝ) ^ (2 + τ) < 1 / (b : ℝ) ^ (⌈τ⌉₊ + 2 + k) := hq.trans_lt hab
  have hpow : (0 : ℝ) < (b : ℝ) ^ (2 + τ) := Real.rpow_pos_of_pos hb0 _
  rw [div_lt_iff₀ hpow] at h1
  -- `γ < b ^ (2 + τ) / b ^ n ≤ b ^ (-k) ≤ (1/2) ^ k`
  have hn : (2 + τ) - ((⌈τ⌉₊ + 2 + k : ℕ) : ℝ) ≤ -(k : ℝ) := by
    have := Nat.le_ceil τ
    push_cast
    linarith
  have h2 : 1 / (b : ℝ) ^ (⌈τ⌉₊ + 2 + k) * (b : ℝ) ^ (2 + τ) =
      (b : ℝ) ^ ((2 + τ) - ((⌈τ⌉₊ + 2 + k : ℕ) : ℝ)) := by
    rw [Real.rpow_sub hb0, Real.rpow_natCast]
    ring
  have h3 : (b : ℝ) ^ ((2 + τ) - ((⌈τ⌉₊ + 2 + k : ℕ) : ℝ)) ≤ (b : ℝ) ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hn
  have h4 : (b : ℝ) ^ (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
    rw [Real.rpow_neg hb0.le, Real.rpow_natCast, one_div_pow, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hb2 k)
  linarith

end

/-! ### Signed errors and return times -/

/-- Signed error of the `n`th convergent in turns. -/
private noncomputable def tau (n : ℕ) : ℝ := (cq n : ℝ) * hermanAlpha - cp n

private lemma tau_step (n : ℕ) :
    tau (n + 2) = tau n + nextQuot (n + 1) (cq (n + 1)) * tau (n + 1) := by
  unfold tau
  rw [cq_succ_succ, cp_succ_succ]
  push_cast
  ring

private lemma tau_even (k : ℕ) : 0 < tau (2 * k) := by
  have h := (hermanAlpha_sub_even k).1
  have hq : (0 : ℝ) < cq (2 * k) := by exact_mod_cast cq_pos _
  rw [sub_pos, div_lt_iff₀ hq, mul_comm hermanAlpha] at h
  exact sub_pos.mpr h

private lemma tau_odd (k : ℕ) : tau (2 * k + 1) < 0 := by
  have hu := cfTerm_antitone.tendsto_le_alternating_series tendsto_hermanAlpha k
  rw [partialSum_eq] at hu
  have hq : (0 : ℝ) < cq (2 * k + 1) := by exact_mod_cast cq_pos _
  rw [le_div_iff₀ hq, mul_comm] at hu
  refine sub_neg.mpr (hu.lt_of_ne ?_)
  intro h
  have hq' := cq_pos (2 * k + 1)
  exact hermanAlpha_liouville.irrational.ne_rational (cp (2 * k + 1)) (cq (2 * k + 1))
    (by push_cast; rw [eq_div_iff hq.ne', mul_comm]; exact h)

private lemma tau_sign (n : ℕ) :
    (0 < tau n ∧ tau (n + 1) < 0) ∨ (tau n < 0 ∧ 0 < tau (n + 1)) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega]; exact .inl ⟨tau_even k, tau_odd k⟩
  · rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    exact .inr ⟨tau_odd k, tau_even _⟩

private lemma tau_ne (n : ℕ) : tau n ≠ 0 := by
  rcases tau_sign n with h | h <;> linarith

private lemma tau_abs (n : ℕ) :
    |tau n| = nextQuot (n + 1) (cq (n + 1)) * |tau (n + 1)| + |tau (n + 2)| := by
  have h := tau_step n
  rcases tau_sign n with h₁ | h₁ <;> rcases tau_sign (n + 1) with h₂ | h₂
  · linarith
  · rw [abs_of_pos h₁.1, abs_of_neg h₁.2, abs_of_pos h₂.2]; linarith
  · rw [abs_of_neg h₁.1, abs_of_pos h₁.2, abs_of_neg h₂.2]; linarith
  · linarith

private lemma tau_mono (n : ℕ) : |tau (n + 1)| + |tau (n + 2)| ≤ |tau n| := by
  rw [tau_abs n]
  have h1 : (1 : ℝ) ≤ nextQuot (n + 1) (cq (n + 1)) := by
    exact_mod_cast nextQuot_pos (n := n + 1) (cq_pos _)
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) h1

private lemma tau_decr (n : ℕ) : |tau (n + 1)| ≤ |tau n| := by
  linarith [tau_mono n, abs_nonneg (tau (n + 2))]

private lemma tau_geometric (N i : ℕ) :
    |tau (N + i)| ≤ 2 * (0.75 : ℝ) ^ i * |tau N| := by
  induction i using Nat.twoStepInduction with
  | zero => simp; linarith [abs_nonneg (tau N)]
  | one => norm_num; linarith [tau_decr N, abs_nonneg (tau N)]
  | more i hi _ =>
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    have := tau_mono (N + i)
    have h := tau_decr (N + i + 1)
    linarith [abs_nonneg (tau (N + i + 2))]

private lemma tau_tend : Filter.Tendsto tau Filter.atTop (nhds 0) := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.75)
    (by norm_num)).const_mul 2).mul_const |tau 0|
  apply squeeze_zero_norm (a := fun i => 2 * (0.75 : ℝ) ^ i * |tau 0|)
  · intro i; simpa using tau_geometric 0 i
  · simpa using ht

private lemma tau_record (n k : ℕ) (hk : 1 ≤ k) (hk' : k < cq (n + 1)) (l : ℤ) :
    |tau n| ≤ |(k : ℝ) * hermanAlpha - l| := by
  let A : ℤ := (-1) ^ n * ((k : ℤ) * cp (n + 1) - l * cq (n + 1))
  let B : ℤ := (-1) ^ n * (l * cq n - (k : ℤ) * cp n)
  have hdet : (-1 : ℤ) ^ n * ((cp (n + 1) : ℤ) * cq n - cp n * cq (n + 1)) = 1 := by
    rw [cq_det, ← mul_pow]; norm_num
  have h₁ : (k : ℤ) = A * cq n + B * cq (n + 1) := by
    dsimp [A, B]
    linear_combination -(k : ℤ) * hdet
  have h₂ : l = A * cp n + B * cp (n + 1) := by
    dsimp [A, B]
    linear_combination -l * hdet
  have heq : (k : ℝ) * hermanAlpha - l = A * tau n + B * tau (n + 1) := by
    have h₁' := congrArg (Int.cast : ℤ → ℝ) h₁
    have h₂' := congrArg (Int.cast : ℤ → ℝ) h₂
    push_cast at h₁' h₂'
    rw [h₁', h₂']
    unfold tau
    ring
  have hor : (1 ≤ A ∧ B ≤ 0) ∨ (A ≤ -1 ∧ 1 ≤ B) := by
    have hn : (0 : ℤ) ≤ cq n := by positivity
    have hn' : (0 : ℤ) ≤ cq (n + 1) := by positivity
    by_cases hb : B ≤ 0
    · refine .inl ⟨?_, hb⟩
      by_contra! ha
      have := add_nonpos (mul_nonpos_of_nonpos_of_nonneg (show A ≤ 0 by omega) hn)
        (mul_nonpos_of_nonpos_of_nonneg hb hn')
      omega
    · refine .inr ⟨?_, by omega⟩
      by_contra! ha
      have h := mul_nonneg (show 0 ≤ A by omega) hn
      have h' := le_mul_of_one_le_left hn' (show 1 ≤ B by omega)
      omega
  rw [heq]
  rcases hor with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have ha' : (1 : ℝ) ≤ A := by exact_mod_cast ha
    have hb' : (B : ℝ) ≤ 0 := by exact_mod_cast hb
    rcases tau_sign n with ⟨ht, hs⟩ | ⟨ht, hs⟩
    · rw [abs_of_pos ht]; exact le_trans (by nlinarith) (le_abs_self _)
    · rw [abs_of_neg ht]; exact le_trans (by nlinarith) (neg_le_abs _)
  · have ha' : (A : ℝ) ≤ -1 := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
    rcases tau_sign n with ⟨ht, hs⟩ | ⟨ht, hs⟩
    · rw [abs_of_pos ht]; exact le_trans (by nlinarith) (neg_le_abs _)
    · rw [abs_of_neg ht]; exact le_trans (by nlinarith) (le_abs_self _)

/-- Number of comparison rounds at return index `i`. -/
private noncomputable def iterations (i : ℕ) : ℕ := ⌊1000 * (1.03 : ℝ) ^ i⌋₊

private lemma digit_bound (j i : ℕ) :
    ∃ k : ℕ, nextQuot (2 ^ j + i + 1) (cq (2 ^ j + i + 1)) + 1 ≤ 2 ^ k ∧
      (k : ℝ) ≤ 3 * 1.03 ^ i := by
  let n := 2 ^ j + i + 1
  change ∃ k : ℕ, nextQuot n (cq n) + 1 ≤ 2 ^ k ∧ _
  have hi : (1 : ℝ) ≤ 1.03 ^ i := one_le_pow₀ (by norm_num)
  unfold nextQuot
  split
  · rename_i h
    obtain ⟨_, hp, hq⟩ := h
    refine ⟨⌊(1.01 : ℝ) ^ n⌋₊ + 1, ?_, ?_⟩
    · rw [pow_succ 2 ⌊(1.01 : ℝ) ^ n⌋₊]
      have : 1 ≤ (2 : ℕ) ^ ⌊(1.01 : ℝ) ^ n⌋₊ := Nat.one_le_two_pow
      omega
    · have hn : n ≤ 2 * (i + 1) := by
        have hj : j < Nat.log 2 n := by
          by_contra! hle
          have := Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) hle
          dsimp [n] at hp this; omega
        have hge : 2 ^ (j + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hj
        rw [pow_succ, hp] at hge
        dsimp [n] at hge ⊢; omega
      have hb : (1.01 : ℝ) ^ n ≤ 1.03 ^ (i + 1) := by
        refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.01) hn).trans ?_
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [pow_succ (1.03 : ℝ)] at hb
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ (1.01 : ℝ) ^ n)]
  · exact ⟨1, by norm_num, by push_cast; linarith⟩

private lemma digit_ratio (j i : ℕ) :
    ∃ k : ℕ, |tau (2 ^ j + i)| ≤ (2 : ℝ) ^ k * |tau (2 ^ j + i + 1)| ∧
      (k : ℝ) ≤ 3 * 1.03 ^ i := by
  obtain ⟨k, hk, hk'⟩ := digit_bound j i
  refine ⟨k, ?_, hk'⟩
  have h' : (nextQuot (2 ^ j + i + 1) (cq (2 ^ j + i + 1)) : ℝ) + 1 ≤ 2 ^ k :=
    by exact_mod_cast hk
  have hm := mul_le_mul_of_nonneg_right h' (abs_nonneg (tau (2 ^ j + i + 1)))
  rw [tau_abs (2 ^ j + i)]
  linarith [tau_decr (2 ^ j + i + 1)]

private lemma enough_iterations (j i : ℕ) :
    25 * |tau (2 ^ j)| ≤ (2 : ℝ) ^ iterations i * |tau (2 ^ j + (i + 1))| := by
  induction i with
  | zero =>
    obtain ⟨k, hk, hk'⟩ := digit_ratio j 0
    norm_num at hk hk'
    have h₁ : k ≤ 3 := by exact_mod_cast hk'
    have h₂ : k + 5 ≤ iterations 0 := by
      apply Nat.le_floor
      rw [pow_zero, mul_one]; push_cast; linarith [show (k : ℝ) ≤ 3 by exact_mod_cast h₁]
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h₂)
      (abs_nonneg (tau (2 ^ j + 1)))
    rw [pow_add] at hh
    norm_num at hh ⊢
    linarith [abs_nonneg (tau (2 ^ j))]
  | succ i ih =>
    obtain ⟨k, hk, hk'⟩ := digit_ratio j (i + 1)
    have h1 : iterations i + k ≤ iterations (i + 1) := by
      apply Nat.le_floor
      push_cast
      rw [pow_succ] at hk' ⊢
      unfold iterations
      linarith [Nat.floor_le (by positivity : 0 ≤ 1000 * (1.03 : ℝ) ^ i),
        show 0 < (1.03 : ℝ) ^ i by positivity]
    refine ih.trans ((mul_le_mul_of_nonneg_left hk (by positivity)).trans ?_)
    rw [← mul_assoc, ← pow_add, Nat.add_assoc (2 ^ j) (i + 1) 1]
    gcongr; norm_num

open Metric Filter Set

/-! ### Analytic displacement fields and scales -/

/-- `U` is the normalised displacement field of a local time map in the chart `g`. -/
private structure Models (g : ℝ ≃o ℝ) (t : ℝ) (U : ℂ → ℂ) (r : ℝ) : Prop where
  hol : DifferentiableOn ℂ U (ball 0 r)
  real : ∀ y : ℝ, |g y| < r → (g (y + t) : ℂ) = g y + t * U (g y)

/-- The times and disc losses for successive closest returns. -/
private structure Scales where
  t : ℕ → ℝ
  a : ℕ → ℕ
  r : ℕ → ℝ
  d : ℕ → ℝ
  E : ℕ → ℝ
  L : ℕ → ℕ
  e : ℕ → ℝ
  ne : ∀ i, t i ≠ 0
  tend : Tendsto t atTop (nhds 0)
  step : ∀ i, t (i + 2) = t i + a i * t (i + 1)
  size : ∀ i, a i * |t (i + 1)| ≤ |t i|
  width : ∀ i, 1 ≤ r i ∧ r i ≤ 2
  loss : ∀ i, r (i + 1) + (4 * (L i : ℝ) + 5) * d i ≤ r i
  positive : ∀ i, 0 < d i
  coarse : ∀ i, 2 * |t i| ≤ E i
  grow : ∀ i, 6 * |t i| ≤ E (i + 1)
  rounds : ∀ i, E i ≤ 4 * 2 ^ L i * |t (i + 1)|
  small : ∀ i, 10000 * E i ≤ e i * d i ^ 2
  budget : ∀ n, ∑ i ∈ Finset.range n, e i ≤ 1 / 8

/-- Bounds on two consecutive normalised return fields at scale `i`. -/
private def PairBound (g : ℝ ≃o ℝ) (S : Scales) (i : ℕ) (U V : ℂ → ℂ) : Prop :=
  Models g (S.t i) U (S.r i) ∧ Models g (S.t (i + 1)) V (S.r i) ∧
    (∀ z ∈ ball (0 : ℂ) (S.r i), ‖U z - 1‖ ≤ 1 / 8 + ∑ j ∈ Finset.range i, S.e j) ∧
    ∀ z ∈ ball (0 : ℂ) (S.r i), |S.t (i + 1)| * ‖V z‖ ≤ S.E i

/-- Magnitude of the first rescaled return time. -/
private noncomputable def seedSize : ℝ := 1 / 10 ^ 30

private lemma seedSize_pos : 0 < seedSize := by unfold seedSize; positivity

/-- Return times and disc radii starting at the convergent of index `2 ^ j`. -/
private noncomputable def clocks (j : ℕ) : Scales := by
  let N := 2 ^ j
  let b := |tau N| / seedSize
  have hτ := abs_pos.mpr (tau_ne N)
  have hε := seedSize_pos
  have hb : 0 < b := by dsimp [b]; positivity
  have heq : seedSize * b = |tau N| := mul_div_cancel₀ _ hε.ne'
  have hj : ∀ i : ℕ, |tau (N + i) / b| ≤ 2 * seedSize * 0.75 ^ i := by
    intro i
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
    exact (tau_geometric N i).trans_eq (by rw [← heq]; ring)
  refine ⟨fun i => tau (N + i) / b, fun i => nextQuot (N + i + 1) (cq (N + i + 1)),
    fun i => 1 + 0.99 ^ i, fun i => 0.0000001 * 0.94 ^ i,
    fun i => 100 * seedSize * 0.75 ^ i, iterations, fun i => 0.001 * 0.95 ^ i,
    fun i => div_ne_zero (tau_ne _) hb.ne', ?_, ?_, ?_, ?_, ?_, fun _ => by positivity,
    ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Tendsto (fun i => N + i) atTop atTop := tendsto_atTop_mono
      (fun i => Nat.le_add_left i N) tendsto_id
    simpa [Function.comp_def] using (tau_tend.comp ht).div_const b
  · intro i
    rw [← Nat.add_assoc, ← Nat.add_assoc N i 1, tau_step]
    ring
  · intro i
    rw [← Nat.add_assoc, abs_div (tau (N + i + 1)) b, abs_div (tau (N + i)) b, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    linarith [tau_abs (N + i), abs_nonneg (tau (N + i + 2))]
  · intro i
    exact ⟨le_add_of_nonneg_right (by positivity), by
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 0.99) (by norm_num) (n := i)]⟩
  · intro i
    have h1 := Nat.floor_le (by positivity : 0 ≤ 1000 * (1.03 : ℝ) ^ i)
    have h2 : (1 : ℝ) ≤ 1.03 ^ i := one_le_pow₀ (by norm_num)
    have h3 : (4 * (iterations i : ℝ) + 5) ≤ 4005 * 1.03 ^ i := by
      unfold iterations; linarith
    have h4 : (1.03 : ℝ) ^ i * 0.94 ^ i ≤ 0.99 ^ i := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (0.94 : ℝ) ^ i),
      show 0 < (0.99 : ℝ) ^ i by positivity]
  · intro i
    linarith [hj i, abs_nonneg (tau (N + i) / b)]
  · intro i
    rw [pow_succ]
    linarith [hj i, abs_nonneg (tau (N + i) / b)]
  · intro i
    rw [abs_div, abs_of_pos hb, ← mul_div_assoc, le_div_iff₀ hb]
    have h0 : (0.75 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have he : 100 * seedSize * 0.75 ^ i * b = 100 * |tau N| * 0.75 ^ i := by
      rw [← heq]; ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_left h0 hτ.le, enough_iterations j i]
  · intro i
    have he : (0.75 : ℝ) ^ i ≤ 0.95 ^ i * (0.94 ^ i) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    unfold seedSize
    linarith [show 0 < (0.75 : ℝ) ^ i by positivity]
  · intro n
    suffices h : ∑ i ∈ Finset.range n, (0.001 : ℝ) * 0.95 ^ i = 0.02 * (1 - 0.95 ^ n) by
      linarith [show 0 < (0.95 : ℝ) ^ n by positivity]
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-! ### Topological conjugacy -/

private lemma map_add_int_of_periodic {h : ℝ → ℝ} (hper : ∀ x, h (x + 1) = h x + 1) (x : ℝ)
    (n : ℤ) : h (x + n) = h x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 := hper (x + ((n : ℤ) : ℝ))
    rw [ih] at h1
    push_cast at h1 ⊢
    rw [← add_assoc, h1]
    ring
  | pred n ih =>
    have h1 := hper (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    have e : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [e, ih] at h1
    push_cast at h1 ⊢
    linarith

private lemma surjective_of_periodic {h : ℝ → ℝ} (hc : Continuous h) (hmono : Monotone h)
    (hper : ∀ x, h (x + 1) = h x + 1) : Function.Surjective h := by
  have hlow : ∀ x, x + (h 0 - 1) ≤ h x := by
    intro x
    have h1 := hmono (Int.floor_le x)
    have h2 := map_add_int_of_periodic hper 0 ⌊x⌋
    rw [zero_add] at h2
    rw [h2] at h1
    have := Int.lt_floor_add_one x
    linarith
  have hupp : ∀ x, h x ≤ x + (h 0 + 1) := by
    intro x
    have h1 := hmono (Int.le_ceil x)
    have h2 := map_add_int_of_periodic hper 0 ⌈x⌉
    rw [zero_add] at h2
    rw [h2] at h1
    have := Int.ceil_lt_add_one x
    linarith
  refine hc.surjective ?_ ?_
  · exact Filter.tendsto_atTop_mono hlow
      (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)
  · exact Filter.tendsto_atBot_mono hupp
      (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id)

section Denjoy

variable (F : AnalyticCircleDiffeo)

private lemma analyticAt_toLift (x : ℝ) : AnalyticAt ℝ F.toLift x :=
  analyticOn_univ.mp F.analytic_to x (Set.mem_univ x)

private lemma analyticAt_invLift (x : ℝ) : AnalyticAt ℝ F.invLift x :=
  analyticOn_univ.mp F.analytic_inv x (Set.mem_univ x)

private lemma continuous_toLift : Continuous F.toLift :=
  continuous_iff_continuousAt.mpr fun x => (analyticAt_toLift F x).continuousAt

private lemma deriv_toLift_periodic (x : ℝ) : deriv F.toLift (x + 1) = deriv F.toLift x := by
  have h1 : deriv (fun y => F.toLift (y + 1)) x = deriv F.toLift (x + 1) :=
    deriv_comp_add_const _ _ _
  have h2 : (fun y => F.toLift (y + 1)) = fun y => F.toLift y + 1 := funext F.lift_periodic
  rw [h2, deriv_add_const] at h1
  exact h1.symm

private lemma deriv_toLift_pos (x : ℝ) : 0 < deriv F.toLift x := by
  refine lt_of_le_of_ne F.strictly_mono.monotone.deriv_nonneg (fun h0 => ?_)
  have h1 : deriv (F.invLift ∘ F.toLift) x = deriv F.invLift (F.toLift x) * deriv F.toLift x :=
    deriv_comp x (analyticAt_invLift F _).differentiableAt (analyticAt_toLift F x).differentiableAt
  have h2 : F.invLift ∘ F.toLift = id := funext F.left_inv
  rw [h2, deriv_id, ← h0, mul_zero] at h1
  exact one_ne_zero h1

private lemma contDiff_logDeriv : ContDiff ℝ 1 (fun x => Real.log (deriv F.toLift x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hd : ContDiffAt ℝ 1 (deriv F.toLift) x := (analyticAt_toLift F x).deriv.contDiffAt
  exact (Real.contDiffAt_log.mpr (deriv_toLift_pos F x).ne').comp x hd

private lemma logDeriv_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ,
    |Real.log (deriv F.toLift x) - Real.log (deriv F.toLift y)| ≤ K * |x - y| := by
  set φ := fun x => Real.log (deriv F.toLift x) with hφ
  have hc : ContDiff ℝ 1 φ := contDiff_logDeriv F
  have hper : Function.Periodic (deriv φ) 1 := by
    intro x
    have h1 : deriv (fun y => φ (y + 1)) x = deriv φ (x + 1) := deriv_comp_add_const _ _ _
    have h2 : (fun y => φ (y + 1)) = φ := funext fun y => by simp [hφ, deriv_toLift_periodic]
    rw [h2] at h1
    exact h1.symm
  obtain ⟨K, hK⟩ := (hper.compact_of_continuous one_ne_zero
    (hc.continuous_deriv le_rfl)).isBounded.exists_norm_le
  refine ⟨max K 0, le_max_right _ _, fun x y => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.univ) (C := max K 0)
    (fun z _ => hc.differentiable (by norm_num) z)
    (fun z _ => (hK _ ⟨z, rfl⟩).trans (le_max_left K 0)) convex_univ (Set.mem_univ y)
    (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using this

private lemma hasDerivAt_iterate (n : ℕ) (x : ℝ) :
    HasDerivAt (F.toLift^[n]) (∏ i ∈ Finset.range n, deriv F.toLift (F.toLift^[i] x)) x := by
  induction n with
  | zero => simpa using hasDerivAt_id x
  | succ n ih =>
    rw [Finset.prod_range_succ, Function.iterate_succ']
    have hf := (analyticAt_toLift F (F.toLift^[n] x)).differentiableAt.hasDerivAt
    convert hf.comp x ih using 1
    ring

private lemma prod_deriv_pos (n : ℕ) (x : ℝ) :
    0 < ∏ i ∈ Finset.range n, deriv F.toLift (F.toLift^[i] x) :=
  Finset.prod_pos fun _ _ => deriv_toLift_pos F _

private lemma log_prod_deriv_sub_le {K : ℝ} (hK : ∀ x y : ℝ,
    |Real.log (deriv F.toLift x) - Real.log (deriv F.toLift y)| ≤ K * |x - y|) (q : ℕ)
    (x y : ℝ) :
    |Real.log (∏ i ∈ Finset.range q, deriv F.toLift (F.toLift^[i] x)) -
        Real.log (∏ i ∈ Finset.range q, deriv F.toLift (F.toLift^[i] y))| ≤
      K * ∑ i ∈ Finset.range q, |F.toLift^[i] x - F.toLift^[i] y| := by
  rw [Real.log_prod (fun i _ => (deriv_toLift_pos F _).ne'),
    Real.log_prod (fun i _ => (deriv_toLift_pos F _).ne'), ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hK _ _)

/-- Open intervals whose integer translates are pairwise disjoint have total length at most `2`. -/
private lemma total_length_le_two {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, ∀ m : ℤ, ∀ z : ℝ, z ∈ Set.Ioo (a i + m) (b i + m) →
      z ∈ Set.Ioo (a j) (b j) → i = j ∧ m = 0) :
    ∑ i ∈ s, (b i - a i) ≤ 2 := by
  classical
  have hle1 : ∀ i ∈ s, b i - a i ≤ 1 := by
    intro i hi
    by_contra hcon
    have hz := hdisj i hi i hi 1 ((a i + 1 + b i) / 2)
      ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by linarith, by linarith⟩
    exact one_ne_zero hz.2
  set A : ι → Set ℝ := fun i => Set.Ioo (a i - ⌊a i⌋) (b i - ⌊a i⌋) with hA
  have hpd : Set.PairwiseDisjoint (↑s) A := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun z hz1 hz2 => hij ?_
    have := hdisj i hi j hj (⌊a j⌋ - ⌊a i⌋) (z + ⌊a j⌋)
      ⟨by push_cast; linarith [hz1.1], by push_cast; linarith [hz1.2]⟩
      ⟨by linarith [hz2.1], by linarith [hz2.2]⟩
    exact this.1
  have hsub : (⋃ i ∈ s, A i) ⊆ Set.Ioo 0 2 := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i, hi, hz⟩ := hz
    have h1 := Int.floor_le (a i)
    have h2 := Int.lt_floor_add_one (a i)
    have h3 := hle1 i hi
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hmeas := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hpd
    (fun i _ => measurableSet_Ioo)
  have hmono := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hmeas, Real.volume_Ioo] at hmono
  simp only [hA, Real.volume_Ioo, sub_sub_sub_cancel_right] at hmono
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => sub_nonneg.mpr (hab i hi))] at hmono
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hmono
  linarith

/-- For irrational `α`, for every `N` there is `q > N` such that `q * α` is strictly closer to an
integer than `k * α` for every `1 ≤ k < q`. -/
private lemma exists_record {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ ∀ k : ℕ, 1 ≤ k → k < q →
      |(q : ℝ) * α - round ((q : ℝ) * α)| < |(k : ℝ) * α - round ((k : ℝ) * α)| := by
  classical
  set d : ℕ → ℝ := fun k => |(k : ℝ) * α - round ((k : ℝ) * α)| with hd
  have hdpos : ∀ k : ℕ, 1 ≤ k → 0 < d k := by
    intro k hk
    refine abs_pos.mpr (sub_ne_zero.mpr ?_)
    exact (hα.natCast_mul (by omega)).ne_int _
  -- a positive lower bound for `d` on `[1, N]`
  obtain ⟨ε, hε, hεN⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ε ≤ d k := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact ⟨1, one_pos, fun k hk hkN => by omega⟩
    · obtain ⟨k1, hk1, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 N) d
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
      exact ⟨d k1, hdpos k1 (Finset.mem_Icc.mp hk1).1,
        fun k hk hkN => hmin k (Finset.mem_Icc.mpr ⟨hk, hkN⟩)⟩
  -- a return closer than `ε`
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨k0, hk0, hk0n, hk0d⟩ := Real.exists_nat_abs_mul_sub_round_le α (Nat.succ_pos n)
  have hk0ε : d k0 < ε := by
    have : 1 / ((n.succ : ℕ) + 1 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith
    exact lt_of_le_of_lt (hk0d.trans this) hn
  obtain ⟨k1, hk1, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 k0) d
    ⟨k0, Finset.mem_Icc.mpr ⟨hk0, le_rfl⟩⟩
  have hex : ∃ k : ℕ, 1 ≤ k ∧ d k ≤ d k1 := ⟨k1, (Finset.mem_Icc.mp hk1).1, le_rfl⟩
  set q := Nat.find hex with hq
  obtain ⟨hq1, hqd⟩ := Nat.find_spec hex
  have hqk1 : q ≤ k1 := Nat.find_min' hex ⟨(Finset.mem_Icc.mp hk1).1, le_rfl⟩
  have hk1k0 := (Finset.mem_Icc.mp hk1).2
  refine ⟨q, ?_, fun k hk hkq => ?_⟩
  · by_contra hqN
    have := hεN q hq1 (by omega)
    have := hmin k0 (Finset.mem_Icc.mpr ⟨hk0, le_rfl⟩)
    linarith
  · have hnot := Nat.find_min hex hkq
    have hk' : ¬ d k ≤ d k1 := fun h => hnot ⟨hk, h⟩
    exact lt_of_le_of_lt hqd (not_le.mp hk')

private lemma dense_of_invariant {α : ℝ} (hα : Irrational α) {S : Set ℝ} {s0 : ℝ} (hs0 : s0 ∈ S)
    (hpa : ∀ s ∈ S, s + α ∈ S) (hma : ∀ s ∈ S, s - α ∈ S) (hp1 : ∀ s ∈ S, s + 1 ∈ S)
    (hm1 : ∀ s ∈ S, s - 1 ∈ S) : Dense S := by
  have hA : ∀ n : ℤ, s0 + n * α ∈ S := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using hs0
    | succ n ih => have := hpa _ ih; push_cast at this ⊢; convert this using 1; ring
    | pred n ih => have := hma _ ih; push_cast at this ⊢; convert this using 1; ring
  have hB : ∀ n m : ℤ, s0 + (n * α + m) ∈ S := by
    intro n m
    induction m using Int.induction_on with
    | zero => simpa using hA n
    | succ m ih => have := hp1 _ ih; push_cast at this ⊢; convert this using 1; ring
    | pred m ih => have := hm1 _ ih; push_cast at this ⊢; convert this using 1; ring
  have hD : Dense ((AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ)) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
  have hS : Dense ((fun t => s0 + t) '' (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ)) :=
    DenseRange.dense_image (Function.Surjective.denseRange fun y => ⟨y - s0, by ring⟩)
      (continuous_const.add continuous_id) hD
  refine hS.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨n, m, rfl⟩ := AddSubgroup.mem_closure_pair.mp ht
  simpa [zsmul_eq_mul] using hB n m

/-- The lift as a Mathlib degree-one lift. -/
private def toDeg1 : CircleDeg1Lift := ⟨⟨F.toLift, F.strictly_mono.monotone⟩, F.lift_periodic⟩

private lemma exists_semiconj {α : ℝ} (hF : HasRotationNumber F.toLift α) :
    ∃ h : CircleDeg1Lift, ∀ x, h (F.toLift x) = h x + α := by
  have hcoe : ∀ n : ℕ, ((toDeg1 F) ^ n) 0 = F.toLift^[n] 0 := fun n => by
    rw [CircleDeg1Lift.coe_pow]; rfl
  have hτ : CircleDeg1Lift.translationNumber (toDeg1 F) = α :=
    tendsto_nhds_unique ((toDeg1 F).tendsto_translationNumber 0)
      ((hF 0).congr fun n => by rw [hcoe])
  have hb1 : Function.Bijective (toDeg1 F) :=
    ⟨F.strictly_mono.injective, fun y => ⟨F.invLift y, F.right_inv y⟩⟩
  have hb2 : Function.Bijective
      ((CircleDeg1Lift.translate (Multiplicative.ofAdd α) : CircleDeg1Liftˣ) : CircleDeg1Lift) := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨y - α, ?_⟩⟩
    · simpa [CircleDeg1Lift.translate_apply] using hxy
    · simp [CircleDeg1Lift.translate_apply]
  obtain ⟨h, hh⟩ := CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq hb1 hb2
    (by rw [hτ, CircleDeg1Lift.translationNumber_translate])
  refine ⟨h, fun x => ?_⟩
  have := hh x
  simp only [CircleDeg1Lift.translate_apply] at this
  rw [show toDeg1 F x = F.toLift x from rfl] at this
  linarith

private lemma iterate_add_int (n : ℕ) (x : ℝ) (m : ℤ) :
    F.toLift^[n] (x + m) = F.toLift^[n] x + m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      map_add_int_of_periodic F.lift_periodic]

private lemma deriv_toLift_add_int (x : ℝ) (m : ℤ) :
    deriv F.toLift (x + m) = deriv F.toLift x := by
  have h1 : deriv (fun y => F.toLift (y + m)) x = deriv F.toLift (x + m) :=
    deriv_comp_add_const _ _ _
  have h2 : (fun y => F.toLift (y + m)) = fun y => F.toLift y + m :=
    funext fun y => map_add_int_of_periodic F.lift_periodic y m
  rw [h2, deriv_add_const] at h1
  exact h1.symm

private lemma prod_deriv_add_int (q : ℕ) (x : ℝ) (m : ℤ) :
    ∏ i ∈ Finset.range q, deriv F.toLift (F.toLift^[i] (x + m)) =
      ∏ i ∈ Finset.range q, deriv F.toLift (F.toLift^[i] x) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [iterate_add_int, deriv_toLift_add_int]

private lemma semiconj_iterate {α : ℝ} {h : ℝ → ℝ} (hh : ∀ x, h (F.toLift x) = h x + α)
    (n : ℕ) (x : ℝ) : h (F.toLift^[n] x) = h x + n * α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hh, ih]
    push_cast
    ring

private lemma semiconj_inv_iterate {α : ℝ} {h : ℝ → ℝ} (hh : ∀ x, h (F.toLift x) = h x + α)
    (n : ℕ) (x : ℝ) : h (F.invLift^[n] x) = h x - n * α := by
  have hg : ∀ y, h (F.invLift y) = h y - α := fun y => by
    have := hh (F.invLift y)
    rw [F.right_inv] at this
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hg, ih]
    push_cast
    ring

private lemma irrational_aux {α : ℝ} (hα : Irrational α) (k m : ℤ) (h : (k : ℝ) * α = m) :
    k = 0 ∧ m = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul] at h
    exact ⟨rfl, by exact_mod_cast h.symm⟩
  · exact absurd h ((hα.intCast_mul hk).ne_int m)

/-- The first `q` iterates of two points of an interval on which `h` is constant move them by a
total of at most `2`. -/
private lemma sum_abs_iterate_wandering {α : ℝ} (hα : Irrational α) (h : CircleDeg1Lift)
    (hh : ∀ x, h (F.toLift x) = h x + α) {a b : ℝ} (hab : a ≤ b)
    (hconst : ∀ z, a ≤ z → z ≤ b → h z = h a) {ξ η : ℝ} (hξ : ξ ∈ Set.Icc a b)
    (hη : η ∈ Set.Icc a b) (q : ℕ) :
    ∑ i ∈ Finset.range q, |F.toLift^[i] ξ - F.toLift^[i] η| ≤ 2 := by
  have hmono : ∀ i : ℕ, Monotone (F.toLift^[i]) := fun i => F.strictly_mono.monotone.iterate i
  have hval : ∀ i : ℕ, ∀ z, F.toLift^[i] a ≤ z → z ≤ F.toLift^[i] b → h z = h a + i * α := by
    intro i z h1 h2
    have e1 := semiconj_iterate F hh i a
    have e2 := semiconj_iterate F hh i b
    rw [hconst b hab le_rfl] at e2
    exact le_antisymm (e2 ▸ h.monotone h2) (e1 ▸ h.monotone h1)
  have hlo : ∀ i : ℕ, F.toLift^[i] a ≤ min (F.toLift^[i] ξ) (F.toLift^[i] η) :=
    fun i => le_min (hmono i hξ.1) (hmono i hη.1)
  have hhi : ∀ i : ℕ, max (F.toLift^[i] ξ) (F.toLift^[i] η) ≤ F.toLift^[i] b :=
    fun i => max_le (hmono i hξ.2) (hmono i hη.2)
  have key := total_length_le_two (Finset.range q)
    (fun i => min (F.toLift^[i] ξ) (F.toLift^[i] η))
    (fun i => max (F.toLift^[i] ξ) (F.toLift^[i] η)) (fun i _ => min_le_max) ?_
  · simpa only [max_sub_min_eq_abs, abs_sub_comm] using key
  · intro i _ j _ m z hz1 hz2
    have hi : h (z - m) = h a + i * α :=
      hval i (z - m) ((hlo i).trans (by linarith [hz1.1])) (by linarith [hz1.2, hhi i])
    have hj : h z = h a + j * α :=
      hval j z ((hlo j).trans hz2.1.le) (hz2.2.le.trans (hhi j))
    have hshift : h (z - m) = h z - m := by
      have := map_add_int_of_periodic h.map_add_one (z - m) m
      rw [sub_add_cancel] at this
      linarith
    obtain ⟨hk, hm⟩ := irrational_aux hα ((i : ℤ) - j) (-m) (by push_cast; linarith)
    exact ⟨by omega, by omega⟩

/-- At a closest return `q`, the first `q` iterates of `x` and of `F⁻ᵠ(x) + p` move by a total of
at most `2`, where `p` is the integer closest to `q α`. -/
private lemma sum_abs_iterate_record {α : ℝ} (h : CircleDeg1Lift)
    (hh : ∀ x, h (F.toLift x) = h x + α) {q : ℕ}
    (hrec : ∀ k : ℕ, 1 ≤ k → k < q →
      |(q : ℝ) * α - round ((q : ℝ) * α)| < |(k : ℝ) * α - round ((k : ℝ) * α)|) (x : ℝ) :
    ∑ i ∈ Finset.range q,
      |F.toLift^[i] x - F.toLift^[i] (F.invLift^[q] x + round ((q : ℝ) * α))| ≤ 2 := by
  set p := round ((q : ℝ) * α) with hp
  set δ := (q : ℝ) * α - p with hδdef
  set y := F.invLift^[q] x + p with hy
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round _
  have hfx : ∀ i : ℕ, h (F.toLift^[i] x) = h x + i * α := fun i => semiconj_iterate F hh i x
  have hfy : ∀ i : ℕ, h (F.toLift^[i] y) = h x + i * α - δ := by
    intro i
    rw [hy, iterate_add_int, map_add_int_of_periodic h.map_add_one, semiconj_iterate F hh,
      semiconj_inv_iterate F hh, hδdef]
    ring
  have hpiece : ∀ i : ℕ, ∀ z, min (F.toLift^[i] x) (F.toLift^[i] y) ≤ z →
      z ≤ max (F.toLift^[i] x) (F.toLift^[i] y) →
      min (h x + i * α) (h x + i * α - δ) ≤ h z ∧ h z ≤ max (h x + i * α) (h x + i * α - δ) := by
    intro i z h1 h2
    have e1 := h.monotone h1
    have e2 := h.monotone h2
    rw [Monotone.map_min h.monotone, hfx, hfy] at e1
    rw [Monotone.map_max h.monotone, hfx, hfy] at e2
    exact ⟨e1, e2⟩
  have key := total_length_le_two (Finset.range q)
    (fun i => min (F.toLift^[i] x) (F.toLift^[i] y))
    (fun i => max (F.toLift^[i] x) (F.toLift^[i] y)) (fun i _ => min_le_max) ?_
  · simpa only [max_sub_min_eq_abs, abs_sub_comm] using key
  · intro i hi j hj m z hz1 hz2
    simp only [Finset.mem_range] at hi hj
    have hzi := hpiece i (z - m) (by linarith [hz1.1]) (by linarith [hz1.2])
    have hzj := hpiece j z hz2.1.le hz2.2.le
    have hshift : h (z - m) = h z - m := by
      have := map_add_int_of_periodic h.map_add_one (z - m) m
      rw [sub_add_cancel] at this
      linarith
    rw [hshift] at hzi
    have hbound : |((i : ℝ) - j) * α + m| ≤ |δ| := by
      rcases le_total 0 δ with hδ0 | hδ0
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hzi hzj
        rw [abs_of_nonneg hδ0, abs_le]
        constructor <;> nlinarith [hzi.1, hzi.2, hzj.1, hzj.2]
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hzi hzj
        rw [abs_of_nonpos hδ0, abs_le]
        constructor <;> nlinarith [hzi.1, hzi.2, hzj.1, hzj.2]
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      have hm : |(m : ℝ)| ≤ 1 / 2 := by simpa using hbound.trans hδ
      by_contra hm0
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      linarith
    · exfalso
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hk := hrec (j - i) (by omega) (by omega)
        have hle : |((j - i : ℕ) : ℝ) * α - round (((j - i : ℕ) : ℝ) * α)| ≤
            |((i : ℝ) - j) * α + m| := by
          calc _ ≤ |((j - i : ℕ) : ℝ) * α - (m : ℤ)| := round_le _ _
            _ = |((i : ℝ) - j) * α + m| := by
              rw [Nat.cast_sub hlt.le, show ((j : ℝ) - i) * α - m = -(((i : ℝ) - j) * α + m) by
                ring, abs_neg]
        linarith
      · have hk := hrec (i - j) (by omega) (by omega)
        have hle : |((i - j : ℕ) : ℝ) * α - round (((i - j : ℕ) : ℝ) * α)| ≤
            |((i : ℝ) - j) * α + m| := by
          calc _ ≤ |((i - j : ℕ) : ℝ) * α - ((-m : ℤ) : ℝ)| := round_le _ _
            _ = |((i : ℝ) - j) * α + m| := by
              rw [Nat.cast_sub hlt.le]; push_cast; ring_nf
        linarith

/-- **Denjoy's theorem**, in the form used here: a degree-one semiconjugacy from the lift to an
irrational rotation is injective. -/
private lemma denjoy_injective {α : ℝ} (hα : Irrational α) {h : CircleDeg1Lift}
    (hh : ∀ x, h (F.toLift x) = h x + α) : Function.Injective h := by
  intro a' b' hab'
  by_contra hne
  obtain ⟨a, b, hab, hheq⟩ : ∃ a b : ℝ, a < b ∧ h a = h b := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a', b', hlt, hab'⟩
    · exact ⟨b', a', hlt, hab'.symm⟩
  have hconst : ∀ z, a ≤ z → z ≤ b → h z = h a := fun z h1 h2 =>
    le_antisymm (hheq ▸ h.monotone h2) (h.monotone h1)
  obtain ⟨K, hK0, hK⟩ := logDeriv_lipschitz F
  have hgmono : StrictMono F.invLift := by
    intro x y hxy
    refine lt_of_not_ge fun hle => ?_
    have := F.strictly_mono.monotone hle
    rw [F.right_inv, F.right_inv] at this
    linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hE : 0 < Real.exp (-(2 * K)) := Real.exp_pos _
  -- the key inequality at a closest return
  have hkey : ∀ q : ℕ, (∀ k : ℕ, 1 ≤ k → k < q →
      |(q : ℝ) * α - round ((q : ℝ) * α)| < |(k : ℝ) * α - round ((k : ℝ) * α)|) →
      2 * Real.exp (-(2 * K)) * (b - a) ≤
        (F.toLift^[q] b - F.toLift^[q] a) + (F.invLift^[q] b - F.invLift^[q] a) := by
    intro q hrec
    set u : ℝ → ℝ := fun y => ∏ i ∈ Finset.range q, deriv F.toLift (F.toLift^[i] y) with hu
    have hu_pos : ∀ y, 0 < u y := fun y => prod_deriv_pos F q y
    have hu_deriv : ∀ y, HasDerivAt (F.toLift^[q]) (u y) y := fun y => hasDerivAt_iterate F q y
    have hfq_cont : Continuous (F.toLift^[q]) := (continuous_toLift F).iterate q
    have hfg : ∀ y, F.toLift^[q] (F.invLift^[q] y) = y :=
      Function.RightInverse.iterate F.right_inv q
    have hgf : ∀ y, F.invLift^[q] (F.toLift^[q] y) = y :=
      Function.LeftInverse.iterate F.left_inv q
    have hfq_mono : StrictMono (F.toLift^[q]) := F.strictly_mono.iterate q
    have hgq_mono : StrictMono (F.invLift^[q]) := hgmono.iterate q
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (F.toLift^[q]) u hab
      hfq_cont.continuousOn (fun y _ => hu_deriv y)
    have hgab : F.invLift^[q] a < F.invLift^[q] b := hgq_mono hab
    obtain ⟨ζ, hζ, hζeq⟩ := exists_hasDerivAt_eq_slope (F.toLift^[q]) u hgab
      hfq_cont.continuousOn (fun y _ => hu_deriv y)
    rw [hfg, hfg] at hζeq
    set η := F.toLift^[q] ζ with hη
    have hηζ : F.invLift^[q] η = ζ := hgf ζ
    have hηab : η ∈ Set.Icc a b := by
      constructor
      · have := hfq_mono hζ.1
        rw [hfg] at this
        exact this.le
      · have := hfq_mono hζ.2
        rw [hfg] at this
        exact this.le
    have hD1 : |Real.log (u ξ) - Real.log (u η)| ≤ K * 2 := by
      have h1 := log_prod_deriv_sub_le F hK q ξ η
      have hs := sum_abs_iterate_wandering F hα h hh hab.le hconst
        (Set.Ioo_subset_Icc_self hξ) hηab q
      calc _ ≤ _ := h1
        _ ≤ K * 2 := by gcongr
    have hD2 : |Real.log (u η) - Real.log (u ζ)| ≤ K * 2 := by
      have h1 := log_prod_deriv_sub_le F hK q η (F.invLift^[q] η + round ((q : ℝ) * α))
      have hs := sum_abs_iterate_record F h hh hrec η
      rw [prod_deriv_add_int] at h1
      rw [hηζ] at h1 hs
      calc _ ≤ _ := h1
        _ ≤ K * 2 := by gcongr
    have hξη : Real.exp (-(2 * K)) * u η ≤ u ξ := by
      have h1 : Real.log (u η) - 2 * K ≤ Real.log (u ξ) := by
        have := (abs_le.mp hD1).1
        linarith
      calc Real.exp (-(2 * K)) * u η = Real.exp (Real.log (u η) - 2 * K) := by
            rw [Real.exp_sub, Real.exp_log (hu_pos η), Real.exp_neg, div_eq_mul_inv, mul_comm]
        _ ≤ Real.exp (Real.log (u ξ)) := Real.exp_le_exp.mpr h1
        _ = u ξ := Real.exp_log (hu_pos ξ)
    have hζη : Real.exp (-(2 * K)) * u ζ ≤ u η := by
      have h1 : Real.log (u ζ) - 2 * K ≤ Real.log (u η) := by
        have := (abs_le.mp hD2).1
        linarith
      calc Real.exp (-(2 * K)) * u ζ = Real.exp (Real.log (u ζ) - 2 * K) := by
            rw [Real.exp_sub, Real.exp_log (hu_pos ζ), Real.exp_neg, div_eq_mul_inv, mul_comm]
        _ ≤ Real.exp (Real.log (u η)) := Real.exp_le_exp.mpr h1
        _ = u η := Real.exp_log (hu_pos η)
    have hgpos : 0 < F.invLift^[q] b - F.invLift^[q] a := sub_pos.mpr hgab
    have h1 : F.toLift^[q] b - F.toLift^[q] a = u ξ * (b - a) := by
      rw [hξeq]
      field_simp
    have h2 : F.invLift^[q] b - F.invLift^[q] a = (b - a) / u ζ := by
      rw [hζeq]
      field_simp
    rw [h1, h2]
    have ht : 0 < u η := hu_pos η
    have hζpos := hu_pos ζ
    have h3 : Real.exp (-(2 * K)) * (b - a) / u η ≤ (b - a) / u ζ := by
      rw [div_le_div_iff₀ ht hζpos]
      nlinarith
    have h4 : Real.exp (-(2 * K)) * u η * (b - a) ≤ u ξ * (b - a) := by nlinarith
    have h5 : 2 ≤ u η + 1 / u η := by
      have : u η + 1 / u η - 2 = (u η - 1) ^ 2 / u η := by
        field_simp
        ring
      have : 0 ≤ (u η - 1) ^ 2 / u η := by positivity
      linarith
    calc 2 * Real.exp (-(2 * K)) * (b - a)
        ≤ Real.exp (-(2 * K)) * (b - a) * (u η + 1 / u η) := by
          have := mul_le_mul_of_nonneg_left h5 (mul_pos hE hba).le
          linarith
      _ = Real.exp (-(2 * K)) * u η * (b - a) + Real.exp (-(2 * K)) * (b - a) / u η := by
        field_simp
      _ ≤ u ξ * (b - a) + (b - a) / u ζ := by linarith
  -- infinitely many closest returns
  set R : Set ℕ := {q | 1 ≤ q ∧ ∀ k : ℕ, 1 ≤ k → k < q →
      |(q : ℝ) * α - round ((q : ℝ) * α)| < |(k : ℝ) * α - round ((k : ℝ) * α)|} with hR
  have hRinf : R.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨q, hNq, hq⟩ := exists_record hα N
    exact ⟨q, ⟨by omega, hq⟩, hNq⟩
  set c0 := 2 * Real.exp (-(2 * K)) * (b - a) with hc0
  have hc0pos : 0 < c0 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c0)
  obtain ⟨t, htR, htcard⟩ := hRinf.exists_subset_card_eq N
  have hlow : (N : ℝ) * c0 ≤ ∑ q ∈ t,
      ((F.toLift^[q] b - F.toLift^[q] a) + (F.invLift^[q] b - F.invLift^[q] a)) := by
    calc (N : ℝ) * c0 = ∑ _q ∈ t, c0 := by rw [Finset.sum_const, htcard, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun q hq => hkey q (htR hq).2
  set A : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n => F.toLift^[n] a) (fun n => F.invLift^[n] a) with hA
  set B : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n => F.toLift^[n] b) (fun n => F.invLift^[n] b) with hB
  set v : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n => (n : ℝ) * α) (fun n => -((n : ℝ) * α)) with hv
  have hval : ∀ i, ∀ z, A i ≤ z → z ≤ B i → h z = h a + v i := by
    intro i z h1 h2
    cases i with
    | inl n =>
      have e1 := semiconj_iterate F hh n a
      have e2 := semiconj_iterate F hh n b
      rw [hconst b hab.le le_rfl] at e2
      exact le_antisymm (e2 ▸ h.monotone h2) (e1 ▸ h.monotone h1)
    | inr n =>
      have e1 := semiconj_inv_iterate F hh n a
      have e2 := semiconj_inv_iterate F hh n b
      rw [hconst b hab.le le_rfl] at e2
      have hvn : v (Sum.inr n) = -((n : ℝ) * α) := rfl
      rw [hvn, ← sub_eq_add_neg]
      exact le_antisymm (e2 ▸ h.monotone h2) (e1 ▸ h.monotone h1)
  have hAB : ∀ i, A i ≤ B i := by
    intro i
    cases i with
    | inl n => exact (F.strictly_mono.monotone.iterate n) hab.le
    | inr n => exact (hgmono.monotone.iterate n) hab.le
  have hmemR : ∀ i ∈ t.disjSum t, 1 ≤ Sum.elim id id i := by
    intro i hi
    cases i with
    | inl n => exact (htR (Finset.inl_mem_disjSum.mp hi)).1
    | inr n => exact (htR (Finset.inr_mem_disjSum.mp hi)).1
  have key := total_length_le_two (t.disjSum t) A B (fun i _ => hAB i) ?_
  · rw [Finset.sum_disjSum] at key
    rw [Finset.sum_add_distrib] at hlow
    have hN2 : 2 < (N : ℝ) * c0 := by
      rw [div_lt_iff₀ hc0pos] at hN
      linarith
    simp only [hA, hB, Sum.elim_inl, Sum.elim_inr] at key
    linarith
  · intro i hi j hj m z hz1 hz2
    have hzi := hval i (z - m) (by linarith [hz1.1]) (by linarith [hz1.2])
    have hzj := hval j z hz2.1.le hz2.2.le
    have hshift : h (z - m) = h z - m := by
      have := map_add_int_of_periodic h.map_add_one (z - m) m
      rw [sub_add_cancel] at this
      linarith
    have hvij : v i + m = v j := by linarith
    have hi1 := hmemR i hi
    have hj1 := hmemR j hj
    cases i with
    | inl n =>
      cases j with
      | inl n' =>
        have hv' : (n : ℝ) * α + m = (n' : ℝ) * α := hvij
        obtain ⟨hk, hm⟩ := irrational_aux hα ((n : ℤ) - n') (-m) (by push_cast; linarith)
        exact ⟨by rw [show n = n' by omega], by omega⟩
      | inr n' =>
        have hv' : (n : ℝ) * α + m = -((n' : ℝ) * α) := hvij
        obtain ⟨hk, -⟩ := irrational_aux hα ((n : ℤ) + n') (-m) (by push_cast; linarith)
        simp only [Sum.elim_inl, Sum.elim_inr, id] at hi1 hj1
        omega
    | inr n =>
      cases j with
      | inl n' =>
        have hv' : -((n : ℝ) * α) + m = (n' : ℝ) * α := hvij
        obtain ⟨hk, -⟩ := irrational_aux hα ((n : ℤ) + n') m (by push_cast; linarith)
        simp only [Sum.elim_inl, Sum.elim_inr, id] at hi1 hj1
        omega
      | inr n' =>
        have hv' : -((n : ℝ) * α) + m = -((n' : ℝ) * α) := hvij
        obtain ⟨hk, hm⟩ := irrational_aux hα ((n' : ℤ) - n) (-m) (by push_cast; linarith)
        exact ⟨by rw [show n = n' by omega], by omega⟩

end Denjoy

private lemma exists_rotation_coordinate (F : AnalyticCircleDiffeo) {α : ℝ} (hα : Irrational α)
    (hF : HasRotationNumber F.toLift α) :
    ∃ h : ℝ → ℝ, Continuous h ∧ StrictMono h ∧ (∀ x, h (x + 1) = h x + 1) ∧
      ∀ x, h (F.toLift x) = h x + α := by
  obtain ⟨h, hh⟩ := exists_semiconj F hF
  have hdense : DenseRange h := by
    refine dense_of_invariant hα (s0 := h 0) ⟨0, rfl⟩ ?_ ?_ ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨F.toLift x, hh x⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨F.invLift x, ?_⟩
      have := hh (F.invLift x)
      rw [F.right_inv] at this
      linarith
    · rintro _ ⟨x, rfl⟩
      exact ⟨x + 1, h.map_add_one x⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨x - 1, ?_⟩
      have := h.map_add_one (x - 1)
      rw [sub_add_cancel] at this
      linarith
  exact ⟨h, h.monotone.continuous_of_denseRange hdense,
    h.monotone.strictMono_of_injective (denjoy_injective F hα hh), h.map_add_one, hh⟩

/-! ### Complex extension of iterates -/

/-- A second-order Taylor bound on a disc. -/
private lemma taylor_two {G : ℂ → ℂ} {c : ℂ} {ρ M : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball c ρ))
    (hM : ∀ w ∈ Metric.ball c ρ, ‖deriv (deriv G) w‖ ≤ M) {w : ℂ} (hw : w ∈ Metric.ball c ρ) :
    ‖G w - G c - deriv G c * (w - c)‖ ≤ M * ‖w - c‖ ^ 2 := by
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg hw
  have hc : c ∈ Metric.ball c ρ := Metric.mem_ball_self hρ
  have hA : AnalyticOnNhd ℂ G (Metric.ball c ρ) := hG.analyticOnNhd Metric.isOpen_ball
  have hd1 : ∀ u ∈ Metric.ball c ρ, ‖deriv G u - deriv G c‖ ≤ M * ‖u - c‖ := by
    intro u hu
    exact Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv G)
      (fun v hv => (hA v hv).deriv.differentiableAt) hM (convex_ball c ρ) hc hu
  set S := Metric.closedBall c ‖w - c‖ with hS
  have hSsub : S ⊆ Metric.ball c ρ :=
    Metric.closedBall_subset_ball (by simpa [dist_eq_norm] using hw)
  have hφ : ∀ u ∈ S, DifferentiableAt ℂ (fun v => G v - deriv G c * v) u :=
    fun u hu => ((hA u (hSsub hu)).differentiableAt).sub (differentiableAt_id.const_mul _)
  have hbound : ∀ u ∈ S, ‖deriv (fun v => G v - deriv G c * v) u‖ ≤ M * ‖w - c‖ := by
    intro u hu
    have hderiv : deriv (fun v => G v - deriv G c * v) u = deriv G u - deriv G c := by
      have := ((hA u (hSsub hu)).differentiableAt.hasDerivAt.sub
        ((hasDerivAt_id u).const_mul (deriv G c))).deriv
      rw [show (fun v => G v - deriv G c * v) = G - fun y => deriv G c * id y from rfl, this,
        mul_one]
    rw [hderiv]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c hc)
    refine (hd1 u (hSsub hu)).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    simpa [hS, dist_eq_norm] using hu
  have hwS : w ∈ S := by
    rw [hS, Metric.mem_closedBall, dist_eq_norm]
  have := Convex.norm_image_sub_le_of_norm_deriv_le (x := c) (y := w) hφ hbound
    (convex_closedBall c _) (Metric.mem_closedBall_self (norm_nonneg _)) hwS
  calc ‖G w - G c - deriv G c * (w - c)‖
      = ‖(G w - deriv G c * w) - (G c - deriv G c * c)‖ := by congr 1; ring
    _ ≤ M * ‖w - c‖ * ‖w - c‖ := this
    _ = M * ‖w - c‖ ^ 2 := by ring

/-- A complex function agreeing on the reals with a real function has the same derivative at real
points. -/
private lemma deriv_eq_of_eq_on_reals {G : ℂ → ℂ} {f : ℝ → ℝ} {y ρ : ℝ} (hρ : 0 < ρ)
    (hG : DifferentiableOn ℂ G (Metric.ball (y : ℂ) ρ))
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (y : ℂ) ρ → G t = f t)
    (hf : DifferentiableAt ℝ f y) : deriv G y = ((deriv f y : ℝ) : ℂ) := by
  have hy : (y : ℂ) ∈ Metric.ball (y : ℂ) ρ := Metric.mem_ball_self hρ
  have h1 : HasDerivAt (fun t : ℝ => G t) (deriv G y) y :=
    ((hG.differentiableAt (Metric.isOpen_ball.mem_nhds hy)).hasDerivAt).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (f t : ℂ)) ((deriv f y : ℝ) : ℂ) y :=
    hf.hasDerivAt.ofReal_comp
  have heq : (fun t : ℝ => G t) =ᶠ[nhds y] (fun t : ℝ => (f t : ℂ)) := by
    have hmem : ∀ᶠ t in nhds y, ((t : ℝ) : ℂ) ∈ Metric.ball (y : ℂ) ρ :=
      (Complex.continuous_ofReal.tendsto y).eventually (Metric.isOpen_ball.mem_nhds hy)
    filter_upwards [hmem] with t ht
    exact hreal t ht
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- A real function analytic at `x` is the restriction to the reals of a complex function that is
differentiable on a disc around `x`. -/
private lemma real_analytic_complex_extension {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    ∃ ρ > 0, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (x : ℂ) ρ) ∧
      ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) ρ → G y = f y := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr : (0 : ℝ) < r := by exact_mod_cast hr0
  -- the real Taylor coefficients, as a complex scalar series
  let c : ℕ → ℝ := fun n => p n (fun _ => 1)
  let P : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))
  have hc : ∀ n, ‖P n‖ ≤ ‖p n‖ := by
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    calc ‖c n‖ ≤ ‖p n‖ * ∏ _i : Fin n, ‖(1 : ℝ)‖ := (p n).le_opNorm _
      _ = ‖p n‖ := by simp
  have hrad : (r : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable ?_
    refine (p.summable_norm_mul_pow (hrR.trans_le hp.r_le)).of_nonneg_of_le
      (fun _ => by positivity) fun n => ?_
    exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
  have hball := (P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hr0) hrad)).comp_sub
    (x : ℂ)
  refine ⟨r, hr, fun z => P.sum (z - x), ?_, ?_⟩
  · refine hball.analyticOnNhd.mono ?_
    intro z hz
    have : z ∈ Metric.eball (x : ℂ) r := by
      rw [Metric.mem_eball, edist_dist]
      exact ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg ENNReal.coe_ne_top |>.mpr (by
        simpa using hz)
    rw [zero_add]
    exact Metric.eball_subset_eball hrad this
  · intro y hy
    have hyr : ‖y - x‖ < r := by
      have := hy
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at this
      exact this
    have hmem : y - x ∈ Metric.eball (0 : ℝ) R := by
      refine Metric.eball_subset_eball hrR.le ?_
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg _) ENNReal.coe_ne_top |>.mpr
        (by simpa using hyr)
    have hsum := hp.hasSum hmem
    rw [add_sub_cancel] at hsum
    have hsumC : HasSum (fun n => ((p n (fun _ => y - x) : ℝ) : ℂ)) (f y : ℂ) :=
      Complex.ofRealCLM.hasSum hsum
    refine (hsumC.congr_fun fun n => ?_).tsum_eq
    show P n (fun _ => (y : ℂ) - x) = ((p n (fun _ => y - x) : ℝ) : ℂ)
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hsmul : (fun _ : Fin n => y - x) = fun i => (y - x) • (fun _ : Fin n => (1 : ℝ)) i := by
      funext i; simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
    simp [c, smul_eq_mul, mul_comm]

private lemma exists_uniform_local_extension (F : AnalyticCircleDiffeo) :
    ∃ ρ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Metric.ball (y : ℂ) ρ) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball (y : ℂ) ρ → G t = F.toLift t) ∧
      (∀ w ∈ Metric.ball (y : ℂ) ρ, ‖deriv (deriv G) w‖ ≤ M) := by
  classical
  choose ρ hρ G hG hGreal using fun x : ℝ =>
    real_analytic_complex_extension (analyticAt_toLift F x)
  have hsub : ∀ x : ℝ, Metric.closedBall (x : ℂ) (ρ x / 2) ⊆ Metric.ball (x : ℂ) (ρ x) :=
    fun x => Metric.closedBall_subset_ball (by linarith [hρ x])
  have hbound : ∀ x : ℝ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ w ∈ Metric.closedBall (x : ℂ) (ρ x / 2), ‖deriv (deriv (G x)) w‖ ≤ B := by
    intro x
    have hcont : ContinuousOn (deriv (deriv (G x))) (Metric.closedBall (x : ℂ) (ρ x / 2)) :=
      fun w hw => ((hG x w (hsub x hw)).deriv.deriv).continuousAt.continuousWithinAt
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall (x : ℂ) (ρ x / 2)).exists_bound_of_continuousOn hcont
    exact ⟨max B 0, le_max_right _ _, fun w hw => (hB w hw).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbound
  set K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Set.Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun x : ℝ => Metric.ball (x : ℂ) (ρ x / 2))
    (fun x => Metric.isOpen_ball) (by
      rintro _ ⟨x, _, rfl⟩
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith [hρ x])⟩)
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric hKc
    (c := fun x : t => Metric.ball ((x : ℝ) : ℂ) (ρ x / 2)) (fun x => Metric.isOpen_ball) (by
      intro k hk
      have := ht hk
      simp only [Set.mem_iUnion] at this ⊢
      obtain ⟨x, hx, hkx⟩ := this
      exact ⟨⟨x, hx⟩, hkx⟩)
  refine ⟨r, hr, ∑ x ∈ t, B x, Finset.sum_nonneg fun x _ => hB0 x, fun y => ?_⟩
  set n : ℤ := ⌊y⌋ with hn
  have hy0 : ((y - n : ℝ) : ℂ) ∈ K :=
    ⟨y - n, ⟨sub_nonneg.mpr (Int.floor_le y), by linarith [Int.lt_floor_add_one y]⟩, rfl⟩
  obtain ⟨⟨x, hxt⟩, hx⟩ := hball _ hy0
  have hmap : ∀ z ∈ Metric.ball (y : ℂ) r, z - n ∈ Metric.ball (x : ℂ) (ρ x / 2) := by
    intro z hz
    apply hx
    rwa [Metric.mem_ball, show ((y - n : ℝ) : ℂ) = (y : ℂ) - n by push_cast; ring,
      dist_sub_right]
  have hhalf : Metric.ball (x : ℂ) (ρ x / 2) ⊆ Metric.ball (x : ℂ) (ρ x) :=
    Metric.ball_subset_ball (by linarith [hρ x])
  refine ⟨fun z => G x (z - n) + n, ?_, ?_, ?_⟩
  · intro z hz
    have hd : DifferentiableAt ℂ (G x) (z - n) :=
      (hG x _ (hhalf (hmap z hz))).differentiableAt
    exact ((hd.comp z (differentiableAt_id.sub_const _)).add_const _).differentiableWithinAt
  · intro s hs
    have hs' := hmap s hs
    have h1 : G x ((s : ℂ) - n) = F.toLift (s - n) := by
      rw [show (s : ℂ) - n = ((s - n : ℝ) : ℂ) by push_cast; ring]
      refine hGreal x _ (hhalf ?_)
      rw [show ((s - n : ℝ) : ℂ) = (s : ℂ) - n by push_cast; ring]
      exact hs'
    have h2 := map_add_int_of_periodic F.lift_periodic (s - n) n
    rw [sub_add_cancel] at h2
    change G x ((s : ℂ) - n) + n = (F.toLift s : ℂ)
    rw [h1, h2]
    push_cast
    ring
  · intro w hw
    have h1 : deriv (fun z => G x (z - n) + n) = fun z => deriv (G x) (z - n) := by
      funext z
      rw [deriv_add_const, deriv_comp_sub_const]
    rw [h1, deriv_comp_sub_const]
    exact (hB x _ (Metric.ball_subset_closedBall (hmap w hw))).trans
      (Finset.single_le_sum (fun x _ => hB0 x) hxt)

private lemma exists_deriv_lower_bound (F : AnalyticCircleDiffeo) :
    ∃ m > 0, ∀ x, m ≤ deriv F.toLift x := by
  have hper : Function.Periodic (deriv F.toLift) 1 := deriv_toLift_periodic F
  have hcont : Continuous (deriv F.toLift) :=
    continuous_iff_continuousAt.mpr fun x => (analyticAt_toLift F x).deriv.continuousAt
  obtain ⟨_, ⟨x0, rfl⟩, hm⟩ :=
    (hper.compact_of_continuous one_ne_zero hcont).exists_isLeast (Set.range_nonempty _)
  exact ⟨deriv F.toLift x0, deriv_toLift_pos F x0, fun x => hm ⟨x, rfl⟩⟩

/-- Bounded distortion through the mean value theorem: if the first `i` iterates move `x` and `y`
by a total of at most `2`, then `(F^i)'(x) ≤ exp (2 K) · |F^i x - F^i y| / |x - y|`. -/
private lemma deriv_iterate_le_of_sum (F : AnalyticCircleDiffeo) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y : ℝ, |Real.log (deriv F.toLift x) - Real.log (deriv F.toLift y)| ≤ K * |x - y|)
    {x y : ℝ} (hxy : x ≠ y) (i : ℕ)
    (hsum : ∑ j ∈ Finset.range i, |F.toLift^[j] x - F.toLift^[j] y| ≤ 2) :
    (∏ j ∈ Finset.range i, deriv F.toLift (F.toLift^[j] x)) ≤
      Real.exp (2 * K) * |F.toLift^[i] x - F.toLift^[i] y| / |x - y| := by
  have hmono : ∀ j : ℕ, Monotone (F.toLift^[j]) := fun j => F.strictly_mono.monotone.iterate j
  have hab : min x y < max x y := by
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hlt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (F.toLift^[i])
    (fun w => ∏ j ∈ Finset.range i, deriv F.toLift (F.toLift^[j] w)) hab
    ((continuous_toLift F).iterate i).continuousOn (fun w _ => hasDerivAt_iterate F i w)
  have hlen : max x y - min x y = |x - y| := by rw [max_sub_min_eq_abs, abs_sub_comm]
  have hval : F.toLift^[i] (max x y) - F.toLift^[i] (min x y) =
      |F.toLift^[i] x - F.toLift^[i] y| := by
    rcases le_total x y with h' | h'
    · rw [max_eq_right h', min_eq_left h', abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hmono i h'))]
    · rw [max_eq_left h', min_eq_right h', abs_of_nonneg (sub_nonneg.mpr (hmono i h'))]
  rw [hval, hlen] at hξeq
  have hs : ∑ j ∈ Finset.range i, |F.toLift^[j] x - F.toLift^[j] ξ| ≤ 2 := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hsum
    have h1 := hξ.1.le
    have h2 := hξ.2.le
    rcases le_total x y with hxy' | hxy'
    · rw [min_eq_left hxy'] at h1
      rw [max_eq_right hxy'] at h2
      have e1 := hmono j h1
      have e2 := hmono j h2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hxy'] at h1
      rw [max_eq_left hxy'] at h2
      have e1 := hmono j h1
      have e2 := hmono j h2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hdist := log_prod_deriv_sub_le F hK i x ξ
  have hlog : Real.log (∏ j ∈ Finset.range i, deriv F.toLift (F.toLift^[j] x)) ≤
      Real.log (∏ j ∈ Finset.range i, deriv F.toLift (F.toLift^[j] ξ)) + 2 * K := by
    have := (abs_le.mp hdist).2
    have hKs := mul_le_mul_of_nonneg_left hs hK0
    linarith
  calc (∏ j ∈ Finset.range i, deriv F.toLift (F.toLift^[j] x))
      = Real.exp (Real.log (∏ j ∈ Finset.range i, deriv F.toLift (F.toLift^[j] x))) :=
        (Real.exp_log (prod_deriv_pos F i x)).symm
    _ ≤ Real.exp (Real.log (∏ j ∈ Finset.range i, deriv F.toLift (F.toLift^[j] ξ)) + 2 * K) :=
        Real.exp_le_exp.mpr hlog
    _ = Real.exp (2 * K) * |F.toLift^[i] x - F.toLift^[i] y| / |x - y| := by
        rw [Real.exp_add, Real.exp_log (prod_deriv_pos F i ξ), hξeq]
        ring

private lemma sum_return_gap (F : AnalyticCircleDiffeo) {h : ℝ → ℝ}
    (hmono : StrictMono h) (hper : ∀ x, h (x + 1) = h x + 1)
    (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha) (n : ℕ) (hδ : |tau n| ≤ 1 / 2)
    {x y : ℝ} (hy : h y = h x + tau n) :
    ∑ i ∈ Finset.range (cq (n + 1)), |F.toLift^[i] x - F.toLift^[i] y| ≤ 2 := by
  let Q := cq (n + 1)
  let δ := tau n
  have hrec : ∀ k : ℕ, 1 ≤ k → k < Q →
      |δ| ≤ |(k : ℝ) * hermanAlpha - round ((k : ℝ) * hermanAlpha)| :=
    fun k hk hk' => tau_record _ _ hk hk' _
  have hhx : ∀ i : ℕ, h (F.toLift^[i] x) = h x + i * hermanAlpha :=
    fun i => semiconj_iterate F hconj i x
  have hhy : ∀ i : ℕ, h (F.toLift^[i] y) = h x + i * hermanAlpha + δ := by
    intro i
    rw [semiconj_iterate F hconj, hy, add_right_comm]
  -- the pieces between the orbits of `x` and `y` are disjoint modulo `1` up to `Q`
  have hsum : ∑ i ∈ Finset.range Q, |F.toLift^[i] x - F.toLift^[i] y| ≤ 2 := by
    have key := total_length_le_two (Finset.range Q)
      (fun i => min (F.toLift^[i] x) (F.toLift^[i] y))
      (fun i => max (F.toLift^[i] x) (F.toLift^[i] y)) (fun i _ => min_le_max) ?_
    · simpa only [max_sub_min_eq_abs, abs_sub_comm] using key
    intro i hi j hj m z hz1 hz2
    simp only [Finset.mem_range] at hi hj
    have hpiece : ∀ k : ℕ, ∀ w, min (F.toLift^[k] x) (F.toLift^[k] y) < w →
        w < max (F.toLift^[k] x) (F.toLift^[k] y) →
        min (h x + k * hermanAlpha) (h x + k * hermanAlpha + δ) < h w ∧
            h w < max (h x + k * hermanAlpha) (h x + k * hermanAlpha + δ) := by
      intro k w h1 h2
      have e1 := hmono h1
      have e2 := hmono h2
      rw [Monotone.map_min hmono.monotone, hhx, hhy] at e1
      rw [Monotone.map_max hmono.monotone, hhx, hhy] at e2
      exact ⟨e1, e2⟩
    have hzi := hpiece i (z - m) (by linarith [hz1.1]) (by linarith [hz1.2])
    have hzj := hpiece j z hz2.1 hz2.2
    have hshift : h (z - m) = h z - m := by
      have := map_add_int_of_periodic hper (z - m) m
      rw [sub_add_cancel] at this
      linarith
    rw [hshift] at hzi
    have hbound : |((i : ℝ) - j) * hermanAlpha + m| < |δ| := by
      rcases le_total 0 δ with hδ0 | hδ0
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hzi hzj
        rw [abs_of_nonneg hδ0, abs_lt]
        constructor <;> nlinarith [hzi.1, hzi.2, hzj.1, hzj.2]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hzi hzj
        rw [abs_of_nonpos hδ0, abs_lt]
        constructor <;> nlinarith [hzi.1, hzi.2, hzj.1, hzj.2]
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      have hm : |(m : ℝ)| < 1 / 2 := by simpa using hbound.trans_le hδ
      by_contra hm0
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      linarith
    · exfalso
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hk := hrec (j - i) (by omega) (by omega)
        have hle : |((j - i : ℕ) : ℝ) * hermanAlpha - round (((j - i : ℕ) : ℝ) * hermanAlpha)| ≤
            |((i : ℝ) - j) * hermanAlpha + m| := by
          calc _ ≤ |((j - i : ℕ) : ℝ) * hermanAlpha - (m : ℤ)| := round_le _ _
            _ = |((i : ℝ) - j) * hermanAlpha + m| := by
              rw [Nat.cast_sub hlt.le,
                  show ((j : ℝ) - i) * hermanAlpha - m = -(((i : ℝ) - j) * hermanAlpha + m) by
                ring, abs_neg]
        linarith
      · have hk := hrec (i - j) (by omega) (by omega)
        have hle : |((i - j : ℕ) : ℝ) * hermanAlpha - round (((i - j : ℕ) : ℝ) * hermanAlpha)| ≤
            |((i : ℝ) - j) * hermanAlpha + m| := by
          calc _ ≤ |((i - j : ℕ) : ℝ) * hermanAlpha - ((-m : ℤ) : ℝ)| := round_le _ _
            _ = |((i : ℝ) - j) * hermanAlpha + m| := by
              rw [Nat.cast_sub hlt.le]; push_cast; ring_nf
        linarith
  exact hsum

open Metric

/-! ### Reciprocal increments on complex discs -/

private lemma reciprocal_expansion (F : AnalyticCircleDiffeo) :
    ∃ r > 0, ∃ C > 0, ∀ x : ℝ, ∃ (G : ℂ → ℂ) (a : ℝ), DifferentiableOn ℂ G (ball x r) ∧
      (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) r → G y = F.toLift y) ∧
      ∀ z ∈ ball (x : ℂ) r, z ≠ x → G z ≠ F.toLift x ∧
        ‖((deriv F.toLift x : ℝ) : ℂ) / (G z - F.toLift x) - 1 / (z - x) - a‖ ≤ C * ‖z - x‖ := by
  obtain ⟨ρ, hρ, M, hM, hG⟩ := exists_uniform_local_extension F
  obtain ⟨m, hm, hmin⟩ := exists_deriv_lower_bound F
  let r := min (ρ / 4) (m / (8 * (M + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : 4 * r ≤ ρ := by linarith [show r ≤ ρ / 4 from min_le_left _ _]
  have hr2 : M * (4 * r) ≤ m / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (M + 1))).mp
      (show r ≤ m / (8 * (M + 1)) from min_le_right _ _)
    linarith
  refine ⟨r, hr, 4 / r ^ 2, by positivity, fun x => ?_⟩
  obtain ⟨G, hd, hreal, hbound⟩ := hG x
  let D := deriv F.toLift x
  have hD : 0 < D := deriv_toLift_pos F x
  have hD' : deriv G x = D :=
    deriv_eq_of_eq_on_reals hρ hd hreal (analyticAt_toLift F x).differentiableAt
  have h0 := hreal x (mem_ball_self hρ)
  have hi : ball (x : ℂ) (4 * r) ⊆ ball x ρ := ball_subset_ball hr1
  have hnorm : ∀ z ∈ ball (x : ℂ) (4 * r), D / 2 ≤ ‖dslope G (x : ℂ) z‖ := by
    intro z hz
    rcases eq_or_ne z (x : ℂ) with rfl | hn
    · rw [dslope_same, hD', Complex.norm_real, Real.norm_of_nonneg hD.le]; linarith
    have h := taylor_two hd hbound (hi hz)
    rw [hD', ← sub_smul_dslope, smul_eq_mul, mul_comm (D : ℂ), ← mul_sub, norm_mul] at h
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have h' : ‖dslope G (x : ℂ) z - D‖ ≤ M * ‖z - x‖ := by
      apply le_of_mul_le_mul_left _ hp
      linarith
    have he := (abs_norm_sub_norm_le _ _).trans h'
    rw [Complex.norm_real, Real.norm_of_nonneg hD.le] at he
    rw [mem_ball, dist_eq_norm] at hz
    linarith [(abs_le.mp he).1, mul_le_mul_of_nonneg_left hz.le hM, show m ≤ D from hmin x]
  have hn : ∀ z ∈ ball (x : ℂ) (4 * r), dslope G x z ≠ 0 := fun z hz =>
    norm_pos_iff.mp ((half_pos hD).trans_le (hnorm z hz))
  let H := fun z : ℂ => (D : ℂ) / dslope G x z
  have hH : DifferentiableOn ℂ H (ball (x : ℂ) (4 * r)) :=
    DifferentiableOn.div (differentiableOn_const _) ((Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 4 * r)))).mpr (hd.mono hi)) hn
  have hHb : ∀ z ∈ ball (x : ℂ) (4 * r), ‖H z‖ ≤ 2 := by
    intro z hz
    dsimp [H]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le,
      div_le_iff₀ (norm_pos_iff.mpr (hn z hz))]
    linarith [hnorm z hz]
  have hH0 : H x = 1 := by
    dsimp [H]
    rw [dslope_same, hD', div_self (Complex.ofReal_ne_zero.mpr hD.ne')]
  have hHreal : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) (4 * r) → H y = ((H y).re : ℂ) := by
    intro y hy
    by_cases h : y = x
    · rw [h, hH0]; simp
    have he : H y = ((D / ((F.toLift y - F.toLift x) / (y - x)) : ℝ) : ℂ) := by
      dsimp [H]
      rw [dslope_of_ne _ (by exact_mod_cast h), slope_def_field, h0, hreal y (hi hy)]
      push_cast; rfl
    rw [he, Complex.ofReal_re]
  have hH' := deriv_eq_of_eq_on_reals (f := fun t : ℝ => (H t).re) (by positivity : 0 < 4 * r)
    hH hHreal (hH.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
      |>.hasDerivAt.real_of_complex.differentiableAt)
  have hB : ∀ w ∈ ball (x : ℂ) r, ‖deriv (deriv H) w‖ ≤ 4 / r ^ 2 := by
    intro w hw
    have hs : closedBall w r ⊆ ball (x : ℂ) (4 * r) := fun z hz =>
      (dist_triangle z w x).trans_lt (by linarith [mem_closedBall.mp hz, mem_ball.mp hw])
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr
      (hH.diffContOnCl_ball hs) (fun z hz => hHb z (hs (sphere_subset_closedBall hz)))
    norm_num [iteratedDeriv_succ, Nat.factorial] at h
    exact h
  have hi' : ball (x : ℂ) r ⊆ ball x (4 * r) := ball_subset_ball (by linarith)
  refine ⟨G, deriv (fun t : ℝ => (H t).re) x, hd.mono (hi'.trans hi),
    fun y hy => hreal _ (hi (hi' hy)), fun z hz hne => ?_⟩
  have he : (z - x) * dslope G x z = G z - F.toLift x := by
    rw [← h0]; exact sub_smul_dslope G _ _
  have hne' := sub_ne_zero.mpr hne
  have hGne := mul_ne_zero hne' (hn _ (hi' hz))
  rw [he] at hGne
  refine ⟨sub_ne_zero.mp hGne, ?_⟩
  have hT := taylor_two (hH.mono hi') hB hz
  rw [hH0, hH'] at hT
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hne')
  rw [← norm_mul, mul_assoc, ← pow_two]
  refine le_trans (le_of_eq ?_) hT
  congr 1
  dsimp [H, D]
  rw [← he]
  field_simp [hn _ (hi' hz)]

/-- Derivative of the `i`th iterate of the lift at `x`. -/
private noncomputable def jac (F : AnalyticCircleDiffeo) (x : ℝ) (i : ℕ) :=
  ∏ j ∈ Finset.range i, deriv F.toLift (F.toLift^[j] x)

private lemma jac_pos (F : AnalyticCircleDiffeo) (x : ℝ) (i : ℕ) : 0 < jac F x i :=
  prod_deriv_pos F i x

private lemma jac_succ (F : AnalyticCircleDiffeo) (x : ℝ) (i : ℕ) :
    jac F x (i + 1) = jac F x i * deriv F.toLift (F.toLift^[i] x) := Finset.prod_range_succ _ _

/-- Uniform local complex expansions of the reciprocal lift increments. -/
private structure InverseTaylor (F : AnalyticCircleDiffeo) (r C : ℝ) (G : ℝ → ℂ → ℂ)
    (a : ℝ → ℝ) : Prop where
  hol : ∀ x, DifferentiableOn ℂ (G x) (ball x r)
  real : ∀ x y : ℝ, (y : ℂ) ∈ ball (x : ℂ) r → G x y = F.toLift y
  bound : ∀ x : ℝ, ∀ z ∈ ball (x : ℂ) r, z ≠ x → G x z ≠ F.toLift x ∧
    ‖((deriv F.toLift x : ℝ) : ℂ) / (G x z - F.toLift x) - 1 / (z - x) - a x‖ ≤ C * ‖z - x‖

private lemma inverse_orbit_bound {F : AnalyticCircleDiffeo} {r C : ℝ} {G : ℝ → ℂ → ℂ}
    {a : ℝ → ℝ} (h : InverseTaylor F r C G a) (x : ℝ) {β : ℝ} (hβ : β < r) (hC : 0 < C)
    (u : ℕ → ℂ) (hu : u 0 ≠ x) (n : ℕ)
    (hn : ∀ i, i < n → ‖u i - (F.toLift^[i] x : ℝ)‖ ≤ β ∧ u (i + 1) = G (F.toLift^[i] x) (u i)) :
    u n ≠ F.toLift^[n] x ∧
    ‖(jac F x n : ℂ) / (u n - (F.toLift^[n] x : ℝ)) - 1 / (u 0 - x) -
      ((∑ i ∈ Finset.range n, jac F x i * a (F.toLift^[i] x) : ℝ) : ℂ)‖ ≤
      C * β * ∑ i ∈ Finset.range n, jac F x i := by
  induction n with
  | zero => simpa [jac]
  | succ n ih =>
    obtain ⟨hne, hest⟩ := ih (fun i hi => hn i (by omega))
    obtain ⟨hd, he⟩ := hn n (by omega)
    have hmem : u n ∈ ball (↑(F.toLift^[n] x) : ℂ) r := by
      rw [mem_ball, dist_eq_norm]; exact hd.trans_lt hβ
    obtain ⟨hn', hb⟩ := h.bound _ _ hmem hne
    rw [he, Function.iterate_succ_apply', jac_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    refine ⟨hn', ?_⟩
    have hb' := (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hd hC.le))
      (jac_pos F x n).le)
    rw [← Real.norm_of_nonneg (jac_pos F x n).le, ← Complex.norm_real, ← norm_mul] at hb'
    refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans ((add_le_add hest hb').trans ?_))
    · congr 1; ring
    · rw [Complex.norm_real, Real.norm_of_nonneg (jac_pos F x n).le]; linarith

private lemma real_orbit_bound {F : AnalyticCircleDiffeo} {r C : ℝ} {G : ℝ → ℂ → ℂ}
    {a : ℝ → ℝ} (h : InverseTaylor F r C G a) {x y : ℝ} (hy : y ≠ x) {β : ℝ} (hβ : β < r)
    (hC : 0 < C) (n : ℕ) (hn : ∀ i, i < n → |F.toLift^[i] y - F.toLift^[i] x| ≤ β) :
    |jac F x n / (F.toLift^[n] y - F.toLift^[n] x) - 1 / (y - x) -
      ∑ i ∈ Finset.range n, jac F x i * a (F.toLift^[i] x)| ≤
      C * β * ∑ i ∈ Finset.range n, jac F x i := by
  have hor : ∀ i, i < n → ‖(F.toLift^[i] y : ℂ) - (F.toLift^[i] x : ℝ)‖ ≤ β := by
    intro i hi
    simpa [← Complex.ofReal_sub] using hn i hi
  have he := inverse_orbit_bound h x hβ hC (fun i => (F.toLift^[i] y : ℂ)) (by simpa) n (by
    intro i hi
    refine ⟨hor i hi, ?_⟩
    rw [Function.iterate_succ_apply', h.real _ _
      (by rw [mem_ball, dist_eq_norm]; exact (hor i hi).trans_lt hβ)])
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast at he ⊢
  exact he.2

private lemma inverse_orbit_bracket {F : AnalyticCircleDiffeo} {r C : ℝ} {G : ℝ → ℂ → ℂ}
    {a : ℝ → ℝ} (h : InverseTaylor F r C G a) (x : ℝ) {β R δ : ℝ} (hβ : β < r)
    (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ) (n : ℕ)
    (hn : ∀ y, |y - x| ≤ R / δ → ∀ i, i < n → |F.toLift^[i] y - F.toLift^[i] x| ≤ β)
    (hs : C * β * (∑ i ∈ Finset.range n, jac F x i) ≤ δ / R) :
    |∑ i ∈ Finset.range n, jac F x i * a (F.toLift^[i] x)| ≤ 2 * (δ / R) := by
  have hp : 0 < R / δ := by positivity
  have hi := F.strictly_mono.iterate n
  have h₁ : x < x + R / δ := by linarith
  have h₂ : x - R / δ < x := by linarith
  have hb := (real_orbit_bound h h₁.ne' hβ hC n
    (hn _ (by rw [add_sub_cancel_left, abs_of_pos hp]))).trans hs
  have ha := (real_orbit_bound h h₂.ne hβ hC n
    (hn _ (by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hp]))).trans hs
  rw [add_sub_cancel_left, one_div, inv_div] at hb
  rw [show x - R / δ - x = -(R / δ) by ring, div_neg, one_div, inv_div] at ha
  have hb' := div_pos (jac_pos F x n) (sub_pos.mpr (hi h₁))
  have ha' := div_neg_of_pos_of_neg (jac_pos F x n) (sub_neg.mpr (hi h₂))
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hb).2, (abs_le.mp ha).1]

private lemma inverse_to_direct {D δ R : ℝ} {u v : ℂ} (hD : 0 < D) (hδ : 0 < δ)
    (hd : δ ≤ 1 / 6) (hR : 0 < R) (hu : u ≠ 0) (hv : v ≠ 0) (hu' : ‖u‖ ≤ R)
    (h : ‖(D : ℂ) / v - 1 / u‖ ≤ 3 * (δ / R)) :
    ‖v‖ ≤ 2 * D * ‖u‖ ∧ ‖v - D * u‖ ≤ 6 * δ * D * ‖u‖ := by
  have he : ‖v - D * u‖ ≤ 3 * δ * ‖v‖ := by
    rw [norm_sub_rev, show (D : ℂ) * u - v = ((D : ℂ) / v - 1 / u) * u * v by field_simp,
      norm_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h hu' (norm_nonneg _) (by positivity))
      (norm_nonneg v)).trans_eq ?_
    field_simp
  have hm := norm_le_norm_sub_add v (D * u)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le] at hm
  have hb : ‖v‖ ≤ 2 * D * ‖u‖ := by nlinarith [norm_nonneg v]
  exact ⟨hb, he.trans (by nlinarith [mul_le_mul_of_nonneg_left hb hδ.le])⟩

private lemma tangent_orbit {F : AnalyticCircleDiffeo} {r C : ℝ} {G : ℝ → ℂ → ℂ}
    {a : ℝ → ℝ} (h : InverseTaylor F r C G a) (x : ℝ) {β R δ : ℝ} (hβ : β < r)
    (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ) (hd : δ ≤ 1 / 6) (n : ℕ)
    (hn : ∀ y, |y - x| ≤ R / δ → ∀ i, i < n → |F.toLift^[i] y - F.toLift^[i] x| ≤ β)
    (hs : C * β * (∑ i ∈ Finset.range n, jac F x i) ≤ δ / R)
    (u : ℕ → ℂ) (hu : u 0 ≠ x) (hclose : ‖u 0 - x‖ ≤ R)
    (ho : ∀ i, i < n → ‖u i - (F.toLift^[i] x : ℝ)‖ ≤ β ∧ u (i + 1) = G (F.toLift^[i] x) (u i)) :
    ‖u n - (F.toLift^[n] x : ℝ)‖ ≤ 2 * jac F x n * ‖u 0 - x‖ ∧
    ‖u n - (F.toLift^[n] x : ℝ) - jac F x n * (u 0 - x)‖ ≤ 6 * δ * jac F x n * ‖u 0 - x‖ := by
  obtain ⟨hne, hest⟩ := inverse_orbit_bound h x hβ hC u hu n ho
  have ha := inverse_orbit_bracket h x hβ hC hR hδ n hn hs
  refine inverse_to_direct (jac_pos F x n) hδ hd hR (sub_ne_zero.mpr hu)
    (sub_ne_zero.mpr hne) hclose ?_
  refine (norm_le_norm_sub_add _
    (↑(∑ i ∈ Finset.range n, jac F x i * a (F.toLift^[i] x)) : ℂ)).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- A holomorphic extension of the iterate with relative error at most `6 * δ` from its tangent. -/
private def TangentDisc (F : AnalyticCircleDiffeo) (x R δ : ℝ) (n : ℕ) : Prop :=
  ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (ball x R) ∧
    (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) R → P y = F.toLift^[n] y) ∧
    ∀ z ∈ ball (x : ℂ) R, ‖P z - (F.toLift^[n] x : ℝ) - jac F x n * (z - x)‖ ≤
      6 * δ * jac F x n * ‖z - x‖

private lemma tangent_disc {F : AnalyticCircleDiffeo} {r C : ℝ} {G : ℝ → ℂ → ℂ}
    {a : ℝ → ℝ} (h : InverseTaylor F r C G a) (x : ℝ) {β R δ : ℝ} (hβ : β < r)
    (hβ0 : 0 < β) (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ) (hd : δ ≤ 1 / 6) (Q : ℕ)
    (hn : ∀ y, |y - x| ≤ R / δ → ∀ i, i < Q → |F.toLift^[i] y - F.toLift^[i] x| ≤ β)
    (hs : C * β * (∑ i ∈ Finset.range Q, jac F x i) ≤ δ / R)
    (hb : ∀ i, i < Q → 2 * jac F x i * R ≤ β) :
    ∀ n, n ≤ Q → TangentDisc F x R δ n := by
  let P : ℕ → ℂ → ℂ := Nat.rec id (fun i p => G (F.toLift^[i] x) ∘ p)
  have hP : ∀ i z, P (i + 1) z = G (F.toLift^[i] x) (P i z) := fun _ _ => rfl
  have hnr : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) R → ∀ n, n ≤ Q → P n y = F.toLift^[n] y := by
    intro y hy n hn'
    have hxy : |y - x| ≤ R / δ := by
      have h₁ : |y - x| < R := by simpa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub] using hy
      exact h₁.le.trans (le_div_self hR.le hδ (by linarith))
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hP, ih (by omega), Function.iterate_succ_apply', h.real]
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (hn _ hxy n hn').trans_lt hβ
  have hor : ∀ n, n ≤ Q → ∀ z ∈ ball (x : ℂ) R,
      ‖P n z - (F.toLift^[n] x : ℝ)‖ ≤ 2 * jac F x n * ‖z - x‖ ∧
      ‖P n z - (F.toLift^[n] x : ℝ) - jac F x n * (z - x)‖ ≤ 6 * δ * jac F x n * ‖z - x‖ := by
    intro n hn' z hz
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hx : z = (x : ℂ)
      · subst z
        simp only [hnr x hz n hn', sub_self, norm_zero, mul_zero, le_refl, and_self]
      have hsum : (∑ i ∈ Finset.range n, jac F x i) ≤ ∑ i ∈ Finset.range Q, jac F x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn')
          fun i _ _ => (jac_pos _ _ _).le
      have hz' : ‖z - x‖ ≤ R := (mem_ball_iff_norm.mp hz).le
      apply tangent_orbit h x hβ hC hR hδ hd n (fun y hy i hi => hn _ hy i (by omega))
        ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans hs) (fun i => P i z) hx hz'
      intro i hi
      exact ⟨(ih i hi (by omega)).1.trans ((mul_le_mul_of_nonneg_left hz'
        (mul_nonneg (by norm_num) (jac_pos _ _ _).le)).trans (hb i (by omega))), hP i z⟩
  have hhol : ∀ n, n ≤ Q → DifferentiableOn ℂ (P n) (ball (x : ℂ) R) := by
    intro n hq
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      refine (h.hol (F.toLift^[n] x)).comp (ih (by omega)) ?_
      intro z hz
      rw [mem_ball, dist_eq_norm]
      exact ((hor n (by omega) z hz).1.trans ((mul_le_mul_of_nonneg_left
        (mem_ball_iff_norm.mp hz).le (mul_nonneg (by norm_num) (jac_pos _ _ _).le)).trans
          (hb n hq))).trans_lt hβ
  exact fun n hq => ⟨P n, hhol n hq, fun y hy => hnr _ hy _ hq, fun z hz => (hor n hq z hz).2⟩

/-! ### Comparison of two commuting displacement fields -/

private lemma mvt_increment {H g : ℝ → ℝ} (h : ∀ y, HasDerivAt H (g y) y)
    {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    ∃ y ∈ uIcc 0 t, t * (g (y + s) - g y) = H (t + s) - H t - (H s - H 0) := by
  let f := fun x => H (x + s) - H x
  let f' := fun x => g (x + s) - g x
  have hd : ∀ y, HasDerivAt f (f' y) y := by
    intro y
    exact ((h _).comp_of_eq y ((hasDerivAt_id' y).add_const s) rfl |>.congr_deriv
      (mul_one _)).sub (h y)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have h0 : f 0 = H s - H 0 := by simp [f]
  rcases lt_or_gt_of_ne ht with ht | ht
  · obtain ⟨y, hy, heq⟩ := exists_hasDerivAt_eq_slope f f' ht hc.continuousOn (fun x _ => hd x)
    rw [h0, eq_div_iff (by linarith : (0 : ℝ) - t ≠ 0)] at heq
    refine ⟨y, by rw [uIcc_of_ge ht.le]; exact Ioo_subset_Icc_self hy, ?_⟩
    change t * f' y = f t - _
    linarith
  · obtain ⟨y, hy, heq⟩ := exists_hasDerivAt_eq_slope f f' ht hc.continuousOn (fun x _ => hd x)
    rw [h0, eq_div_iff (by linarith : t - 0 ≠ 0)] at heq
    refine ⟨y, by rw [uIcc_of_le ht.le]; exact Ioo_subset_Icc_self hy, ?_⟩
    change t * f' y = f t - _
    linarith

private lemma times_calibration (g : ℝ ≃o ℝ) {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) :
    ∃ y ∈ uIcc 0 t, ∃ w ∈ uIcc 0 s, t * (g (y + s) - g y) = s * (g (w + t) - g w) := by
  let H := fun x => ∫ y in (0 : ℝ)..x, g y
  have h : ∀ x, HasDerivAt H (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable _ _)
      (g.continuous.stronglyMeasurable.stronglyMeasurableAtFilter) g.continuous.continuousAt
  obtain ⟨y, hy, he⟩ := mvt_increment h ht s
  obtain ⟨w, hw, he'⟩ := mvt_increment h hs t
  refine ⟨y, hy, w, hw, ?_⟩
  rw [he, he', add_comm t]
  ring

private lemma ofReal_in_ball {x r : ℝ} : (x : ℂ) ∈ ball (0 : ℂ) r ↔ |x| < r := by
  simp [Metric.mem_ball]

private lemma Models.shift_bound {g : ℝ ≃o ℝ} (hg : g 0 = 0) {t r E : ℝ} {U : ℂ → ℂ}
    (hu : Models g t U r) (hr : 0 < r) (he : |t| * ‖U 0‖ ≤ E) {w : ℝ} (hw : w ∈ uIcc 0 t) :
    |g w| ≤ E := by
  have h : (g t : ℂ) = t * U 0 := by simpa [hg] using hu.real 0 (by simpa [hg])
  have h' := congrArg norm h
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul] at h'
  have ht : |g t| ≤ E := h'.trans_le he
  have hE := (abs_nonneg _).trans ht
  rw [abs_le] at ht ⊢
  rcases mem_uIcc.mp hw with hw | hw
  · exact ⟨by linarith [g.monotone hw.1], (g.monotone hw.2).trans ht.2⟩
  · exact ⟨ht.1.trans (g.monotone hw.1), by linarith [g.monotone hw.2]⟩

private lemma Models.shift_eq {g : ℝ ≃o ℝ} {t s r E : ℝ} {U V : ℂ → ℂ}
    (hu : Models g t U r) (hv : Models g s V r) (hr : E < r)
    (hU : ∀ z ∈ ball (0 : ℂ) r, |t| * ‖U z‖ ≤ E)
    (hV : ∀ z ∈ ball (0 : ℂ) r, |s| * ‖V z‖ ≤ E) (hE : 0 ≤ E) :
    ∀ z ∈ ball (0 : ℂ) (r - E),
      (s : ℂ) * (V (z + t * U z) - V z) = (t : ℂ) * (U (z + s * V z) - U z) := by
  have hs : ball (0 : ℂ) (r - E) ⊆ ball 0 r := ball_subset_ball (by linarith)
  have step : ∀ (t : ℝ) (U : ℂ → ℂ), (∀ z ∈ ball (0 : ℂ) r, |t| * ‖U z‖ ≤ E) →
      MapsTo (fun z => z + t * U z) (ball (0 : ℂ) (r - E)) (ball 0 r) := by
    intro t U h z hz
    have hz' := h z (hs hz)
    simp only [mem_ball, dist_zero_right] at hz ⊢
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hl := step t U hU
  have hh := step s V hV
  have hu' := hu.hol.mono hs
  have hv' := hv.hol.mono hs
  have ha : DifferentiableOn ℂ (fun z => (s : ℂ) * (V (z + t * U z) - V z))
      (ball 0 (r - E)) := ((hv.hol.comp (differentiableOn_id.add
        (hu'.const_mul (t : ℂ))) hl).sub hv').const_mul _
  have hb : DifferentiableOn ℂ (fun z => (t : ℂ) * (U (z + s * V z) - U z))
      (ball 0 (r - E)) := ((hu.hol.comp (differentiableOn_id.add
        (hv'.const_mul (s : ℂ))) hh).sub hu').const_mul _
  have h0 : (0 : ℂ) ∈ ball 0 (r - E) := mem_ball_self (by linarith)
  have heq := (ha.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
    (hb.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected h0
  suffices h : _ by exact fun z hz => heq h hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hε (sub_pos.mpr hr))
  obtain ⟨y, hy⟩ := g.surjective x
  have hgy : |g y| < r - E := by rw [hy, abs_of_pos hx]; exact hx'.trans_le (min_le_right _ _)
  have hu0 := hu.real y (by linarith)
  have hv0 := hv.real y (by linarith)
  have hu1 := hl (ofReal_in_ball.mpr hgy)
  have hv1 := hh (ofReal_in_ball.mpr hgy)
  simp only [← hu0, ← hv0] at hu1 hv1
  have hu2 := hu.real _ (ofReal_in_ball.mp hv1)
  have hv2 := hv.real _ (ofReal_in_ball.mp hu1)
  rw [add_right_comm] at hu2
  refine ⟨(g y : ℂ), ⟨?_, by simp [hy, hx.ne']⟩, ?_⟩
  · simp only [mem_ofPred_eq, ← hu0, ← hv0]
    linear_combination hu2 - hv2 + hv0 - hu0
  · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, hy, abs_of_pos hx]
    exact hx'.trans_le (min_le_left _ _)

private lemma smaller_disc {r d : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) (r - d)) :
    closedBall z d ⊆ ball (0 : ℂ) r := by
  intro w hw
  exact (dist_triangle w z 0).trans_lt (by linarith [mem_closedBall.mp hw, mem_ball.mp hz])

private lemma field_taylor {r d B : ℝ} {V : ℂ → ℂ} (hd : 0 < d)
    (hV : DifferentiableOn ℂ V (ball 0 r)) (hB : ∀ z ∈ ball (0 : ℂ) r, ‖V z‖ ≤ B)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (r - 2 * d)) {w : ℂ} (hw : ‖w‖ < d) :
    ‖V (z + w) - V z - deriv V z * w‖ ≤ (2 * B / d ^ 2) * ‖w‖ ^ 2 := by
  have hz' : z ∈ ball (0 : ℂ) (r - d - d) := by rwa [show r - d - d = r - 2 * d by ring]
  have hs : ball z d ⊆ ball (0 : ℂ) (r - d) := ball_subset_closedBall.trans (smaller_disc hz')
  have hb : ∀ u ∈ ball z d, ‖deriv (deriv V) u‖ ≤ 2 * B / d ^ 2 := by
    intro u hu
    have hs' := smaller_disc (hs hu)
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hd
      (hV.diffContOnCl_ball hs') (fun x hx => hB x (hs' (sphere_subset_closedBall hx)))
    norm_num [iteratedDeriv_succ, Nat.factorial] at h
    exact h
  have hw' : z + w ∈ ball z d := by simpa [mem_ball, dist_eq_norm] using hw
  simpa only [add_sub_cancel_left] using taylor_two
    (hV.mono (hs.trans (ball_subset_ball (by linarith)))) hb hw'

private lemma diff_quotient_error {r d B E : ℝ} {V : ℂ → ℂ} (hd : 0 < d)
    (hV : DifferentiableOn ℂ V (ball 0 r)) (hB : ∀ z ∈ ball (0 : ℂ) r, ‖V z‖ ≤ B)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (r - 2 * d)) {u : ℂ} {t : ℝ} (ht : t ≠ 0)
    (hstep : |t| * ‖u‖ ≤ E) (hsmall : E < d) :
    ‖(V (z + t * u) - V z) / t - deriv V z * u‖ ≤ (2 * B / d ^ 2) * E * ‖u‖ := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have he : ‖(t : ℂ) * u‖ = |t| * ‖u‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := field_taylor hd hV hB hz
    (show ‖(t : ℂ) * u‖ < d by rw [he]; exact hstep.trans_lt hsmall)
  rw [he] at h
  have hpos : 0 ≤ B := (norm_nonneg _).trans (hB z (ball_subset_ball (by linarith) hz))
  rw [div_sub' ht', norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (abs_pos.mpr ht)]
  calc _ = ‖V (z + t * u) - V z - deriv V z * (t * u)‖ := by congr 1; ring
    _ ≤ _ := h
    _ = 2 * B / d ^ 2 * (|t| * ‖u‖) * ‖u‖ * |t| := by ring
    _ ≤ _ := by gcongr

private lemma near_one_bounds {u : ℂ} (h : ‖u - 1‖ ≤ 1 / 4) :
    1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2 := by
  have h' := abs_le.mp ((abs_norm_sub_norm_le u 1).trans h)
  rw [norm_one] at h'
  constructor <;> linarith

private lemma ratio_bound {g : ℝ ≃o ℝ} {t s r d E B : ℝ} {U V : ℂ → ℂ}
    (ht : t ≠ 0) (hs : s ≠ 0) (hu : Models g t U r) (hv : Models g s V r)
    (hd : 0 < d) (hd' : E < d) (hr : 1 ≤ r) (hd1 : d ≤ 1)
    (hU : ∀ z ∈ ball (0 : ℂ) r, ‖U z - 1‖ ≤ 1 / 4)
    (hV : ∀ z ∈ ball (0 : ℂ) r, ‖V z‖ ≤ B)
    (hstep : 2 * |t| ≤ E) (hstep' : ∀ z ∈ ball (0 : ℂ) r, |s| * ‖V z‖ ≤ E) :
    ∀ z ∈ ball (0 : ℂ) (r - 2 * d), HasDerivAt (V / U)
      ((deriv V z * U z - V z * deriv U z) / U z ^ 2) z ∧
      ‖(deriv V z * U z - V z * deriv U z) / U z ^ 2‖ ≤ 32 * (B / d ^ 2) * E := by
  have hE : 0 ≤ E := le_trans (by positivity) hstep
  have hb : ∀ z ∈ ball (0 : ℂ) r, ‖U z‖ ≤ 2 := fun z hz => (near_one_bounds (hU z hz)).2
  have hfield : ∀ z ∈ ball (0 : ℂ) r, |t| * ‖U z‖ ≤ E := by
    intro z hz
    exact le_trans (mul_le_mul_of_nonneg_left (hb _ hz) (abs_nonneg t)) (by linarith)
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hz
  obtain ⟨hl, hh⟩ := near_one_bounds (hU _ hz')
  have hne : U z ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨((hv.hol.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt.div
    (hu.hol.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt hne), ?_⟩
  have h₁ := diff_quotient_error hd hv.hol hV hz ht (hfield z hz') hd'
  have h₂ := diff_quotient_error hd hu.hol hb hz hs (hstep' z hz') hd'
  have hcomm := hu.shift_eq hv (by linarith) hfield hstep' hE z
    (ball_subset_ball (by linarith) hz)
  have he : (V (z + t * U z) - V z) / t = (U (z + s * V z) - U z) / s := by
    rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr ht) (Complex.ofReal_ne_zero.mpr hs)]
    linear_combination hcomm
  rw [he, norm_sub_rev] at h₁
  have hB : 0 ≤ B := (norm_nonneg _).trans (hV z hz')
  have hl2 : (1 : ℝ) / 4 ≤ ‖U z‖ ^ 2 := by nlinarith
  have hmain : ‖deriv V z * U z - V z * deriv U z‖ ≤ 8 * (B / d ^ 2) * E := by
    rw [mul_comm (V z)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    calc _ ≤ 2 * B / d ^ 2 * E * 2 + 2 * 2 / d ^ 2 * E * B := by gcongr; exact hV z hz'
      _ = _ := by ring
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hmain
    _ = 32 * (B / d ^ 2) * E * (1 / 4) := by ring
    _ ≤ _ := by gcongr

private lemma calibration_anchor {g : ℝ ≃o ℝ} (hg : g 0 = 0) {t s r E : ℝ} {U V : ℂ → ℂ}
    (ht : t ≠ 0) (hs : s ≠ 0) (hu : Models g t U r) (hv : Models g s V r)
    (hr : 0 < r) (hE : E < r) (h₁ : |t| * ‖U 0‖ ≤ E) (h₂ : |s| * ‖V 0‖ ≤ E) :
    ∃ x y : ℂ, ‖x‖ ≤ E ∧ ‖y‖ ≤ E ∧ V x = U y := by
  obtain ⟨y, hy, w, hw, h⟩ := times_calibration g ht hs
  have hgy := hu.shift_bound hg hr h₁ hy
  have hgw := hv.shift_bound hg hr h₂ hw
  refine ⟨g y, g w, by simpa, by simpa, ?_⟩
  have h' := congrArg Complex.ofReal h
  push_cast at h'
  rw [hv.real y (hgy.trans_lt hE), hu.real w (hgw.trans_lt hE)] at h'
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht)
    (Complex.ofReal_ne_zero.mpr hs))
  linear_combination h'

private lemma improve_norm {g : ℝ ≃o ℝ} (hg : g 0 = 0) {t s r d E B : ℝ} {U V : ℂ → ℂ}
    (ht : t ≠ 0) (hs : s ≠ 0) (hu : Models g t U r) (hv : Models g s V r)
    (hd : 0 < d) (hd' : E < d) (hr : 1 ≤ r - 4 * d) (hr' : r ≤ 2)
    (hU : ∀ z ∈ ball (0 : ℂ) r, ‖U z - 1‖ ≤ 1 / 4)
    (hV : ∀ z ∈ ball (0 : ℂ) r, ‖V z‖ ≤ B) (hB : 1 ≤ B)
    (hstep : 2 * |t| ≤ E) (hstep' : ∀ z ∈ ball (0 : ℂ) r, |s| * ‖V z‖ ≤ E) :
    ∀ z ∈ ball (0 : ℂ) (r - 4 * d), ‖V z - U z‖ ≤ 300 * (B / d ^ 2) * E := by
  have hE : 0 ≤ E := le_trans (by positivity) hstep
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self (by linarith)
  have hb : ∀ z ∈ ball (0 : ℂ) r, ‖U z‖ ≤ 2 := fun z hz => (near_one_bounds (hU z hz)).2
  have hb0 : |t| * ‖U 0‖ ≤ E :=
    (mul_le_mul_of_nonneg_left (hb 0 h0) (abs_nonneg _)).trans (by linarith)
  obtain ⟨x, y, hx, hy, hxy⟩ := calibration_anchor hg ht hs hu hv (by linarith) (by linarith)
    hb0 (hstep' 0 h0)
  have hx' : x ∈ ball (0 : ℂ) (r - 2 * d) := by rw [mem_ball, dist_zero_right]; linarith
  have hy' : y ∈ ball (0 : ℂ) (r - 2 * d) := by rw [mem_ball, dist_zero_right]; linarith
  have hi : ball (0 : ℂ) (r - 2 * d) ⊆ ball 0 r := ball_subset_ball (by linarith)
  have hn : ∀ z ∈ ball (0 : ℂ) r, U z ≠ 0 := fun z hz => norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (near_one_bounds (hU z hz)).1)
  have hder : ∀ z ∈ ball (0 : ℂ) (r - 2 * d), ‖deriv U z‖ ≤ 2 / d := by
    intro z hz
    have hin := smaller_disc (ball_subset_ball (show r - 2 * d ≤ r - d by linarith) hz)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd (hu.hol.diffContOnCl_ball hin)
      (fun w hw => hb w (hin (sphere_subset_closedBall hw)))
  have huxy : ‖U y - U x‖ ≤ 2 / d * (2 * E) := by
    refine (Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz =>
      hu.hol.differentiableAt (isOpen_ball.mem_nhds (hi hz))) hder
      (convex_ball _ _) hx' hy').trans ?_
    gcongr
    exact (norm_sub_le _ _).trans (by linarith)
  have h1 : ‖(V / U) x - 1‖ ≤ 8 * (B / d ^ 2) * E := by
    rw [Pi.div_apply, hxy, div_sub_one (hn x (hi hx')), norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (hn x (hi hx')))]
    calc _ ≤ _ := huxy
      _ = 8 * (d / d ^ 2) * E * (1 / 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        · linarith
        · exact (near_one_bounds (hU x (hi hx'))).1
  have hder' := ratio_bound ht hs hu hv hd hd' (by linarith) (by linarith) hU hV hstep hstep'
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) (r - 2 * d) := ball_subset_ball (by linarith) hz
  have hdist : ‖z - x‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [mem_ball, dist_zero_right] at hz
    linarith
  have h2 : ‖(V / U) z - (V / U) x‖ ≤ 32 * (B / d ^ 2) * E * 4 := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := V / U) (C := 32 * (B / d ^ 2) * E)
      (fun w hw => (hder' w hw).1.differentiableAt) (fun w hw => by
        rw [(hder' w hw).1.deriv]; exact (hder' w hw).2) (convex_ball _ _) hx' hz'
    exact h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have h3 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h2 h1)
  rw [show V z - U z = ((V / U) z - 1) * U z by
    rw [Pi.div_apply, sub_mul, div_mul_cancel₀ _ (hn _ (hi hz')), one_mul], norm_mul]
  refine (mul_le_mul h3 (hb z (hi hz')) (norm_nonneg _) (by positivity)).trans ?_
  have : 0 ≤ (B / d ^ 2) * E := by positivity
  linarith

/-! ### Passage to the next return -/

private lemma Models.shrink {g : ℝ ≃o ℝ} {t r r' : ℝ} {U : ℂ → ℂ}
    (h : Models g t U r) (hle : r' ≤ r) : Models g t U r' :=
  ⟨h.hol.mono (ball_subset_ball hle), fun y hy => h.real y (hy.trans_le hle)⟩

private lemma Scales.e_pos (S : Scales) (i : ℕ) : 0 < S.e i := by
  have ht := abs_pos.mpr (S.ne i)
  have h := S.small i
  have h' : 0 < S.e i * S.d i ^ 2 := lt_of_lt_of_le (by linarith [S.coarse i]) h
  exact pos_of_mul_pos_left h' (sq_nonneg _)

private lemma Scales.bounds (S : Scales) (i : ℕ) :
    S.e i ≤ 1 / 8 ∧ S.d i ≤ 1 ∧ S.E i < S.d i ∧ S.r (i + 1) + S.d i ≤ S.r i := by
  have hsum := S.budget (i + 1)
  rw [Finset.sum_range_succ] at hsum
  have he : S.e i ≤ 1 / 8 := le_trans (le_add_of_nonneg_left
    (Finset.sum_nonneg fun j _ => (S.e_pos j).le)) hsum
  have hd := S.positive i
  have hloss := S.loss i
  have hl : 0 ≤ (S.L i : ℝ) * S.d i := by positivity
  have hd1 : S.d i ≤ 1 := by linarith [(S.width i).2, (S.width (i + 1)).1]
  refine ⟨he, hd1, ?_, by linarith⟩
  have h := (S.small i).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  nlinarith

private lemma fields_close {g : ℝ ≃o ℝ} (hg : g 0 = 0) (S : Scales) (i : ℕ)
    {U V : ℂ → ℂ} (h : PairBound g S i U V) :
    ∀ z ∈ ball (0 : ℂ) (S.r (i + 1) + S.d i), ‖V z - U z‖ ≤ S.e i := by
  obtain ⟨hu, hv, hU, hV⟩ := h
  have hd := S.positive i
  have hsm := S.small i
  have he := S.e_pos i
  obtain ⟨he', hd', hE, hr⟩ := S.bounds i
  have hnear : ∀ z ∈ ball (0 : ℂ) (S.r i), ‖U z - 1‖ ≤ 1 / 4 := fun z hz =>
    (hU z hz).trans (by linarith [S.budget i])
  let R := fun k : ℕ => S.r i - 4 * k * S.d i
  have hRi : ∀ k, R k ≤ S.r i := fun k => sub_le_self _ (by positivity)
  have hR : ∀ k, k ≤ S.L i → S.r (i + 1) + S.d i ≤ R k - 4 * S.d i := by
    intro k hk
    dsimp [R]
    have hkd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ S.L i) hd.le
    linarith [S.loss i]
  have hb : ∀ (k : ℕ), k ≤ S.L i → ∀ (B : ℝ), 1 ≤ B →
      (∀ z ∈ ball (0 : ℂ) (R k), ‖V z‖ ≤ B) →
      ∀ z ∈ ball (0 : ℂ) (R k - 4 * S.d i), ‖V z - U z‖ ≤ S.e i * B / 4 := by
    intro k hk B hB hV' z hz
    have hi := ball_subset_ball (α := ℂ) (x := 0) (hRi k)
    have hest := improve_norm hg (S.ne i) (S.ne (i + 1)) (hu.shrink (hRi k))
      (hv.shrink (hRi k)) hd hE (by linarith [hR k hk, (S.width (i + 1)).1])
      ((hRi k).trans (S.width i).2) (fun w hw => hnear _ (hi hw)) hV' hB
      (S.coarse i) (fun w hw => hV _ (hi hw)) z hz
    refine hest.trans ?_
    have hp : 1200 * S.E i ≤ S.e i * S.d i ^ 2 := by linarith [S.coarse i, abs_nonneg (S.t i)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ B by linarith)]
  have hrep : ∀ k : ℕ, k ≤ S.L i → ∀ z ∈ ball (0 : ℂ) (R k),
      ‖V z‖ ≤ 4 * 2 ^ (S.L i - k) := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      simp only [R, Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hz
      rw [Nat.sub_zero]
      apply le_of_mul_le_mul_left _ (abs_pos.mpr (S.ne (i + 1)))
      rw [mul_comm |S.t (i + 1)| (4 * _)]
      exact (hV z hz).trans (S.rounds i)
    | succ k ih =>
      intro hk z hz
      have hz' : z ∈ ball (0 : ℂ) (R k - 4 * S.d i) := by
        rwa [show R k - 4 * S.d i = R (k + 1) by dsimp [R]; push_cast; ring]
      have hh : 1 ≤ (2 : ℝ) ^ (S.L i - k) := one_le_pow₀ (by norm_num)
      have hest := hb k (by omega) _ (by linarith) (ih (by omega)) z hz'
      have hlim := (near_one_bounds (hnear z (ball_subset_ball (hRi _) hz))).2
      have ha := norm_sub_le_norm_sub_add_norm_sub (V z) (U z) 0
      simp only [sub_zero] at ha
      have hp : 1 ≤ (2 : ℝ) ^ (S.L i - (k + 1)) := one_le_pow₀ (by norm_num)
      rw [show S.L i - k = S.L i - (k + 1) + 1 by omega, pow_succ] at hest
      nlinarith [mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (2 : ℝ) ^ (S.L i - (k + 1)))]
  have hf := hrep (S.L i) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hf
  intro z hz
  exact (hb _ le_rfl 4 (by norm_num) hf z (ball_subset_ball (hR _ le_rfl) hz)).trans (by linarith)

private lemma compose_times {g : ℝ ≃o ℝ} {t s r d : ℝ} {U V : ℂ → ℂ}
    (hu : Models g t U (r + d)) (hv : Models g s V (r + d))
    (hU : ∀ z ∈ ball (0 : ℂ) (r + d), ‖U z‖ ≤ 2)
    (hV : ∀ z ∈ ball (0 : ℂ) (r + d), ‖V z‖ ≤ 2)
    (a : ℕ) (ha : a * |s| ≤ |t|) (hd : 4 * |t| < d) (hne : t + a * s ≠ 0) :
    ∃ W, Models g (t + a * s) W r ∧
      ∀ z ∈ ball (0 : ℂ) r, |t + a * s| * ‖W z‖ ≤ 6 * |t| := by
  have hd' : 0 < d := lt_of_le_of_lt (by positivity) hd
  have hi : ball (0 : ℂ) r ⊆ ball 0 (r + d) := ball_subset_ball (by linarith)
  have h : ∀ n : ℕ, n ≤ a → ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (ball 0 r) ∧
      (∀ y : ℝ, |g y| < r → (g (y + (t + n * s)) : ℂ) = P (g y)) ∧
      ∀ z ∈ ball (0 : ℂ) r, ‖P z - z‖ ≤ 2 * |t| + 2 * n * |s| := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun z => z + t * U z, (differentiableOn_id.add
        ((hu.hol.mono hi).const_mul _)), fun y hy => ?_, fun z hz => ?_⟩
      · simpa using hu.real y (by linarith)
      · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (hU z (hi hz)) (abs_nonneg t)
    | succ n ih =>
      intro hn
      obtain ⟨P, hP, hPr, hPb⟩ := ih (by omega)
      have hm : MapsTo P (ball (0 : ℂ) r) (ball 0 (r + d)) := by
        intro z hz
        have h₁ : (n : ℝ) * |s| ≤ |t| := le_trans (by gcongr; omega) ha
        rw [mem_ball, dist_zero_right] at hz ⊢
        exact (norm_le_norm_sub_add (P z) z).trans_lt (by linarith [hPb z (by simpa using hz)])
      refine ⟨fun z => P z + s * V (P z), hP.add ((hv.hol.comp hP hm).const_mul _),
        fun y hy => ?_, fun z hz => ?_⟩
      · have hy' := hm (ofReal_in_ball.mpr hy)
        rw [← hPr y hy] at hy'
        rw [show y + (t + ↑(n + 1) * s) = y + (t + n * s) + s by push_cast; ring,
          hv.real _ (ofReal_in_ball.mp hy'), hPr y hy]
      · rw [show P z + s * V (P z) - z = (P z - z) + s * V (P z) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Nat.cast_succ]
        linarith [hPb z hz, mul_le_mul_of_nonneg_left (hV _ (hm hz)) (abs_nonneg s)]
  obtain ⟨P, hP, hPr, hPb⟩ := h a le_rfl
  have hne' := Complex.ofReal_ne_zero.mpr hne
  refine ⟨fun z => (P z - z) / ((t + a * s : ℝ) : ℂ),
    ⟨(hP.sub differentiableOn_id).div_const _, fun y hy => ?_⟩, fun z hz => ?_⟩
  · rw [hPr y hy, mul_div_cancel₀ _ hne', add_sub_cancel]
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, mul_div_cancel₀ _ hne']
    linarith [hPb z hz, abs_nonneg t]

private lemma next_fields {g : ℝ ≃o ℝ} (hg : g 0 = 0) (S : Scales) (i : ℕ)
    {U V : ℂ → ℂ} (h : PairBound g S i U V) :
    ∃ W, PairBound g S (i + 1) V W ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖V z - U z‖ ≤ S.e i := by
  have hc := fields_close hg S i h
  obtain ⟨hu, hv, hU, _⟩ := h
  obtain ⟨he', hd', hE, hr⟩ := S.bounds i
  have hd := S.positive i
  have hh : ∀ z ∈ ball (0 : ℂ) (S.r (i + 1) + S.d i),
      ‖V z - 1‖ ≤ 1 / 8 + ∑ j ∈ Finset.range (i + 1), S.e j := by
    intro z hz
    rw [Finset.sum_range_succ]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (U z) _).trans
      (by linarith [hc z hz, hU z (ball_subset_ball hr hz)])
  have hb : 4 * |S.t i| < S.d i := by
    have hsm := (S.small i).trans (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
    nlinarith [S.coarse i, abs_nonneg (S.t i)]
  have hW : ∃ W, Models g (S.t (i + 2)) W (S.r (i + 1)) ∧
      ∀ z ∈ ball (0 : ℂ) (S.r (i + 1)), |S.t (i + 2)| * ‖W z‖ ≤ 6 * |S.t i| := by
    have hn := S.ne (i + 2)
    rw [S.step] at hn ⊢
    exact compose_times (hu.shrink hr) (hv.shrink hr)
      (fun z hz => (near_one_bounds ((hU z (ball_subset_ball hr hz)).trans
        (by linarith [S.budget i]))).2)
      (fun z hz => (near_one_bounds ((hh z hz).trans (by linarith [S.budget (i + 1)]))).2)
      _ (S.size i) hb hn
  obtain ⟨W, hW, hW'⟩ := hW
  refine ⟨W, ⟨hv.shrink (by linarith), hW, fun z hz => hh z (ball_subset_ball (by linarith) hz),
    fun z hz => (hW' z hz).trans (S.grow i)⟩, fun z hz => hc z ?_⟩
  exact ball_subset_ball (by linarith [(S.width (i + 1)).1]) hz

/-! ### A nonvanishing limit field and its local time coordinate -/

private lemma limit_field (g : ℝ ≃o ℝ) (hg : g 0 = 0) (S : Scales)
    {U V : ℂ → ℂ} (h : PairBound g S 0 U V) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, W z ≠ 0) ∧
      ∀ y : ℝ, |g y| < 1 → Tendsto
        (fun i => ((g (y + S.t i) : ℂ) - g y) / S.t i) atTop (nhds (W (g y))) := by
  let T := fun i => {p : (ℂ → ℂ) × (ℂ → ℂ) // PairBound g S i p.1 p.2}
  have hnext : ∀ i, ∀ p : T i, ∃ q : T (i + 1),
      ∀ z ∈ ball (0 : ℂ) 1, ‖q.val.1 z - p.val.1 z‖ ≤ S.e i := by
    intro i p
    obtain ⟨W, hw, he⟩ := next_fields hg S i p.property
    exact ⟨⟨⟨p.val.2, W⟩, hw⟩, he⟩
  choose step hstep using hnext
  let p : ∀ i, T i := Nat.rec (motive := T) ⟨⟨U, V⟩, h⟩ step
  let u := fun i => (p i).val.1
  have hu : ∀ i, Models g (S.t i) (u i) 1 := fun i =>
    (p i).property.1.shrink (S.width i).1
  let D := fun (i : ℕ) (z : ℂ) => u (i + 1) z - u i z
  have hD : ∀ i, DifferentiableOn ℂ (D i) (ball 0 1) := fun i =>
    (hu (i + 1)).hol.sub (hu i).hol
  have hDb : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ‖D i z‖ ≤ S.e i := fun i => hstep i (p i)
  have hs := summable_of_sum_range_le (fun i => (S.e_pos i).le) S.budget
  let W := fun z => (∑' i, D i z) + u 0 z
  have hW : DifferentiableOn ℂ W (ball 0 1) :=
    (Complex.differentiableOn_tsum_of_summable_norm hs hD isOpen_ball hDb).add (hu 0).hol
  have ht : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun i => u i z) atTop (nhds (W z)) := by
    intro z hz
    have ht := (tendstoUniformlyOn_tsum_nat hs hDb).tendsto_at hz
    have he : (fun n => ∑ i ∈ Finset.range n, D i z) = fun n => u n z - u 0 z := by
      funext n
      exact Finset.sum_range_sub (fun i => u i z) n
    rw [he] at ht
    simpa [W] using ht.add_const (u 0 z)
  refine ⟨W, hW, fun z hz => ?_, fun y hy => ?_⟩
  · have hbound : ‖W z - 1‖ ≤ 1 / 4 := by
      apply le_of_tendsto ((ht z hz).sub_const 1).norm
      exact Eventually.of_forall fun i => ((p i).property.2.2.1 z
        (ball_subset_ball (S.width i).1 hz)).trans (by linarith [S.budget i])
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (near_one_bounds hbound).1)
  · apply (ht _ (ofReal_in_ball.mpr hy)).congr'
    filter_upwards with i
    rw [(hu i).real y hy, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (S.ne i))]

private lemma noninc_of_increments {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (S : Scales)
    (ht : ∀ y ∈ Icc a b, Tendsto (fun i => (f (y + S.t i) - f y) / S.t i) atTop (nhds 0)) :
    f b ≤ f a := by
  by_contra! h
  let c := (f b - f a) / (2 * (b - a))
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  let v := fun y => f y - c * y
  have hv : ContinuousOn v (Icc a b) := hf.sub (continuousOn_const.mul continuousOn_id)
  have hlt : v a < v b := by
    have heq : c * (2 * (b - a)) = f b - f a := div_mul_cancel₀ _ (by linarith)
    dsimp [v]
    linarith
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hv
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hv
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun he => by
    have := hmin (left_mem_Icc.mpr hab.le)
    rw [he] at this
    exact (not_le_of_gt hlt) this)
  have hay : a < y := lt_of_le_of_ne hy.1 (fun he => by
    have := hmax (right_mem_Icc.mpr hab.le)
    rw [← he] at this
    exact (not_le_of_gt hlt) this)
  obtain ⟨i, h₁, h₂, h₃, h₄⟩ := ((S.tend.eventually (gt_mem_nhds (sub_pos.mpr hxb))).and
    ((S.tend.eventually (lt_mem_nhds (sub_neg.mpr hay))).and
    (((ht x hx).eventually (gt_mem_nhds hc)).and ((ht y hy).eventually (gt_mem_nhds hc))))).exists
  change S.t i < b - x at h₁
  change a - y < S.t i at h₂
  change (f (x + S.t i) - f x) / S.t i < c at h₃
  change (f (y + S.t i) - f y) / S.t i < c at h₄
  rcases lt_or_gt_of_ne (S.ne i) with hn | hp
  · have hm := hmax (show y + S.t i ∈ Icc a b from ⟨by linarith, by linarith [hy.2]⟩)
    change f _ - c * _ ≤ f _ - c * _ at hm
    linarith [(div_lt_iff_of_neg hn).mp h₄]
  · have hm := hmin (show x + S.t i ∈ Icc a b from ⟨by linarith [hx.1], by linarith⟩)
    change f _ - c * _ ≤ f _ - c * _ at hm
    linarith [(div_lt_iff₀ hp).mp h₃]

private lemma analytic_of_fields (g : ℝ ≃o ℝ) (hg : g 0 = 0) (S : Scales)
    {U V : ℂ → ℂ} (h : PairBound g S 0 U V) : AnalyticAt ℝ g.symm 0 := by
  obtain ⟨W, hW, hWne, hlim⟩ := limit_field g hg S h
  obtain ⟨P, hP⟩ := (hW.inv hWne).isExactOn_ball
  have hPh : DifferentiableOn ℂ P (ball 0 1) := fun z hz =>
    (hP z hz).differentiableAt.differentiableWithinAt
  let f := fun y : ℝ => (P (g y)).re - y
  have ht : ∀ y, |g y| < 1 → Tendsto (fun i => (f (y + S.t i) - f y) / S.t i) atTop (nhds 0) := by
    intro y hy
    have hgy : (g y : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_in_ball.mpr hy
    have h₁ : Tendsto (fun i => (g (y + S.t i) : ℂ)) atTop (nhdsWithin (g y : ℂ) {(g y : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hs : Tendsto (fun i => y + S.t i) atTop (nhds y) := by simpa using S.tend.const_add y
        exact (Complex.continuous_ofReal.tendsto _).comp ((g.continuous.tendsto _).comp hs)
      · exact Eventually.of_forall fun i => by simp [S.ne i]
    have hd := (hasDerivAt_iff_tendsto_slope.mp (hP _ hgy)).comp h₁
    have hh := hd.mul (hlim y hy)
    simp only [Pi.inv_apply, inv_mul_cancel₀ (hWne _ hgy)] at hh
    have hq : Tendsto (fun i => (P (g (y + S.t i)) - P (g y)) / (S.t i : ℂ)) atTop
        (nhds 1) := by
      apply hh.congr'
      filter_upwards with i
      have hn : (g (y + S.t i) : ℂ) - g y ≠ 0 := sub_ne_zero.mpr (by simp [S.ne i])
      simp only [Function.comp_apply, slope_def_field]
      field_simp
    have hh' := (Complex.continuous_re.continuousAt.tendsto.comp hq).sub_const 1
    rw [Complex.one_re, sub_self] at hh'
    apply hh'.congr'
    filter_upwards with i
    simp only [Function.comp_apply, Complex.div_ofReal_re, Complex.sub_re, f]
    field_simp [S.ne i]
    ring
  have hc : ∀ y, |g y| < 1 → ContinuousAt f y := by
    intro y hy
    have hc' : ContinuousAt (fun u => (g u : ℂ)) y :=
      (Complex.continuous_ofReal.comp g.continuous).continuousAt
    have hc'' := (hP _ (ofReal_in_ball.mpr hy)).continuousAt.comp (f := fun u => (g u : ℂ)) hc'
    exact ((Complex.continuous_re.tendsto _).comp hc'').sub tendsto_id
  have heq : ∀ a b, a < b → |g a| < 1 → |g b| < 1 → f a = f b := by
    intro a b hab ha hb
    have hmid : ∀ y ∈ Icc a b, |g y| < 1 := fun y hy => abs_lt.mpr
      ⟨(abs_lt.mp ha).1.trans_le (g.monotone hy.1), (g.monotone hy.2).trans_lt (abs_lt.mp hb).2⟩
    have hfc : ContinuousOn f (Icc a b) := fun y hy => (hc y (hmid y hy)).continuousWithinAt
    have hft := fun y hy => ht y (hmid y hy)
    refine le_antisymm ?_ (noninc_of_increments hab f hfc S hft)
    apply neg_le_neg_iff.mp
    refine noninc_of_increments hab (fun x => -f x) hfc.neg S fun y hy => ?_
    have hneg := (hft y hy).neg
    rw [neg_zero] at hneg
    exact hneg.congr' (Eventually.of_forall fun i => by rw [← neg_div]; ring)
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have ha : AnalyticAt ℝ (fun x : ℝ => (P x).re - f 0) 0 := by
    have hpc : AnalyticAt ℝ P ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (hPh.analyticOnNhd isOpen_ball _ h0).restrictScalars
    have hp' : AnalyticAt ℝ (fun x : ℝ => P ↑x) 0 :=
      hpc.comp (f := Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt _)
    exact ((Complex.reCLM.analyticAt _).comp (f := fun x : ℝ => P ↑x) hp').sub analyticAt_const
  apply ha.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  have hzero : |g 0| < 1 := by simp [hg]
  have hx' : |g (g.symm x)| < 1 := by simpa [Metric.mem_ball] using hx
  have hfx : f (g.symm x) = f 0 := by
    rcases lt_trichotomy (g.symm x) 0 with hlt | he | hgt
    · exact heq _ _ hlt hx' hzero
    · rw [he]
    · exact (heq _ _ hgt hzero hx').symm
  change (P x).re - f 0 = g.symm x
  change (P (g (g.symm x))).re - g.symm x = f 0 at hfx
  rw [g.apply_symm_apply] at hfx
  linarith

/-! ### The return pair at a minimum of the displacement -/

/-- The return lift after subtracting the convergent numerator. -/
private noncomputable def ret (F : AnalyticCircleDiffeo) (n : ℕ) (x : ℝ) : ℝ :=
  F.toLift^[cq n] x - (cp n : ℝ)

private lemma coord_ret (F : AnalyticCircleDiffeo) {h : ℝ → ℝ}
    (hper : ∀ x, h (x + 1) = h x + 1) (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha)
    (n : ℕ) (x : ℝ) : h (ret F n x) = h x + tau n := by
  have he := map_add_int_of_periodic hper (ret F n x) (cp n)
  rw [Int.cast_natCast, ret, sub_add_cancel, semiconj_iterate F hconj] at he
  unfold ret tau; linarith

private lemma uniform_gap {h : ℝ → ℝ} (hc : Continuous h) (hmono : StrictMono h)
    (hper : ∀ x, h (x + 1) = h x + 1) {β : ℝ} (hβ : 0 < β) :
    ∃ d > 0, ∀ x y, |h x - h y| < d → |x - y| ≤ β := by
  let f : ℝ → ℝ := fun x => h (x + β) - h x
  have hf : Function.Periodic f 1 := by
    intro x
    dsimp [f]
    rw [add_right_comm, hper, hper]; ring
  have hcf : Continuous f := (hc.comp (continuous_id.add continuous_const)).sub hc
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (hf.compact_of_continuous one_ne_zero hcf).exists_isLeast
    (Set.range_nonempty _)
  refine ⟨f x, sub_pos.mpr (hmono (by linarith : x < x + β)), fun y z hyz => ?_⟩
  have h₁ : f x ≤ h (y + β) - h y := hx ⟨y, rfl⟩
  have h₂ : f x ≤ h (z + β) - h z := hx ⟨z, rfl⟩
  rw [abs_lt] at hyz
  have h₃ := hmono.lt_iff_lt.mp (show h z < h (y + β) by linarith)
  have h₄ := hmono.lt_iff_lt.mp (show h y < h (z + β) by linarith)
  rw [abs_le]; constructor <;> linarith

private lemma min_return (F : AnalyticCircleDiffeo) {h : ℝ → ℝ} (hmono : StrictMono h)
    (hper : ∀ x, h (x + 1) = h x + 1) (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha)
    {n : ℕ} (ht : 0 < tau n) :
    ∃ x m : ℝ, 0 < m ∧ ret F n x = x + m ∧ jac F x (cq n) = 1 ∧ ∀ y, y + m ≤ ret F n y := by
  let f := fun y => ret F n y - y
  have hp : Function.Periodic f 1 := by
    intro y
    have he := iterate_add_int F (cq n) y 1
    rw [Int.cast_one] at he
    dsimp [f, ret]; rw [he]; ring
  have hd : ∀ x, HasDerivAt f (jac F x (cq n) - 1) x := fun x =>
    ((hasDerivAt_iterate F (cq n) x).sub_const _).sub (hasDerivAt_id' x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (hp.compact_of_continuous one_ne_zero hc).exists_isLeast
    (Set.range_nonempty _)
  have hmin : IsMinOn f Set.univ x := fun y _ => hx ⟨y, rfl⟩
  have h0 := (hmin.isLocalMin (Filter.univ_mem)).hasDerivAt_eq_zero (hd x)
  have hlt := hmono.lt_iff_lt.mp (show h x < h (ret F n x) by
    rw [coord_ret F hper hconj]; linarith)
  refine ⟨x, f x, sub_pos.mpr hlt, by dsimp [f]; ring, sub_eq_zero.mp h0, fun y => ?_⟩
  have hy : f x ≤ ret F n y - y := hx ⟨y, rfl⟩
  linarith

private lemma gap_grid {h : ℝ → ℝ} (hmono : StrictMono h) {m t : ℝ}
    (hgap : ∀ y, h (y + m) ≤ h y + t) (k : ℕ) {x y : ℝ} (hxy : |y - x| ≤ k * m) :
    |h y - h x| ≤ k * t := by
  have hk : ∀ n : ℕ, ∀ w, h (w + n * m) ≤ h w + n * t := by
    intro n w
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, ← add_assoc]
      exact (hgap _).trans (by linarith)
  rw [abs_le] at hxy ⊢
  constructor
  · linarith [hmono.monotone (show x ≤ y + k * m by linarith), hk k y]
  · linarith [hmono.monotone (show y ≤ x + k * m by linarith), hk k x]

private lemma return_jac_bound (F : AnalyticCircleDiffeo) {h : ℝ → ℝ} (hmono : StrictMono h)
    (hper : ∀ x, h (x + 1) = h x + 1) (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha) :
    ∃ E > 0, ∀ n : ℕ, |tau n| ≤ 1 / 2 → ∀ x m : ℝ, 0 < m → ret F n x = x + m →
      (∑ i ∈ Finset.range (cq (n + 1)), jac F x i) * m ≤ 2 * E ∧
      ∀ i, i < cq (n + 1) → jac F x i * m ≤ E * |F.toLift^[i] (x + m) - F.toLift^[i] x| := by
  obtain ⟨K, hK0, hK⟩ := logDeriv_lipschitz F
  let E := Real.exp (2 * K)
  have he : 0 < E := Real.exp_pos _
  refine ⟨E, he, fun n hτ x m hm hx => ?_⟩
  have hcoord : h (x + m) = h x + tau n := by rw [← hx, coord_ret F hper hconj]
  have hsum := sum_return_gap F hmono hper hconj n hτ hcoord
  have hb : ∀ i, i < cq (n + 1) →
      jac F x i * m ≤ E * |F.toLift^[i] x - F.toLift^[i] (x + m)| := by
    intro i hi
    have hsub := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi.le)
      (fun j _ _ => abs_nonneg _)).trans hsum
    have h := deriv_iterate_le_of_sum F hK0 hK (by linarith : x ≠ x + m) i hsub
    rw [show x - (x + m) = -m by ring, abs_neg, abs_of_pos hm, le_div_iff₀ hm] at h
    exact h
  refine ⟨?_, fun i hi => by rw [abs_sub_comm]; exact hb _ hi⟩
  rw [Finset.sum_mul, mul_comm 2]
  refine (Finset.sum_le_sum (fun i hi => hb i (Finset.mem_range.mp hi))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum he.le

private lemma select_return (F : AnalyticCircleDiffeo) {h : ℝ → ℝ} (hc : Continuous h)
    (hmono : StrictMono h) (hper : ∀ x, h (x + 1) = h x + 1)
    (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 6) :
    ∃ (j : ℕ) (x m : ℝ), 0 < tau (2 ^ j) ∧ 0 < m ∧ ret F (2 ^ j) x = x + m ∧
      jac F x (cq (2 ^ j)) = 1 ∧ TangentDisc F x (L * m) δ (cq (2 ^ j)) ∧
      TangentDisc F x (L * m) δ (cq (2 ^ j + 1)) := by
  obtain ⟨r, hr, C, hC, hG⟩ := reciprocal_expansion F
  choose G a hol real bd using hG
  have hInv : InverseTaylor F r C G a := ⟨hol, real, bd⟩
  obtain ⟨E, hE, hbound⟩ := return_jac_bound F hmono hper hconj
  let β := min (r / 2) (δ / (2 * C * L * E))
  have hβ : 0 < β := by unfold β; positivity
  have hβr : β < r := (min_le_left _ _).trans_lt (by linarith)
  have hβc : β * (2 * C * L * E) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let η := β / (2 * L * E)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d, hd, hgap⟩ := uniform_gap hc hmono hper hβ
  obtain ⟨b, hb, hgap'⟩ := uniform_gap hc hmono hper hη
  obtain ⟨k, hk⟩ := exists_nat_gt (L / δ)
  have ht := tau_tend.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have ht' : Tendsto (fun j : ℕ => |tau (2 ^ j)|) atTop (nhds 0) := by
    simpa [Function.comp_def] using ht.abs
  have htk : Tendsto (fun j : ℕ => k * tau (2 ^ j)) atTop (nhds 0) := by
    simpa [Function.comp_def] using ht.const_mul (k : ℝ)
  obtain ⟨j, hj, hs, hs', hs''⟩ := ((eventually_ge_atTop 1).and
    ((ht'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      ((ht'.eventually (gt_mem_nhds hb)).and (htk.eventually (gt_mem_nhds hd))))).exists
  let n := 2 ^ j
  have hτ : 0 < tau n := by
    rw [show n = 2 * 2 ^ (j - 1) by dsimp [n]; rw [← pow_succ', Nat.sub_add_cancel hj]]
    exact tau_even _
  obtain ⟨x, m, hm, hx, hjac, hmin⟩ := min_return F hmono hper hconj hτ
  have hτ' : |tau n| < 1 / 2 := hs
  obtain ⟨hsum, hmax⟩ := hbound n hτ'.le x m hm hx
  have hor : ∀ y, |y - x| ≤ L * m / δ → ∀ i, i < cq (n + 1) →
      |F.toLift^[i] y - F.toLift^[i] x| ≤ β := by
    intro y hy i _
    apply hgap
    rw [semiconj_iterate F hconj, semiconj_iterate F hconj, add_sub_add_right_eq_sub]
    refine (gap_grid hmono (m := m) (t := tau n) ?_ k ?_).trans_lt hs''
    · intro w
      exact (hmono.monotone (hmin w)).trans_eq (coord_ret F hper hconj n w)
    · exact hy.trans ((show L * m / δ = L / δ * m by ring).trans_le
        (mul_le_mul_of_nonneg_right hk.le hm.le))
  have hS : C * β * (∑ i ∈ Finset.range (cq (n + 1)), jac F x i) ≤ δ / (L * m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ C * β * L by positivity)]
  have hsmall : ∀ i, i < cq (n + 1) → 2 * jac F x i * (L * m) ≤ β := by
    intro i hi
    have he : |F.toLift^[i] (x + m) - F.toLift^[i] x| ≤ η := by
      apply hgap'
      rw [semiconj_iterate F hconj, semiconj_iterate F hconj, add_sub_add_right_eq_sub,
        ← hx, coord_ret F hper hconj, add_sub_cancel_left]
      exact hs'
    have hJ := (hmax i hi).trans (mul_le_mul_of_nonneg_left he hE.le)
    have hη' : η * (2 * L * E) = β := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hJ hL.le]
  have h := tangent_disc hInv x hβr hβ hC (by positivity) hδ hδ' _ hor hS hsmall
  exact ⟨j, x, m, hτ, hm, hx, hjac, h _ (cq_le_succ _), h _ le_rfl⟩

/-- A holomorphic extension of the return displacement to the disc of radius `2 * c`. -/
private def ReturnDisc (F : AnalyticCircleDiffeo) (n : ℕ) (x c : ℝ) (U : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ U (ball (x : ℂ) (2 * c)) ∧
    ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) (2 * c) → U y = ((ret F n y - y : ℝ) : ℂ)

private lemma difference_disc (F : AnalyticCircleDiffeo) {n : ℕ} {x c : ℝ}
    (h : TangentDisc F x (2 * c) (seedSize / 1000) (cq n)) :
    ∃ U : ℂ → ℂ, ReturnDisc F n x c U ∧
      ∀ z ∈ ball (x : ℂ) (2 * c),
        ‖U z - (↑(ret F n x - x) : ℂ) - (jac F x (cq n) - 1 : ℂ) * (z - x)‖ ≤
          (seedSize * c / 8) * jac F x (cq n) := by
  obtain ⟨P, hd, hr, he⟩ := h
  refine ⟨fun z => P z - ↑(cp n) - z, ⟨(hd.sub_const _).sub differentiableOn_id, ?_⟩,
    fun z hz => ?_⟩
  · intro y hy
    simp only [hr y hy, ret, Complex.ofReal_sub, Complex.ofReal_natCast]
  · refine le_trans (le_of_eq ?_) ((he z hz).trans ?_)
    · congr 1
      unfold ret
      push_cast; ring
    · have hpos := seedSize_pos
      have hj := jac_pos F x (cq n)
      rw [mem_ball, dist_eq_norm] at hz
      have hc : 0 < c := by linarith [norm_nonneg (z - x)]
      linarith [mul_le_mul_of_nonneg_left hz.le (show 0 ≤ seedSize * jac F x (cq n) by positivity),
        show 0 < seedSize * c * jac F x (cq n) by positivity]

private lemma opposite_return (F : AnalyticCircleDiffeo) {h : ℝ → ℝ} (hmono : StrictMono h)
    (hper : ∀ x, h (x + 1) = h x + 1) (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha)
    {n : ℕ} (ht : 0 < tau n) {x c m : ℝ} (hm : 0 < m) (he : seedSize * c = m)
    {U : ℂ → ℂ} (hU : ReturnDisc F n x c U)
    (hUb : ∀ z ∈ ball (x : ℂ) (2 * c), ‖U z - m‖ ≤ m / 8)
    (y : ℝ) (hy : |y - x| ≤ c) : |ret F (n + 1) y - y| ≤ 2 * m := by
  have hε : seedSize ≤ 1 / 4 := by norm_num [seedSize]
  have hc : 0 ≤ c := (abs_nonneg _).trans hy
  have hm' : 2 * m < c := by nlinarith
  have hy' : ((y - 2 * m : ℝ) : ℂ) ∈ ball (x : ℂ) (2 * c) := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le] at hy; rw [abs_lt]; constructor <;> linarith
  have hgap := hUb _ hy'
  rw [hU.2 _ hy', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hgap
  have hsmall : ret F n (y - 2 * m) < y := by linarith [(abs_le.mp hgap).2]
  have hh := hmono hsmall
  rw [coord_ret F hper hconj] at hh
  have ht' : tau (n + 1) < 0 := by rcases tau_sign n with hs | hs <;> linarith
  have ht'' := tau_decr n
  rw [abs_of_pos ht, abs_of_neg ht'] at ht''
  have hu := coord_ret F hper hconj (n + 1) y
  have h₁ := hmono.lt_iff_lt.mp (show h (y - 2 * m) < h (ret F (n + 1) y) by linarith)
  have h₂ := hmono.lt_iff_lt.mp (show h (ret F (n + 1) y) < h y by linarith)
  rw [abs_le]; constructor <;> linarith

private lemma slope_of_second {v w D c m : ℝ} (hc : 0 < c) (hm : 0 < m) (hε : seedSize * c = m)
    (hv : |v| ≤ 2 * m) (hw : |w| ≤ 2 * m)
    (he : |w - v - (D - 1) * c| ≤ m / 8 * D) : D ≤ 2 ∧ |D - 1| * c ≤ 6 * m := by
  have h₀ : seedSize ≤ 1 / 20 := by norm_num [seedSize]
  have h₁ : 20 * m ≤ c := by nlinarith
  rw [abs_le] at hv hw he
  have hD' : D ≤ 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ D - 1 by linarith)]
  refine ⟨hD', ?_⟩
  rw [← abs_of_pos hc, ← abs_mul, abs_le]
  constructor <;> nlinarith

private lemma two_discs (F : AnalyticCircleDiffeo) {h : ℝ → ℝ} (hmono : StrictMono h)
    (hper : ∀ x, h (x + 1) = h x + 1) (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha)
    {n : ℕ} (ht : 0 < tau n) {x c m : ℝ} (hm : 0 < m) (hc : 0 < c) (he : seedSize * c = m)
    (hx : ret F n x = x + m) (hj : jac F x (cq n) = 1)
    (ht₁ : TangentDisc F x (2 * c) (seedSize / 1000) (cq n))
    (ht₂ : TangentDisc F x (2 * c) (seedSize / 1000) (cq (n + 1))) :
    ∃ U V, ReturnDisc F n x c U ∧ ReturnDisc F (n + 1) x c V ∧
      (∀ z ∈ ball (x : ℂ) (2 * c), ‖U z - m‖ ≤ m / 8) ∧
      ∀ z ∈ ball (x : ℂ) (2 * c), ‖V z‖ ≤ 100 * m := by
  obtain ⟨U, hU, hUb⟩ := difference_disc F ht₁
  obtain ⟨V, hV, hVb⟩ := difference_disc F ht₂
  simp only [hx, add_sub_cancel_left, hj, Complex.ofReal_one, sub_self, zero_mul, sub_zero, he,
    mul_one] at hUb
  refine ⟨U, V, hU, hV, hUb, ?_⟩
  have ho := opposite_return F hmono hper hconj ht hm he hU hUb
  have hv := ho x (by simp [hc.le])
  have hw := ho (x + c) (by simp [abs_of_pos hc])
  have hmem : ((x + c : ℝ) : ℂ) ∈ ball (x : ℂ) (2 * c) := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      add_sub_cancel_left, abs_of_pos hc]; linarith
  have hb := hVb _ hmem
  rw [hV.2 _ hmem, ← Complex.ofReal_sub (x + c) x, add_sub_cancel_left, ← Complex.ofReal_one,
    ← Complex.ofReal_sub (jac F x (cq (n + 1))) 1, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, he] at hb
  obtain ⟨hd, hd'⟩ := slope_of_second hc hm he hv hw hb
  intro z hz
  have hb' := hVb z hz
  rw [he] at hb'
  rw [mem_ball, dist_eq_norm] at hz
  let v := ret F (n + 1) x - x
  let D := jac F x (cq (n + 1))
  have h₁ := norm_le_norm_sub_add (V z) (v : ℂ)
  have h₂ := norm_le_norm_sub_add (V z - v) (((D : ℂ) - 1) * (z - x))
  rw [Complex.norm_real, Real.norm_eq_abs] at h₁
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h₂
  push_cast at h₂
  change |v| ≤ _ at hv
  change D ≤ 2 at hd
  change |D - 1| * c ≤ _ at hd'
  change ‖V z - v - ((D : ℂ) - 1) * (z - x)‖ ≤ m / 8 * D at hb'
  linarith [mul_le_mul_of_nonneg_left hz.le (abs_nonneg (D - 1)),
    mul_le_mul_of_nonneg_left hd hm.le]

/-! ### Normalisation of the return pair -/

private lemma local_chart {h : ℝ → ℝ} (hc : Continuous h) (hmono : StrictMono h)
    (hper : ∀ x, h (x + 1) = h x + 1) (x : ℝ) {c b : ℝ} (hc' : 0 < c) (hb : 0 < b) :
    ∃ g : ℝ ≃o ℝ, g 0 = 0 ∧ ∀ y, h (x + c * g y) = h x + b * y := by
  let H := StrictMono.orderIsoOfSurjective h hmono (surjective_of_periodic hc hmono.monotone hper)
  let f := fun y => (H.symm (h x + b * y) - x) / c
  have hf : StrictMono f := by
    intro y z hyz
    dsimp [f]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (H.symm.strictMono
      (add_lt_add_right (mul_lt_mul_of_pos_left hyz hb) _)) _) hc'
  have he : ∀ y, h (x + c * f y) = h x + b * y := by
    intro y
    dsimp [f]
    rw [mul_div_cancel₀ _ hc'.ne', add_sub_cancel]
    exact H.apply_symm_apply _
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨(h (x + c * y) - h x) / b, ?_⟩
    have he' := he ((h (x + c * y) - h x) / b)
    rw [mul_div_cancel₀ _ hb.ne', add_sub_cancel] at he'
    exact mul_left_cancel₀ hc'.ne' (add_left_cancel (hmono.injective he'))
  have h0 := he 0
  rw [mul_zero, add_zero] at h0
  have hf0 : f 0 = 0 := (mul_eq_zero.mp (add_eq_left.mp (hmono.injective h0))).resolve_left hc'.ne'
  exact ⟨StrictMono.orderIsoOfSurjective f hf hsurj, hf0, he⟩

private lemma field_rescale {F : AnalyticCircleDiffeo} {h : ℝ → ℝ} (hmono : StrictMono h)
    (hper : ∀ x, h (x + 1) = h x + 1) (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha)
    {x c b : ℝ} (hc : 0 < c) (hb : 0 < b) {g : ℝ ≃o ℝ}
    (hg : ∀ y, h (x + c * g y) = h x + b * y)
    {n : ℕ} {U : ℂ → ℂ} (hU : ReturnDisc F n x c U) {t : ℝ} (ht : t = tau n / b) :
    Models g t (fun z => U (x + c * z) / ((c : ℂ) * t)) 2 := by
  have ht' : t ≠ 0 := ht.symm ▸ div_ne_zero (tau_ne _) hb.ne'
  have hi : Set.MapsTo (fun z : ℂ => x + c * z) (ball 0 2) (ball (x : ℂ) (2 * c)) := by
    intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le,
      mul_comm 2]
    exact mul_lt_mul_of_pos_left (by simpa [mem_ball] using hz) hc
  refine ⟨(hU.1.comp ((differentiableOn_id.const_mul (c : ℂ)).const_add (x : ℂ)) hi).div_const _,
    fun y hy => ?_⟩
  have he : ret F n (x + c * g y) = x + c * g (y + t) := by
    apply hmono.injective
    rw [coord_ret F hper hconj, hg, hg, mul_add, ht, mul_div_cancel₀ _ hb.ne']
    ring
  have hxy : (x : ℂ) + c * g y ∈ ball (x : ℂ) (2 * c) :=
    hi (show (g y : ℂ) ∈ ball (0 : ℂ) 2 by simpa [mem_ball] using hy)
  rw [show (x : ℂ) + c * g y = ((x + c * g y : ℝ) : ℂ) by push_cast; rfl] at hxy ⊢
  rw [hU.2 _ hxy, he]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne', Complex.ofReal_ne_zero.mpr ht']
  ring

private lemma exists_initial_fields (F : AnalyticCircleDiffeo)
    {h : ℝ → ℝ} (hc : Continuous h)
    (hmono : StrictMono h) (hper : ∀ x, h (x + 1) = h x + 1)
    (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha) :
    ∃ (g : ℝ ≃o ℝ) (S : Scales) (U V : ℂ → ℂ) (x c b : ℝ), 0 < c ∧ g 0 = 0 ∧
      PairBound g S 0 U V ∧ ∀ y : ℝ, h y = h x + b * g.symm ((y - x) / c) := by
  have hε := seedSize_pos
  obtain ⟨j, x, m, ht, hm, hx, hj, ht₁, ht₂⟩ := select_return F hc hmono hper hconj
    (show 0 < 2 / seedSize by positivity) (show 0 < seedSize / 1000 by positivity)
    (by norm_num [seedSize])
  let n := 2 ^ j
  let c := m / seedSize
  let b := |tau n| / seedSize
  have hc' : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := div_pos (abs_pos.mpr (tau_ne _)) hε
  have he : seedSize * c = m := mul_div_cancel₀ _ hε.ne'
  rw [show 2 / seedSize * m = 2 * c by dsimp [c]; ring] at ht₁ ht₂
  obtain ⟨U, V, hU, hV, hUb, hVb⟩ := two_discs F hmono hper hconj ht hm hc' he hx hj ht₁ ht₂
  obtain ⟨g, hg0, hg⟩ := local_chart hc hmono hper x hc' hb
  let S := clocks j
  have hs0 : S.t 0 = tau n / b := rfl
  have hs1 : S.t 1 = tau (n + 1) / b := rfl
  have ht0 : S.t 0 = seedSize := by
    rw [hs0, div_eq_iff hb.ne']
    unfold b
    rw [mul_div_cancel₀ _ hε.ne', abs_of_pos ht]
  have hr : S.r 0 = 2 := by change 1 + (0.99 : ℝ) ^ (0 : ℕ) = 2; norm_num
  have hE : S.E 0 = 100 * seedSize := by change 100 * seedSize * (0.75 : ℝ) ^ (0 : ℕ) = _; ring
  have hi : ∀ z ∈ ball (0 : ℂ) 2, (x : ℂ) + c * z ∈ ball (x : ℂ) (2 * c) := by
    intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc'.le,
      mul_comm 2]
    exact mul_lt_mul_of_pos_left (by simpa [mem_ball] using hz) hc'
  refine ⟨g, S, fun z => U (x + c * z) / ((c : ℂ) * S.t 0),
    fun z => V (x + c * z) / ((c : ℂ) * S.t 1), x, c, b, hc', hg0, ?_, ?_⟩
  · unfold PairBound
    rw [hr]
    refine ⟨field_rescale hmono hper hconj hc' hb hg hU hs0,
      field_rescale hmono hper hconj hc' hb hg hV hs1, fun z hz => ?_, fun z hz => ?_⟩
    · rw [ht0, mul_comm (c : ℂ), ← Complex.ofReal_mul, he,
        div_sub_one (Complex.ofReal_ne_zero.mpr hm.ne'), norm_div, Complex.norm_real,
        Real.norm_of_nonneg hm.le, Finset.range_zero, Finset.sum_empty, add_zero, div_le_iff₀ hm]
      linarith [hUb _ (hi z hz)]
    · rw [hE, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc'.le,
        Real.norm_eq_abs, Nat.zero_add]
      have hn := abs_pos.mpr (S.ne 1)
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc _ ≤ |S.t 1| * (100 * m) := mul_le_mul_of_nonneg_left (hVb _ (hi z hz)) hn.le
        _ = _ := by rw [← he]; ring
  · intro y
    have hy := hg (g.symm ((y - x) / c))
    rwa [g.apply_symm_apply, mul_div_cancel₀ _ hc'.ne', add_sub_cancel] at hy

/-! ### Analytic conjugacy from an analytic rotation coordinate -/

private lemma isAnalyticallyConjugate_of_analyticOn (F : AnalyticCircleDiffeo) {α : ℝ}
    (hα : Irrational α) {h : ℝ → ℝ} (hmono : StrictMono h)
    (hper : ∀ x, h (x + 1) = h x + 1) (hconj : ∀ x, h (F.toLift x) = h x + α)
    (han : AnalyticOn ℝ h Set.univ) :
    IsAnalyticallyConjugateToRotation F.toLift α := by
  have hA : ∀ x, AnalyticAt ℝ h x := fun x => analyticOn_univ.mp han x (Set.mem_univ x)
  have hFA : ∀ x, AnalyticAt ℝ F.toLift x :=
    fun x => analyticOn_univ.mp F.analytic_to x (Set.mem_univ x)
  have hGA : ∀ x, AnalyticAt ℝ F.invLift x :=
    fun x => analyticOn_univ.mp F.analytic_inv x (Set.mem_univ x)
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hsurj := surjective_of_periodic hcont hmono.monotone hper
  have hsa : ∀ x, (StrictMono.orderIsoOfSurjective h hmono hsurj).symm (h x) = x :=
    StrictMono.orderIsoOfSurjective_symm_apply_self h hmono hsurj
  have has : ∀ y, h ((StrictMono.orderIsoOfSurjective h hmono hsurj).symm y) = y :=
    StrictMono.orderIsoOfSurjective_self_symm_apply h hmono hsurj
  set g := (StrictMono.orderIsoOfSurjective h hmono hsurj).symm with hg
  have hgc : Continuous g := (StrictMono.orderIsoOfSurjective h hmono hsurj).symm.continuous
  -- derivative relations
  have hdF : ∀ x, deriv F.toLift x ≠ 0 := by
    intro x hx
    have h1 : deriv (F.invLift ∘ F.toLift) x = deriv F.invLift (F.toLift x) * deriv F.toLift x :=
      deriv_comp x (hGA _).differentiableAt (hFA x).differentiableAt
    have h2 : F.invLift ∘ F.toLift = id := funext F.left_inv
    rw [h2, deriv_id, hx, mul_zero] at h1
    exact one_ne_zero h1
  have hdconj : ∀ x, deriv h (F.toLift x) * deriv F.toLift x = deriv h x := by
    intro x
    have h1 : deriv (h ∘ F.toLift) x = deriv h (F.toLift x) * deriv F.toLift x :=
      deriv_comp x (hA _).differentiableAt (hFA x).differentiableAt
    have h2 : h ∘ F.toLift = fun y => h y + α := funext hconj
    rw [h2, deriv_add_const] at h1
    exact h1.symm
  have hdper : ∀ x, deriv h (x + 1) = deriv h x := by
    intro x
    have h1 : deriv (fun y => h (y + 1)) x = deriv h (x + 1) := deriv_comp_add_const _ _ _
    have h2 : (fun y => h (y + 1)) = fun y => h y + 1 := funext hper
    rw [h2, deriv_add_const] at h1
    exact h1.symm
  have hderiv_ne : ∀ x, deriv h x ≠ 0 := by
    intro x0 hx0
    set Z := {x : ℝ | deriv h x = 0} with hZ
    have hZF : ∀ z ∈ Z, F.toLift z ∈ Z := by
      intro z hz
      have := hdconj z
      rw [show deriv h z = 0 from hz] at this
      exact (mul_eq_zero.mp this).resolve_right (hdF z)
    have hZG : ∀ z ∈ Z, F.invLift z ∈ Z := by
      intro z hz
      have := hdconj (F.invLift z)
      rw [F.right_inv, show deriv h z = 0 from hz, zero_mul] at this
      exact this.symm
    have hZp : ∀ z ∈ Z, z + 1 ∈ Z := by
      intro z hz
      change deriv h (z + 1) = 0
      rw [hdper]; exact hz
    have hZm : ∀ z ∈ Z, z - 1 ∈ Z := by
      intro z hz
      change deriv h (z - 1) = 0
      rw [← hdper, sub_add_cancel]; exact hz
    have hZint : ∀ z ∈ Z, ∀ m : ℤ, z + m ∈ Z := by
      intro z hz m
      induction m using Int.induction_on with
      | zero => simpa using hz
      | succ n ih =>
        have := hZp _ ih
        push_cast at this ⊢
        rwa [← add_assoc]
      | pred n ih =>
        have := hZm _ ih
        push_cast at this ⊢
        convert this using 1
        ring
    have hhG : ∀ z, h (F.invLift z) = h z - α := by
      intro z
      have := hconj (F.invLift z)
      rw [F.right_inv] at this
      linarith
    have horbitα : ∀ n : ℤ, ∃ z ∈ Z, h z = h x0 + n * α := by
      intro n
      induction n using Int.induction_on with
      | zero => exact ⟨x0, hx0, by simp⟩
      | succ n ih =>
        obtain ⟨z, hz, hzh⟩ := ih
        refine ⟨F.toLift z, hZF z hz, ?_⟩
        rw [hconj, hzh]
        push_cast
        ring
      | pred n ih =>
        obtain ⟨z, hz, hzh⟩ := ih
        refine ⟨F.invLift z, hZG z hz, ?_⟩
        rw [hhG, hzh]
        push_cast
        ring
    have horbit : ∀ n m : ℤ, ∃ z ∈ Z, h z = h x0 + (n • α + m • (1 : ℝ)) := by
      intro n m
      obtain ⟨z, hz, hzh⟩ := horbitα n
      refine ⟨z + m, hZint z hz m, ?_⟩
      rw [map_add_int_of_periodic hper, hzh, zsmul_eq_mul, zsmul_eq_mul, mul_one]
      ring
    have hD : Dense ((AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ)) :=
      dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
    have hS : Dense ((fun t => h x0 + t) '' (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ)) := by
      refine DenseRange.dense_image ?_ (continuous_const.add continuous_id) hD
      exact Function.Surjective.denseRange fun y => ⟨y - h x0, by ring⟩
    have hhZ : Dense (h '' Z) := by
      refine hS.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨n, m, rfl⟩ := AddSubgroup.mem_closure_pair.mp ht
      obtain ⟨z, hz, hzh⟩ := horbit n m
      exact ⟨z, hz, hzh⟩
    have hZd : Dense Z := by
      have := DenseRange.dense_image
        (Function.Surjective.denseRange fun x => ⟨h x, hsa x⟩) hgc hhZ
      refine this.mono ?_
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hsa]
      exact hz
    have hdc : Continuous (deriv h) :=
      continuous_iff_continuousAt.mpr fun x => (hA x).deriv.continuousAt
    have hclosed : IsClosed Z := isClosed_eq hdc continuous_const
    have hZuniv : ∀ x, deriv h x = 0 := by
      intro x
      have hx : x ∈ closure Z := by rw [hZd.closure_eq]; trivial
      rw [hclosed.closure_eq] at hx
      exact hx
    have hconst := is_const_of_deriv_eq_zero (fun x => (hA x).differentiableAt) hZuniv 0 1
    exact (hmono zero_lt_one).ne hconst
  refine ⟨⟨h, g, han, ?_, hper, ?_, hsa, has, hmono⟩, hconj⟩
  · refine analyticOn_univ.mpr fun y _ => ?_
    have hid : g ∘ h = id := funext hsa
    have key := (analyticAt_comp_iff_of_deriv_ne_zero (g := g) (hA (g y)) (hderiv_ne _)).mp
      (by rw [hid]; exact analyticAt_id)
    rwa [has] at key
  · intro y
    apply hmono.injective
    rw [has, hper, has]

/-! ### Analyticity of the rotation coordinate at the chosen angle -/

/-- A rotation coordinate that is analytic at one point is analytic everywhere. -/
private lemma analyticOn_of_analyticAt (F : AnalyticCircleDiffeo) {α : ℝ} (hα : Irrational α)
    {h : ℝ → ℝ} (hc : Continuous h) (hmono : StrictMono h) (hper : ∀ x, h (x + 1) = h x + 1)
    (hconj : ∀ x, h (F.toLift x) = h x + α) {x0 : ℝ} (hx0 : AnalyticAt ℝ h x0) :
    AnalyticOn ℝ h Set.univ := by
  set W := {x : ℝ | AnalyticAt ℝ h x} with hW
  have hWF : ∀ x ∈ W, F.toLift x ∈ W := by
    intro x hx
    have he : (fun y => h (F.invLift y) + α) = h := funext fun y => by
      have := hconj (F.invLift y)
      rw [F.right_inv] at this
      linarith
    have hA : AnalyticAt ℝ (fun y => h (F.invLift y) + α) (F.toLift x) := by
      refine AnalyticAt.add ?_ analyticAt_const
      refine AnalyticAt.comp (g := h) (f := F.invLift) ?_ (analyticAt_invLift F _)
      rw [F.left_inv]
      exact hx
    rw [he] at hA
    exact hA
  have hWG : ∀ x ∈ W, F.invLift x ∈ W := by
    intro x hx
    have he : (fun y => h (F.toLift y) - α) = h := funext fun y => by
      rw [hconj]
      ring
    have hA : AnalyticAt ℝ (fun y => h (F.toLift y) - α) (F.invLift x) := by
      refine AnalyticAt.sub ?_ analyticAt_const
      refine AnalyticAt.comp (g := h) (f := F.toLift) ?_ (analyticAt_toLift F _)
      rw [F.right_inv]
      exact hx
    rw [he] at hA
    exact hA
  have hWp : ∀ x ∈ W, x + 1 ∈ W := by
    intro x hx
    have he : (fun y => h (y - 1) + 1) = h := funext fun y => by
      have := hper (y - 1)
      rw [sub_add_cancel] at this
      linarith
    have hA : AnalyticAt ℝ (fun y => h (y - 1) + 1) (x + 1) := by
      refine AnalyticAt.add ?_ analyticAt_const
      refine AnalyticAt.comp (g := h) (f := fun y => y - 1) ?_ (by fun_prop)
      show AnalyticAt ℝ h (x + 1 - 1)
      rwa [add_sub_cancel_right]
    rw [he] at hA
    exact hA
  have hWm : ∀ x ∈ W, x - 1 ∈ W := by
    intro x hx
    have he : (fun y => h (y + 1) - 1) = h := funext fun y => by
      rw [hper]
      ring
    have hA : AnalyticAt ℝ (fun y => h (y + 1) - 1) (x - 1) := by
      refine AnalyticAt.sub ?_ analyticAt_const
      refine AnalyticAt.comp (g := h) (f := fun y => y + 1) ?_ (by fun_prop)
      show AnalyticAt ℝ h (x - 1 + 1)
      rwa [sub_add_cancel]
    rw [he] at hA
    exact hA
  have hall : ∀ x, x ∈ W := by
    by_contra hcon
    obtain ⟨z0, hz0⟩ := not_forall.mp hcon
    set Z := Wᶜ with hZ
    have hsurj := surjective_of_periodic hc hmono.monotone hper
    set e := StrictMono.orderIsoOfSurjective h hmono hsurj with he
    have hsa : ∀ x, e.symm (h x) = x :=
      StrictMono.orderIsoOfSurjective_symm_apply_self h hmono hsurj
    have has : ∀ y, h (e.symm y) = y :=
      StrictMono.orderIsoOfSurjective_self_symm_apply h hmono hsurj
    have himg : h '' Z = e.symm ⁻¹' Z := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        change e.symm (h z) ∈ Z
        rw [hsa]
        exact hz
      · intro hy
        exact ⟨e.symm y, hy, has y⟩
    have hclosed : IsClosed (h '' Z) := by
      rw [himg]
      exact (isOpen_analyticAt ℝ h).isClosed_compl.preimage e.symm.continuous
    have hdense : Dense (h '' Z) := by
      refine dense_of_invariant hα (s0 := h z0) ⟨z0, hz0, rfl⟩ ?_ ?_ ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨F.toLift z, fun hFz => hz ?_, hconj z⟩
        have := hWG _ hFz
        rwa [F.left_inv] at this
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨F.invLift z, fun hGz => hz ?_, ?_⟩
        · have := hWF _ hGz
          rwa [F.right_inv] at this
        · have := hconj (F.invLift z)
          rw [F.right_inv] at this
          linarith
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨z + 1, fun h1 => hz ?_, hper z⟩
        have := hWm _ h1
        rwa [add_sub_cancel_right] at this
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨z - 1, fun h1 => hz ?_, ?_⟩
        · have := hWp _ h1
          rwa [sub_add_cancel] at this
        · have := hper (z - 1)
          rw [sub_add_cancel] at this
          linarith
    have huniv : h '' Z = Set.univ := by
      rw [← hclosed.closure_eq]
      exact hdense.closure_eq
    obtain ⟨z, hz, hzx⟩ : h x0 ∈ h '' Z := by rw [huniv]; trivial
    rw [hmono.injective hzx] at hz
    exact hz hx0
  exact analyticOn_univ.mpr fun x _ => hall x

/-- At the chosen angle, the rotation coordinate is analytic at some point. -/
private lemma exists_analyticAt_rotation_coordinate (F : AnalyticCircleDiffeo)
    {h : ℝ → ℝ} (hc : Continuous h)
    (hmono : StrictMono h) (hper : ∀ x, h (x + 1) = h x + 1)
    (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha) :
    ∃ x0, AnalyticAt ℝ h x0 := by
  obtain ⟨g, S, U, V, x, c, b, hc0, hg, hUV, heq⟩ :=
    exists_initial_fields F hc hmono hper hconj
  have ha := analytic_of_fields g hg S hUV
  have hin : AnalyticAt ℝ (fun y : ℝ => (y - x) / c) x :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hc0.ne'
  have hg' : AnalyticAt ℝ g.symm ((x - x) / c) := by simpa using ha
  refine ⟨x, ?_⟩
  have hh : h = fun y => h x + b * g.symm ((y - x) / c) := funext heq
  rw [hh]
  exact analyticAt_const.add (analyticAt_const.mul (hg'.comp (f := fun y : ℝ => (y - x) / c) hin))

private lemma analyticOn_rotation_coordinate (F : AnalyticCircleDiffeo)
    {h : ℝ → ℝ} (hc : Continuous h)
    (hmono : StrictMono h) (hper : ∀ x, h (x + 1) = h x + 1)
    (hconj : ∀ x, h (F.toLift x) = h x + hermanAlpha) :
    AnalyticOn ℝ h Set.univ := by
  obtain ⟨x0, hx0⟩ := exists_analyticAt_rotation_coordinate F hc hmono hper hconj
  exact analyticOn_of_analyticAt F hermanAlpha_liouville.irrational hc hmono hper hconj hx0

/--
**Herman's analytic linearization problem, as a statement to prove.**
The statement that there is an irrational real number $\alpha$ that is not Diophantine such that,
for every real-analytic circle diffeomorphism whose lift $F$ has rotation number $\alpha$, $F$ is
analytically conjugate to the rotation by $\alpha$.

Yoccoz characterized the Herman class $\mathcal{H}$ of rotation numbers $\alpha$ for which every
real-analytic circle diffeomorphism with rotation number $\alpha$ is analytically linearizable, and
proved that $\mathcal{H}$ strictly contains the set of Diophantine numbers.

Source: H. Eliasson, B. Fayad and R.
Krikorian, Jean-Christophe Yoccoz and the theory of circle diffeomorphisms (2018),
arXiv:1810.07107 (account of J.-C. Yoccoz, Analytic linearization of circle diffeomorphisms,
Lecture Notes in Math. 1784, Springer (2002), 125-173), https://arxiv.org/abs/1810.07107.
-/
public theorem conjecture_holds : conjecture := by
  have hirr : Irrational hermanAlpha := hermanAlpha_liouville.irrational
  refine ⟨hermanAlpha, hirr, not_isDiophantine_of_liouville hermanAlpha_liouville, ?_⟩
  intro F hF
  obtain ⟨h, hc, hmono, hper, hconj⟩ := exists_rotation_coordinate F hirr hF
  exact isAnalyticallyConjugate_of_analyticOn F hirr hmono hper hconj
    (analyticOn_rotation_coordinate F hc hmono hper hconj)

end MathlibExt.Analysis.HermanProblem290Wanted
