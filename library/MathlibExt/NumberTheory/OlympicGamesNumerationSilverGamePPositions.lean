/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BeattyOctalGame
public import MathlibExt.NumberTheory.PellLucasSequence
public import MathlibExt.NumberTheory.PellNumberSequence
import MathlibExt.NumberTheory.DiophantineApproximation.ThreeGap
import MathlibExt.NumberTheory.PellCassiniIdentity
import MathlibExt.NumberTheory.PellNumberRecurrence
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.OlympicGamesNumerationExistsTwoPellHalfCompanionRepresentation
import Mathlib.Tactic.IntervalCases

/-!
# P-positions of the silver game

For the Beatty octal game with ratios `1 + √2` and `(2 + √2) / 2`, the empty heap and
heaps of sizes `P_{2k+1}` and `H_{2k+2}` (`k ≥ 0`) form a stable and absorbing set.
Here `P` and `H` denote the Pell numbers and the Pell–Lucas (half-companion Pell) numbers.
Instead of the paper's numeration argument, we characterize the positive positions as strict
record lows of the fractional parts of `x * (√2 - 1)` for positive integers `x`.

## References

* Michael Fisher, Keith Hazen, and Craig Tennenhouse, *Olympic Games: Three Impartial Games with
  Infinite Octal Codes*, INTEGERS 24 (2024), Article G3, pp. 1–38, Proposition 2 and Theorem 7.
* S. Beatty, *Problem 3173*, American Mathematical Monthly 33 (1926), no. 3, p. 159
  (the partition of the positive integers by complementary Beatty sequences).
* `MathlibExt.NumberTheory.DiophantineApproximation.ThreeGap`: the fractional-part lemmas
  `Int.fract_intCast_mul_pos_of_irrational`, `Int.fract_sub_eq_sub_of_le`, and
  `Int.fract_sub_eq_one_add_sub_of_lt`.
-/

namespace MetaMathlibExt

local notation "α" => (1 + Real.sqrt 2)
local notation "β" => ((2 + Real.sqrt 2) / 2)
local notation "γ" => (Real.sqrt 2 - 1)

@[expose] public section

private theorem silver_gamma_bounds : 0 < γ ∧ γ < 1 / 2 := by
  have hlo : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

private theorem silver_alpha_mul_gamma : α * γ = 1 := by
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem silver_alpha_inv : α⁻¹ = γ :=
  inv_eq_of_mul_eq_one_right silver_alpha_mul_gamma

private theorem silver_beta_inv : β⁻¹ = 1 - γ := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)) / 2

private theorem silver_gamma_irrational : Irrational γ := by
  have hs := (by decide : Nat.Prime 2).irrational_sqrt
  simpa using hs.sub_intCast 1

private noncomputable def silverFract (x : ℤ) : ℝ := Int.fract ((x : ℝ) * γ)

-- Membership in the first sequence means the next integer above xγ is below (x+1)γ.
private theorem silver_beatty_alpha_iff {x : ℤ} (hx : 0 < x) :
    (∃ k : ℤ, 0 < k ∧ beattySeq α k = x) ↔ 1 - γ < silverFract x := by
  have hα : 0 < α := by positivity
  have hinterval (k : ℤ) : beattySeq α k = x ↔
      (x : ℝ) * γ ≤ k ∧ (k : ℝ) < (x : ℝ) * γ + γ := by
    rw [beattySeq, Int.floor_eq_iff, ← div_le_iff₀ hα, ← lt_div_iff₀ hα,
      div_eq_mul_inv _ α, div_eq_mul_inv _ α, silver_alpha_inv, add_mul, one_mul]
  let t : ℝ := (x : ℝ) * γ
  have hpos : 0 < t := mul_pos (by exact_mod_cast hx) silver_gamma_bounds.1
  have hr : 0 < Int.fract t :=
    Int.fract_intCast_mul_pos_of_irrational silver_gamma_irrational hx.ne'
  change (∃ k : ℤ, 0 < k ∧ beattySeq α k = x) ↔ 1 - γ < Int.fract t
  rw [← Int.self_sub_floor]
  constructor
  · rintro ⟨k, -, hk⟩
    obtain ⟨hle, hlt⟩ := (hinterval k).mp hk
    change t ≤ (k : ℝ) at hle
    change (k : ℝ) < t + γ at hlt
    have hfk : ⌊t⌋ < k := by
      rw [← Int.cast_lt (R := ℝ)]
      linarith only [hr, hle, Int.self_sub_floor t]
    have hfk' : (⌊t⌋ : ℝ) + 1 ≤ k := by exact_mod_cast (Int.add_one_le_iff.mpr hfk)
    linarith only [hfk', hlt]
  · intro h
    refine ⟨⌊t⌋ + 1, by have := Int.floor_nonneg.mpr hpos.le; omega, (hinterval _).mpr ?_⟩
    change t ≤ ((⌊t⌋ + 1 : ℤ) : ℝ) ∧ ((⌊t⌋ + 1 : ℤ) : ℝ) < t + γ
    push_cast
    exact ⟨(Int.lt_floor_add_one t).le, by linarith only [h]⟩

private theorem silver_beatty_beta_iff {x : ℤ} (hx : 0 < x) :
    (∃ k : ℤ, 0 < k ∧ beattySeq β k = x) ↔ silverFract x ≤ 1 - γ := by
  have hα : Irrational α := by
    convert silver_gamma_irrational.add_intCast 2 using 1
    push_cast
    ring
  have hconj : Real.HolderConjugate α β := by
    refine Real.holderConjugate_iff.mpr ⟨?_, by rw [silver_alpha_inv, silver_beta_inv]; ring⟩
    linarith only [silver_gamma_bounds.1]
  have h := (Set.ext_iff.mp (hα.beattySeq_symmDiff_beattySeq_pos hconj) x).mpr hx
  rw [Set.mem_symmDiff] at h
  change ((∃ k : ℤ, 0 < k ∧ beattySeq α k = x) ∧ ¬(∃ k : ℤ, 0 < k ∧ beattySeq β k = x)) ∨
    ((∃ k : ℤ, 0 < k ∧ beattySeq β k = x) ∧ ¬(∃ k : ℤ, 0 < k ∧ beattySeq α k = x)) at h
  rw [silver_beatty_alpha_iff hx] at h
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · simp [hb, ha.not_ge]
  · simp [hb, le_of_not_gt ha]

private theorem silver_ge_index_aux (n : ℕ) :
    n ≤ pellNumber n ∧ n + 1 ≤ pellNumber (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : n + 1 + 1 = n + 2 := by omega
    rw [e, pellNumber_succ_succ]
    omega

private theorem silver_ge_index (n : ℕ) : n ≤ pellNumber n := (silver_ge_index_aux n).1

private theorem silver_halfCompanion_eq (n : ℕ) :
    pellLucasSequence (2 * n + 2) = pellNumber (2 * n + 1) + pellNumber (2 * n + 2) := by
  have h := (pellLucasSequence_pellNumber_succ (2 * n + 1)).2
  have e : (2 * n + 1) + 1 = 2 * n + 2 := by omega
  rw [e] at h
  omega

private theorem silver_signed_error_even (n : ℕ) :
    (pellNumber (2 * n + 2) : ℝ) * γ - pellNumber (2 * n + 1) = -γ ^ (2 * n + 1) * γ := by
  have h := (pellNumber_odd_mul_one_add_sqrt_two n).1
  linear_combination -γ * h + (pellNumber (2 * n + 1) : ℝ) * silver_alpha_mul_gamma

private theorem silver_signed_error_odd (n : ℕ) :
    (pellNumber (2 * n + 1) : ℝ) * γ - pellNumber (2 * n) = γ ^ (2 * n + 1) := by
  induction n with
  | zero => simp [show pellNumber 1 = 1 from rfl, show pellNumber 0 = 0 from rfl]
  | succ n ih =>
    have h2 := silver_signed_error_even n
    have hP1 : pellNumber (2 * (n + 1) + 1)
        = 2 * pellNumber (2 * n + 2) + pellNumber (2 * n + 1) := by
      have e : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      have e' : (2 * n + 1) + 1 = 2 * n + 2 := by omega
      rw [e, pellNumber_succ_succ, e']
    have hP2 : pellNumber (2 * (n + 1))
        = 2 * pellNumber (2 * n + 1) + pellNumber (2 * n) := by
      have e : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [e, pellNumber_succ_succ]
    have hP1R : ((pellNumber (2 * (n + 1) + 1) : ℕ) : ℝ)
        = 2 * pellNumber (2 * n + 2) + pellNumber (2 * n + 1) := by exact_mod_cast hP1
    have hP2R : ((pellNumber (2 * (n + 1)) : ℕ) : ℝ)
        = 2 * pellNumber (2 * n + 1) + pellNumber (2 * n) := by exact_mod_cast hP2
    have hpow : γ ^ (2 * (n + 1) + 1) = γ ^ (2 * n + 1) * γ ^ 2 := by
      have e3 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      rw [e3, pow_add]
    linear_combination 2 * h2 + ih + γ * hP1R - hP2R - hpow
      - γ ^ (2 * n + 1) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem silver_pell_cassini (n : ℕ) :
    (pellNumber (2 * n + 1) : ℤ) * pellNumber (2 * n + 1)
      - pellNumber (2 * n + 2) * pellNumber (2 * n) = 1 := by
  have h := pell_cassini_identity pellNumber rfl rfl pellNumber_succ_succ (2 * n + 1) (by omega)
  have e1 : 2 * n + 1 - 1 = 2 * n := by omega
  have e2 : 2 * n + 1 + 1 = 2 * n + 2 := by omega
  have hneg : (-1 : ℤ) ^ (2 * n + 1) = -1 := (odd_two_mul_add_one n).neg_one_pow
  rw [e1, e2, hneg] at h
  linear_combination -h

private theorem silver_block_cover {x : ℤ} (hx : 0 < x) :
    ∃ (n : ℕ) (k : ℤ), 0 ≤ k ∧ k < 2 ∧ (pellNumber (2 * n + 1) : ℤ)
      + k * pellNumber (2 * n + 2) ≤ x ∧
      x < (pellNumber (2 * n + 1) : ℤ) + (k + 1) * pellNumber (2 * n + 2) := by
  have hex : ∃ n : ℕ, x < pellNumber (2 * n + 3) := by
    refine ⟨x.toNat, ?_⟩
    have h := silver_ge_index (2 * x.toNat + 3)
    omega
  let n := Nat.find hex
  have hu : x < pellNumber (2 * n + 3) := Nat.find_spec hex
  have hl : (pellNumber (2 * n + 1) : ℤ) ≤ x := by
    by_contra! h
    cases hn : n with
    | zero =>
      have hone : pellNumber 1 = 1 := rfl
      norm_num [hn, hone] at h
      omega
    | succ j =>
      have he : 2 * n + 1 = 2 * j + 3 := by omega
      exact Nat.find_min hex (show j < n by omega) (he ▸ h)
  have hrec : pellNumber (2 * n + 3)
      = 2 * pellNumber (2 * n + 2) + pellNumber (2 * n + 1) := by
    have e : 2 * n + 3 = (2 * n + 1) + 2 := by omega
    have e' : (2 * n + 1) + 1 = 2 * n + 2 := by omega
    rw [e, pellNumber_succ_succ, e']
  by_cases h₁ : x < (pellNumber (2 * n + 1) : ℤ) + pellNumber (2 * n + 2)
  · exact ⟨n, 0, by norm_num, by norm_num, by simpa using hl, by simpa using h₁⟩
  · refine ⟨n, 1, by norm_num, by norm_num, by simpa using le_of_not_gt h₁, ?_⟩
    have hrecZ : ((pellNumber (2 * n + 3) : ℕ) : ℤ)
        = 2 * pellNumber (2 * n + 2) + pellNumber (2 * n + 1) := by exact_mod_cast hrec
    omega

-- The candidate p + kq minimizes the fractional part below p + (k+1)q, strictly away from itself.
private theorem silver_block_min (n : ℕ) {k : ℤ} (hk₀ : 0 ≤ k) (hk₂ : k < 2) :
    let p := (pellNumber (2 * n + 1) : ℤ)
    let q := (pellNumber (2 * n + 2) : ℤ)
    0 < p + k * q ∧ ∀ x : ℤ, 0 < x → x < p + (k + 1) * q → x ≠ p + k * q →
      silverFract (p + k * q) < silverFract x := by
  let p := (pellNumber (2 * n + 1) : ℤ)
  let q := (pellNumber (2 * n + 2) : ℤ)
  let u := (pellNumber (2 * n) : ℤ)
  let e : ℝ := γ ^ (2 * n + 1)
  change 0 < p + k * q ∧ ∀ x : ℤ, 0 < x → x < p + (k + 1) * q → x ≠ p + k * q → _
  have hp : 0 < p := by
    have h := silver_ge_index (2 * n + 1)
    dsimp [p]
    omega
  have hq : 0 < q := by
    have h := silver_ge_index (2 * n + 2)
    dsimp [q]
    omega
  have hγ := silver_gamma_bounds.1
  have hγ' : γ < 1 := silver_gamma_bounds.2.trans (by norm_num)
  have he : 0 < e := pow_pos hγ _
  have he' : e < 1 := pow_lt_one₀ hγ.le hγ' (by omega)
  have hk₀' : 0 ≤ (k : ℝ) := by exact_mod_cast hk₀
  have hk₁' : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
  have hw : 0 < 1 - (k : ℝ) * γ := by
    linarith only [silver_gamma_bounds.2, mul_le_mul_of_nonneg_right hk₁' hγ.le]
  have hw' : 1 - (k : ℝ) * γ ≤ 1 := by linarith only [mul_nonneg hk₀' hγ.le]
  have hpγ : (p : ℝ) * γ - (u : ℝ) = e := by
    dsimp only [p, u, e]
    exact_mod_cast silver_signed_error_odd n
  have hqγ : (q : ℝ) * γ - (p : ℝ) = -e * γ := by
    dsimp only [q, p, e]
    exact_mod_cast silver_signed_error_even n
  have hfrac : silverFract (p + k * q) = e * (1 - k * γ) := by
    refine Int.fract_eq_iff.mpr ⟨(mul_pos he hw).le, ?_, u + k * p, ?_⟩
    · exact (mul_le_of_le_one_right he.le hw').trans_lt he'
    · push_cast
      linear_combination hpγ + (k : ℝ) * hqγ
  refine ⟨add_pos_of_pos_of_nonneg hp (mul_nonneg hk₀ hq.le), ?_⟩
  intro x hx hlt hne
  rw [hfrac]
  -- Cassini gives determinant one, so the indicated coefficients reconstruct both coordinates.
  let z : ℤ := ⌊(x : ℝ) * γ⌋
  have hd : p * p - q * u = 1 := silver_pell_cassini n
  let a := p * x - q * z
  let b := p * z - u * x
  have hx' : x = a * p + b * q := by
    dsimp [a, b]
    linear_combination -x * hd
  have hz' : z = a * u + b * p := by
    dsimp [a, b]
    linear_combination -z * hd
  have herr : silverFract x = e * (a - b * γ) := by
    change (x : ℝ) * γ - z = _
    have hxR := congrArg (fun z : ℤ => (z : ℝ)) hx'
    have hzR := congrArg (fun z : ℤ => (z : ℝ)) hz'
    push_cast at hxR hzR
    linear_combination γ * hxR - hzR + (a : ℝ) * hpγ + (b : ℝ) * hqγ
  by_contra! hc
  rw [herr, mul_le_mul_iff_right₀ he] at hc
  have hpos : 0 < silverFract x :=
    Int.fract_intCast_mul_pos_of_irrational silver_gamma_irrational hx.ne'
  rw [herr, mul_pos_iff_of_pos_left he] at hpos
  have ha : 1 ≤ a := by
    by_contra! ha
    have ha₀ : a ≤ 0 := by omega
    have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha₀
    have hb : b < 0 := by
      have hbγ : (b : ℝ) * γ < 0 := by linarith only [haR, hpos]
      exact_mod_cast (neg_of_mul_neg_left hbγ hγ.le)
    exact hx.not_ge (hx' ▸ add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha₀ hp.le)
      (mul_nonpos_of_nonpos_of_nonneg hb.le hq.le))
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb : k ≤ b := by
    by_contra! hb
    have hbR : (b : ℝ) < k := by exact_mod_cast hb
    linarith only [hc, haR, mul_lt_mul_of_pos_right hbR hγ]
  have hb' : k + 1 ≤ b := by
    by_contra! hb'
    have heq : b = k := by omega
    rw [heq] at hc
    have ha' : (a : ℝ) ≤ 1 := by linarith only [hc]
    have hae : a = 1 := le_antisymm (by exact_mod_cast ha') ha
    exact hne (by simpa only [hae, heq, one_mul] using hx')
  have hbound := add_le_add (le_mul_of_one_le_left hp.le ha) (mul_le_mul_of_nonneg_right hb' hq.le)
  exact hlt.not_ge (hx' ▸ hbound)

private def IsSilverRecord (x : ℤ) : Prop :=
  0 < x ∧ ∀ y : ℤ, 0 < y → y < x → silverFract x < silverFract y

private theorem silver_record_candidate (n : ℕ) {k : ℤ} (hk₀ : 0 ≤ k) (hk₂ : k < 2) :
    IsSilverRecord ((pellNumber (2 * n + 1) : ℤ) + k * pellNumber (2 * n + 2)) := by
  obtain ⟨hpos, hmin⟩ := silver_block_min n hk₀ hk₂
  refine ⟨hpos, fun y hy hlt => hmin y hy ?_ hlt.ne⟩
  have hq := silver_ge_index (2 * n + 2)
  rw [add_mul, one_mul]
  omega

private theorem silver_record_iff (x : ℤ) : IsSilverRecord x ↔
    ∃ n : ℕ, x = pellNumber (2 * n + 1) ∨ x = pellLucasSequence (2 * n + 2) := by
  constructor
  · rintro ⟨hx, hrecord⟩
    obtain ⟨n, k, hk₀, hk₂, hle, hu⟩ := silver_block_cover hx
    obtain ⟨hpos, hmin⟩ := silver_block_min n hk₀ hk₂
    have heq : x = (pellNumber (2 * n + 1) : ℤ) + k * pellNumber (2 * n + 2) := by
      by_contra hne
      exact (hrecord _ hpos (lt_of_le_of_ne hle (Ne.symm hne))).not_gt (hmin _ hx hu hne)
    refine ⟨n, ?_⟩
    interval_cases k
    · left; simpa using heq
    · right
      have hH : ((pellLucasSequence (2 * n + 2) : ℕ) : ℤ)
          = pellNumber (2 * n + 1) + pellNumber (2 * n + 2) := by
        exact_mod_cast silver_halfCompanion_eq n
      omega
  · rintro ⟨n, rfl | rfl⟩
    · simpa using silver_record_candidate n (k := 0) (by norm_num) (by norm_num)
    · have hH : ((pellNumber (2 * n + 1) : ℕ) : ℤ) + 1 * pellNumber (2 * n + 2)
          = pellLucasSequence (2 * n + 2) := by
        have h := silver_halfCompanion_eq n
        omega
      rw [← hH]
      exact silver_record_candidate n (k := 1) (by norm_num) (by norm_num)

private theorem silver_record_fract_le {x : ℤ} (hx : IsSilverRecord x) : silverFract x ≤ γ := by
  have hone : silverFract 1 = γ := by
    simpa only [silverFract, Int.cast_one, one_mul] using
      Int.fract_eq_self.mpr ⟨silver_gamma_bounds.1.le,
        silver_gamma_bounds.2.trans (by norm_num : (1 : ℝ) / 2 < 1)⟩
  by_cases h : x = 1
  · exact (h ▸ hone).le
  · rw [← hone]
    exact (hx.2 1 (by norm_num) (by have := hx.1; omega)).le

/-- **P-positions of the silver game.** Let $P_n$ be the Pell numbers and $H_n$ the Pell–Lucas
numbers ($H_0 = H_1 = 1$, $H_{n+2} = 2H_{n+1} + H_n$). In the silver game a heap of $n$ tokens
may be removed entirely when $n = \lfloor k(1 + \sqrt 2) \rfloor$ for some integer $k \ge 1$, and
$i$ tokens may be removed from a heap of $n > i$ tokens, leaving $n - i$, when
$i = \lfloor k(2 + \sqrt 2)/2 \rfloor$ for some integer $k \ge 1$ (the Beatty octal moves for
$1 + \sqrt 2$ and $(2 + \sqrt 2)/2$). Let $S$ be the set of natural numbers consisting of $0$ and
the $P_{2k+1}$ and $H_{2k+2}$ for $k \ge 0$, that is $0, 1, 3, 5, 17, 29, 99, \dots$ Then $S$ is
stable: no move leads from a heap size in $S$ to a heap size in $S$. And $S$ is absorbing: from
every heap size outside $S$ some move leads to a heap size in $S$.

Since every move shrinks the heap, a stable and absorbing set is the set of P-positions, so the
P-positions of the silver game are exactly the heap sizes in $S$.

Source: Michael Fisher, Keith Hazen, and Craig Tennenhouse, *Olympic Games: Three Impartial
Games with Infinite Octal Codes*, INTEGERS 24 (2024), Article G3, Theorem 7. -/
public theorem silverGame_pPositions (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔
      x = 0 ∨ ∃ k, x = pellNumber (2 * k + 1) ∨ x = pellLucasSequence (2 * k + 2)) :
    (∀ x y, x ∈ P → beattyOctalMove (1 + Real.sqrt 2) ((2 + Real.sqrt 2) / 2) x y → y ∉ P) ∧
      ∀ x, x ∉ P → ∃ y, beattyOctalMove (1 + Real.sqrt 2) ((2 + Real.sqrt 2) / 2) x y ∧ y ∈ P := by
  have hP' (x : ℕ) : x ∈ P ↔ x = 0 ∨ IsSilverRecord x := by
    rw [hP x]
    constructor
    · rintro (rfl | ⟨k, rfl | rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ((silver_record_iff _).mpr ⟨k, Or.inl rfl⟩)
      · exact Or.inr ((silver_record_iff _).mpr ⟨k, Or.inr rfl⟩)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · obtain ⟨n, h1 | h2⟩ := (silver_record_iff _).mp h
        · exact Or.inr ⟨n, Or.inl (by exact_mod_cast h1)⟩
        · exact Or.inr ⟨n, Or.inr (by exact_mod_cast h2)⟩
  have hzero : 0 ∈ P := (hP' 0).mpr (Or.inl rfl)
  constructor
  · intro x y hx hmove hy
    have hyx := beattyOctalMove_lt hmove
    have hxpos : 0 < x := by omega
    have hxr := ((hP' x).mp hx).resolve_left hxpos.ne'
    by_cases hyzero : y = 0
    · subst y
      have hx' : 0 < (x : ℤ) := by exact_mod_cast hxpos
      have ha := (silver_beatty_alpha_iff hx').mp (beattyOctalMove_zero_iff.mp hmove).2
      linarith only [ha, silver_record_fract_le hxr, silver_gamma_bounds.2]
    · have hypos := Nat.pos_of_ne_zero hyzero
      have hyr := ((hP' y).mp hy).resolve_left hyzero
      have hxy := hxr.2 y hyr.1 (by exact_mod_cast hyx)
      have hb := (beattyOctalMove_pos_iff hypos).mp hmove |>.2
      rw [Int.ofNat_sub hyx.le] at hb
      have hsub : 0 < (x : ℤ) - y := by omega
      have hble := (silver_beatty_beta_iff hsub).mp hb
      have hwrap : silverFract ((x : ℤ) - y) = 1 + silverFract x - silverFract y := by
        simpa only [silverFract, Int.cast_sub, sub_mul] using
          Int.fract_sub_eq_one_add_sub_of_lt (x := ((x : ℤ) : ℝ) * γ) (y := ((y : ℤ) : ℝ) * γ) hxy
      rw [hwrap] at hble
      have hpos : 0 < silverFract x :=
        Int.fract_intCast_mul_pos_of_irrational silver_gamma_irrational hxr.1.ne'
      linarith only [hble, silver_record_fract_le hyr, hpos]
  · intro x hx
    have hxne : x ≠ 0 := fun h => hx (h.symm ▸ hzero)
    have hxpos : 0 < (x : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hxne
    by_cases ha : 1 - γ < silverFract x
    · refine ⟨0, beattyOctalMove_zero_iff.mpr ⟨by exact_mod_cast hxpos, ?_⟩, hzero⟩
      exact (silver_beatty_alpha_iff hxpos).mpr ha
    · obtain ⟨n, k, hk₀, hk₂, hl, hu⟩ := silver_block_cover hxpos
      let z := (pellNumber (2 * n + 1) : ℤ) + k * pellNumber (2 * n + 2)
      have hzr : IsSilverRecord z := silver_record_candidate n hk₀ hk₂
      let y := z.toNat
      have hyz : (y : ℤ) = z := Int.toNat_of_nonneg hzr.1.le
      have hy : y ∈ P := (hP' y).mpr (Or.inr (hyz.symm ▸ hzr))
      have hyx : y < x := (show y ≤ x by omega).lt_of_ne (fun h => hx (h ▸ hy))
      have hzne : (x : ℤ) ≠ z := by
        rw [← hyz]
        exact_mod_cast hyx.ne'
      have hdiff := (silver_block_min n hk₀ hk₂).2 x hxpos hu hzne
      have hypos : 0 < y := by
        exact_mod_cast (hyz.symm ▸ hzr.1 : 0 < (y : ℤ))
      refine ⟨y, (beattyOctalMove_pos_iff hypos).mpr ⟨hyx, ?_⟩, hy⟩
      rw [Int.ofNat_sub hyx.le, hyz]
      have hsub : 0 < (x : ℤ) - z := by omega
      apply (silver_beatty_beta_iff hsub).mpr
      have hfrac : silverFract ((x : ℤ) - z) = silverFract x - silverFract z := by
        simpa only [silverFract, Int.cast_sub, sub_mul] using
          Int.fract_sub_eq_sub_of_le (x := ((x : ℤ) : ℝ) * γ) (y := (z : ℝ) * γ) hdiff.le
      rw [hfrac]
      have hpos : 0 < silverFract z :=
        Int.fract_intCast_mul_pos_of_irrational silver_gamma_irrational hzr.1.ne'
      linarith only [le_of_not_gt ha, hpos]

end

end MetaMathlibExt
