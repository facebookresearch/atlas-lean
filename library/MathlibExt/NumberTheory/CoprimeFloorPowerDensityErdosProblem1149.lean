/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Density of `n` coprime to `⌊n^α⌋` (Erdős Problem 1149)

Erdős Problem 1149: let `α > 0` be a real number, not an integer. The density of integers `n ≥ 1`
for which `gcd(n, ⌊n^α⌋) = 1` is `6/π²`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic
import MathlibExt.NumberTheory.DiophantineApproximation.WeylCriterion
import MathlibExt.NumberTheory.KusminLandau

@[expose] public section

namespace MathlibExt.NumberTheory.CoprimeFloorPowerDensityErdosProblem1149Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1149, https://www.erdosproblems.com/1149 (status
PROVED). UnsolvedMath record UM-30007190 (`EP-1149`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Natural density is the repository's `Set.HasDensity`. Compared with the formal-conjectures statement
`ErdosProblems/1149.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 1149: for every real `α > 0` that is not an integer, the integers `n ≥ 1` with
`gcd(n, ⌊n^α⌋) = 1` have natural density `6 / π²`. -/
def coprimeFloorPowerDensity : Prop :=
  ∀ α : ℝ, 0 < α → α ∉ Set.range ((↑) : ℤ → ℝ) →
    {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊}.HasDensity (6 / Real.pi ^ 2)

open Filter Finset Real ArithmeticFunction
open scoped Topology ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ))

private lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma phase_sub_int (x : ℝ) (m : ℤ) : phase (x - m) = phase x := by
  simp only [phase]
  rw [show 2 * (π : ℂ) * Complex.I * ((x - m : ℝ) : ℂ) =
    2 * π * Complex.I * x + (-m : ℤ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cot_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) : cot (π * η / 2) ≤ 1 / η := by
  have hx : 0 < π * η / 2 := by positivity
  have hx' : π * η / 2 ≤ π / 2 := by nlinarith [pi_pos]
  have hs := Real.mul_le_sin hx.le hx'
  have hsp : 0 < sin (π * η / 2) := by
    have : 0 < 2 / π * (π * η / 2) := by positivity
    linarith
  rw [cot_eq_cos_div_sin, div_le_div_iff₀ hsp h0]
  have hc := cos_le_one (π * η / 2)
  have : 2 / π * (π * η / 2) = η := by field_simp
  nlinarith

/-- Kusmin–Landau on a block `[l, u]` whose phase increments lie in `[m + η, m + 1 - η]`. -/
private lemma kl_block {f : ℕ → ℝ} {l u : ℕ} (hlu : l ≤ u) {m : ℤ} {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2)
    (hmono : ∀ n n', l ≤ n → n ≤ n' → n' < u → f (n + 1) - f n ≤ f (n' + 1) - f n')
    (hgap : ∀ n, l ≤ n → n < u → m + η ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ m + 1 - η) :
    ‖∑ n ∈ Icc l u, phase (f n)‖ ≤ 1 / η := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hlu
  have hsum : ∑ n ∈ Icc l (l + N), phase (f n) =
      ∑ j ∈ range (N + 1), Complex.exp (2 * (π : ℂ) * Complex.I *
        ((f (l + j) - m * (l + j : ℕ) : ℝ) : ℂ)) := by
    rw [show Icc l (l + N) = Ico l (l + N + 1) by ext; simp, sum_Ico_eq_sum_range,
      show l + N + 1 - l = N + 1 by omega]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← phase_sub_int (f (l + j)) (m * (l + j : ℕ))]
    simp only [phase]; push_cast; ring_nf
  rw [hsum]
  refine (kusmin_landau hη hη' ?_ ?_).trans (cot_le hη hη')
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    have := hmono (l + i) (l + j) (by omega) (by omega) (by omega)
    simp only [show l + (i + 1) = l + i + 1 by ring, show l + (j + 1) = l + j + 1 by ring]
    push_cast; linarith
  · intro j hj
    have := hgap (l + j) (by omega) (by omega)
    simp only [Set.mem_Icc, show l + (j + 1) = l + j + 1 by ring]
    push_cast; constructor <;> linarith


/-- Second differences in `[λ, Rλ]` control the first differences between any two indices. -/
private lemma diff_bounds {f : ℕ → ℝ} {K : ℕ} {lam R : ℝ}
    (h2 : ∀ n, n + 2 < K → lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ∧
      (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ≤ R * lam)
    {n n' : ℕ} (hnn : n ≤ n') (hn' : n' + 1 < K) :
    (n' - n : ℝ) * lam ≤ (f (n' + 1) - f n') - (f (n + 1) - f n) ∧
      (f (n' + 1) - f n') - (f (n + 1) - f n) ≤ (n' - n : ℝ) * (R * lam) := by
  induction n', hnn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    obtain ⟨h₃, h₄⟩ := h2 k (by omega)
    push_cast
    constructor <;> nlinarith

/-- **Second-difference test.** If the second differences of `f` lie in `[λ, Rλ]` with
`0 < λ ≤ 1`, the exponential sum over `[0, K)` is at most `(4R + 9)(K√λ + 1/√λ)`. -/
private lemma second_diff_test {f : ℕ → ℝ} {K : ℕ} {lam R : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hR : 1 ≤ R)
    (h2 : ∀ n, n + 2 < K → lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ∧
      (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ≤ R * lam) :
    ‖∑ n ∈ range K, phase (f n)‖ ≤ (4 * R + 9) * (K * √lam + 1 / √lam) := by
  set a : ℕ → ℝ := fun n ↦ f (n + 1) - f n with ha
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  set η := √lam / 2 with hηdef
  have hη : 0 < η := by positivity
  have hη' : η ≤ 1 / 2 := by
    have : √lam ≤ 1 := Real.sqrt_le_one.mpr hlam1
    linarith
  have hmono {n n' : ℕ} (h : n ≤ n') (h' : n' + 1 < K) : a n ≤ a n' := by
    have := (diff_bounds h2 h h').1
    have : (0 : ℝ) ≤ (n' - n : ℝ) * lam := mul_nonneg (by
      have : (n : ℝ) ≤ n' := by exact_mod_cast h
      linarith) hlam.le
    simp only [ha]; linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [range_zero, sum_empty, norm_zero, CharP.cast_eq_zero, zero_mul, one_div,
      zero_add, ge_iff_le]
    positivity
  set M := K - 1
  have hKM : K = M + 1 := by omega
  -- the fibre of `m`
  set g : ℕ → ℤ := fun n ↦ ⌊a n + η⌋
  have fibre (m : ℤ) : ‖∑ n ∈ range M with g n = m, phase (f n)‖ ≤ 2 * η / lam + 1 + 1 / η := by
    set s := (range M).filter fun n ↦ g n = m
    have mem (n : ℕ) : n ∈ s ↔ n < M ∧ (m : ℝ) - η ≤ a n ∧ a n < m + 1 - η := by
      simp only [s, mem_filter, mem_range, g, Int.floor_eq_iff]
      constructor <;> rintro ⟨h, h', h''⟩ <;> exact ⟨h, by linarith, by linarith⟩
    have hnear : ‖∑ n ∈ s with a n < m + η, phase (f n)‖ ≤ 2 * η / lam + 1 := by
      set t := s.filter fun n ↦ a n < m + η
      rcases t.eq_empty_or_nonempty with ht | ht
      · rw [ht, sum_empty, norm_zero]; positivity
      have hl := mem_filter.mp (t.min'_mem ht)
      have hu := mem_filter.mp (t.max'_mem ht)
      have hlu := t.min'_le_max' ht
      have hl' := (mem _).mp hl.1
      have hu' := (mem _).mp hu.1
      have hd := (diff_bounds h2 hlu (by omega)).1
      have hlen : ((t.max' ht : ℕ) : ℝ) - (t.min' ht : ℕ) ≤ 2 * η / lam := by
        rw [le_div_iff₀ hlam]; simp only [ha] at hl' hu' hl hu; linarith [hl.2, hu.2]
      calc ‖∑ n ∈ t, phase (f n)‖ ≤ ∑ _n ∈ t, (1 : ℝ) :=
            norm_sum_le_of_le _ fun n _ ↦ (norm_phase _).le
        _ = (#t : ℝ) := by simp
        _ ≤ (#(Icc (t.min' ht) (t.max' ht)) : ℝ) := by
          exact_mod_cast card_le_card fun n hn ↦ mem_Icc.mpr ⟨t.min'_le n hn, t.le_max' n hn⟩
        _ ≤ 2 * η / lam + 1 := by
          rw [Nat.card_Icc]
          have : ((t.max' ht + 1 - t.min' ht : ℕ) : ℝ) = (t.max' ht : ℝ) + 1 - (t.min' ht : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [this]; linarith
    have hfar : ‖∑ n ∈ s with ¬a n < m + η, phase (f n)‖ ≤ 1 / η := by
      set t := s.filter fun n ↦ ¬a n < m + η
      rcases t.eq_empty_or_nonempty with ht | ht
      · rw [ht, sum_empty, norm_zero]; positivity
      have hl := mem_filter.mp (t.min'_mem ht)
      have hu := mem_filter.mp (t.max'_mem ht)
      have hlu := t.min'_le_max' ht
      have hl' := (mem _).mp hl.1
      have hu' := (mem _).mp hu.1
      have heq : t = Icc (t.min' ht) (t.max' ht) := by
        refine Subset.antisymm (fun n hn ↦ mem_Icc.mpr ⟨t.min'_le n hn, t.le_max' n hn⟩) ?_
        intro n hn
        rw [mem_Icc] at hn
        have h₁ := hmono hn.1 (by omega)
        have h₂ := hmono hn.2 (by omega)
        refine mem_filter.mpr ⟨(mem n).mpr ⟨by omega, ?_, ?_⟩, ?_⟩
        · linarith [hl'.2.1]
        · linarith [hu'.2.2]
        · push Not at hl ⊢; linarith [hl.2]
      rw [heq]
      refine kl_block (m := m) hlu hη hη' (fun n n' h h' h'' ↦ hmono h' (by omega)) fun n h h' ↦ ?_
      have h₁ := hmono h (by omega)
      have h₂ := hmono h'.le (by omega)
      push Not at hl
      exact ⟨by simp only [ha] at hl h₁; linarith [hl.2], by
        simp only [ha] at hu' h₂; linarith [hu'.2.2]⟩
    rw [← sum_filter_add_sum_filter_not s fun n ↦ a n < m + η]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- the number of fibres
  have hmaps : ∀ n ∈ range M, g n ∈ Icc (g 0) (g (M - 1)) := by
    intro n hn
    rw [mem_range] at hn
    exact mem_Icc.mpr ⟨Int.floor_mono (by linarith [hmono (Nat.zero_le n) (by omega)]),
      Int.floor_mono (by linarith [hmono (show n ≤ M - 1 by omega) (by omega)])⟩
  have hcard : (#(Icc (g 0) (g (M - 1))) : ℝ) ≤ K * R * lam + 2 := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · rw [hM, Nat.zero_sub, Icc_self, card_singleton]; push_cast
      have : 0 ≤ (K : ℝ) * R * lam := by positivity
      linarith
    have hle : g 0 ≤ g (M - 1) :=
      Int.floor_mono (by linarith [hmono (Nat.zero_le (M - 1)) (by omega)])
    rw [Int.card_Icc]
    have hc : ((g (M - 1) + 1 - g 0).toNat : ℝ) = ((g (M - 1) + 1 - g 0 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hc]
    push_cast
    have hd := (diff_bounds h2 (Nat.zero_le (M - 1)) (by omega)).2
    have h1 := Int.floor_le (a (M - 1) + η)
    have h2' := Int.lt_floor_add_one (a 0 + η)
    have hM1 : ((M - 1 : ℕ) : ℝ) - 0 ≤ K := by
      have : ((M - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (show M - 1 ≤ K by omega)
      linarith
    have : ((M - 1 : ℕ) - 0 : ℝ) * (R * lam) ≤ K * R * lam := by
      have := mul_le_mul_of_nonneg_right hM1 (by positivity : (0 : ℝ) ≤ R * lam)
      linarith
    simp only [g, ha, Nat.cast_zero, sub_zero] at hd h1 h2' this ⊢
    linarith
  rw [hKM, sum_range_succ, ← sum_fiberwise_of_maps_to hmaps]
  have hsum : ‖∑ k ∈ Icc (g 0) (g (M - 1)), ∑ n ∈ range M with g n = k, phase (f n)‖ ≤
      (K * R * lam + 2) * (2 * η / lam + 1 + 1 / η) := by
    refine (norm_sum_le_of_le _ fun k _ ↦ fibre k).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hη2 : 2 * η / lam = 1 / √lam := by
    rw [hηdef]; field_simp; rw [Real.sq_sqrt hlam.le]
  have hη3 : 1 / η = 2 / √lam := by rw [hηdef]; field_simp
  have hsl : lam ≤ √lam := by
    have := Real.sqrt_le_sqrt hlam1
    rw [Real.sqrt_one] at this
    nlinarith [Real.sq_sqrt hlam.le]
  have hinv : 1 ≤ 1 / √lam := by
    rw [le_div_iff₀ hsq]; simpa using Real.sqrt_le_one.mpr hlam1
  rw [← hKM]
  refine (norm_add_le _ _).trans ?_
  rw [norm_phase]
  rw [hη2, hη3] at hsum
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have e1 : (K * R * lam + 2) * (1 / √lam + 1 + 2 / √lam) =
      3 * R * (K * lam / √lam) + K * R * lam + 6 / √lam + 2 := by ring
  have e2 : K * lam / √lam = K * √lam := by
    field_simp; rw [Real.sq_sqrt hlam.le]
  rw [e1, e2] at hsum
  have : K * R * lam ≤ R * (K * √lam) := by
    have := mul_le_mul_of_nonneg_left hsl (by positivity : (0 : ℝ) ≤ K * R)
    linarith
  have : (0 : ℝ) ≤ K * √lam := by positivity
  have e3 : 6 / √lam = 6 * (1 / √lam) := by ring
  nlinarith


private lemma phase_sub (x y : ℝ) : phase (x - y) = phase x * conj (phase y) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma sum_sq_norm_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (z : ι → κ → ℂ) :
    ((∑ m ∈ s, ‖∑ j ∈ t, z m j‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ t, ∑ j ∈ t, ∑ m ∈ s, z m i * conj (z m j) := by
  push_cast
  simp only [← Complex.mul_conj', map_sum, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

private lemma sum_shift_le (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r) {n L : ℕ} (hn : n + 1 ≤ L) :
    ∑ r ∈ range n, B (r + 1) ≤ ∑ r ∈ Ico 1 L, B r := by
  rw [show ∑ r ∈ range n, B (r + 1) = ∑ r ∈ Ico 1 (n + 1), B r by
    rw [sum_Ico_eq_sum_range]; simp [add_comm]]
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hn) fun _ _ _ ↦ hB _

/-- Mean square of inner sums, with a bound on each correlation depending on the lag. -/
private lemma mean_square_le {ι : Type*} (s : Finset ι) (L : ℕ) (z : ι → ℕ → ℂ) {A : ℝ} (B : ℕ → ℝ)
    (hB₀ : ∀ r, 0 ≤ B r) (hA : ∀ i < L, ‖∑ m ∈ s, z m i * conj (z m i)‖ ≤ A)
    (hB : ∀ i j, i < j → j < L → ‖∑ m ∈ s, z m i * conj (z m j)‖ ≤ B (j - i)) :
    ∑ m ∈ s, ‖∑ j ∈ range L, z m j‖ ^ 2 ≤ L * (A + 2 * ∑ r ∈ Ico 1 L, B r) := by
  have h : (∑ m ∈ s, ‖∑ j ∈ range L, z m j‖ ^ 2 : ℝ) =
      ‖((∑ m ∈ s, ‖∑ j ∈ range L, z m j‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)]
  rw [h, sum_sq_norm_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [show (L : ℝ) * (A + 2 * ∑ r ∈ Ico 1 L, B r) =
    ∑ _i ∈ range L, (A + 2 * ∑ r ∈ Ico 1 L, B r) by simp only [sum_const, card_range, nsmul_eq_mul]]
  refine sum_le_sum fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [← sum_filter_add_sum_filter_not (range L) (fun j ↦ j < i),
    ← sum_filter_add_sum_filter_not ((range L).filter fun j ↦ ¬j < i) (fun j ↦ j = i)]
  have e1 : (range L).filter (fun j ↦ j < i) = range i := by
    ext j; simp only [mem_filter, mem_range]; omega
  have e2 : ((range L).filter fun j ↦ ¬j < i).filter (fun j ↦ j = i) = {i} := by
    ext j; simp only [mem_filter, mem_range, mem_singleton]; omega
  have e3 : ((range L).filter fun j ↦ ¬j < i).filter (fun j ↦ ¬j = i) = Ico (i + 1) L := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e1, e2, e3, sum_singleton]
  have hlow : ‖∑ j ∈ range i, ∑ m ∈ s, z m i * conj (z m j)‖ ≤ ∑ r ∈ Ico 1 L, B r := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range i, ‖∑ m ∈ s, z m i * conj (z m j)‖ ≤ ∑ j ∈ range i, B (i - j) := by
          refine sum_le_sum fun j hj ↦ ?_
          rw [mem_range] at hj
          rw [← Complex.norm_conj, map_sum]
          simpa [mul_comm] using hB j i hj hi
      _ = ∑ r ∈ range i, B (r + 1) := by
          rw [← sum_range_reflect]
          exact sum_congr rfl fun r hr ↦ by rw [mem_range] at hr; congr 1; omega
      _ ≤ _ := sum_shift_le B hB₀ (by omega)
  have hhigh : ‖∑ j ∈ Ico (i + 1) L, ∑ m ∈ s, z m i * conj (z m j)‖ ≤ ∑ r ∈ Ico 1 L, B r := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Ico (i + 1) L, ‖∑ m ∈ s, z m i * conj (z m j)‖ ≤
          ∑ j ∈ Ico (i + 1) L, B (j - i) := by
          refine sum_le_sum fun j hj ↦ ?_
          rw [mem_Ico] at hj
          exact hB i j (by omega) hj.2
      _ = ∑ r ∈ range (L - (i + 1)), B (r + 1) := by
          rw [sum_Ico_eq_sum_range]
          exact sum_congr rfl fun r _ ↦ by congr 1; omega
      _ ≤ _ := sum_shift_le B hB₀ (by omega)
  have := norm_add_le (∑ j ∈ range i, ∑ m ∈ s, z m i * conj (z m j))
    (∑ m ∈ s, z m i * conj (z m i) + ∑ j ∈ Ico (i + 1) L, ∑ m ∈ s, z m i * conj (z m j))
  have := norm_add_le (∑ m ∈ s, z m i * conj (z m i))
    (∑ j ∈ Ico (i + 1) L, ∑ m ∈ s, z m i * conj (z m j))
  rw [← add_assoc] at *
  linarith [hA i hi]

/-- **Van der Corput's inequality**, with a bound `B r` for the sum differenced at lag `r`. -/
private lemma vdc {N L : ℕ} (a : ℕ → ℝ) (B : ℕ → ℝ) (hL : 1 ≤ L) (hLN : L ≤ N) (hB₀ : ∀ r, 0 ≤ B r)
    (hB : ∀ r, 1 ≤ r → r < L → ‖∑ n ∈ range (N - r), phase (a (n + r) - a n)‖ ≤ B r) :
    ‖∑ n ∈ range N, phase (a n)‖ ^ 2 ≤ 2 * N * (N / L + 2 / L * ∑ r ∈ Ico 1 L, B r) := by
  let z (m j : ℕ) : ℂ := if m ∈ Ico j (N + j) then phase (a (m - j)) else 0
  let M := N + L
  have hz (j : ℕ) (hj : j < L) : ∑ m ∈ range M, z m j = ∑ n ∈ range N, phase (a n) := by
    have hf : (range M).filter (fun m ↦ m ∈ Ico j (N + j)) = Ico j (N + j) := by
      ext m; simp only [mem_filter, mem_range, mem_Ico, M]; omega
    rw [← sum_filter, hf, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun n _ ↦ by rw [Nat.add_sub_cancel_left]
  have hpair (i j : ℕ) (hij : i ≤ j) (hj : j < L) : ∑ m ∈ range M, z m i * conj (z m j) =
      ∑ n ∈ range (N - (j - i)), phase (a (n + (j - i)) - a n) := by
    have hf : (range M).filter (fun m ↦ m ∈ Ico j (N + i)) = Ico j (N + i) := by
      ext m; simp only [mem_filter, mem_range, mem_Ico, M]; omega
    have he : ∀ m ∈ range M, z m i * conj (z m j) = if m ∈ Ico j (N + i) then
        phase (a (m - i) - a (m - j)) else 0 := by
      intro m _
      simp only [z, mem_Ico]
      split_ifs <;> first | omega | simp [phase_sub]
    rw [sum_congr rfl he, ← sum_filter, hf, sum_Ico_eq_sum_range,
      show N + i - j = N - (j - i) by omega]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [show j + n - i = n + (j - i) by omega, Nat.add_sub_cancel_left]
  have hms := mean_square_le (range M) L z (A := N) B hB₀ (fun i hi ↦ by
      rw [hpair i i le_rfl hi]
      simpa using norm_sum_le_of_le (range (N - (i - i))) fun n _ ↦
        (norm_phase (a (n + (i - i)) - a n)).le)
    (fun i j hij hj ↦ by
      rw [hpair i j hij.le hj]
      exact hB (j - i) (by omega) (by omega))
  have hS : (L : ℂ) * ∑ n ∈ range N, phase (a n) = ∑ m ∈ range M, ∑ j ∈ range L, z m j := by
    rw [sum_comm, sum_congr rfl fun j hj ↦ hz j (mem_range.mp hj)]
    simp
  have hCS : ((L : ℝ) * ‖∑ n ∈ range N, phase (a n)‖) ^ 2 ≤
      M * (L * (N + 2 * ∑ r ∈ Ico 1 L, B r)) := by
    rw [show (L : ℝ) * ‖∑ n ∈ range N, phase (a n)‖ = ‖(L : ℂ) * ∑ n ∈ range N, phase (a n)‖ by
      simp, hS]
    calc
      _ ≤ (∑ m ∈ range M, ‖∑ j ∈ range L, z m j‖) ^ 2 := by
        gcongr; exact norm_sum_le _ _
      _ ≤ (#(range M) : ℝ) * ∑ m ∈ range M, ‖∑ j ∈ range L, z m j‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by rw [card_range]; gcongr
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hM : (M : ℝ) ≤ 2 * N := by
    have : M ≤ 2 * N := by omega
    exact_mod_cast this
  have hsB : 0 ≤ ∑ r ∈ Ico 1 L, B r := sum_nonneg fun r _ ↦ hB₀ r
  have hfin : (L : ℝ) ^ 2 * ‖∑ n ∈ range N, phase (a n)‖ ^ 2 ≤
      L ^ 2 * (2 * N * (N / L + 2 / L * ∑ r ∈ Ico 1 L, B r)) := by
    rw [← mul_pow]
    refine hCS.trans ?_
    calc (M : ℝ) * (L * (N + 2 * ∑ r ∈ Ico 1 L, B r)) ≤
          2 * N * (L * (N + 2 * ∑ r ∈ Ico 1 L, B r)) := by gcongr
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left hfin (by positivity)


private lemma iter_sub_shift (f : ℕ → ℝ) (j r n : ℕ) :
    (fwdDiff 1)^[j] (fun m ↦ f (m + r) - f m) n =
      (fwdDiff 1)^[j] f (n + r) - (fwdDiff 1)^[j] f n := by
  simp only [fwdDiff_iter_eq_sum_shift, smul_sub, sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun k _ ↦ by rw [show n + r + k • 1 = n + k • 1 + r by ring]

private lemma iter_succ_apply (f : ℕ → ℝ) (j n : ℕ) :
    (fwdDiff 1)^[j + 1] f n = (fwdDiff 1)^[j] f (n + 1) - (fwdDiff 1)^[j] f n := by
  rw [Function.iterate_succ_apply']; rfl

/-- The `j`-th difference of `f(· + r) - f` is a sum of `r` shifted `(j+1)`-th differences. -/
private lemma diff_shift (f : ℕ → ℝ) (j r n : ℕ) :
    (fwdDiff 1)^[j] (fun m ↦ f (m + r) - f m) n =
      ∑ s ∈ range r, (fwdDiff 1)^[j + 1] f (n + s) := by
  rw [iter_sub_shift]
  simp only [iter_succ_apply]
  exact (sum_range_sub (fun s ↦ (fwdDiff 1)^[j] f (n + s)) r).symm

/-- `Good j R p q C`: if the `j`-th differences lie in `[λ, Rλ]`, with `0 < λ ≤ 1`, the sum over
`[0, K)` is at most `C (K λ^p + K^(1-q) λ^(-q/2))`. -/
private def Good (j : ℕ) (R p q C : ℝ) : Prop :=
  ∀ (K : ℕ) (lam : ℝ) (f : ℕ → ℝ), 0 < lam → lam ≤ 1 →
    (∀ n, n + j < K → lam ≤ (fwdDiff 1)^[j] f n ∧ (fwdDiff 1)^[j] f n ≤ R * lam) →
    ‖∑ n ∈ range K, phase (f n)‖ ≤ C * (K * lam ^ p + (K : ℝ) ^ (1 - q) * lam ^ (-(q / 2)))

private lemma good_two {R : ℝ} (hR : 1 ≤ R) : Good 2 R (1 / 2) 1 (4 * R + 9) := by
  intro K lam f hlam hlam1 h
  have h2 : ∀ n, n + 2 < K → lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ∧
      (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ≤ R * lam := by
    intro n hn
    have := h n hn
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, fwdDiff,
      id] at this
    simpa [add_assoc] using this
  have := second_diff_test hlam hlam1 hR h2
  rw [← Real.sqrt_eq_rpow, sub_self, Real.rpow_zero, one_mul,
    show -(1 / 2 : ℝ) = -(1 / 2) from rfl, Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow,
    ← one_div]
  exact this


private lemma rpow_sq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) : (x ^ e) ^ 2 = x ^ (2 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num; ring_nf

/-- One van der Corput step: a `j`-th difference test gives a `(j+1)`-th difference test. -/
private lemma good_succ {j : ℕ} {R p q C : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hq1 : q ≤ 1) (hC : 0 ≤ C) (hg : Good j R p q C) :
    Good (j + 1) R (p / (2 * (1 + p))) (q / 2) (4 * (1 + C)) := by
  intro K lam f hlam hlam1 h
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [range_zero, sum_empty, norm_zero, CharP.cast_eq_zero]; positivity
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set mu := lam ^ (-(p / (1 + p))) with hmu
  have hpp : 0 < p / (1 + p) := by positivity
  have hmu1 : 1 ≤ mu := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by linarith)
  set L := ⌊mu⌋₊ with hLdef
  have hL1 : 1 ≤ L := Nat.le_floor (by simpa using hmu1)
  have hLmu : (L : ℝ) ≤ mu := Nat.floor_le (by linarith)
  have hmuL : mu < L + 1 := Nat.lt_floor_add_one mu
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hmulam : mu * lam = lam ^ (1 / (1 + p)) := by
    rw [hmu, ← Real.rpow_add_one hlam.ne']; congr 1; field_simp; ring
  have hmuinv : 1 / mu = lam ^ (p / (1 + p)) := by
    rw [hmu, Real.rpow_neg hlam.le, one_div, inv_inv]
  have hmulam1 : mu * lam ≤ 1 := by
    rw [hmulam]; exact Real.rpow_le_one hlam.le hlam1 (by positivity)
  set X := (K : ℝ) * lam ^ (p / (2 * (1 + p)))
  set Y := (K : ℝ) ^ (1 - q / 2) * lam ^ (-(q / 2 / 2))
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  by_cases hKL : K < L
  · -- trivially, `‖S‖ ≤ K ≤ Y`
    have hKmu : (K : ℝ) ≤ mu := by
      have : (K : ℝ) ≤ L := by exact_mod_cast hKL.le
      linarith
    have hYK : (K : ℝ) ≤ Y := by
      have e : lam ^ (-(q / 2 / 2)) = mu ^ (q * (1 + p) / (4 * p)) := by
        rw [hmu, ← Real.rpow_mul hlam.le]; congr 1; field_simp; ring
      have h1 : (K : ℝ) ^ (q / 2) ≤ (K : ℝ) ^ (q * (1 + p) / (4 * p)) :=
        Real.rpow_le_rpow_of_exponent_le hKr (by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
      have h2 : (K : ℝ) ^ (q * (1 + p) / (4 * p)) ≤ mu ^ (q * (1 + p) / (4 * p)) :=
        Real.rpow_le_rpow hK0.le hKmu (by positivity)
      have h3 : (K : ℝ) = (K : ℝ) ^ (1 - q / 2) * (K : ℝ) ^ (q / 2) := by
        rw [← Real.rpow_add hK0]; simp
      simp only [Y, e]
      calc (K : ℝ) = (K : ℝ) ^ (1 - q / 2) * (K : ℝ) ^ (q / 2) := h3
        _ ≤ _ := by gcongr; exact h1.trans h2
    calc ‖∑ n ∈ range K, phase (f n)‖ ≤ K := by
          simpa using norm_sum_le_of_le (range K) fun n _ ↦ (norm_phase (f n)).le
      _ ≤ X + Y := by linarith
      _ ≤ 4 * (1 + C) * (X + Y) := le_mul_of_one_le_left (by positivity) (by linarith)
  push Not at hKL
  set B := C * (K * (L * lam) ^ p + (K : ℝ) ^ (1 - q) * lam ^ (-(q / 2))) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ r, 1 ≤ r → r < L →
      ‖∑ n ∈ range (K - r), phase (f (n + r) - f n)‖ ≤ (fun _ ↦ B) r := by
    intro r hr hrL
    have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hrL' : (r : ℝ) ≤ L := by exact_mod_cast hrL.le
    have hlr : 0 < r * lam := by positivity
    have hlr1 : r * lam ≤ 1 := by nlinarith
    have hgr := hg (K - r) (r * lam) (fun m ↦ f (m + r) - f m) hlr hlr1 (fun n hn ↦ by
      rw [diff_shift]
      constructor
      · calc r * lam = ∑ _s ∈ range r, lam := by simp
          _ ≤ _ := sum_le_sum fun s hs ↦ (h (n + s) (by rw [mem_range] at hs; omega)).1
      · calc ∑ s ∈ range r, (fwdDiff 1)^[j + 1] f (n + s) ≤ ∑ _s ∈ range r, R * lam :=
            sum_le_sum fun s hs ↦ (h (n + s) (by rw [mem_range] at hs; omega)).2
          _ = R * (r * lam) := by simp; ring)
    refine hgr.trans ?_
    simp only [hBdef]
    have hKr' : ((K - r : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K r
    have h1 : (r * lam) ^ p ≤ (L * lam) ^ p := Real.rpow_le_rpow hlr.le (by nlinarith) hp.le
    have h2 : ((K - r : ℕ) : ℝ) ^ (1 - q) ≤ (K : ℝ) ^ (1 - q) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hKr' (by linarith)
    have h3 : (r * lam) ^ (-(q / 2)) ≤ lam ^ (-(q / 2)) :=
      Real.rpow_le_rpow_of_nonpos hlam (by nlinarith) (by linarith)
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hKr' h1 (by positivity) (by positivity))
      (mul_le_mul h2 h3 (by positivity) (by positivity))) hC
  have hv := vdc f (fun _ ↦ B) hL1 hKL (fun _ ↦ hB0) hB
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at hv
  have hL0 : (0 : ℝ) < L := by linarith
  have hsum : 2 / (L : ℝ) * (((L - 1 : ℕ) : ℝ) * B) ≤ 2 * B := by
    have h1 : ((L - 1 : ℕ) : ℝ) / L ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le L 1) hL0.le
    calc 2 / (L : ℝ) * (((L - 1 : ℕ) : ℝ) * B) = 2 * B * (((L - 1 : ℕ) : ℝ) / L) := by ring
      _ ≤ 2 * B * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * B := mul_one _
  have hinvL : 1 / (L : ℝ) ≤ 2 * lam ^ (p / (1 + p)) := by
    rw [← hmuinv, div_le_iff₀ hL0]
    have : 1 ≤ 2 * (1 / mu) * L ↔ mu ≤ 2 * L := by
      rw [show 2 * (1 / mu) * L = 2 * L / mu by ring, le_div_iff₀ (by linarith)]; simp
    rw [this]; linarith
  have hLlam : (L * lam) ^ p ≤ lam ^ (p / (1 + p)) := by
    calc (L * lam) ^ p ≤ (mu * lam) ^ p := Real.rpow_le_rpow (by positivity) (by nlinarith) hp.le
      _ = lam ^ (p / (1 + p)) := by
        rw [hmulam, ← Real.rpow_mul hlam.le]; congr 1; ring
  have hX2 : X ^ 2 = (K : ℝ) ^ 2 * lam ^ (p / (1 + p)) := by
    simp only [X, mul_pow, rpow_sq hlam.le]; congr 2; field_simp
  have hY2 : Y ^ 2 = (K : ℝ) * (K : ℝ) ^ (1 - q) * lam ^ (-(q / 2)) := by
    simp only [Y, mul_pow, rpow_sq hlam.le, rpow_sq hK0.le]
    rw [show (2 * (1 - q / 2)) = 1 + (1 - q) by ring, Real.rpow_add hK0, Real.rpow_one]
    congr 2; ring
  have hS2 : ‖∑ n ∈ range K, phase (f n)‖ ^ 2 ≤ 4 * (1 + C) * (X ^ 2 + Y ^ 2) := by
    refine hv.trans ?_
    have hdiv : (K : ℝ) / L = K * (1 / L) := by ring
    rw [hX2, hY2, hdiv]
    have hlp : 0 ≤ lam ^ (p / (1 + p)) := by positivity
    have hB' : B ≤ C * (K * lam ^ (p / (1 + p)) + (K : ℝ) ^ (1 - q) * lam ^ (-(q / 2))) := by
      simp only [hBdef]; gcongr
    set l1 := lam ^ (p / (1 + p))
    set l2 := lam ^ (-(q / 2))
    set Q := (K : ℝ) ^ (1 - q)
    have hP2 : 0 ≤ (K : ℝ) * Q * l2 := by positivity
    calc 2 * (K : ℝ) * (K * (1 / L) + 2 / L * (((L - 1 : ℕ) : ℝ) * B)) ≤
          2 * K * (K * (2 * l1) + 2 * B) := by
          gcongr
      _ ≤ 2 * K * (K * (2 * l1) + 2 * (C * (K * l1 + Q * l2))) := by gcongr
      _ = 4 * (1 + C) * (K ^ 2 * l1) + 4 * C * (K * Q * l2) := by ring
      _ ≤ 4 * (1 + C) * (K ^ 2 * l1 + K * Q * l2) := by
          have e : 4 * (1 + C) * (K ^ 2 * l1 + K * Q * l2) =
            4 * (1 + C) * (K ^ 2 * l1) + 4 * C * (K * Q * l2) + 4 * (K * Q * l2) := by ring
          rw [e]; linarith
  have hfin : ‖∑ n ∈ range K, phase (f n)‖ ^ 2 ≤ (4 * (1 + C) * (X + Y)) ^ 2 := by
    have hc1 : (1 : ℝ) ≤ 4 * (1 + C) := by linarith
    have hxy : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by
      have e : (X + Y) ^ 2 = X ^ 2 + Y ^ 2 + 2 * (X * Y) := by ring
      rw [e]; linarith [mul_nonneg hX hY]
    calc ‖∑ n ∈ range K, phase (f n)‖ ^ 2 ≤ 4 * (1 + C) * (X ^ 2 + Y ^ 2) := hS2
      _ ≤ 4 * (1 + C) * (X + Y) ^ 2 := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ ≤ 4 * (1 + C) * (4 * (1 + C)) * (X + Y) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hc1) (by positivity)
      _ = (4 * (1 + C) * (X + Y)) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hfin


/-- The exponents and constants of the `(n+2)`-th difference test. -/
private noncomputable def pS : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => pS n / (2 * (1 + pS n))

private noncomputable def CS (R : ℝ) : ℕ → ℝ
  | 0 => 4 * R + 9
  | n + 1 => 4 * (1 + CS R n)

private lemma pS_pos (n : ℕ) : 0 < pS n ∧ pS n ≤ 1 / 2 := by
  induction n with
  | zero => norm_num [pS]
  | succ n ih =>
    simp only [pS]
    refine ⟨by have := ih.1; positivity, ?_⟩
    rw [div_le_iff₀ (by linarith [ih.1])]; nlinarith [ih.1, ih.2]

private lemma pS_anti {m n : ℕ} (h : m ≤ n) : pS n ≤ pS m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    refine le_trans ?_ ih
    simp only [pS]
    have := pS_pos n
    rw [div_le_iff₀ (by linarith)]; nlinarith

private lemma CS_nonneg {R : ℝ} (hR : 1 ≤ R) (n : ℕ) : 0 ≤ CS R n := by
  induction n with
  | zero => simp only [CS]; linarith
  | succ n ih => simp only [CS]; linarith

private lemma CS_mono {R : ℝ} (hR : 1 ≤ R) {m n : ℕ} (h : m ≤ n) : CS R m ≤ CS R n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => simp only [CS]; linarith [CS_nonneg hR n]

/-- **The `(n+2)`-th difference test.** -/
private lemma good_all {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    Good (n + 2) R (pS n) ((1 / 2) ^ n) (CS R n) := by
  induction n with
  | zero => simpa [pS, CS] using good_two hR
  | succ n ih =>
    have hq : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hq1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := good_succ (pS_pos n).1 (by linarith [(pS_pos n).2]) hq hq1 (CS_nonneg hR n) ih
    simpa [pS, CS, pow_succ, add_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using this

/-- **Iterated mean value theorem for forward differences.** -/
private lemma iter_diff_bounds (j : ℕ) : ∀ (F : ℕ → ℝ → ℝ) (x m M : ℝ),
    (∀ k y, x ≤ y → y ≤ x + j → HasDerivAt (F k) (F (k + 1) y) y) →
    (∀ y, x ≤ y → y ≤ x + j → m ≤ F j y ∧ F j y ≤ M) →
    m ≤ (fwdDiff 1)^[j] (F 0) x ∧ (fwdDiff 1)^[j] (F 0) x ≤ M := by
  induction j with
  | zero => intro F x m M _ hb; simpa using hb x le_rfl (by simp)
  | succ j ih =>
    intro F x m M hd hb
    rw [Function.iterate_succ_apply]
    set F' : ℕ → ℝ → ℝ := fun k y ↦ F k (y + 1) - F k y
    have h0 : fwdDiff 1 (F 0) = F' 0 := rfl
    rw [h0]
    refine ih F' x m M (fun k y hy hy' ↦ ?_) (fun y hy hy' ↦ ?_)
    · push_cast at hd
      exact ((hd k (y + 1) (by linarith) (by linarith)).comp_add_const y 1).sub
        (hd k y hy (by linarith))
    · push_cast at hd hb
      obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (F j) (F (j + 1)) (by linarith : y < y + 1)
        (fun z hz ↦
          (hd j z (by linarith [hz.1]) (by linarith [hz.2])).continuousAt.continuousWithinAt)
        (fun z hz ↦ hd j z (by linarith [hz.1]) (by linarith [hz.2]))
      have hF' : F' j y = F (j + 1) ξ := by
        simp only [F']; rw [he]; ring
      rw [hF']
      exact hb ξ (by linarith [hξ.1]) (by linarith [hξ.2])

private lemma iter_nat_real (g : ℝ → ℝ) (j n : ℕ) :
    (fwdDiff 1)^[j] (fun m : ℕ ↦ g m) n = (fwdDiff 1)^[j] g (n : ℝ) := by
  simp only [fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun k _ ↦ ?_
  push_cast; ring_nf


private lemma norm_sum_phase_neg (s : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ n ∈ s, phase (-f n)‖ = ‖∑ n ∈ s, phase (f n)‖ := by
  have h (x : ℝ) : phase (-x) = conj (phase x) := by
    rw [← zero_sub, phase_sub]; simp [phase]
  simp only [h, ← map_sum, Complex.norm_conj]

/-- `P β k = β (β - 1) ⋯ (β - k + 1)`. -/
private noncomputable def P (β : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (β - i)

private lemma P_ne_zero {β : ℝ} (hβ : β ∉ Set.range ((↑) : ℤ → ℝ)) (k : ℕ) : P β k ≠ 0 := by
  rw [P, prod_ne_zero_iff]
  intro i _ h
  exact hβ ⟨i, by rw [sub_eq_zero] at h; simp [h]⟩

private lemma rpow_between {u γ : ℝ} (hu : 1 ≤ u) (hu2 : u ≤ 2) :
    (2 : ℝ) ^ (-|γ|) ≤ u ^ γ ∧ u ^ γ ≤ (2 : ℝ) ^ |γ| := by
  constructor
  · calc (2 : ℝ) ^ (-|γ|) ≤ u ^ (-|γ|) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hu2 (by linarith [abs_nonneg γ])
      _ ≤ u ^ γ := Real.rpow_le_rpow_of_exponent_le hu (by linarith [neg_abs_le γ])
  · calc u ^ γ ≤ u ^ |γ| := Real.rpow_le_rpow_of_exponent_le hu (le_abs_self γ)
      _ ≤ (2 : ℝ) ^ |γ| := Real.rpow_le_rpow (by linarith) hu2 (abs_nonneg γ)

/-- The `j`-th difference test applied to one block `t (K + n)^β`, `n < K`. -/
private lemma block_bound {β t : ℝ} {m K L : ℕ} (hK : 1 ≤ K) (hLK : L ≤ K)
    (hP : t * P β (m + 2) ≠ 0)
    (hlam1 : |t * P β (m + 2)| * (K : ℝ) ^ (β - (m + 2 : ℕ)) * 2 ^ (-|β - (m + 2 : ℕ)|) ≤ 1) :
    ‖∑ n ∈ range L, phase (t * ((K : ℝ) + n) ^ β)‖ ≤
      CS (4 ^ |β - (m + 2 : ℕ)|) m *
        (K * (|t * P β (m + 2)| * (K : ℝ) ^ (β - (m + 2 : ℕ)) * 2 ^ (-|β - (m + 2 : ℕ)|)) ^ pS m +
        (K : ℝ) ^ (1 - (1 / 2 : ℝ) ^ m) *
        (|t * P β (m + 2)| * (K : ℝ) ^ (β - (m + 2 : ℕ)) * 2 ^ (-|β - (m + 2 : ℕ)|)) ^
          (-((1 / 2 : ℝ) ^ m / 2))) := by
  set j := m + 2
  set e := |β - (j : ℕ)|
  set c := t * P β j
  set lam := |c| * (K : ℝ) ^ (β - (j : ℕ)) * 2 ^ (-e)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hlam : 0 < lam := by
    have : 0 < |c| := abs_pos.mpr hP
    positivity
  set sg : ℝ := if 0 < c then 1 else -1
  have hsg : sg * c = |c| := by
    simp only [sg]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hP)]; ring
  have hR : (1 : ℝ) ≤ 4 ^ e := Real.one_le_rpow (by norm_num) (abs_nonneg _)
  have hnorm : ‖∑ n ∈ range L, phase (t * ((K : ℝ) + n) ^ β)‖ =
      ‖∑ n ∈ range L, phase (sg * (t * ((K : ℝ) + n) ^ β))‖ := by
    simp only [sg]; split_ifs
    · simp
    · rw [← norm_sum_phase_neg]; simp
  rw [hnorm]
  have hLr : (L : ℝ) ≤ K := by exact_mod_cast hLK
  have hq1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := by
    have : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  refine (good_all hR m L lam (fun n : ℕ ↦ sg * (t * ((K : ℝ) + n) ^ β)) hlam hlam1
    fun n hn ↦ ?_).trans ?_
  rotate_left
  · have hCS0 : 0 ≤ CS (4 ^ e) m := CS_nonneg hR m
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCS0
    · exact mul_le_mul_of_nonneg_right hLr (by positivity)
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hLr hq1)
        (by positivity)
  replace hn : n + j < K := by omega
  rw [iter_nat_real (fun y ↦ sg * (t * ((K : ℝ) + y) ^ β))]
  set F : ℕ → ℝ → ℝ := fun k y ↦ sg * (t * P β k) * ((K : ℝ) + y) ^ (β - k)
  have hF0 : F 0 = fun y ↦ sg * (t * ((K : ℝ) + y) ^ β) := by
    funext y; simp [F, P]; ring
  rw [← hF0]
  refine iter_diff_bounds j F n lam (4 ^ e * lam) (fun k y hy _ ↦ ?_) (fun y hy hy' ↦ ?_)
  · have hy0 : 0 < (K : ℝ) + y := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have h1 := ((Real.hasDerivAt_rpow_const (p := β - k) (Or.inl hy0.ne')).comp y
      ((hasDerivAt_id y).const_add (K : ℝ))).const_mul (sg * (t * P β k))
    convert h1 using 1
    · rfl
    simp only [F]
    rw [show P β (k + 1) = P β k * (β - k) from prod_range_succ _ _,
      show β - ((k + 1 : ℕ) : ℝ) = β - k - 1 by push_cast; ring]
    ring
  · have hn' : (n : ℝ) + j < K := by exact_mod_cast hn
    have hy0 : (0 : ℝ) ≤ y := le_trans (Nat.cast_nonneg n) hy
    have hu1 : 1 ≤ ((K : ℝ) + y) / K := by rw [le_div_iff₀ hK0]; linarith
    have hu2 : ((K : ℝ) + y) / K ≤ 2 := by rw [div_le_iff₀ hK0]; linarith
    have hb := rpow_between (γ := β - (j : ℕ)) hu1 hu2
    have hsplit : ((K : ℝ) + y) ^ (β - (j : ℕ)) =
        (K : ℝ) ^ (β - (j : ℕ)) * (((K : ℝ) + y) / K) ^ (β - (j : ℕ)) := by
      rw [Real.div_rpow (by linarith) hK0.le]; field_simp
    have hFj : F j y = |c| * (K : ℝ) ^ (β - (j : ℕ)) * (((K : ℝ) + y) / K) ^ (β - (j : ℕ)) := by
      simp only [F]; rw [← hsg, hsplit]; simp only [c]; ring
    have h4 : (4 : ℝ) ^ e * 2 ^ (-e) = 2 ^ e := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]; ring_nf
    have hpos : 0 ≤ |c| * (K : ℝ) ^ (β - (j : ℕ)) := by positivity
    rw [hFj]
    constructor
    · simp only [lam]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb.1 hpos |>.trans_eq'
        (by ring) |>.trans (by rw [mul_assoc])
    · simp only [lam]
      calc |c| * (K : ℝ) ^ (β - (j : ℕ)) * (((K : ℝ) + y) / K) ^ (β - (j : ℕ)) ≤
            |c| * (K : ℝ) ^ (β - (j : ℕ)) * 2 ^ e := mul_le_mul_of_nonneg_left hb.2 hpos
        _ = 4 ^ e * (|c| * (K : ℝ) ^ (β - (j : ℕ)) * 2 ^ (-e)) := by rw [← h4]; ring


private lemma rpow_mono_exp {K x y : ℝ} (hK : 1 ≤ K) (h : x ≤ y) : K ^ x ≤ K ^ y :=
  Real.rpow_le_rpow_of_exponent_le hK h

/-- **Power saving for `∑ e(t (K + n)^β)`**, uniformly for `K^(-β/2) ≤ t ≤ K^A`. -/
private theorem expSum_bound {β : ℝ} (hβ : 0 < β) (hβZ : β ∉ Set.range ((↑) : ℤ → ℝ)) {A : ℝ}
    (_hA : 0 ≤ A) : ∃ C c : ℝ, 0 < c ∧ ∀ K L : ℕ, 1 ≤ K → L ≤ K → ∀ t : ℝ,
      (K : ℝ) ^ (-(β / 2)) ≤ t → t ≤ (K : ℝ) ^ A →
      ‖∑ n ∈ range L, phase (t * ((K : ℝ) + n) ^ β)‖ ≤ C * (K : ℝ) ^ (1 - c) := by
  classical
  set J : ℕ := ⌈A + β⌉₊ + 2 with hJ
  set ε : ℝ := 1 / 4
  set δ : ℝ := min (3 / 4) (β / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  set w : ℕ → ℝ := fun j ↦ |P β j| * 2 ^ (-|β - j|)
  have hw : ∀ j, 0 < w j := fun j ↦ by
    have := abs_pos.mpr (P_ne_zero hβZ j); positivity
  set chi : ℝ := 1 + ∑ j ∈ range (J + 1), w j
  have hchi : 1 ≤ chi := by
    have := sum_nonneg fun j (_ : j ∈ range (J + 1)) ↦ (hw j).le; linarith
  set clo : ℝ := min 1 ((range (J + 1)).inf' nonempty_range_add_one w)
  have hclo : 0 < clo := lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hw j)
  have hclo1 : clo ≤ 1 := min_le_left _ _
  set Ctot : ℝ := ∑ j ∈ range (J + 1), CS (4 ^ |β - j|) (j - 2)
  have hCS : ∀ j : ℕ, 0 ≤ CS (4 ^ |β - j|) (j - 2) := fun j ↦
    CS_nonneg (Real.one_le_rpow (by norm_num) (abs_nonneg _)) _
  have hCtot : 0 ≤ Ctot := sum_nonneg fun j _ ↦ hCS j
  have hpJ := pS_pos J
  set c : ℝ := min (ε * pS J) (δ * (1 / 2) ^ J / 2)
  have hc : 0 < c := lt_min (mul_pos (by norm_num) hpJ.1) (by have := hδ; positivity)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by simp only [ε]; nlinarith [hpJ.1, hpJ.2])
  set K₁ : ℝ := chi ^ (1 / ε)
  refine ⟨Ctot * (chi + 1 / clo) + K₁ ^ c, c, hc, fun K L hK hLK t ht1 ht2 ↦ ?_⟩
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1c : 0 ≤ (K : ℝ) ^ (1 - c) := by positivity
  have hsplit : (K : ℝ) = (K : ℝ) ^ c * (K : ℝ) ^ (1 - c) := by
    rw [← Real.rpow_add hK0]; simp
  have htriv : ‖∑ n ∈ range L, phase (t * ((K : ℝ) + n) ^ β)‖ ≤ K := by
    have := norm_sum_le_of_le (range L) fun n _ ↦ (norm_phase (t * ((K : ℝ) + n) ^ β)).le
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    exact this.trans (by exact_mod_cast hLK)
  have hmain0 : 0 ≤ Ctot * (chi + 1 / clo) * (K : ℝ) ^ (1 - c) := by positivity
  by_cases hKK : (K : ℝ) < K₁
  · have : (K : ℝ) ^ c ≤ K₁ ^ c := Real.rpow_le_rpow hK0.le hKK.le hc.le
    calc _ ≤ (K : ℝ) := htriv
      _ = (K : ℝ) ^ c * (K : ℝ) ^ (1 - c) := hsplit
      _ ≤ K₁ ^ c * (K : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_right this hK1c
      _ ≤ _ := by rw [add_mul]; linarith [hmain0]
  push Not at hKK
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hchiK : chi * (K : ℝ) ^ (-ε) ≤ 1 := by
    have : chi ≤ (K : ℝ) ^ ε := by
      calc chi = K₁ ^ ε := by rw [← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hKK (by norm_num)
    rw [Real.rpow_neg hK0.le, ← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  -- the adaptive choice of `j`
  have hJ2 : 2 ≤ J := by rw [hJ]; omega
  have hex : ∃ j : ℕ, 2 ≤ j ∧ t * (K : ℝ) ^ (β - j) ≤ (K : ℝ) ^ (-ε) := by
    refine ⟨J, hJ2, ?_⟩
    have hJ' : A + β + 2 ≤ (J : ℝ) := by
      have := Nat.le_ceil (A + β); push_cast [hJ]; linarith
    calc t * (K : ℝ) ^ (β - J) ≤ (K : ℝ) ^ A * (K : ℝ) ^ (β - J) := by gcongr
      _ = (K : ℝ) ^ (A + (β - J)) := (Real.rpow_add hK0 _ _).symm
      _ ≤ _ := rpow_mono_exp hKr (by norm_num [ε]; linarith)
  have hJprop : t * (K : ℝ) ^ (β - J) ≤ (K : ℝ) ^ (-ε) := by
    have hJ' : A + β + 2 ≤ (J : ℝ) := by
      have := Nat.le_ceil (A + β); push_cast [hJ]; linarith
    calc t * (K : ℝ) ^ (β - J) ≤ (K : ℝ) ^ A * (K : ℝ) ^ (β - J) := by gcongr
      _ = (K : ℝ) ^ (A + (β - J)) := (Real.rpow_add hK0 _ _).symm
      _ ≤ _ := rpow_mono_exp hKr (by norm_num [ε]; linarith)
  obtain ⟨j, ⟨hj2, hjup⟩, hjmin⟩ : ∃ j : ℕ, (2 ≤ j ∧ t * (K : ℝ) ^ (β - j) ≤ (K : ℝ) ^ (-ε)) ∧
      ∀ i < j, ¬(2 ≤ i ∧ t * (K : ℝ) ^ (β - i) ≤ (K : ℝ) ^ (-ε)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ Nat.find_min hex hi⟩
  have hjJ : j ≤ J := by
    by_contra h; exact hjmin J (by omega) ⟨hJ2, hJprop⟩
  have hjlow : (K : ℝ) ^ (-2 + δ) ≤ t * (K : ℝ) ^ (β - j) := by
    rcases (show j = 2 ∨ 2 < j by omega) with h2 | h2
    · rw [h2]
      calc (K : ℝ) ^ (-2 + δ) ≤ (K : ℝ) ^ (-(β / 2) + (β - ((2 : ℕ) : ℝ))) :=
            rpow_mono_exp hKr (by push_cast; linarith [min_le_right (3 / 4 : ℝ) (β / 2)])
        _ = (K : ℝ) ^ (-(β / 2)) * (K : ℝ) ^ (β - ((2 : ℕ) : ℝ)) := Real.rpow_add hK0 _ _
        _ ≤ _ := by gcongr
    · have hmin := hjmin (j - 1) (by omega)
      have hlt : (K : ℝ) ^ (-ε) < t * (K : ℝ) ^ (β - ((j - 1 : ℕ) : ℝ)) := by
        by_contra hcon; exact hmin ⟨by omega, not_lt.mp hcon⟩
      have e1 : t * (K : ℝ) ^ (β - ((j - 1 : ℕ) : ℝ)) = t * (K : ℝ) ^ (β - j) * K := by
        rw [Nat.cast_sub (by omega), show β - ((j : ℝ) - ((1 : ℕ) : ℝ)) = (β - j) + 1 by
          push_cast; ring, Real.rpow_add_one hK0.ne']; ring
      rw [e1] at hlt
      have : (K : ℝ) ^ (-2 + δ) ≤ (K : ℝ) ^ (-ε) * (K : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hK0]
        exact rpow_mono_exp hKr (by norm_num [ε]; linarith [min_le_left (3 / 4 : ℝ) (β / 2)])
      calc (K : ℝ) ^ (-2 + δ) ≤ (K : ℝ) ^ (-ε) * (K : ℝ)⁻¹ := this
        _ ≤ t * (K : ℝ) ^ (β - j) * K * (K : ℝ)⁻¹ := by gcongr
        _ = _ := by field_simp
  -- the block bound at this `j`
  obtain ⟨m, hm⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have hwj : w j ≤ chi := by
    have := single_le_sum (fun i (_ : i ∈ range (J + 1)) ↦ (hw i).le)
      (mem_range.mpr (by omega : j < J + 1))
    linarith
  have hwj' : clo ≤ w j := (min_le_right _ _).trans (inf'_le _ (mem_range.mpr (by omega)))
  have hlam_eq : |t * P β j| * (K : ℝ) ^ (β - j) * 2 ^ (-|β - j|) =
      w j * (t * (K : ℝ) ^ (β - j)) := by
    simp only [w, abs_mul, abs_of_pos ht0]; ring
  set lam := |t * P β j| * (K : ℝ) ^ (β - j) * 2 ^ (-|β - j|)
  have hlam_up : lam ≤ chi * (K : ℝ) ^ (-ε) := by
    rw [hlam_eq]; exact mul_le_mul hwj hjup (by positivity) (by positivity)
  have hlam_lo : clo * (K : ℝ) ^ (-2 + δ) ≤ lam := by
    rw [hlam_eq]; exact mul_le_mul hwj' hjlow (by positivity) (hw j).le
  have hlam1 : lam ≤ 1 := hlam_up.trans hchiK
  have hP : t * P β j ≠ 0 := mul_ne_zero ht0.ne' (P_ne_zero hβZ j)
  subst hm
  have hb := block_bound (β := β) (t := t) (m := m) (K := K) (L := L) hK hLK hP hlam1
  change _ ≤ CS (4 ^ |β - ((m + 2 : ℕ) : ℝ)|) m * (K * lam ^ pS m +
    (K : ℝ) ^ (1 - (1 / 2 : ℝ) ^ m) * lam ^ (-((1 / 2 : ℝ) ^ m / 2))) at hb
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hpm := pS_pos m
  have hmJ : m ≤ J := by omega
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hq1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have T1 : (K : ℝ) * lam ^ pS m ≤ chi * (K : ℝ) ^ (1 - c) := by
    have h1 : lam ^ pS m ≤ chi ^ pS m * ((K : ℝ) ^ (-ε)) ^ pS m := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow hlam0.le hlam_up hpm.1.le
    have h2 : chi ^ pS m ≤ chi := by
      calc chi ^ pS m ≤ chi ^ (1 : ℝ) := rpow_mono_exp hchi (by linarith [hpm.2])
        _ = chi := Real.rpow_one chi
    have h3 : (K : ℝ) * ((K : ℝ) ^ (-ε)) ^ pS m ≤ (K : ℝ) ^ (1 - c) := by
      rw [← Real.rpow_mul hK0.le]
      calc (K : ℝ) * (K : ℝ) ^ (-ε * pS m) = (K : ℝ) ^ (1 + -ε * pS m) := by
            rw [Real.rpow_add hK0, Real.rpow_one]
        _ ≤ _ := rpow_mono_exp hKr (by
            have := pS_anti hmJ
            have : c ≤ ε * pS J := min_le_left _ _
            have : ε * pS J ≤ ε * pS m := by simp only [ε]; linarith
            linarith)
    calc (K : ℝ) * lam ^ pS m ≤ (K : ℝ) * (chi ^ pS m * ((K : ℝ) ^ (-ε)) ^ pS m) := by gcongr
      _ = chi ^ pS m * ((K : ℝ) * ((K : ℝ) ^ (-ε)) ^ pS m) := by ring
      _ ≤ chi * (K : ℝ) ^ (1 - c) := mul_le_mul h2 h3 (by positivity) (by positivity)
  have T2 : (K : ℝ) ^ (1 - (1 / 2 : ℝ) ^ m) * lam ^ (-((1 / 2 : ℝ) ^ m / 2)) ≤
      1 / clo * (K : ℝ) ^ (1 - c) := by
    set q := (1 / 2 : ℝ) ^ m
    have h1 : lam ^ (-(q / 2)) ≤ clo ^ (-(q / 2)) * ((K : ℝ) ^ (-2 + δ)) ^ (-(q / 2)) := by
      rw [← Real.mul_rpow hclo.le (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hlam_lo (by linarith)
    have h2 : clo ^ (-(q / 2)) ≤ 1 / clo := by
      calc clo ^ (-(q / 2)) ≤ clo ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hclo hclo1 (by linarith)
        _ = 1 / clo := by rw [Real.rpow_neg_one, one_div]
    have h3 : (K : ℝ) ^ (1 - q) * ((K : ℝ) ^ (-2 + δ)) ^ (-(q / 2)) ≤ (K : ℝ) ^ (1 - c) := by
      rw [← Real.rpow_mul hK0.le, ← Real.rpow_add hK0]
      refine rpow_mono_exp hKr ?_
      have hqJ : ((1 : ℝ) / 2) ^ J ≤ q := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmJ
      have : c ≤ δ * (1 / 2) ^ J / 2 := min_le_right _ _
      have : δ * (1 / 2) ^ J / 2 ≤ δ * q / 2 := by gcongr
      nlinarith
    calc (K : ℝ) ^ (1 - q) * lam ^ (-(q / 2)) ≤
          (K : ℝ) ^ (1 - q) * (clo ^ (-(q / 2)) * ((K : ℝ) ^ (-2 + δ)) ^ (-(q / 2))) := by gcongr
      _ = clo ^ (-(q / 2)) * ((K : ℝ) ^ (1 - q) * ((K : ℝ) ^ (-2 + δ)) ^ (-(q / 2))) := by ring
      _ ≤ 1 / clo * (K : ℝ) ^ (1 - c) := mul_le_mul h2 h3 (by positivity) (by positivity)
  have hCm : CS (4 ^ |β - ((m + 2 : ℕ) : ℝ)|) m ≤ Ctot := by
    have := single_le_sum (fun i (_ : i ∈ range (J + 1)) ↦ hCS i)
      (mem_range.mpr (by omega : m + 2 < J + 1))
    simpa using this
  have hCm0 : 0 ≤ CS (4 ^ |β - ((m + 2 : ℕ) : ℝ)|) m := by simpa using hCS (m + 2)
  calc _ ≤ _ := hb
    _ ≤ CS (4 ^ |β - ((m + 2 : ℕ) : ℝ)|) m *
          (chi * (K : ℝ) ^ (1 - c) + 1 / clo * (K : ℝ) ^ (1 - c)) :=
        mul_le_mul_of_nonneg_left (add_le_add T1 T2) hCm0
    _ ≤ Ctot * (chi * (K : ℝ) ^ (1 - c) + 1 / clo * (K : ℝ) ^ (1 - c)) :=
        mul_le_mul_of_nonneg_right hCm (by positivity)
    _ = Ctot * (chi + 1 / clo) * (K : ℝ) ^ (1 - c) := by ring
    _ ≤ _ := by
        rw [add_mul]
        have : 0 ≤ K₁ ^ c * (K : ℝ) ^ (1 - c) := by positivity
        linarith


/-- **Dyadic summation.** Bounds `C K^(1-c)` on the blocks `[K, K + L)`, `L ≤ K`, `K ≥ K₀`,
give `‖∑_{n<N} g n‖ ≤ 2K₀ + 7C N^(1-c)`. -/
private lemma dyadic {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {C c : ℝ} {K₀ : ℕ} (hC : 0 ≤ C) (hc : 0 < c)
    (hc2 : c ≤ 1 / 2) (hK₀ : 1 ≤ K₀)
    (hb : ∀ K L : ℕ, K₀ ≤ K → L ≤ K → ‖∑ n ∈ range L, g (K + n)‖ ≤ C * (K : ℝ) ^ (1 - c))
    (N : ℕ) : ‖∑ n ∈ range N, g n‖ ≤ 2 * K₀ + 7 * C * (N : ℝ) ^ (1 - c) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N < 2 * K₀
    · have : ‖∑ n ∈ range N, g n‖ ≤ N := by
        simpa using norm_sum_le_of_le (range N) fun n _ ↦ hg n
      have h2 : (N : ℝ) ≤ 2 * K₀ := by exact_mod_cast hN.le
      have : 0 ≤ 7 * C * (N : ℝ) ^ (1 - c) := by positivity
      linarith
    push Not at hN
    set M := N - N / 2
    have hMN : M < N := by omega
    have hsplit : ∑ n ∈ range N, g n = ∑ n ∈ range M, g n + ∑ n ∈ range (N / 2), g (M + n) := by
      rw [← sum_range_add_sum_Ico _ (show M ≤ N by omega), sum_Ico_eq_sum_range,
        show N - M = N / 2 by simp only [M]; omega]
    rw [hsplit]
    have h1 := ih M hMN
    have hKM : K₀ ≤ M := by simp only [M]; omega
    have hLM : N / 2 ≤ M := by simp only [M]; omega
    have h2 := hb M (N / 2) hKM hLM
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hMle : (M : ℝ) ≤ 3 / 4 * N := by
      have : 4 * M ≤ 3 * N := by omega
      have : (4 * M : ℝ) ≤ 3 * N := by exact_mod_cast this
      linarith
    have hθ : ((3 : ℝ) / 4) ^ (1 - c) ≤ 7 / 8 := by
      have h1 : ((3 : ℝ) / 4) ^ (1 - c) ≤ ((3 : ℝ) / 4) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h2 : ((3 : ℝ) / 4) ^ (1 / 2 : ℝ) ≤ 7 / 8 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hMp : (M : ℝ) ^ (1 - c) ≤ 7 / 8 * (N : ℝ) ^ (1 - c) := by
      calc (M : ℝ) ^ (1 - c) ≤ (3 / 4 * N : ℝ) ^ (1 - c) :=
            Real.rpow_le_rpow hM0 hMle (by linarith)
        _ = ((3 : ℝ) / 4) ^ (1 - c) * (N : ℝ) ^ (1 - c) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)
        _ ≤ _ := mul_le_mul_of_nonneg_right hθ (by positivity)
    calc ‖∑ n ∈ range M, g n + ∑ n ∈ range (N / 2), g (M + n)‖ ≤
          ‖∑ n ∈ range M, g n‖ + ‖∑ n ∈ range (N / 2), g (M + n)‖ := norm_add_le _ _
      _ ≤ (2 * K₀ + 7 * C * (M : ℝ) ^ (1 - c)) + C * (M : ℝ) ^ (1 - c) := add_le_add h1 h2
      _ = 2 * K₀ + 8 * C * (M : ℝ) ^ (1 - c) := by ring
      _ ≤ 2 * K₀ + 8 * C * (7 / 8 * (N : ℝ) ^ (1 - c)) := by gcongr
      _ = 2 * K₀ + 7 * C * (N : ℝ) ^ (1 - c) := by ring

private lemma phase_eq_exp (x : ℝ) : Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I) = phase x := by
  simp only [phase]; push_cast; ring_nf

private lemma weyl_rpow_pos {β : ℝ} (hβ : 0 < β) (hβZ : β ∉ Set.range ((↑) : ℤ → ℝ)) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ range N, phase (t * (n : ℝ) ^ β)) atTop (𝓝 0) := by
  obtain ⟨C, c, hc, hb⟩ := expSum_bound hβ hβZ (A := 1) zero_le_one
  set c' := min c (1 / 2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hC : 1 ≤ C := by
    have := hb 1 1 le_rfl le_rfl 1 (by simp) (by simp)
    simpa [norm_phase] using this
  set K₀ : ℕ := max 1 (max ⌈t ^ (-(2 / β))⌉₊ ⌈t⌉₊)
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  have hblock : ∀ K L : ℕ, K₀ ≤ K → L ≤ K →
      ‖∑ n ∈ range L, phase (t * ((K + n : ℕ) : ℝ) ^ β)‖ ≤ C * (K : ℝ) ^ (1 - c') := by
    intro K L hK hLK
    have hK1 : 1 ≤ K := le_trans hK₀ hK
    have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hK0 : (0 : ℝ) < K := by linarith
    have hKt : t ^ (-(2 / β)) ≤ K := by
      have := Nat.le_ceil (t ^ (-(2 / β)))
      have h2 : (⌈t ^ (-(2 / β))⌉₊ : ℝ) ≤ K := by
        exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hK)
      linarith
    have ht1 : (K : ℝ) ^ (-(β / 2)) ≤ t := by
      calc (K : ℝ) ^ (-(β / 2)) ≤ (t ^ (-(2 / β))) ^ (-(β / 2)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hKt (by linarith)
        _ = t := by rw [← Real.rpow_mul ht.le]; field_simp; simp
    have ht2 : t ≤ (K : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have := Nat.le_ceil t
      have h2 : (⌈t⌉₊ : ℝ) ≤ K := by
        exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hK)
      linarith
    have := hb K L hK1 hLK t ht1 ht2
    push_cast
    refine this.trans (mul_le_mul_of_nonneg_left (rpow_mono_exp hKr ?_) (by linarith))
    linarith [min_le_left c (1 / 2)]
  have hd := dyadic (g := fun n ↦ phase (t * (n : ℝ) ^ β)) (fun n ↦ (norm_phase _).le)
    (by linarith) hc' (min_le_right _ _) hK₀ hblock
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (K₀ : ℝ) * (1 / (N : ℝ)) + 7 * C * (N : ℝ) ^ (-c'))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-c')) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hc').comp tendsto_natCast_atTop_atTop
    simpa using (h1.const_mul (2 * (K₀ : ℝ))).add (h2.const_mul (7 * C))
  refine squeeze_zero' (Eventually.of_forall fun N ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have e : (N : ℝ) ^ (-c') = (N : ℝ) ^ (1 - c') * (1 / N) := by
    rw [show -c' = (1 - c') + (-1) by ring, Real.rpow_add hNr, Real.rpow_neg_one, one_div]
  rw [e]
  have := hd N
  calc 1 / (N : ℝ) * ‖∑ n ∈ range N, phase (t * (n : ℝ) ^ β)‖ ≤
        1 / N * (2 * K₀ + 7 * C * (N : ℝ) ^ (1 - c')) := by gcongr
    _ = _ := by ring

/-- The Weyl sums of `t k^β` are `o(N)`, for `t ≠ 0` and non-integer `β > 0`. -/
private lemma weyl_rpow {β : ℝ} (hβ : 0 < β) (hβZ : β ∉ Set.range ((↑) : ℤ → ℝ)) {t : ℝ}
    (ht : t ≠ 0) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ range N, phase (t * (n : ℝ) ^ β)) atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne ht with htn | htp
  · have := weyl_rpow_pos hβ hβZ (neg_pos.mpr htn)
    rw [tendsto_zero_iff_norm_tendsto_zero] at this ⊢
    refine this.congr fun N ↦ ?_
    have h := norm_sum_phase_neg (range N) (fun n ↦ t * (n : ℝ) ^ β)
    simp only [neg_mul]
    rw [norm_mul, norm_mul, h]
  · exact weyl_rpow_pos hβ hβZ htp


/-- The `n < N`, `n ≥ 1`, with `d ∣ n` and `d ∣ ⌊n^α⌋`. -/
private noncomputable def cnt (α : ℝ) (d N : ℕ) : ℕ :=
  #{n ∈ range N | 1 ≤ n ∧ d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊}

private lemma dvd_floor_iff {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    d ∣ ⌊(d : ℝ) * y⌋₊ ↔ Int.fract y < 1 / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hfl : (⌊y⌋₊ : ℝ) = ⌊y⌋ := by
    rw [← Int.natCast_floor_eq_floor hy]; rfl
  have hsplit : (d : ℝ) * y = d * Int.fract y + ((d * ⌊y⌋₊ : ℕ) : ℝ) := by
    push_cast; rw [hfl, Int.fract]; ring
  have hfr := Int.fract_nonneg y
  rw [hsplit, Nat.floor_add_natCast (by positivity), Nat.dvd_add_left (dvd_mul_right d _)]
  have hlt : ⌊(d : ℝ) * Int.fract y⌋₊ < d := by
    rw [Nat.floor_lt (by positivity)]
    calc (d : ℝ) * Int.fract y < d * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one y) hd0
      _ = d := mul_one _
  constructor
  · intro h
    have h0 : ⌊(d : ℝ) * Int.fract y⌋₊ = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
    rw [Nat.floor_eq_zero] at h0
    rw [lt_div_iff₀ hd0]; linarith
  · intro h
    have : ⌊(d : ℝ) * Int.fract y⌋₊ = 0 := by
      rw [Nat.floor_eq_zero]; rw [lt_div_iff₀ hd0] at h; linarith
    rw [this]; exact dvd_zero d

private lemma rpow_mul_split {α : ℝ} {d k : ℕ} (hd : 1 ≤ d) :
    ((d * k : ℕ) : ℝ) ^ α = d * ((d : ℝ) ^ (α - 1) * (k : ℝ) ^ α) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  rw [Real.mul_rpow hd0.le (Nat.cast_nonneg k), Real.rpow_sub_one hd0.ne']
  field_simp

/-- `cnt` counts the `k ∈ [1, M)` with `fract(d^(α-1) k^α) < 1/d`, where `M = (N-1)/d + 1`. -/
private lemma cnt_eq {α : ℝ} {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    cnt α d N = ((range ((N - 1) / d + 1)).filter fun k : ℕ ↦ 1 ≤ k ∧
      Int.fract ((d : ℝ) ^ (α - 1) * (k : ℝ) ^ α) < 1 / d).card := by
  rw [cnt]
  symm
  refine card_nbij' (fun k ↦ d * k) (fun n ↦ n / d) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk ⊢
    obtain ⟨hkM, hk1, hfr⟩ := hk
    have hdk : d * k < N := by
      have : k ≤ (N - 1) / d := by omega
      have := (Nat.le_div_iff_mul_le (by omega)).mp this
      have hN : 1 ≤ N := by
        by_contra h; push Not at h
        have : N = 0 := by omega
        subst this; simp at this; omega
      rw [Nat.mul_comm] at this; omega
    refine ⟨hdk, by nlinarith, dvd_mul_right d k, ?_⟩
    rw [rpow_mul_split hd, dvd_floor_iff hd (by positivity)]; exact hfr
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨hnN, hn1, ⟨k, rfl⟩, hfl⟩ := hn
    have hd0 : 0 < d := by omega
    rw [Nat.mul_div_cancel_left k hd0]
    refine ⟨?_, ?_, ?_⟩
    · have : k ≤ (N - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by rw [Nat.mul_comm]; omega)
      omega
    · by_contra h; push Not at h; interval_cases k; simp at hn1
    · rw [rpow_mul_split hd, dvd_floor_iff hd (by positivity)] at hfl; exact hfl
  · intro k _; simp only; exact Nat.mul_div_cancel_left k (by omega)
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    exact Nat.mul_div_cancel' hn.2.2.1


/-- For a fixed `d ≥ 1`, the proportion of the `n` counted by `cnt` is `1 / d²`. -/
private lemma cnt_tendsto {α : ℝ} (hα : 0 < α) (hαZ : α ∉ Set.range ((↑) : ℤ → ℝ)) {d : ℕ}
    (hd : 1 ≤ d) : Tendsto (fun N : ℕ ↦ (cnt α d N : ℝ) / N) atTop (𝓝 (1 / (d : ℝ) ^ 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set c : ℝ := (d : ℝ) ^ (α - 1)
  have hc : 0 < c := by positivity
  set x : ℕ → ℝ := fun k ↦ c * (k : ℝ) ^ α
  have hW : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ range N,
      Complex.exp (((2 * π * (h : ℝ) * x n : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro h hh
    have hne : (h : ℝ) * c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hh) hc.ne'
    refine (weyl_rpow hα hαZ hne).congr fun N ↦
      congrArg (fun s ↦ (1 / (N : ℂ)) * s) (sum_congr rfl fun n _ ↦ ?_)
    rw [show 2 * π * (h : ℝ) * x n = 2 * π * ((h : ℝ) * c * (n : ℝ) ^ α) by simp only [x]; ring,
      phase_eq_exp]
  have hud := (MetaMathlibExt.weyl_criterion x).mpr hW 0 (1 / d) le_rfl (by positivity)
    (by rw [div_le_one hd0]; exact_mod_cast hd)
  simp only [sub_zero] at hud
  set M : ℕ → ℕ := fun N ↦ (N - 1) / d + 1
  have hM : Tendsto M atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b * d + 1, fun N hN ↦ ?_⟩
    simp only [M]
    have : b ≤ (N - 1) / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hG := hud.comp hM
  have hMN : Tendsto (fun N : ℕ ↦ (M N : ℝ) / N) atTop (𝓝 (1 / d)) := by
    have hlo : ∀ N : ℕ, 1 ≤ N → (1 / d : ℝ) - 1 / (d * N) ≤ (M N : ℝ) / N := by
      intro N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : N - 1 < d * M N := by
        simp only [M]; have := Nat.lt_mul_div_succ (N - 1) (show 0 < d by omega); linarith
      have h2 : ((N : ℝ) - 1) < d * M N := by
        have : ((N - 1 : ℕ) : ℝ) < ((d * M N : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub hN] at this; linarith
      rw [show (1 / d : ℝ) - 1 / (d * N) = ((N : ℝ) - 1) / (d * N) by field_simp,
        div_le_div_iff₀ (by positivity) hNr]
      nlinarith
    have hhi : ∀ N : ℕ, 1 ≤ N → (M N : ℝ) / N ≤ 1 / d + 1 / N := by
      intro N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : d * ((N - 1) / d) ≤ N - 1 := Nat.mul_div_le (N - 1) d
      have h2 : (d : ℝ) * (((N - 1) / d : ℕ) : ℝ) ≤ N := by
        have : ((d * ((N - 1) / d) : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub hN] at this; linarith
      have h3 : (((N - 1) / d : ℕ) : ℝ) / N ≤ 1 / d := by
        rw [div_le_div_iff₀ hNr hd0]; linarith
      simp only [M]; push_cast; rw [add_div]; linarith
    have hl1 : Tendsto (fun N : ℕ ↦ (1 / d : ℝ) - 1 / (d * N)) atTop (𝓝 (1 / d)) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (1 / (d : ℝ))
      simpa [one_div, mul_comm] using (tendsto_const_nhds (x := (1 / d : ℝ))).sub this
    have hl2 : Tendsto (fun N : ℕ ↦ (1 / d : ℝ) + 1 / N) atTop (𝓝 (1 / d)) := by
      simpa using (tendsto_const_nhds (x := (1 / d : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl1 hl2
      (eventually_atTop.mpr ⟨1, hlo⟩) (eventually_atTop.mpr ⟨1, hhi⟩)
  have hcnt : ∀ N : ℕ, (cnt α d N : ℝ) =
      (#{n ∈ range (M N) | 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < 1 / d} : ℝ) - 1 := by
    intro N
    rw [cnt_eq hd N]
    have h0 : 0 ∈ (range (M N)).filter (fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < 1 / d) := by
      simp only [mem_filter, mem_range, x, M]
      refine ⟨Nat.succ_pos _, Int.fract_nonneg _, ?_⟩
      rw [Nat.cast_zero, Real.zero_rpow hα.ne', mul_zero, Int.fract_zero]; positivity
    rw [← card_erase_add_one h0, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    congr 2
    ext k
    simp only [mem_filter, mem_erase, mem_range, x, M]
    constructor
    · rintro ⟨hk, hk1, hfr⟩; exact ⟨by omega, hk, Int.fract_nonneg _, hfr⟩
    · rintro ⟨hk0, hk, -, hfr⟩; exact ⟨hk, by omega, hfr⟩
  have key : Tendsto (fun N : ℕ ↦
      (#{n ∈ range (M N) | 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < 1 / d} : ℝ) / M N *
        ((M N : ℝ) / N) - 1 / N) atTop (𝓝 (1 / d * (1 / d) - 0)) :=
    (hG.mul hMN).sub tendsto_one_div_atTop_nhds_zero_nat
  rw [show (1 : ℝ) / (d : ℝ) ^ 2 = 1 / d * (1 / d) - 0 by ring]
  refine key.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hM0 : (0 : ℝ) < M N := by simp only [M]; positivity
  change _ = (cnt α d N : ℝ) / N
  rw [hcnt N, sub_div, div_mul_div_comm, mul_comm _ (M N : ℝ), mul_div_mul_left _ _ hM0.ne']


private lemma phase_add_int (x : ℝ) (m : ℤ) : phase (x + m) = phase x := by
  have := phase_sub_int x (-m); simpa using this

/-- **Counting small fractional parts.** If `δ ≤ 1/(8H)`, the `k ∈ s` with `fract (x k) < δ` number
at most `(4/H) (#s + 2 ∑_{1 ≤ r < H} ‖∑_{k ∈ s} e(r x_k)‖)`. -/
private lemma count_small {s : Finset ℕ} {x : ℕ → ℝ} {H : ℕ} (hH : 1 ≤ H) {δ : ℝ}
    (hδ : 8 * H * δ ≤ 1) :
    (#{k ∈ s | Int.fract (x k) < δ} : ℝ) ≤
      4 / H * (#s + 2 * ∑ r ∈ Ico 1 H, ‖∑ k ∈ s, phase (r * x k)‖) := by
  set bad := s.filter fun k ↦ Int.fract (x k) < δ
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  set z : ℕ → ℕ → ℂ := fun k h ↦ phase (h * x k)
  have hpt : ∀ k ∈ bad, (H : ℝ) / 2 ≤ ‖∑ h ∈ range H, z k h‖ := by
    intro k hk
    have hfr := (mem_filter.mp hk).2
    have hre : ∀ h ∈ range H, 1 / 2 ≤ (z k h).re := by
      intro h hh
      rw [mem_range] at hh
      have hz : z k h = phase (h * Int.fract (x k)) := by
        simp only [z]
        rw [show (h : ℝ) * x k = h * Int.fract (x k) + ((h * ⌊x k⌋ : ℤ) : ℝ) by
          push_cast; rw [Int.fract]; ring, phase_add_int]
      rw [hz, phase, Complex.exp_re]
      have hy0 : 0 ≤ 2 * π * (h * Int.fract (x k)) := by
        have := Int.fract_nonneg (x k); positivity
      have hy1 : 2 * π * (h * Int.fract (x k)) ≤ π / 3 := by
        have hhH : (h : ℝ) ≤ H := by exact_mod_cast hh.le
        have h1 : (h : ℝ) * Int.fract (x k) ≤ H * δ := by
          have := Int.fract_nonneg (x k)
          exact mul_le_mul hhH hfr.le this (by positivity)
        nlinarith [pi_pos]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      norm_num
      have hc : cos (π / 3) ≤ cos (2 * π * (h * Int.fract (x k))) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith [pi_pos]) hy1
      rw [Real.cos_pi_div_three] at hc
      linarith
    calc (H : ℝ) / 2 = ∑ _h ∈ range H, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ h ∈ range H, (z k h).re := sum_le_sum hre
      _ = (∑ h ∈ range H, z k h).re := (Complex.re_sum _ _).symm
      _ ≤ ‖∑ h ∈ range H, z k h‖ := Complex.re_le_norm _
  have hms := mean_square_le s H z (A := #s) (fun r ↦ ‖∑ k ∈ s, phase (r * x k)‖)
    (fun _ ↦ norm_nonneg _) (fun i _ ↦ by
      simp only [z]
      have : ∀ k ∈ s, phase (i * x k) * conj (phase (i * x k)) = 1 := fun k _ ↦ by
        rw [Complex.mul_conj', norm_phase]; simp
      rw [sum_congr rfl this]; simp)
    (fun i j hij hj ↦ by
      simp only [z]
      have : ∀ k ∈ s, phase (i * x k) * conj (phase (j * x k)) =
          conj (phase (((j - i : ℕ) : ℝ) * x k)) := fun k _ ↦ by
        rw [← phase_sub, Nat.cast_sub hij.le]
        have h := phase_sub 0 (((j : ℝ) - i) * x k)
        simp only [zero_sub, phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
        simp only [phase] at h ⊢
        rw [← h]; congr 1; push_cast; ring
      rw [sum_congr rfl this, ← map_sum, Complex.norm_conj])
  have hlow : (#bad : ℝ) * ((H : ℝ) / 2) ^ 2 ≤ ∑ k ∈ s, ‖∑ h ∈ range H, z k h‖ ^ 2 := by
    calc (#bad : ℝ) * ((H : ℝ) / 2) ^ 2 = ∑ _k ∈ bad, ((H : ℝ) / 2) ^ 2 := by simp
      _ ≤ ∑ k ∈ bad, ‖∑ h ∈ range H, z k h‖ ^ 2 :=
          sum_le_sum fun k hk ↦ pow_le_pow_left₀ (by positivity) (hpt k hk) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
  have := hlow.trans hms
  rw [show (#bad : ℝ) * ((H : ℝ) / 2) ^ 2 = H * ((#bad : ℝ) * H / 4) by ring] at this
  have h2 := le_of_mul_le_mul_left this hH0
  rw [div_mul_eq_mul_div, le_div_iff₀ hH0]
  linarith


private lemma three_quarters {c : ℝ} (hc2 : c ≤ 1 / 2) : ((3 : ℝ) / 4) ^ (1 - c) ≤ 7 / 8 := by
  have h1 : ((3 : ℝ) / 4) ^ (1 - c) ≤ ((3 : ℝ) / 4) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h2 : ((3 : ℝ) / 4) ^ (1 / 2 : ℝ) ≤ 7 / 8 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

/-- **Dyadic summation from `K₀`.** -/
private lemma dyadic_from {g : ℕ → ℂ} {C c : ℝ} {K₀ : ℕ} (hC : 0 ≤ C) (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hK₀ : 1 ≤ K₀)
    (hb : ∀ K L : ℕ, K₀ ≤ K → L ≤ K → ‖∑ n ∈ range L, g (K + n)‖ ≤ C * (K : ℝ) ^ (1 - c))
    (X : ℕ) : ‖∑ n ∈ Ico K₀ X, g n‖ ≤ 8 * C * (X : ℝ) ^ (1 - c) := by
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    have hX0 : 0 ≤ 8 * C * (X : ℝ) ^ (1 - c) := by positivity
    by_cases hX : X ≤ K₀
    · rw [Ico_eq_empty_of_le hX, sum_empty, norm_zero]; exact hX0
    push Not at hX
    by_cases hX2 : X ≤ 2 * K₀
    · rw [sum_Ico_eq_sum_range]
      have := hb K₀ (X - K₀) le_rfl (by omega)
      have hK : (K₀ : ℝ) ^ (1 - c) ≤ (X : ℝ) ^ (1 - c) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX.le) (by linarith)
      have : 0 ≤ C * (X : ℝ) ^ (1 - c) := by positivity
      nlinarith
    push Not at hX2
    set Y := X - X / 2
    have hYX : Y < X := by omega
    have hKY : K₀ ≤ Y := by simp only [Y]; omega
    have hsplit : ∑ n ∈ Ico K₀ X, g n = ∑ n ∈ Ico K₀ Y, g n + ∑ n ∈ range (X / 2), g (Y + n) := by
      rw [← sum_Ico_consecutive _ hKY hYX.le, add_right_inj, sum_Ico_eq_sum_range,
        show X - Y = X / 2 by simp only [Y]; omega]
    rw [hsplit]
    have h1 := ih Y hYX
    have h2 := hb Y (X / 2) hKY (by simp only [Y]; omega)
    have hYle : (Y : ℝ) ≤ 3 / 4 * X := by
      have : 4 * Y ≤ 3 * X := by simp only [Y]; omega
      have : (4 * Y : ℝ) ≤ 3 * X := by exact_mod_cast this
      linarith
    have hYp : (Y : ℝ) ^ (1 - c) ≤ 7 / 8 * (X : ℝ) ^ (1 - c) := by
      calc (Y : ℝ) ^ (1 - c) ≤ (3 / 4 * X : ℝ) ^ (1 - c) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hYle (by linarith)
        _ = ((3 : ℝ) / 4) ^ (1 - c) * (X : ℝ) ^ (1 - c) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
        _ ≤ _ := mul_le_mul_of_nonneg_right (three_quarters hc2) (by positivity)
    calc ‖∑ n ∈ Ico K₀ Y, g n + ∑ n ∈ range (X / 2), g (Y + n)‖ ≤
          ‖∑ n ∈ Ico K₀ Y, g n‖ + ‖∑ n ∈ range (X / 2), g (Y + n)‖ := norm_add_le _ _
      _ ≤ 8 * C * (Y : ℝ) ^ (1 - c) + C * (Y : ℝ) ^ (1 - c) := add_le_add h1 h2
      _ = 9 * C * (Y : ℝ) ^ (1 - c) := by ring
      _ ≤ 9 * C * (7 / 8 * (X : ℝ) ^ (1 - c)) := by gcongr
      _ ≤ 8 * C * (X : ℝ) ^ (1 - c) := by nlinarith

/-- `∑_{z < d ≤ X} 1/d² ≤ 1/z`. -/
private lemma sum_inv_sq_le {z : ℕ} (hz : 1 ≤ z) (X : ℕ) :
    ∑ d ∈ Ioc z X, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / z := by
  have key : ∀ X : ℕ, ∑ d ∈ Ioc z X, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / z - 1 / (max z X : ℕ) := by
    intro X
    induction X with
    | zero => simp
    | succ X ih =>
      by_cases hX : z ≤ X
      · rw [show Ioc z (X + 1) = insert (X + 1) (Ioc z X) by
          ext d; simp only [mem_insert, mem_Ioc]; omega, sum_insert (by simp)]
        rw [show max z (X + 1) = X + 1 by omega]
        rw [show max z X = X by omega] at ih
        have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hz.trans hX
        have : (1 : ℝ) / ((X + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / X - 1 / ((X + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith
        linarith
      · rw [show Ioc z (X + 1) = ∅ by ext d; simp only [mem_Ioc]; simp; omega, sum_empty]
        rw [show max z (X + 1) = z by omega]; simp
  have := key X
  have : (0 : ℝ) ≤ 1 / (max z X : ℕ) := by positivity
  linarith

/-- `∑_{1 ≤ d ≤ X} d^(c-1) ≤ X^c / c` for `0 < c ≤ 1`. -/
private lemma sum_rpow_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (X : ℕ) :
    ∑ d ∈ Icc 1 X, (d : ℝ) ^ (c - 1) ≤ (X : ℝ) ^ c / c := by
  induction X with
  | zero => simp [Real.zero_rpow hc.ne']
  | succ X ih =>
    rw [show Icc 1 (X + 1) = insert (X + 1) (Icc 1 X) by
      ext d; simp only [mem_insert, mem_Icc]; omega, sum_insert (by simp)]
    have hstep : ((X + 1 : ℕ) : ℝ) ^ (c - 1) ≤ (((X + 1 : ℕ) : ℝ) ^ c - (X : ℝ) ^ c) / c := by
      -- Bernoulli: `(1 - 1/(X+1))^c ≤ 1 - c/(X+1)`
      set y : ℝ := ((X + 1 : ℕ) : ℝ)
      have hy : (1 : ℝ) ≤ y := by
        simp only [y]; push_cast; linarith [(Nat.cast_nonneg X : (0 : ℝ) ≤ X)]
      have hy0 : (0 : ℝ) < y := by linarith
      have hb := rpow_one_add_le_one_add_mul_self (show -1 ≤ -1 / y by
        rw [neg_div, neg_le_neg_iff, div_le_one hy0]; exact hy) hc.le hc1
      have hX : (X : ℝ) = y * (1 + -1 / y) := by simp only [y]; push_cast; field_simp; ring
      rw [hX, Real.mul_rpow hy0.le
        (by rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hy0]; exact hy)]
      rw [le_div_iff₀ hc]
      have hyc : y ^ (c - 1) * y = y ^ c := by rw [← Real.rpow_add_one hy0.ne']; ring_nf
      have : y ^ c * (1 + -1 / y) ^ c ≤ y ^ c * (1 + c * (-1 / y)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      have e : y ^ c * (1 + c * (-1 / y)) = y ^ c - c * (y ^ (c - 1)) := by
        rw [← hyc]; field_simp; ring
      nlinarith
    calc _ ≤ (((X + 1 : ℕ) : ℝ) ^ c - (X : ℝ) ^ c) / c + (X : ℝ) ^ c / c := add_le_add hstep ih
      _ = _ := by ring


/-- Weyl sums `∑_{K₀ ≤ n < X} e(t n^β)` with `1 ≤ t ≤ K₀^A` are `O(X^(1-c))`. -/
private lemma sum_from_le {β : ℝ} (hβ : 0 < β) (hβZ : β ∉ Set.range ((↑) : ℤ → ℝ)) {A : ℝ}
    (hA : 0 ≤ A) : ∃ C c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ K₀ X : ℕ, 1 ≤ K₀ → ∀ t : ℝ, 1 ≤ t →
      t ≤ (K₀ : ℝ) ^ A → ‖∑ n ∈ Ico K₀ X, phase (t * (n : ℝ) ^ β)‖ ≤ 8 * C * (X : ℝ) ^ (1 - c) := by
  obtain ⟨C, c, hc, hb⟩ := expSum_bound hβ hβZ hA
  have hC : 1 ≤ C := by
    have := hb 1 1 le_rfl le_rfl 1 (by simp) (by simp)
    simpa [norm_phase] using this
  refine ⟨C, min c (1 / 2), lt_min hc (by norm_num), min_le_right _ _, by linarith,
    fun K₀ X hK₀ t ht1 ht2 ↦ ?_⟩
  refine dyadic_from (g := fun n ↦ phase (t * (n : ℝ) ^ β)) (by linarith) (lt_min hc (by norm_num))
    (min_le_right _ _) hK₀ (fun K L hK hLK ↦ ?_) X
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK₀.trans hK
  have h1 : (K : ℝ) ^ (-(β / 2)) ≤ t :=
    (Real.rpow_le_one_of_one_le_of_nonpos hKr (by linarith)).trans ht1
  have h2 : t ≤ (K : ℝ) ^ A :=
    ht2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hK) hA)
  have := hb K L (le_trans hK₀ hK) hLK t h1 h2
  push_cast
  refine this.trans (mul_le_mul_of_nonneg_left (rpow_mono_exp hKr ?_) (by linarith))
  linarith [min_le_left c (1 / 2)]

/-- Weyl sums over `[0, M)`, with the first `K₀` terms bounded trivially. -/
private lemma sum_range_le {β C c t : ℝ} {K₀ M : ℕ} (hC : 0 ≤ C)
    (h : ‖∑ n ∈ Ico K₀ M, phase (t * (n : ℝ) ^ β)‖ ≤ 8 * C * (M : ℝ) ^ (1 - c)) :
    ‖∑ n ∈ range M, phase (t * (n : ℝ) ^ β)‖ ≤ K₀ + 8 * C * (M : ℝ) ^ (1 - c) := by
  have h0 : 0 ≤ 8 * C * (M : ℝ) ^ (1 - c) := by positivity
  by_cases hM : M ≤ K₀
  · have := norm_sum_le_of_le (range M) fun n _ ↦ (norm_phase (t * (n : ℝ) ^ β)).le
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    have : (M : ℝ) ≤ K₀ := by exact_mod_cast hM
    linarith
  push Not at hM
  rw [← sum_range_add_sum_Ico _ hM.le]
  have := norm_sum_le_of_le (range K₀) fun n _ ↦ (norm_phase (t * (n : ℝ) ^ β)).le
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
  exact (norm_add_le _ _).trans (add_le_add this h)


private lemma M_le {N d : ℕ} (hd : 1 ≤ d) : (((N - 1) / d + 1 : ℕ) : ℝ) ≤ (N : ℝ) / d + 1 := by
  push_cast
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (((N - 1) / d : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / d := Nat.cast_div_le
  have h2 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have h3 : ((N - 1 : ℕ) : ℝ) / d ≤ (N : ℝ) / d := div_le_div_of_nonneg_right h2 hd0.le
  linarith

/-- **Regime I**: a divisor `16 ≤ d ≤ √N`. -/
private lemma regimeI {α : ℝ} (hα : 1 < α) (hαZ : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∃ C c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ N d : ℕ, 16 ≤ d → d * d ≤ N →
      (cnt α d N : ℝ) ≤ 64 * ((N : ℝ) / d + 1) / d + 8 * ((N : ℝ) ^ (1 / 4 : ℝ) + 1) +
        64 * C * ((N : ℝ) / d + 1) ^ (1 - c) := by
  obtain ⟨C, c, hc, hc2, hC, hs⟩ := sum_from_le (β := α) (by linarith) hαZ (A := 2 * α)
    (by linarith)
  refine ⟨C, c, hc, hc2, hC, fun N d hd hdN ↦ ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hdr : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hNr : (d : ℝ) * d ≤ N := by exact_mod_cast hdN
  have hN0 : (0 : ℝ) < N := by nlinarith
  set M := (N - 1) / d + 1
  set cd : ℝ := (d : ℝ) ^ (α - 1)
  have hcd : 1 ≤ cd := Real.one_le_rpow (by linarith) (by linarith)
  set H := d / 8
  have hH : 2 ≤ H := by omega
  have hHr : (d : ℝ) / 16 ≤ H := by
    have : d ≤ 16 * H := by omega
    have : (d : ℝ) ≤ 16 * H := by exact_mod_cast this
    linarith
  have hH0 : (0 : ℝ) < H := by linarith
  set K₀ := ⌈(N : ℝ) ^ (1 / 4 : ℝ)⌉₊
  have hK₀ : 1 ≤ K₀ := Nat.one_le_iff_ne_zero.mpr (by
    simp only [K₀, ne_eq, Nat.ceil_eq_zero, not_le]; positivity)
  have hK₀r : (K₀ : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (cnt α d N : ℝ) ≤
      (((range M).filter fun k : ℕ ↦ Int.fract (cd * (k : ℝ) ^ α) < 1 / d).card : ℝ) := by
    rw [cnt_eq hd1]
    exact_mod_cast card_le_card fun k hk ↦ by
      simp only [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.2⟩
  have h8 : 8 * (H : ℝ) * (1 / d) ≤ 1 := by
    have : 8 * H ≤ d := by omega
    have : (8 * H : ℝ) ≤ d := by exact_mod_cast this
    rw [mul_one_div, div_le_one hd0]; linarith
  have h2 := count_small (s := range M) (x := fun k ↦ cd * (k : ℝ) ^ α) (by omega : 1 ≤ H) h8
  have hdα : (d : ℝ) ^ α ≤ (K₀ : ℝ) ^ (2 * α) := by
    have hsq : (d : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by nlinarith)
    calc (d : ℝ) ^ α ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ α :=
          Real.rpow_le_rpow hd0.le hsq (by linarith)
      _ = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * α) := by
          rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le]; ring_nf
      _ ≤ (K₀ : ℝ) ^ (2 * α) := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by linarith)
  have h3 : ∀ r ∈ Ico 1 H, ‖∑ k ∈ range M, phase (r * (cd * (k : ℝ) ^ α))‖ ≤
      K₀ + 8 * C * (M : ℝ) ^ (1 - c) := by
    intro r hr
    rw [mem_Ico] at hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.1
    have hrd : (r : ℝ) ≤ d := by exact_mod_cast (show r ≤ d by omega)
    have ht1 : 1 ≤ (r : ℝ) * cd := by nlinarith
    have ht2 : (r : ℝ) * cd ≤ (K₀ : ℝ) ^ (2 * α) := by
      refine le_trans ?_ hdα
      calc (r : ℝ) * cd ≤ d * cd := mul_le_mul_of_nonneg_right hrd (by linarith)
        _ = (d : ℝ) ^ α := by
          simp only [cd]; rw [← Real.rpow_one_add' hd0.le (by linarith)]; ring_nf
    have := sum_range_le (β := α) (K₀ := K₀) (M := M) hC (hs K₀ M hK₀ ((r : ℝ) * cd) ht1 ht2)
    calc ‖∑ k ∈ range M, phase (r * (cd * (k : ℝ) ^ α))‖ =
          ‖∑ k ∈ range M, phase (r * cd * (k : ℝ) ^ α)‖ := by simp only [mul_assoc]
      _ ≤ _ := this
  have hsum : ∑ r ∈ Ico 1 H, ‖∑ k ∈ range M, phase (r * (cd * (k : ℝ) ^ α))‖ ≤
      H * (K₀ + 8 * C * (M : ℝ) ^ (1 - c)) := by
    refine (sum_le_sum h3).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((H - 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H 1
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hM : (M : ℝ) ≤ (N : ℝ) / d + 1 := M_le hd1
  have hMc : (M : ℝ) ^ (1 - c) ≤ ((N : ℝ) / d + 1) ^ (1 - c) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hM (by linarith)
  have h4H : 4 / (H : ℝ) ≤ 64 / d := by
    rw [div_le_div_iff₀ hH0 hd0]; linarith
  simp only [card_range] at h2
  calc (cnt α d N : ℝ) ≤ 4 / H * (M + 2 * ∑ r ∈ Ico 1 H,
        ‖∑ k ∈ range M, phase (r * (cd * (k : ℝ) ^ α))‖) := h1.trans h2
    _ ≤ 4 / H * (M + 2 * (H * (K₀ + 8 * C * (M : ℝ) ^ (1 - c)))) := by gcongr
    _ = 4 / H * M + 8 * (K₀ + 8 * C * (M : ℝ) ^ (1 - c)) := by field_simp; ring
    _ ≤ 64 / d * ((N : ℝ) / d + 1) + 8 * (((N : ℝ) ^ (1 / 4 : ℝ) + 1) +
          8 * C * ((N : ℝ) / d + 1) ^ (1 - c)) := by
        gcongr
    _ = _ := by ring


/-- **Regime II**: for fixed `k ≤ D₀`, the `d ∈ [D₀, D₁)` with `fract(k^α d^(α-1)) < 1/D₀`. -/
private lemma regimeII {α : ℝ} (hα : 1 < α) (hαZ : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∃ C c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ D₀ D₁ k : ℕ, 256 ≤ D₀ → 1 ≤ k → k ≤ D₀ →
      (((Ico D₀ D₁).filter fun d : ℕ ↦ Int.fract ((k : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / D₀).card
        : ℝ) ≤ 128 * D₁ / √(D₀ : ℝ) + 64 * C * (D₁ : ℝ) ^ (1 - c) := by
  have hβZ : α - 1 ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨m, hm⟩; exact hαZ ⟨m + 1, by push_cast; linarith⟩
  obtain ⟨C, c, hc, hc2, hC, hs⟩ := sum_from_le (β := α - 1) (by linarith) hβZ (A := α + 1)
    (by linarith)
  refine ⟨C, c, hc, hc2, hC, fun D₀ D₁ k hD₀ hk1 hkD ↦ ?_⟩
  have hD₀r : (256 : ℝ) ≤ D₀ := by exact_mod_cast hD₀
  have hS : 16 ≤ Nat.sqrt D₀ := Nat.le_sqrt.mpr (by omega)
  set H := Nat.sqrt D₀ / 8
  have hH : 2 ≤ H := by omega
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hSD : Nat.sqrt D₀ ≤ D₀ := Nat.sqrt_le_self D₀
  have h8 : 8 * (H : ℝ) * (1 / D₀) ≤ 1 := by
    have : 8 * H ≤ D₀ := by omega
    have : (8 * H : ℝ) ≤ D₀ := by exact_mod_cast this
    rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hHsq : √(D₀ : ℝ) / 32 ≤ H := by
    have h1 : √(D₀ : ℝ) < Nat.sqrt D₀ + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have := Nat.lt_succ_sqrt D₀
      have : (D₀ : ℝ) < ((Nat.sqrt D₀ + 1) * (Nat.sqrt D₀ + 1) : ℕ) := by exact_mod_cast this
      push_cast at this; nlinarith
    have h2 : Nat.sqrt D₀ ≤ 16 * H := by omega
    have h2' : (Nat.sqrt D₀ : ℝ) ≤ 16 * H := by exact_mod_cast h2
    have h3 : (16 : ℝ) ≤ Nat.sqrt D₀ := by exact_mod_cast hS
    linarith
  have hsq0 : 0 < √(D₀ : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h4H : 4 / (H : ℝ) ≤ 128 / √(D₀ : ℝ) := by
    rw [div_le_div_iff₀ hH0 hsq0]; linarith
  have h2 := count_small (s := Ico D₀ D₁) (x := fun d ↦ (k : ℝ) ^ α * (d : ℝ) ^ (α - 1))
    (by omega : 1 ≤ H) h8
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h3 : ∀ r ∈ Ico 1 H, ‖∑ d ∈ Ico D₀ D₁, phase (r * ((k : ℝ) ^ α * (d : ℝ) ^ (α - 1)))‖ ≤
      8 * C * (D₁ : ℝ) ^ (1 - c) := by
    intro r hr
    rw [mem_Ico] at hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.1
    have hkα : 1 ≤ (k : ℝ) ^ α := Real.one_le_rpow hk1r (by linarith)
    have ht1 : 1 ≤ (r : ℝ) * (k : ℝ) ^ α := by nlinarith
    have ht2 : (r : ℝ) * (k : ℝ) ^ α ≤ (D₀ : ℝ) ^ (α + 1) := by
      have hrD : (r : ℝ) ≤ D₀ := by exact_mod_cast (show r ≤ D₀ by omega)
      have hkD' : (k : ℝ) ^ α ≤ (D₀ : ℝ) ^ α :=
        Real.rpow_le_rpow (by linarith) (by exact_mod_cast hkD) (by linarith)
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      exact mul_le_mul hkD' hrD (by linarith) (by positivity)
    have := hs D₀ D₁ (by omega) ((r : ℝ) * (k : ℝ) ^ α) ht1 ht2
    calc ‖∑ d ∈ Ico D₀ D₁, phase (r * ((k : ℝ) ^ α * (d : ℝ) ^ (α - 1)))‖ =
          ‖∑ d ∈ Ico D₀ D₁, phase (r * (k : ℝ) ^ α * (d : ℝ) ^ (α - 1))‖ := by
          simp only [mul_assoc]
      _ ≤ _ := this
  have hsum : ∑ r ∈ Ico 1 H, ‖∑ d ∈ Ico D₀ D₁, phase (r * ((k : ℝ) ^ α * (d : ℝ) ^ (α - 1)))‖ ≤
      H * (8 * C * (D₁ : ℝ) ^ (1 - c)) := by
    refine (sum_le_sum h3).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((H - 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H 1
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hcard : ((Ico D₀ D₁).card : ℝ) ≤ D₁ := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le D₁ D₀
  calc _ ≤ 4 / (H : ℝ) * ((Ico D₀ D₁).card + 2 * ∑ r ∈ Ico 1 H,
        ‖∑ d ∈ Ico D₀ D₁, phase (r * ((k : ℝ) ^ α * (d : ℝ) ^ (α - 1)))‖) := h2
    _ ≤ 4 / H * (D₁ + 2 * (H * (8 * C * (D₁ : ℝ) ^ (1 - c)))) := by gcongr
    _ = 4 / H * D₁ + 64 * C * (D₁ : ℝ) ^ (1 - c) := by field_simp; ring
    _ ≤ 128 / √(D₀ : ℝ) * D₁ + 64 * C * (D₁ : ℝ) ^ (1 - c) := by gcongr
    _ = _ := by ring


/-- At most `L + 1` naturals `q` satisfy `x ≤ d q < x + L d`. -/
private lemma card_mul_mem_le {d : ℕ} (hd : 1 ≤ d) (s : Finset ℕ) {x L : ℝ} (hx : 0 ≤ x)
    (hL : 0 ≤ L)
    (h : ∀ q ∈ s, x ≤ d * q ∧ (d * q : ℝ) < x + L * d) : (#s : ℝ) ≤ L + 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub : s ⊆ Icc ⌈x / d⌉₊ ⌊x / d + L⌋₊ := by
    intro q hq
    obtain ⟨h1, h2⟩ := h q hq
    rw [mem_Icc]
    constructor
    · rw [Nat.ceil_le, div_le_iff₀ hd0]; linarith
    · apply Nat.le_floor
      rw [div_add' _ _ _ hd0.ne', le_div_iff₀ hd0]; linarith
  calc (#s : ℝ) ≤ #(Icc ⌈x / d⌉₊ ⌊x / d + L⌋₊) := by exact_mod_cast card_le_card hsub
    _ ≤ L + 1 := by
      rw [Nat.card_Icc]
      have h1 : (⌊x / d + L⌋₊ : ℝ) ≤ x / d + L := Nat.floor_le (by positivity)
      have h2 : x / d ≤ (⌈x / d⌉₊ : ℝ) := Nat.le_ceil _
      rcases le_or_gt ⌈x / d⌉₊ (⌊x / d + L⌋₊ + 1) with h | h
      · rw [Nat.cast_sub h]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le h.le]; push_cast; linarith

/-- `(x+1)^p - x^p ≤ p (x+1)^(p-1)` for `p ≥ 1`, `x ≥ 0`. -/
private lemma rpow_succ_sub_le {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    (x + 1) ^ p - x ^ p ≤ p * (x + 1) ^ (p - 1) := by
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ p) (fun y ↦ p * y ^ (p - 1))
    (by linarith : x < x + 1) (Real.continuous_rpow_const (by linarith)).continuousOn
    (fun y _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp))
  simp only [add_sub_cancel_left, div_one] at he
  rw [← he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hξ.1]) hξ.2.le
    (by linarith)) (by linarith)

/-- **The case `α < 1`.** `cnt α d N ≤ C N / d² + N^α / d`, and `cnt α d N = 0` once `N^α ≤ d`. -/
private lemma small_alpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N d : ℕ, 1 ≤ d → 1 ≤ N →
      (cnt α d N : ℝ) ≤ C * N / (d : ℝ) ^ 2 + (N : ℝ) ^ α / d ∧
      ((N : ℝ) ^ α ≤ d → cnt α d N = 0) := by
  set p := 1 / α
  have hp : 1 ≤ p := by rw [le_div_iff₀ hα0]; linarith
  refine ⟨p * 2 ^ (p - 1), by positivity, fun N d hd hN ↦ ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set S := (range N).filter fun n ↦ 1 ≤ n ∧ d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊
  have hS : cnt α d N = #S := rfl
  have hmem {n : ℕ} (hn : n ∈ S) : n < N ∧ 1 ≤ n ∧ d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊ := by
    simpa [S] using hn
  have hm1 {n : ℕ} (hn : n ∈ S) : 1 ≤ ⌊(n : ℝ) ^ α⌋₊ := by
    have := (hmem hn).2.1
    exact Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast this) hα0.le)
  have hmlt {n : ℕ} (hn : n ∈ S) : (⌊(n : ℝ) ^ α⌋₊ : ℝ) < (N : ℝ) ^ α := by
    have h1 := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) α)
    have h2 : (n : ℝ) ^ α < (N : ℝ) ^ α :=
      Real.rpow_lt_rpow (Nat.cast_nonneg _) (by exact_mod_cast (hmem hn).1) hα0
    linarith
  constructor
  swap
  · intro hNd
    rw [hS, card_eq_zero, filter_eq_empty_iff]
    intro n hn hP
    have hnS : n ∈ S := mem_filter.mpr ⟨hn, hP⟩
    have h1 := Nat.le_of_dvd (hm1 hnS) (hmem hnS).2.2.2
    have : (d : ℝ) ≤ ⌊(n : ℝ) ^ α⌋₊ := by exact_mod_cast h1
    linarith [hmlt hnS]
  -- fibres by `j = ⌊n^α⌋ / d`
  set J := ⌊(N : ℝ) ^ α⌋₊ / d
  have hmaps : ∀ n ∈ S, ⌊(n : ℝ) ^ α⌋₊ / d ∈ Icc 1 J := by
    intro n hn
    obtain ⟨-, -, -, hdm⟩ := hmem hn
    rw [mem_Icc]
    constructor
    · obtain ⟨j, hj⟩ := hdm
      have := hm1 hn
      rw [hj, Nat.mul_div_cancel_left _ (by omega)]
      by_contra h; push Not at h; interval_cases j; rw [mul_zero] at hj; omega
    · apply Nat.div_le_div_right
      exact Nat.le_floor (by linarith [hmlt hn, Nat.floor_le (Real.rpow_nonneg
        (Nat.cast_nonneg n) α)])
  have hfib : ∀ j ∈ Icc 1 J, ((S.filter fun n : ℕ ↦ ⌊(n : ℝ) ^ α⌋₊ / d = j).card : ℝ) ≤
      p * 2 ^ (p - 1) * (N : ℝ) ^ (1 - α) / d + 1 := by
    intro j hj
    rw [mem_Icc] at hj
    set F := S.filter fun n : ℕ ↦ ⌊(n : ℝ) ^ α⌋₊ / d = j
    have hdj : ((d * j : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) ^ α := by
      have h1 : d * j ≤ ⌊(N : ℝ) ^ α⌋₊ := by
        have := Nat.mul_div_le ⌊(N : ℝ) ^ α⌋₊ d
        calc d * j ≤ d * J := Nat.mul_le_mul_left d hj.2
          _ ≤ _ := this
      have h2 : ((d * j : ℕ) : ℝ) ≤ (N : ℝ) ^ α :=
        (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hNr hα0.le
      linarith
    have hx0 : (0 : ℝ) ≤ ((d * j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hℓ : (((d * j : ℕ) : ℝ) + 1) ^ p - ((d * j : ℕ) : ℝ) ^ p ≤
        p * 2 ^ (p - 1) * (N : ℝ) ^ (1 - α) := by
      refine (rpow_succ_sub_le hp hx0).trans ?_
      have : (((d * j : ℕ) : ℝ) + 1) ^ (p - 1) ≤ (2 * (N : ℝ) ^ α) ^ (p - 1) :=
        Real.rpow_le_rpow (by positivity) hdj (by linarith)
      have e : (2 * (N : ℝ) ^ α) ^ (p - 1) = 2 ^ (p - 1) * (N : ℝ) ^ (1 - α) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2; simp only [p]; field_simp
      rw [e] at this
      nlinarith [show (0 : ℝ) ≤ p by linarith]
    -- the fibre, divided by `d`, lies in an interval of length `ℓ / d`
    have hinj : Set.InjOn (fun n ↦ n / d) F := by
      intro a ha b hb hab
      have ha' := (hmem (mem_filter.mp ha).1).2.2.1
      have hb' := (hmem (mem_filter.mp hb).1).2.2.1
      simp only at hab
      rw [← Nat.div_mul_cancel ha', ← Nat.div_mul_cancel hb', hab]
    have hcard : (#F : ℝ) = #(F.image fun n ↦ n / d) := by
      rw [card_image_of_injOn hinj]
    rw [hcard]
    have hℓ0 : 0 ≤ ((((d * j : ℕ) : ℝ) + 1) ^ p - ((d * j : ℕ) : ℝ) ^ p) / d := by
      have : ((d * j : ℕ) : ℝ) ^ p ≤ (((d * j : ℕ) : ℝ) + 1) ^ p :=
        Real.rpow_le_rpow hx0 (by linarith) (by linarith)
      exact div_nonneg (by linarith) hd0.le
    refine (card_mul_mem_le hd _ (Real.rpow_nonneg hx0 p) hℓ0 fun q hq ↦ ?_).trans ?_
    · obtain ⟨n, hnF, rfl⟩ := mem_image.mp hq
      have hnS := (mem_filter.mp hnF).1
      have hj' := (mem_filter.mp hnF).2
      obtain ⟨-, -, hdn, hdm⟩ := hmem hnS
      have hfl : ⌊(n : ℝ) ^ α⌋₊ = d * j := by
        rw [← hj', Nat.mul_div_cancel' hdm]
      have hnq : ((d * (n / d) : ℕ) : ℝ) = n := by rw [Nat.mul_div_cancel' hdn]
      push_cast at hnq ⊢
      rw [hnq]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hnα : (n : ℝ) = ((n : ℝ) ^ α) ^ p := by
        rw [← Real.rpow_mul hn0]; simp only [p]; field_simp; simp
      constructor
      · have h1 : ((d * j : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
          rw [← hfl]; exact Nat.floor_le (by positivity)
        rw [hnα]
        push_cast at h1
        exact Real.rpow_le_rpow (by positivity) h1 (by linarith)
      · have h2 : (n : ℝ) ^ α < ((d * j : ℕ) : ℝ) + 1 := by
          rw [← hfl]; exact Nat.lt_floor_add_one _
        rw [hnα, div_mul_cancel₀ _ hd0.ne', add_sub_cancel]
        push_cast at h2 ⊢
        exact Real.rpow_lt_rpow (by positivity) h2 (by linarith)
    · have := div_le_div_of_nonneg_right hℓ hd0.le
      linarith
  have hJ : (#(Icc 1 J) : ℝ) ≤ (N : ℝ) ^ α / d := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc (J : ℝ) ≤ (⌊(N : ℝ) ^ α⌋₊ : ℝ) / d := Nat.cast_div_le
      _ ≤ (N : ℝ) ^ α / d := div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hd0.le
  rw [hS, card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ j ∈ Icc 1 J, ((S.filter fun n : ℕ ↦ ⌊(n : ℝ) ^ α⌋₊ / d = j).card : ℝ) ≤
        ∑ _j ∈ Icc 1 J, (p * 2 ^ (p - 1) * (N : ℝ) ^ (1 - α) / d + 1) := sum_le_sum hfib
    _ = #(Icc 1 J) * (p * 2 ^ (p - 1) * (N : ℝ) ^ (1 - α) / d + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ α / d * (p * 2 ^ (p - 1) * (N : ℝ) ^ (1 - α) / d + 1) := by gcongr
    _ = p * 2 ^ (p - 1) * ((N : ℝ) ^ α * (N : ℝ) ^ (1 - α)) / (d : ℝ) ^ 2 + (N : ℝ) ^ α / d := by
        ring
    _ = _ := by rw [← Real.rpow_add (by linarith)]; simp


/-- `∑_{1 ≤ d ≤ X} 1/d ≤ 2 √X`. -/
private lemma sum_inv_le (X : ℕ) : ∑ d ∈ Icc 1 X, (1 : ℝ) / d ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
  have h := sum_rpow_le (c := 1 / 2) (by norm_num) (by norm_num) X
  have h2 : ∑ d ∈ Icc 1 X, (1 : ℝ) / d ≤ ∑ d ∈ Icc 1 X, (d : ℝ) ^ (1 / 2 - 1 : ℝ) := by
    refine sum_le_sum fun d hd ↦ ?_
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    rw [one_div, ← Real.rpow_neg_one]
    exact rpow_mono_exp hd1 (by norm_num)
  linarith [show (X : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (X : ℝ) ^ (1 / 2 : ℝ) by ring]

/-- Eventually `A N^(1-η) ≤ ε N`. -/
private lemma eventually_rpow_le {A η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, A * (N : ℝ) ^ (1 - η) ≤ ε * N := by
  have h : Tendsto (fun N : ℕ ↦ A * (N : ℝ) ^ (-η)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul A
  filter_upwards [h.eventually (ge_mem_nhds hε), eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have e : (N : ℝ) ^ (1 - η) = (N : ℝ) ^ (-η) * N := by
    rw [show 1 - η = -η + 1 by ring, Real.rpow_add_one hN0.ne']
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hN hN0.le

/-- **The tail for `α < 1`.** -/
private lemma tail_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, ∀ᶠ N : ℕ in atTop, ∑ d ∈ Ioc z N, (cnt α d N : ℝ) ≤ ε * N := by
  obtain ⟨C, hC, hb⟩ := small_alpha hα0 hα1
  set z : ℕ := ⌈2 * C / ε⌉₊ + 1
  have hz1 : 1 ≤ z := by omega
  have hzC : C / z ≤ ε / 2 := by
    have hz : 2 * C / ε < z := by
      have := Nat.le_ceil (2 * C / ε); push_cast [z]; linarith
    have hz0 : (0 : ℝ) < z := by exact_mod_cast hz1
    rw [div_lt_iff₀ hε] at hz
    rw [div_le_iff₀ hz0]; linarith
  set η := (1 - α) / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hexp : 0 < 1 - α * (1 + η) := by simp only [η]; nlinarith
  refine ⟨z, ?_⟩
  filter_upwards [eventually_rpow_le (A := 1 / η)
    (by simp only [η] at hexp ⊢; linarith : 0 < 1 - α * (1 + η))
    (by positivity : 0 < ε / 2), eventually_ge_atTop 1] with N hN hN1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set X := ⌊(N : ℝ) ^ α⌋₊
  have hterm : ∀ d ∈ Ioc z N, (cnt α d N : ℝ) ≤ C * N / (d : ℝ) ^ 2 +
      (if d ≤ X then (N : ℝ) ^ α * (1 / d) else 0) := by
    intro d hd
    have hd1 : 1 ≤ d := by have := (mem_Ioc.mp hd).1; omega
    obtain ⟨h1, h2⟩ := hb N d hd1 hN1
    split_ifs with hdX
    · rw [mul_one_div]; exact h1
    · have : (N : ℝ) ^ α ≤ d := by
        push Not at hdX
        exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hdX)
      rw [h2 this]; push_cast; positivity
  have hs1 : ∑ d ∈ Ioc z N, C * N / (d : ℝ) ^ 2 ≤ ε / 2 * N := by
    have := sum_inv_sq_le hz1 N
    calc ∑ d ∈ Ioc z N, C * N / (d : ℝ) ^ 2 = C * N * ∑ d ∈ Ioc z N, (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun d _ ↦ by ring
      _ ≤ C * N * (1 / z) := by gcongr
      _ = C / z * N := by ring
      _ ≤ ε / 2 * N := by gcongr
  have hs2 : ∑ d ∈ Ioc z N, (if d ≤ X then (N : ℝ) ^ α * (1 / d) else 0) ≤
      1 / η * (N : ℝ) ^ (α * (1 + η)) := by
    calc ∑ d ∈ Ioc z N, (if d ≤ X then (N : ℝ) ^ α * (1 / d) else 0) ≤
          ∑ d ∈ Icc 1 X, (N : ℝ) ^ α * (1 / d) := by
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun _ _ _ ↦ by positivity
          simp only [mem_filter, mem_Ioc] at hd; rw [mem_Icc]; omega
      _ = (N : ℝ) ^ α * ∑ d ∈ Icc 1 X, (d : ℝ) ^ (-1 : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun d _ ↦ by rw [Real.rpow_neg_one, one_div]
      _ ≤ (N : ℝ) ^ α * ((X : ℝ) ^ η / η) := by
          gcongr
          refine le_trans (sum_le_sum fun d hd ↦ ?_) (sum_rpow_le hη (by simp only [η]; linarith) X)
          exact rpow_mono_exp (by exact_mod_cast (mem_Icc.mp hd).1) (by linarith)
      _ ≤ (N : ℝ) ^ α * (((N : ℝ) ^ α) ^ η / η) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = 1 / η * (N : ℝ) ^ (α * (1 + η)) := by
          rw [← Real.rpow_mul (by positivity), mul_add, mul_one, Real.rpow_add (by positivity)]
          ring
  have hN' : 1 / η * (N : ℝ) ^ (α * (1 + η)) ≤ ε / 2 * N := by
    have := hN
    rwa [show 1 - (1 - α * (1 + η)) = α * (1 + η) by ring] at this
  calc ∑ d ∈ Ioc z N, (cnt α d N : ℝ) ≤ ∑ d ∈ Ioc z N, (C * N / (d : ℝ) ^ 2 +
        (if d ≤ X then (N : ℝ) ^ α * (1 / d) else 0)) := sum_le_sum hterm
    _ = _ + _ := sum_add_distrib
    _ ≤ ε / 2 * N + ε / 2 * N := add_le_add hs1 (hs2.trans hN')
    _ = ε * N := by ring


/-- `∑_{1 ≤ d ≤ X} 1/d ≤ X^η / η`. -/
private lemma sum_inv_le_rpow {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (X : ℕ) :
    ∑ d ∈ Icc 1 X, (1 : ℝ) / d ≤ (X : ℝ) ^ η / η := by
  refine le_trans (sum_le_sum fun d hd ↦ ?_) (sum_rpow_le hη hη1 X)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  rw [one_div, ← Real.rpow_neg_one]
  exact rpow_mono_exp hd1 (by linarith)

/-- Large divisors: swap the roles of `d` and `k = n / d`. -/
private lemma swap_bound (α : ℝ) {N S : ℕ} (hS : N < (S + 1) * (S + 1)) :
    ∑ d ∈ Ioc S N, (cnt α d N : ℝ) ≤ ∑ k ∈ Icc 1 S,
      (((Ico (S + 1) (N / k + 1)).filter fun d : ℕ ↦
        Int.fract ((k : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / ((S + 1 : ℕ) : ℝ)).card : ℝ) := by
  set Q : ℕ → ℕ → Prop := fun d k ↦ k * d < N ∧
    Int.fract ((k : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / ((S + 1 : ℕ) : ℝ)
  have h1 : ∀ d ∈ Ioc S N, (cnt α d N : ℝ) ≤ (((Icc 1 S).filter fun k ↦ Q d k).card : ℝ) := by
    intro d hd
    rw [mem_Ioc] at hd
    have hd1 : 1 ≤ d := by omega
    rw [cnt_eq hd1]
    refine Nat.cast_le.mpr (card_le_card fun k hk ↦ ?_)
    simp only [mem_filter, mem_range, mem_Icc, Q] at hk ⊢
    obtain ⟨hkM, hk1, hfr⟩ := hk
    have hkd : k * d < N := by
      have : k ≤ (N - 1) / d := by omega
      have := (Nat.le_div_iff_mul_le (by omega)).mp this
      omega
    refine ⟨⟨hk1, ?_⟩, hkd, ?_⟩
    · by_contra h; push Not at h
      have : (S + 1) * (S + 1) ≤ k * d := Nat.mul_le_mul h hd.1
      omega
    · rw [mul_comm]
      refine hfr.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast hd.1
  have h2 : ∑ d ∈ Ioc S N, (((Icc 1 S).filter fun k ↦ Q d k).card : ℝ) =
      ∑ k ∈ Icc 1 S, (((Ioc S N).filter fun d ↦ Q d k).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    exact sum_comm
  refine (sum_le_sum h1).trans (h2.le.trans (sum_le_sum fun k hk ↦ ?_))
  refine Nat.cast_le.mpr (card_le_card fun d hd ↦ ?_)
  simp only [mem_filter, mem_Ioc, mem_Ico, Q] at hd ⊢
  obtain ⟨⟨hSd, -⟩, hkd, hfr⟩ := hd
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  refine ⟨⟨by omega, ?_⟩, hfr⟩
  have : d ≤ N / k := (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; omega)
  omega


private lemma sum_pow_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {N S : ℕ}
    (hSN : (S : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 S, (2 * (N : ℝ) / d) ^ (1 - c) ≤ 2 / c * (N : ℝ) ^ (1 - c / 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∀ d ∈ Icc 1 S,
      (2 * (N : ℝ) / d) ^ (1 - c) = (2 * (N : ℝ)) ^ (1 - c) * (d : ℝ) ^ (c - 1) := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    rw [Real.div_rpow (by positivity) hd0.le, div_eq_mul_inv, ← Real.rpow_neg hd0.le]; ring_nf
  rw [sum_congr rfl e, ← mul_sum]
  have h1 := sum_rpow_le hc hc1 S
  have h2 : (S : ℝ) ^ c ≤ (N : ℝ) ^ (c / 2) := by
    calc (S : ℝ) ^ c ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ c := Real.rpow_le_rpow (by positivity) hSN hc.le
      _ = (N : ℝ) ^ (c / 2) := by rw [← Real.rpow_mul hN0.le]; ring_nf
  have h3 : (2 * (N : ℝ)) ^ (1 - c) ≤ 2 * (N : ℝ) ^ (1 - c) := by
    rw [Real.mul_rpow (by norm_num) hN0.le]
    gcongr
    calc (2 : ℝ) ^ (1 - c) ≤ 2 ^ (1 : ℝ) := rpow_mono_exp (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  calc (2 * (N : ℝ)) ^ (1 - c) * ∑ d ∈ Icc 1 S, (d : ℝ) ^ (c - 1) ≤
        2 * (N : ℝ) ^ (1 - c) * ((N : ℝ) ^ (c / 2) / c) := by
        gcongr; exact h1.trans (div_le_div_of_nonneg_right h2 hc.le)
    _ = 2 / c * ((N : ℝ) ^ (1 - c) * (N : ℝ) ^ (c / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hN0]; ring_nf

/-- **The tail for `α > 1`.** -/
private lemma tail_gt_one {α : ℝ} (hα : 1 < α) (hαZ : α ∉ Set.range ((↑) : ℤ → ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ z : ℕ, ∀ᶠ N : ℕ in atTop, ∑ d ∈ Ioc z N, (cnt α d N : ℝ) ≤ ε * N := by
  obtain ⟨C₁, c₁, hc₁, hc₁2, hC₁, hI⟩ := regimeI hα hαZ
  obtain ⟨C₂, c₂, hc₂, hc₂2, hC₂, hII⟩ := regimeII hα hαZ
  set z : ℕ := max 16 ⌈256 / ε⌉₊
  have hz16 : 16 ≤ z := le_max_left _ _
  have hz : 64 / (z : ℝ) ≤ ε / 4 := by
    have h1 : 256 / ε ≤ (z : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
    rw [div_le_iff₀ hz0]; rw [div_le_iff₀ hε] at h1; linarith
  set η := min (min (c₁ / 2) (c₂ / 2)) (3 / 16)
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  set A := 128 + 16 + 2 * 64 * C₁ / c₁ + 2048 + 2 * 64 * C₂ / c₂
  refine ⟨z, ?_⟩
  filter_upwards [eventually_rpow_le (A := A) hη (by positivity : 0 < ε / 2),
    eventually_ge_atTop ((z + 256) * (z + 256))] with N hN hNbig
  have hN1 : 1 ≤ N := le_trans (Nat.mul_pos (by positivity) (by positivity)) hNbig
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  set S := Nat.sqrt N
  have hSS : S * S ≤ N := Nat.sqrt_le N
  have hS1 : N < (S + 1) * (S + 1) := Nat.lt_succ_sqrt N
  have hzS : z + 256 ≤ S := Nat.le_sqrt.mpr hNbig
  have hSN : S ≤ N := Nat.sqrt_le_self N
  have hSr : (S : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : S ^ 2 ≤ N))
  have hNpow : ∀ e : ℝ, e ≤ 1 - η → (N : ℝ) ^ e ≤ (N : ℝ) ^ (1 - η) :=
    fun e he ↦ rpow_mono_exp hNr he
  have hη1 : η ≤ c₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ c₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ 3 / 16 := min_le_right _ _
  -- regime I
  have hpartI : ∑ d ∈ Ioc z S, (cnt α d N : ℝ) ≤ ε / 4 * N +
      (128 + 16 + 2 * 64 * C₁ / c₁) * (N : ℝ) ^ (1 - η) := by
    have hterm : ∀ d ∈ Ioc z S, (cnt α d N : ℝ) ≤ 64 * N * (1 / (d : ℝ) ^ 2) + 64 * (1 / d) +
        16 * (N : ℝ) ^ (1 / 4 : ℝ) + 64 * C₁ * (2 * (N : ℝ) / d) ^ (1 - c₁) := by
      intro d hd
      rw [mem_Ioc] at hd
      have hd16 : 16 ≤ d := by omega
      have hdd : d * d ≤ N := le_trans (Nat.mul_le_mul hd.2 hd.2) hSS
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hdN : (d : ℝ) ≤ N := by exact_mod_cast hd.2.trans hSN
      have h2 : (N : ℝ) / d + 1 ≤ 2 * N / d := by
        rw [div_add_one hd0.ne', div_le_div_iff_of_pos_right hd0]; linarith
      have hq : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hNr (by norm_num)
      have := hI N d hd16 hdd
      have h3 : ((N : ℝ) / d + 1) ^ (1 - c₁) ≤ (2 * (N : ℝ) / d) ^ (1 - c₁) :=
        Real.rpow_le_rpow (by positivity) h2 (by linarith)
      have h4 : 64 * ((N : ℝ) / d + 1) / d = 64 * N * (1 / (d : ℝ) ^ 2) + 64 * (1 / d) := by
        field_simp
      nlinarith
    have hS' : ∀ f : ℕ → ℝ, (∀ d, 0 ≤ f d) → ∑ d ∈ Ioc z S, f d ≤ ∑ d ∈ Icc 1 S, f d :=
      fun f hf ↦ sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
        rw [mem_Ioc] at hd; rw [mem_Icc]; omega) fun d _ _ ↦ hf d
    have t0 : ∑ d ∈ Ioc z S, 64 * N * (1 / (d : ℝ) ^ 2) ≤ ε / 4 * N := by
      rw [← mul_sum]
      have := sum_inv_sq_le (by omega : 1 ≤ z) S
      calc 64 * (N : ℝ) * ∑ d ∈ Ioc z S, 1 / (d : ℝ) ^ 2 ≤ 64 * N * (1 / z) := by gcongr
        _ = 64 / z * N := by ring
        _ ≤ ε / 4 * N := by gcongr
    have t1 : ∑ d ∈ Ioc z S, 64 * (1 / (d : ℝ)) ≤ 128 * (N : ℝ) ^ (1 - η) := by
      rw [← mul_sum]
      have h := (hS' (fun d ↦ 1 / (d : ℝ)) fun d ↦ by positivity).trans (sum_inv_le S)
      have h2 : (S : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
        refine le_trans
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hSN) (by norm_num))
          (hNpow _ (by linarith))
      nlinarith
    have t2 : ∑ d ∈ Ioc z S, 16 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ 16 * (N : ℝ) ^ (1 - η) := by
      rw [sum_const, nsmul_eq_mul]
      have hc : ((Ioc z S).card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Nat.card_Ioc]
        exact le_trans (by exact_mod_cast Nat.sub_le S z) hSr
      have : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
        rw [← Real.rpow_add hN0]; exact hNpow _ (by linarith)
      have hq : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
      nlinarith
    have t3 : ∑ d ∈ Ioc z S, 64 * C₁ * (2 * (N : ℝ) / d) ^ (1 - c₁) ≤
        2 * 64 * C₁ / c₁ * (N : ℝ) ^ (1 - η) := by
      rw [← mul_sum]
      have h := (hS' (fun d ↦ (2 * (N : ℝ) / d) ^ (1 - c₁)) fun d ↦ by positivity).trans
        (sum_pow_le hc₁ (by linarith) hSr hN1)
      have h2 : (N : ℝ) ^ (1 - c₁ / 2) ≤ (N : ℝ) ^ (1 - η) := hNpow _ (by linarith)
      calc 64 * C₁ * ∑ d ∈ Ioc z S, (2 * (N : ℝ) / d) ^ (1 - c₁) ≤
            64 * C₁ * (2 / c₁ * (N : ℝ) ^ (1 - c₁ / 2)) := by gcongr
        _ ≤ 64 * C₁ * (2 / c₁ * (N : ℝ) ^ (1 - η)) := by gcongr
        _ = _ := by ring
    calc ∑ d ∈ Ioc z S, (cnt α d N : ℝ) ≤ ∑ d ∈ Ioc z S, (64 * N * (1 / (d : ℝ) ^ 2) +
          64 * (1 / d) + 16 * (N : ℝ) ^ (1 / 4 : ℝ) + 64 * C₁ * (2 * (N : ℝ) / d) ^ (1 - c₁)) :=
          sum_le_sum hterm
      _ = (∑ d ∈ Ioc z S, 64 * N * (1 / (d : ℝ) ^ 2)) + (∑ d ∈ Ioc z S, 64 * (1 / (d : ℝ))) +
          (∑ d ∈ Ioc z S, 16 * (N : ℝ) ^ (1 / 4 : ℝ)) +
          (∑ d ∈ Ioc z S, 64 * C₁ * (2 * (N : ℝ) / d) ^ (1 - c₁)) := by
          simp only [sum_add_distrib]
      _ ≤ ε / 4 * N + 128 * (N : ℝ) ^ (1 - η) + 16 * (N : ℝ) ^ (1 - η) +
          2 * 64 * C₁ / c₁ * (N : ℝ) ^ (1 - η) := by linarith
      _ = _ := by ring
  -- regime II
  have hpartII : ∑ d ∈ Ioc S N, (cnt α d N : ℝ) ≤
      (2048 + 2 * 64 * C₂ / c₂) * (N : ℝ) ^ (1 - η) := by
    refine (swap_bound α hS1).trans ?_
    have hD0 : 256 ≤ S + 1 := ((Nat.le_add_left 256 z).trans hzS).trans (Nat.le_succ S)
    have hsqS : (N : ℝ) ^ (1 / 4 : ℝ) ≤ √((S + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h : (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((S + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
        have : (N : ℝ) < ((S : ℝ) + 1) * ((S : ℝ) + 1) := by exact_mod_cast hS1
        calc (N : ℝ) ≤ ((S : ℝ) + 1) * ((S : ℝ) + 1) := this.le
          _ = ((S + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      calc (N : ℝ) ^ (1 / 4 : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hN0.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)
    have hq0 : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hN34 : (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [div_eq_iff hq0.ne', ← Real.rpow_add hN0]; norm_num
    have hterm : ∀ k ∈ Icc 1 S, (((Ico (S + 1) (N / k + 1)).filter fun d : ℕ ↦
        Int.fract ((k : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / ((S + 1 : ℕ) : ℝ)).card : ℝ) ≤
        256 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 / (k : ℝ)) + 64 * C₂ * (2 * (N : ℝ) / k) ^ (1 - c₂) := by
      intro k hk
      obtain ⟨hk1, hkS⟩ := mem_Icc.mp hk
      have h := hII (S + 1) (N / k + 1) k hD0 hk1 (by omega)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast hkS.trans hSN
      have hD1 : ((N / k + 1 : ℕ) : ℝ) ≤ 2 * N / k := by
        push_cast
        have h1 : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
        have h2 : (1 : ℝ) ≤ (N : ℝ) / k := by rw [le_div_iff₀ hk0]; linarith
        have h3 : 2 * (N : ℝ) / k = (N : ℝ) / k + (N : ℝ) / k := by ring
        linarith
      have hsq0 : 0 < √((S + 1 : ℕ) : ℝ) := lt_of_lt_of_le hq0 hsqS
      have e1 : 128 * ((N / k + 1 : ℕ) : ℝ) / √((S + 1 : ℕ) : ℝ) ≤
          256 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 / (k : ℝ)) := by
        calc 128 * ((N / k + 1 : ℕ) : ℝ) / √((S + 1 : ℕ) : ℝ) ≤
              128 * (2 * N / k) / (N : ℝ) ^ (1 / 4 : ℝ) := by
              gcongr
          _ = 256 * ((N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) * (1 / (k : ℝ)) := by ring
          _ = _ := by rw [hN34]
      have e2 : 64 * C₂ * ((N / k + 1 : ℕ) : ℝ) ^ (1 - c₂) ≤
          64 * C₂ * (2 * (N : ℝ) / k) ^ (1 - c₂) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hD1 (by linarith))
          (by positivity)
      linarith
    have hs1 : ∑ k ∈ Icc 1 S, 256 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 / (k : ℝ)) ≤
        2048 * (N : ℝ) ^ (1 - η) := by
      rw [← mul_sum]
      have h1 := sum_inv_le_rpow (η := 1 / 8) (by norm_num) (by norm_num) S
      have h2 : (S : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
        calc (S : ℝ) ^ (1 / 8 : ℝ) ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hSr (by norm_num)
          _ = _ := by rw [← Real.rpow_mul hN0.le]; norm_num
      have h3 : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
        rw [← Real.rpow_add hN0]; exact hNpow _ (by linarith)
      calc 256 * (N : ℝ) ^ (3 / 4 : ℝ) * ∑ k ∈ Icc 1 S, (1 / (k : ℝ)) ≤
            256 * (N : ℝ) ^ (3 / 4 : ℝ) * ((N : ℝ) ^ (1 / 16 : ℝ) / (1 / 8)) := by
            gcongr; exact h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))
        _ = 2048 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ)) := by ring
        _ ≤ _ := by gcongr
    have hs2 : ∑ k ∈ Icc 1 S, 64 * C₂ * (2 * (N : ℝ) / k) ^ (1 - c₂) ≤
        2 * 64 * C₂ / c₂ * (N : ℝ) ^ (1 - η) := by
      rw [← mul_sum]
      have h := sum_pow_le hc₂ (by linarith) hSr hN1
      have h2 : (N : ℝ) ^ (1 - c₂ / 2) ≤ (N : ℝ) ^ (1 - η) := hNpow _ (by linarith)
      calc 64 * C₂ * ∑ k ∈ Icc 1 S, (2 * (N : ℝ) / k) ^ (1 - c₂) ≤
            64 * C₂ * (2 / c₂ * (N : ℝ) ^ (1 - c₂ / 2)) := by gcongr
        _ ≤ 64 * C₂ * (2 / c₂ * (N : ℝ) ^ (1 - η)) := by gcongr
        _ = _ := by ring
    calc _ ≤ ∑ k ∈ Icc 1 S, (256 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 / (k : ℝ)) +
          64 * C₂ * (2 * (N : ℝ) / k) ^ (1 - c₂)) := sum_le_sum hterm
      _ = _ + _ := sum_add_distrib
      _ ≤ 2048 * (N : ℝ) ^ (1 - η) + 2 * 64 * C₂ / c₂ * (N : ℝ) ^ (1 - η) := add_le_add hs1 hs2
      _ = _ := by ring
  rw [← sum_Ioc_consecutive _ (show z ≤ S by omega) hSN]
  have : A * (N : ℝ) ^ (1 - η) = (128 + 16 + 2 * 64 * C₁ / c₁) * (N : ℝ) ^ (1 - η) +
      (2048 + 2 * 64 * C₂ / c₂) * (N : ℝ) ^ (1 - η) := by simp only [A]; ring
  have hεN : 0 ≤ ε * N := by positivity
  rw [show ε / 4 * (N : ℝ) = 1 / 4 * (ε * N) by ring] at hpartI
  rw [show ε / 2 * (N : ℝ) = 1 / 2 * (ε * N) by ring] at hN
  linarith


/-- `∑_{d ≥ 1} μ(d) / d² = 6 / π²`. -/
private lemma hasSum_moebius_div_sq :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (μ n : ℝ) / (n : ℝ) ^ 2) (6 / π ^ 2) := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hz := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h2
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta h2, riemannZeta_two] at hz
  have hL : LSeries (fun n ↦ (μ n : ℂ)) 2 = ((6 / π ^ 2 : ℝ) : ℂ) := by
    rw [eq_inv_of_mul_eq_one_right hz]
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    push_cast; field_simp
  have hs := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h2).LSeriesHasSum
  rw [hL] at hs
  have hre := Complex.hasSum_re hs
  rw [Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [hn, ↓reduceIte]
    rw [LSeries.term_of_ne_zero hn, show ((n : ℂ) ^ (2 : ℂ)) = ((n ^ 2 : ℕ) : ℂ) by
      norm_cast]
    push_cast
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re]

/-- The divisors `d > z` contribute little, uniformly in `N`. -/
private lemma tail_small {α : ℝ} (hα : 0 < α) (hαZ : α ∉ Set.range ((↑) : ℤ → ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ z : ℕ, ∀ᶠ N : ℕ in atTop, ∑ d ∈ Ioc z N, (cnt α d N : ℝ) ≤ ε * N := by
  rcases lt_trichotomy α 1 with h | h | h
  · exact tail_lt_one hα h hε
  · exact absurd ⟨1, by simp [h]⟩ hαZ
  · exact tail_gt_one h hαZ hε

/-- Möbius inversion of the coprimality condition. -/
private lemma count_eq (α : ℝ) (N : ℕ) :
    ((#{n ∈ range N | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊} : ℕ) : ℝ) =
      ∑ d ∈ range (N + 1), (μ d : ℝ) * cnt α d N := by
  have key (n : ℕ) (hn : n ∈ range N) : (if 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊ then (1 : ℝ) else 0) =
      ∑ d ∈ range (N + 1), (μ d : ℝ) *
        (if 1 ≤ n ∧ d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊ then 1 else 0) := by
    set m := ⌊(n : ℝ) ^ α⌋₊
    by_cases h1 : 1 ≤ n
    · have hg : 0 < n.gcd m := Nat.gcd_pos_of_pos_left _ h1
      have hdiv : ∑ d ∈ (n.gcd m).divisors, (μ d : ℝ) = if n.gcd m = 1 then 1 else 0 := by
        have := congrArg (fun f : ArithmeticFunction ℤ ↦ (f (n.gcd m) : ℝ)) moebius_mul_coe_zeta
        simp only [coe_mul_zeta_apply] at this
        push_cast at this
        rw [this]; split_ifs with h
        · rw [h]; simp
        · simp [ArithmeticFunction.one_apply_ne h]
      have hsub : (n.gcd m).divisors ⊆ range (N + 1) := fun d hd ↦ by
        have := Nat.divisor_le hd
        have := Nat.gcd_le_left m h1
        simp only [mem_range] at hn ⊢; omega
      rw [← sum_subset hsub (fun d _ hd ↦ ?_)]
      · simp only [h1, true_and, Nat.Coprime]
        rw [← hdiv]
        refine sum_congr rfl fun d hd ↦ ?_
        rw [Nat.mem_divisors, Nat.dvd_gcd_iff] at hd
        simp [hd.1]
      · rw [Nat.mem_divisors, Nat.dvd_gcd_iff] at hd
        simp only [h1, true_and]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h, hg.ne'⟩ hd), mul_zero]
    · simp [h1]
  rw [card_filter, Nat.cast_sum, sum_congr rfl fun n hn ↦ by push_cast; exact key n hn, sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← mul_sum, cnt, card_filter, Nat.cast_sum]
  push_cast; rfl

private theorem density_main {α : ℝ} (hα : 0 < α) (hαZ : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊}.HasDensity (6 / Real.pi ^ 2) := by
  rw [Set.hasDensity_nat_iff]
  have hset (N : ℕ) : {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊} ∩ Set.Iio N =
      ↑((range N).filter fun n ↦ 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊) := by
    ext n; simp [and_comm]
  simp only [hset, Set.ncard_coe_finset, count_eq]
  set f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (μ n : ℝ) / (n : ℝ) ^ 2
  have hcnt0 (N : ℕ) : cnt α 0 N = 0 := by
    rw [cnt, card_eq_zero, filter_eq_empty_iff]
    rintro n - ⟨h1, h0, -⟩
    rw [zero_dvd_iff] at h0; omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z₁, hz₁⟩ := tail_small hα hαZ (show 0 < ε / 4 by positivity)
  obtain ⟨z₂, hz₂⟩ := Metric.tendsto_atTop.mp hasSum_moebius_div_sq.tendsto_sum_nat (ε / 4)
    (by positivity)
  set z := max z₁ z₂
  have hfin : Tendsto (fun N : ℕ ↦ ∑ d ∈ range (z + 1), (μ d : ℝ) * cnt α d N / N) atTop
      (𝓝 (∑ d ∈ range (z + 1), f d)) := by
    refine tendsto_finsetSum _ fun d _ ↦ ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [f, hcnt0]
    · simp only [f, hd.ne', ite_false, mul_div_assoc, div_eq_mul_one_div (μ d : ℝ)]
      exact (cnt_tendsto hα hαZ hd).const_mul _
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hfin (ε / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hz₁
  refine ⟨max (max N₀ N₁) (z + 1), fun N hN ↦ ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hzN : z + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsplit := sum_range_add_sum_Ico (fun d ↦ (μ d : ℝ) * cnt α d N) (show z + 1 ≤ N + 1 by omega)
  rw [show Ico (z + 1) (N + 1) = Ioc z N by ext; simp] at hsplit
  have htail : |∑ d ∈ Ioc z N, (μ d : ℝ) * cnt α d N| ≤ ε / 4 * N := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ ↦ ?_).trans
      ((sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (le_max_left _ _))
        fun _ _ _ ↦ by positivity).trans (hN₁ N hN1)))
    rw [abs_mul]
    have : |(μ d : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast this
    exact (mul_le_of_le_one_left (abs_nonneg _) this).trans
      (le_of_eq (abs_of_nonneg (by positivity)))
  have h1 := hN₀ N hN0
  have h2 := hz₂ (z + 1) (by omega)
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [← hsplit, add_div]
  have h3 : |(∑ d ∈ Ioc z N, (μ d : ℝ) * cnt α d N) / N| ≤ ε / 4 := by
    rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]; exact htail
  rw [← sum_div] at h1
  calc _ = |((∑ d ∈ range (z + 1), (μ d : ℝ) * cnt α d N) / N - ∑ d ∈ range (z + 1), f d) +
        (∑ d ∈ range (z + 1), f d - 6 / π ^ 2) +
        (∑ d ∈ Ioc z N, (μ d : ℝ) * cnt α d N) / N| := by congr 1; ring
    _ ≤ _ := abs_add_three _ _ _
    _ < ε := by simp only [f] at h1; linarith


/--
Resolved true: Bergelson and Richter proved (Theorem 1) that if `f` belongs to a Hardy field, `log t
log₄ t ≺ f(t)` and `t^{j-1} ≺ f(t) ≺ t^j` for some `j ∈ ℕ`, then the `n` with `gcd(n, ⌊f(n)⌋) = 1`
have natural density `6/π²`; `f(t) = t^α` with `α > 0` not an integer satisfies both conditions with
`j = ⌈α⌉`. erdosproblems.com/1149 lists the problem as proved. Source: T. F. Bloom, Erdős Problems,
Problem #1149, https://www.erdosproblems.com/1149 (status PROVED); resolution: V. Bergelson and F.
K. Richter, On the density of coprime tuples of the form (n, ⌊f_1(n)⌋, ..., ⌊f_k(n)⌋), where f_1,
..., f_k are functions from a Hardy field, in Number Theory - Diophantine Problems, Uniform
Distribution and Applications, Springer (2017), 109-135, Theorem 1 (for f in a Hardy field with log
t log₄ t ≺ f(t) and t^{j-1} ≺ f(t) ≺ t^j for some j ∈ ℕ, the n with gcd(n, ⌊f(n)⌋) = 1 have density
6/π²; f(t) = t^α, α > 0 not an integer, satisfies both conditions with j = ⌈α⌉);
erdosproblems.com/1149, arXiv:1611.08044.
-/
public theorem coprimeFloorPowerDensity_holds : coprimeFloorPowerDensity :=
  fun _ hα hαZ ↦ density_main hα hαZ

end MathlibExt.NumberTheory.CoprimeFloorPowerDensityErdosProblem1149Wanted
