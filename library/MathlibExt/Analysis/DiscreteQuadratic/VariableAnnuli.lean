/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.DiscreteQuadratic.MaximalAverages
public import MathlibExt.Analysis.DiscreteQuadratic.QuadraticSums
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole

/-!
# Discrete quadratic Hilbert kernels with variable radii
-/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteQuadratic

noncomputable section

open Finset
open scoped ComplexConjugate

/-- The quadratically modulated Hilbert kernel for distances in `[N, 2N)`. -/
def kernel (N : ℕ) (a : ℝ) (k : ℤ) : ℂ :=
  if N ≤ k.natAbs ∧ k.natAbs < 2 * N then phase (a * (k : ℝ) ^ 2) / k else 0

/-- One annulus of the quadratically modulated Hilbert transform. -/
def annulus (f : ℤ →₀ ℂ) (x : ℤ) (N : ℕ) (a : ℝ) : ℂ :=
  ∑ y ∈ f.support, f y * kernel N a (x - y)

/-- A rational approximation at scale `N`, with denominator and scaled error at most
`N ^ (1 / 100)`. -/
def IsMajor (a : ℝ) (N : ℕ) (r : ℚ) : Prop :=
  r.den ^ 100 ≤ N ∧ (|a - r| * (N : ℝ) ^ 2) ^ 100 ≤ N

open scoped Matrix.Norms.L2Operator

private lemma kernel_zero {N : ℕ} {k : ℤ} (a : ℝ) (h : 2 * N ≤ k.natAbs) :
    kernel N a k = 0 := by simp [kernel, not_lt.mpr h]

private lemma kernel_bound (N : ℕ) (a : ℝ) (k : ℤ) :
    ‖kernel N a k‖ ≤ 2 / (N + 1 : ℝ) := by
  unfold kernel
  split
  · rename_i h
    rw [norm_div, norm_phase, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast]
    have hk : 0 < (k.natAbs : ℝ) := by exact_mod_cast (show 0 < k.natAbs by omega)
    rw [div_le_div_iff₀ hk (by positivity), one_mul]
    exact_mod_cast (show N + 1 ≤ 2 * k.natAbs by omega)
  · rw [norm_zero]; positivity

private def entry (N M : ℕ) (a b : ℝ) (h : ℤ) : ℂ :=
  ∑ z ∈ Icc (-(2 * (M : ℤ))) (2 * M), kernel N a (h + z) * conj (kernel M b z)

private lemma entry_zero {N M : ℕ} {h : ℤ} (a b : ℝ) (hm : M ≤ N) (hh : 4 * N < h.natAbs) :
    entry N M a b h = 0 := by
  apply sum_eq_zero
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := mem_Icc.mp hz
  rw [kernel_zero a (by omega), zero_mul]

private lemma entry_bound (N M : ℕ) (a b : ℝ) (h : ℤ) :
    ‖entry N M a b h‖ ≤ 16 / (N + 1 : ℝ) := by
  let I := Icc (-(2 * (M : ℤ))) (2 * M)
  have hI : (I.card : ℝ) ≤ 4 * ((M : ℝ) + 1) := by
    exact_mod_cast (show I.card ≤ 4 * (M + 1) by unfold I; rw [Int.card_Icc]; omega)
  calc
    _ ≤ ∑ _ ∈ I, (2 / (N + 1 : ℝ)) * (2 / (M + 1 : ℝ)) := by
      apply norm_sum_le_of_le
      intro z _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (kernel_bound _ _ _) (kernel_bound _ _ _) (norm_nonneg _) (by positivity)
    _ ≤ 4 * ((M : ℝ) + 1) * ((2 / (N + 1 : ℝ)) * (2 / (M + 1 : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by field_simp; ring

private def gram (R : ℤ → ℕ) (a : ℤ → ℝ) (x y : ℤ) : ℂ :=
  entry (R x) (R y) (a x) (a y) (x - y)

private lemma gram_eq (R : ℤ → ℕ) (a : ℤ → ℝ) (x y : ℤ) (Y : Finset ℤ)
    (hY : ∀ z : ℤ, (y - z).natAbs ≤ 2 * R y → z ∈ Y) :
    (∑ z ∈ Y, kernel (R x) (a x) (x - z) * conj (kernel (R y) (a y) (y - z))) =
      gram R a x y := by
  let S := Y.filter fun z => (y - z).natAbs ≤ 2 * R y
  rw [← sum_subset (show S ⊆ Y from filter_subset _ _) (by
    intro z hz hz'
    have hn : 2 * R y < (y - z).natAbs := lt_of_not_ge fun h => hz' (mem_filter.mpr ⟨hz, h⟩)
    rw [kernel_zero (a y) hn.le, map_zero, mul_zero])]
  unfold gram entry
  refine sum_bij' (fun z _ => y - z) (fun t _ => y - t) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have := (mem_filter.mp hz).2
    rw [mem_Icc]
    omega
  · intro t ht
    obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
    have h : (y - (y - t)).natAbs ≤ 2 * R y := by omega
    exact mem_filter.mpr ⟨hY _ h, h⟩
  · intros; omega
  · intros; omega
  · intro z _
    rw [show x - y + (y - z) = x - z by omega]

private lemma gram_upper (X : Finset ℤ) (R : ℤ → ℕ) (a : ℤ → ℝ) (τ : ℝ) (ht : 0 < τ)
    (hr : ∀ x ∈ X, ∑ y ∈ X.filter (fun y => R y ≤ R x), ‖gram R a x y‖ ≤ τ) :
    ∃ B : Matrix X X ℝ, (∀ i j, 0 ≤ B i j) ∧
      (∀ i j : X, R j ≤ R i → ‖gram R a i j‖ ≤ B i j) ∧ ‖B‖ ^ 2 ≤ 40 * 64 * τ := by
  let B : Matrix X X ℝ := Matrix.of fun x y => if R y ≤ R x then ‖gram R a x y‖ else 0
  have hn (i j : X) : 0 ≤ B i j := by unfold B; rw [Matrix.of_apply]; split <;> positivity
  refine ⟨B, hn, fun i j h => by simp [B, h], ?_⟩
  apply small_mass X X (fun x => 4 * R x) B (by norm_num) ht.le
  · intro x
    simp_rw [abs_of_nonneg (hn x _)]
    have h := hr x x.property
    rw [sum_filter, ← sum_coe_sort X] at h
    exact h
  · intro x y
    rw [abs_of_nonneg (hn x y)]
    by_cases hy : R y ≤ R x
    · dsimp only [B, Matrix.of_apply, gram]
      rw [ite_eq_left hy, average, Matrix.of_apply]
      by_cases hd : ((x : ℤ) - y).natAbs ≤ 4 * R x
      · rw [ite_eq_left hd]
        refine (entry_bound _ _ _ _ _).trans ?_
        push_cast
        field_simp
        linarith
      · rw [ite_eq_right hd, entry_zero _ _ hy (lt_of_not_ge hd), norm_zero, mul_zero]
    · have h : B x y = 0 := by simp [B, hy]
      rw [h]
      exact mul_nonneg (by norm_num) (average_nonneg _ _ _ _ _)

private lemma annulus_bound (X : Finset ℤ) (R : ℤ → ℕ) (a : ℤ → ℝ)
    (f : ℤ →₀ ℂ) (τ : ℝ) (ht : 0 < τ)
    (hr : ∀ x ∈ X, ∑ y ∈ X.filter (fun y => R y ≤ R x), ‖gram R a x y‖ ≤ τ) :
    windowNorm X (fun x => annulus f x (R x) (a x)) ≤
      11 * τ ^ (1 / 4 : ℝ) * windowNorm f.support f := by
  -- The input matrix must include the entire support of every row, even where `f` vanishes.
  let Y := f.support ∪ X.biUnion fun y => Icc (y - 2 * R y) (y + 2 * R y)
  have hf : f.support ⊆ Y := subset_union_left
  let K (x z : ℤ) := kernel (R x) (a x) (x - z)
  let A : Matrix X Y ℂ := Matrix.of fun x z => K x z
  obtain ⟨B, hn, hb, hnorm⟩ := gram_upper X R a τ ht hr
  have hA : ‖A‖ ^ 2 ≤ 2 * ‖B‖ := by
    apply norm_sq_of_gram A B (fun i => R i) hn
    intro i j hij
    refine le_trans (le_of_eq (congrArg norm ?_)) (hb i j hij)
    rw [Matrix.mul_apply]
    simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, K]
    rw [sum_coe_sort Y (fun z => kernel (R i) (a i) (i - z) *
      conj (kernel (R j) (a j) (j - z)))]
    apply gram_eq
    intro z hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨j, j.property, mem_Icc.mpr (by omega)⟩)
  have hnormA : ‖A‖ ≤ 11 * τ ^ (1 / 4 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [mul_pow, ← Real.rpow_mul_natCast ht.le]
    norm_num
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) hA 2]
  have he (x : ℤ) : annulus f x (R x) (a x) = ∑ z ∈ Y, K x z * f z := by
    unfold annulus
    simp_rw [mul_comm (f _) (kernel _ _ _)]
    exact sum_subset hf fun z _ hz => by rw [Finsupp.notMem_support_iff.mp hz, mul_zero]
  simp_rw [he]
  refine (windowNorm_mul X Y K f).trans ?_
  rw [windowNorm_support _ _ hf]
  exact mul_le_mul_of_nonneg_right hnormA (Real.sqrt_nonneg _)

/-! ### Summation against a reciprocal weight

Each half of the odd kernel is a positive combination of interval indicators. Its total
coefficient is `1 / N`, so a bound on interval sums can be applied twice to a Gram entry.
-/

private def tailWeight (N j : ℕ) : ℝ := if j < 2 * N then 1 / (j : ℝ) else 0

private def coeff (N j : ℕ) : ℝ := tailWeight N j - tailWeight N (j + 1)

private lemma coeff_nonneg {N j : ℕ} (h : j ∈ Ico N (2 * N)) : 0 ≤ coeff N j := by
  obtain ⟨hj, hj'⟩ := mem_Ico.mp h
  have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  unfold coeff tailWeight
  rw [ite_eq_left hj', sub_nonneg]
  split
  · exact one_div_le_one_div_of_le hp (by push_cast; linarith)
  · positivity

private lemma coeff_sum {N m : ℕ} (hm : m < 2 * N) :
    ∑ j ∈ Ico m (2 * N), coeff N j = 1 / (m : ℝ) := by
  have h := sum_Ico_sub (tailWeight N) hm.le
  simp only [sum_sub_distrib] at h
  unfold coeff
  rw [sum_sub_distrib]
  have ht : tailWeight N m = 1 / (m : ℝ) := ite_eq_left hm
  have he : tailWeight N (2 * N) = 0 := by simp [tailWeight]
  linarith

private def half (N : ℕ) (k : ℤ) : ℂ :=
  ∑ j ∈ Ico N (2 * N), if (N : ℤ) ≤ k ∧ k ≤ (j : ℤ) then (coeff N j : ℂ) else 0

private lemma half_eq (N : ℕ) (k : ℤ) :
    half N k = if (N : ℤ) ≤ k ∧ k < 2 * (N : ℤ) then 1 / (k : ℂ) else 0 := by
  unfold half
  split
  · rename_i hk
    rw [← sum_filter, show (Ico N (2 * N)).filter (fun j : ℕ => (N : ℤ) ≤ k ∧ k ≤ (j : ℤ)) =
        Ico k.toNat (2 * N) by ext; simp only [mem_filter, mem_Ico]; omega,
      ← Complex.ofReal_sum, coeff_sum (by omega), Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  · rename_i hk
    exact sum_eq_zero fun j hj => ite_eq_right (by have := mem_Ico.mp hj; omega)

/-- The odd Hilbert kernel on the annulus `N ≤ |k| < 2N`. -/
private def weight (N : ℕ) (k : ℤ) : ℂ :=
  if N ≤ k.natAbs ∧ k.natAbs < 2 * N then 1 / (k : ℂ) else 0

private lemma weight_eq (N : ℕ) (k : ℤ) : weight N k = half N k - half N (-k) := by
  rw [half_eq, half_eq, weight]
  split_ifs <;> first | omega | simp

/-- The modulation multiplies the odd Hilbert weight by the corresponding phase. -/
private lemma kernel_eq (N : ℕ) (a : ℝ) (k : ℤ) :
    kernel N a k = weight N k * phase (a * k ^ 2) := by
  unfold kernel weight
  split <;> ring

private lemma half_sum {N : ℕ} (hN : 0 < N) (l u h : ℤ) (s : Bool) (g : ℤ → ℂ)
    (B : ℝ) (hb : ∀ i j : ℤ, l ≤ i → j ≤ u → ‖∑ z ∈ Icc i j, g z‖ ≤ B) :
    ‖∑ z ∈ Icc l u, half N (if s then h + z else -(h + z)) * g z‖ ≤ B / N := by
  let k (z : ℤ) := if s then h + z else -(h + z)
  have hd (m : ℕ) : ‖∑ z ∈ (Icc l u).filter (fun z => (N : ℤ) ≤ k z ∧ k z ≤ (m : ℤ)),
      g z‖ ≤ B := by
    cases s
    · have he : (Icc l u).filter (fun z => (N : ℤ) ≤ k z ∧ k z ≤ (m : ℤ)) =
          Icc (max l (-m - h)) (min u (-N - h)) := by
        ext z
        simp [k]
        omega
      rw [he]
      exact hb _ _ (le_max_left _ _) (min_le_left _ _)
    · have he : (Icc l u).filter (fun z => (N : ℤ) ≤ k z ∧ k z ≤ (m : ℤ)) =
          Icc (max l (N - h)) (min u (m - h)) := by
        ext z
        simp [k]
        omega
      rw [he]
      exact hb _ _ (le_max_left _ _) (min_le_left _ _)
  unfold half
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ Ico N (2 * N), coeff N j * B := by
      apply norm_sum_le_of_le
      intro j hj
      have hj' := coeff_nonneg hj
      simp_rw [ite_mul, zero_mul]
      rw [← sum_filter, ← mul_sum, norm_mul, Complex.norm_of_nonneg hj']
      exact mul_le_mul_of_nonneg_left (hd j) hj'
    _ = _ := by rw [← sum_mul, coeff_sum (by omega)]; ring

/-- An interval sum bound gains `2 / N` after insertion of a shifted odd Hilbert weight. -/
private lemma weighted_sum {N : ℕ} (hN : 0 < N) (l u h : ℤ) (g : ℤ → ℂ)
    (B : ℝ) (hb : ∀ i j : ℤ, l ≤ i → j ≤ u → ‖∑ z ∈ Icc i j, g z‖ ≤ B) :
    ‖∑ z ∈ Icc l u, weight N (h + z) * g z‖ ≤ 2 * B / N := by
  simp_rw [weight_eq, sub_mul, sum_sub_distrib]
  rw [two_mul, add_div]
  exact (norm_sub_le _ _).trans (add_le_add (half_sum hN l u h true g B hb)
    (half_sum hN l u h false g B hb))

private lemma entry_cancel {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (a b : ℝ) (h : ℤ)
    (τ : ℝ) (hb : ∀ l u : ℤ, -(2 * (M : ℤ)) ≤ l → u ≤ 2 * (M : ℤ) →
      ‖∑ z ∈ Icc l u, phase ((a - b) * z ^ 2 + 2 * h * a * z)‖ ≤ τ * M) :
    ‖entry N M a b h‖ ≤ 4 * τ / N := by
  let g (z : ℤ) := phase ((a - b) * z ^ 2 + 2 * h * a * z)
  let G (z : ℤ) := weight M (0 + z) * g z
  have ht (l u : ℤ) (hl : -(2 * (M : ℤ)) ≤ l) (hu : u ≤ 2 * (M : ℤ)) :
      ‖∑ z ∈ Icc l u, G z‖ ≤ 2 * τ := by
    refine (weighted_sum hM l u 0 g (τ * M) fun i j hi hj =>
      hb i j (hl.trans hi) (hj.trans hu)).trans ?_
    exact le_of_eq (by field_simp)
  have he : entry N M a b h = phase (a * h ^ 2) *
      ∑ z ∈ Icc (-(2 * (M : ℤ))) (2 * M), weight N (h + z) * G z := by
    unfold entry
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    have hw : conj (weight M z) = weight M z := by unfold weight; split <;> simp
    have hp : phase (a * (((h + z : ℤ) : ℝ)) ^ 2) * conj (phase (b * z ^ 2)) =
        phase (a * h ^ 2) * g z := by
      unfold g
      rw [← phase_sub, ← AddChar.map_add_eq_mul, Int.cast_add]
      ring_nf
    rw [kernel_eq, kernel_eq, map_mul (starRingEnd ℂ), hw]
    unfold G
    rw [zero_add]
    linear_combination weight N (h + z) * weight M z * hp
  rw [he, norm_mul, norm_phase, one_mul]
  refine (weighted_sum hN _ _ h G (2 * τ) ht).trans ?_
  exact le_of_eq (by ring)

/-! ### Exceptional offsets -/

open MetaMathlibExt

private def Resonant (D : ℝ) (M : ℕ) (a b : ℝ) (h : ℤ) : Prop :=
  ∃ (p : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ D ^ 3 ∧
    |(a - b) - p / (q : ℝ)| * (M : ℝ) ^ 2 ≤ D ^ 5 ∧
    distToNearestInt (h * (2 * q * a)) * M ≤ D ^ 8

private lemma entry_resonant {D : ℝ} (hd : 100000000 ≤ D) {M N : ℕ}
    (hm : D ^ 21 ≤ M) (hmn : M ≤ N) (a b : ℝ) (h : ℤ)
    (he : 4 / D / N < ‖entry N M a b h‖) : Resonant D M a b h := by
  have hd' : 0 < D := by linarith
  have hp : 0 < M := Nat.cast_pos.mp ((by positivity : 0 < D ^ 21).trans_le hm)
  have hn := hp.trans_le hmn
  have hex : ∃ l u : ℤ, -(2 * (M : ℤ)) ≤ l ∧ u ≤ 2 * (M : ℤ) ∧
      D⁻¹ * M ≤ ‖∑ z ∈ Icc l u, phase ((a - b) * z ^ 2 + 2 * h * a * z)‖ := by
    by_contra! hab
    apply (not_le.mpr he)
    rw [div_eq_mul_inv 4 D]
    exact entry_cancel hn hp a b h D⁻¹ fun l u hl hu => (hab l u hl hu).le
  obtain ⟨l, u, hl, hu, hs⟩ := hex
  have hsize : 100000000 ≤ (D⁻¹) ^ 20 * M := by
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (by rwa [← pow_succ'])
  obtain ⟨p, q, hq, hv, hr, hc⟩ := inverse_quadratic (a - b) (2 * h * a) D⁻¹ M l u
    (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hsize hl hu hs
  refine ⟨p, q, hq, ?_, ?_, ?_⟩
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hv
    exact hv.trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (pow_succ' D 2).symm)
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
    exact hr.trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (pow_succ' D 4).symm)
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hc
    rw [show (h : ℝ) * (2 * q * a) = q * (2 * h * a) by ring]
    exact hc.trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (pow_succ' D 7).symm)

private lemma div_den_bound (r : ℚ) {m : ℕ} (hm : 0 < m) :
    (r / m).den ≤ r.den * m := by
  have he : r / m = (r.num : ℚ) / ((r.den * m : ℕ) : ℤ) := by
    push_cast
    rw [← div_div, Rat.num_div_den]
  rw [he, Rat.intCast_div_eq_divInt]
  have ht := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd r.num ((r.den * m : ℕ) : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at ht
  exact Nat.le_of_dvd (Nat.mul_pos r.den_pos hm) ht

private lemma many_offsets {D σ a : ℝ} (hd : 100000000 ≤ D) {N : ℕ}
    (hn : D ^ 21 ≤ N) (hs : 0 ≤ σ) (hs' : σ * N ≤ 4 * D ^ 8) (S : Finset ℤ)
    (hS : N / D < (S.card : ℝ)) (hH : ∀ h ∈ S, h.natAbs ≤ 4 * N)
    (hw : ∀ h ∈ S, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ D ^ 3 ∧
      distToNearestInt (h * (2 * q * a)) ≤ σ) :
    ∃ r : ℚ, (r.den : ℝ) ≤ D ^ 8 ∧ |a - r| * N ≤ 8 * σ * D ^ 4 := by
  have hd' : 0 < D := by linarith
  have h1 : 1 ≤ D := by linarith
  have hn' : 0 < (N : ℝ) := (by positivity : 0 < D ^ 21).trans_le hn
  let Q := Icc 1 ⌊D ^ 3⌋₊
  have hQ : (Q.card : ℝ) ≤ D ^ 3 := by
    rw [show Q.card = ⌊D ^ 3⌋₊ by simp [Q, Nat.card_Icc]]
    exact Nat.floor_le (by positivity)
  choose! v hv hv' hh using hw
  have hmap : ∀ h ∈ S, v h ∈ Q := fun h hS => mem_Icc.mpr ⟨hv _ hS, Nat.le_floor (hv' _ hS)⟩
  have hmul : Q.card • ((N : ℝ) / D ^ 4) < (S.card : ℝ) := by
    rw [nsmul_eq_mul]
    refine lt_of_le_of_lt ?_ hS
    calc
      _ ≤ D ^ 3 * (N / D ^ 4) := by gcongr
      _ = _ := by field_simp
  obtain ⟨q, hq, hcard⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to hmap hmul
  obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
  have hq₃ : (q : ℝ) ≤ D ^ 3 := (Nat.cast_le.mpr hq₂).trans (Nat.floor_le (by positivity))
  let ρ := 1 / (4 * D ^ 4)
  have hρ : ρ * ((4 * N : ℕ) : ℝ) = N / D ^ 4 := by unfold ρ; push_cast; field_simp
  have hsize : 100 ≤ ρ * ((4 * N : ℕ) : ℝ) := by
    rw [hρ, le_div_iff₀ (by positivity)]
    calc
      _ ≤ D * D ^ 4 := by gcongr; linarith
      _ = D ^ 5 := (pow_succ' _ _).symm
      _ ≤ _ := (pow_le_pow_right₀ h1 (by decide : 5 ≤ 21)).trans hn
  have hσ : 100 * σ ≤ ρ := by
    unfold ρ
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hn'
    calc
      _ = 400 * D ^ 4 * (σ * N) := by ring
      _ ≤ 400 * D ^ 4 * (4 * D ^ 8) := by gcongr
      _ = 1600 * D ^ 12 := by ring
      _ ≤ D * D ^ 12 := by gcongr; linarith
      _ = D ^ 13 := (pow_succ' _ _).symm
      _ ≤ _ := by rw [one_mul]; exact (pow_le_pow_right₀ h1 (by decide : 13 ≤ 21)).trans hn
  obtain ⟨r, hr, he⟩ := recurrence (2 * q * a) ρ σ (4 * N) (S.filter fun h => v h = q)
    hs hσ hsize (hρ.le.trans hcard.le) (by
      intro h hmem
      obtain ⟨hS, hvq⟩ := mem_filter.mp hmem
      exact ⟨hH _ hS, hvq ▸ hh h hS⟩)
  have hq₀ : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
  have hp : 0 < (q : ℝ) := by linarith
  refine ⟨r / (2 * q : ℕ), ?_, ?_⟩
  · unfold ρ at hr
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hr
    calc
      _ ≤ ((r.den * (2 * q) : ℕ) : ℝ) := Nat.cast_le.mpr (div_den_bound _ (by omega))
      _ ≤ (16 * (4 * D ^ 4)) * (2 * D ^ 3) := by push_cast; gcongr
      _ = 128 * D ^ 7 := by ring
      _ ≤ D * D ^ 7 := by gcongr; linarith
      _ = D ^ 8 := (pow_succ' _ _).symm
  · rw [hρ, ← mul_div_assoc, div_le_iff₀ (by positivity)] at he
    push_cast
    rw [show a - (r : ℝ) / (2 * q) = (2 * q * a - r) / (2 * q) by field_simp,
      abs_div, abs_of_pos (by positivity : 0 < 2 * (q : ℝ)), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact he.trans (le_mul_of_one_le_right (by positivity) (by linarith))

private def Separated (D : ℝ) (X : Finset ℤ) (R : ℤ → ℕ) (a : ℤ → ℝ) : Prop :=
  ∀ x ∈ X, ∃ b σ : ℝ, 0 ≤ σ ∧ σ * R x ≤ 4 * D ^ 8 ∧
    (∀ r : ℚ, (r.den : ℝ) ≤ D ^ 8 → |b - r| * R x ≤ 8 * σ * D ^ 4 → False) ∧
    ∀ y ∈ X, R y ≤ R x → (x - y).natAbs ≤ 4 * R x →
      Resonant D (R y) (a x) (a y) (x - y) →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ D ^ 3 ∧ distToNearestInt ((x - y : ℤ) * (2 * q * b)) ≤ σ

private lemma row_estimate (D : ℝ) (X : Finset ℤ) (R : ℤ → ℕ) (a : ℤ → ℝ)
    (hd : 1 ≤ D) (hp : ∀ x ∈ X, D ^ 21 ≤ R x)
    (hsep : 100000000 ≤ D → Separated D X R a) (x : ℤ) (hx : x ∈ X) :
    ∑ y ∈ X.filter (fun y => R y ≤ R x), ‖gram R a x y‖ ≤ 10 ^ 11 / D := by
  let N := R x
  let S := X.filter fun y => R y ≤ N
  let T := S.filter fun y => (x - y).natAbs ≤ 4 * N
  let F (y : ℤ) := ‖gram R a x y‖
  have hd' : 0 < D := by linarith
  have hn : 0 < (N : ℝ) := (by positivity : 0 < D ^ 21).trans_le (hp x hx)
  have hn' : 0 < N := by exact_mod_cast hn
  have he : ∑ y ∈ T, F y = ∑ y ∈ S, F y := by
    refine sum_subset (filter_subset _ _) fun y hy hy' => ?_
    have ht : 4 * N < (x - y).natAbs := lt_of_not_ge fun h => hy' (mem_filter.mpr ⟨hy, h⟩)
    unfold F gram
    rw [entry_zero _ _ (mem_filter.mp hy).2 ht, norm_zero]
  change ∑ y ∈ S, F y ≤ _
  rw [← he]
  have hc : (T.card : ℝ) ≤ 9 * N := by
    have hs : T ⊆ Icc (x - 4 * (N : ℤ)) (x + 4 * N) := fun y hy => by
      have := (mem_filter.mp hy).2
      rw [mem_Icc]
      omega
    have h := card_le_card hs
    rw [Int.card_Icc] at h
    exact_mod_cast (show T.card ≤ 9 * N by omega)
  have hu (y : ℤ) : F y ≤ 16 / N :=
    (entry_bound _ _ _ _ _).trans
      (div_le_div_of_nonneg_left (by norm_num) hn (by unfold N; linarith))
  by_cases hD : 100000000 ≤ D
  · obtain ⟨b, σ, hs, hs', hbad, hw⟩ := hsep hD x hx
    let P := fun y => 4 / D / N < F y
    have hP : ((T.filter P).card : ℝ) ≤ N / D := by
      let H := (T.filter P).image fun y => x - y
      have hi : H.card = (T.filter P).card := card_image_of_injective _ (by
        intro i j h; dsimp at h; omega)
      rw [← hi]
      by_contra! hlarge
      have hH (h : ℤ) (hh : h ∈ H) : h.natAbs ≤ 4 * N := by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hh
        exact (mem_filter.mp (mem_filter.mp hy).1).2
      obtain ⟨r, hr, hr'⟩ := many_offsets (a := b) hD (hp x hx) hs hs' H hlarge hH (by
        intro h hh
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hh
        obtain ⟨hy, hP⟩ := mem_filter.mp hy
        obtain ⟨hy, hxy⟩ := mem_filter.mp hy
        obtain ⟨hy, hle⟩ := mem_filter.mp hy
        exact hw y hy hle hxy (entry_resonant hD (hp y hy) hle _ _ _ hP))
      exact hbad r hr hr'
    rw [← sum_filter_add_sum_filter_not T P F]
    refine (add_le_add (sum_le_card_nsmul _ F (16 / N) (fun y _ => hu y))
      (sum_le_card_nsmul _ F (4 / D / N) (fun y hy => not_lt.mp (mem_filter.mp hy).2))).trans ?_
    rw [nsmul_eq_mul, nsmul_eq_mul]
    have htc := (Nat.cast_le.mpr (card_filter_le T fun y => ¬P y)).trans hc
    calc
      _ ≤ (N / D) * (16 / N) + 9 * (N : ℝ) * (4 / D / N) := by gcongr
      _ ≤ _ := by field_simp; norm_num
  · refine (sum_le_card_nsmul _ F (16 / N) fun y _ => hu y).trans ?_
    rw [nsmul_eq_mul]
    calc
      _ ≤ 9 * (N : ℝ) * (16 / N) := by gcongr
      _ ≤ _ := by field_simp; linarith

private def gain (D : ℝ) := 11 * ((10 : ℝ) ^ 11 / D) ^ (1 / 4 : ℝ)

private lemma separated_bound (D : ℝ) (X : Finset ℤ) (R : ℤ → ℕ) (a : ℤ → ℝ)
    (hd : 1 ≤ D) (hp : ∀ x ∈ X, D ^ 21 ≤ R x)
    (hsep : 100000000 ≤ D → Separated D X R a) (f : ℤ →₀ ℂ) :
    windowNorm X (fun x => annulus f x (R x) (a x)) ≤ gain D * windowNorm f.support f := by
  have : 0 < D := by linarith
  exact annulus_bound X R a f _ (by positivity) (row_estimate D X R a hd hp hsep)

private lemma gain_summable {a : ℝ} (ha : 1 < a) : Summable fun j : ℕ => gain (a ^ j) := by
  have ha' : 0 < a := by linarith
  have h := summable_geometric_of_lt_one (by positivity : 0 ≤ a ^ (-(1 / 4 : ℝ)))
    (Real.rpow_lt_one_of_one_lt_of_neg ha (by norm_num))
  refine (h.mul_left (11 * ((10 : ℝ) ^ 11) ^ (1 / 4 : ℝ))).congr ?_
  intro j
  unfold gain
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg ha'.le, inv_pow,
    ← Real.rpow_mul_natCast ha'.le, ← Real.rpow_natCast_mul ha'.le, mul_comm (j : ℝ)]
  ring

/-- For finitely supported input and any finite output window, the first six dyadic scales
and the later annuli with no `IsMajor` approximation at any output have ℓ² bounds summable
in the scale index, uniformly in the real modulation chosen at each output. -/
lemma minor_bound : ∃ c : ℕ → ℝ, Summable c ∧ ∀ (j : ℕ) (X : Finset ℤ)
    (a : ℤ → ℝ) (f : ℤ →₀ ℂ),
    (∀ x ∈ X, ¬(64 ≤ (2 : ℕ) ^ j ∧ ∃ r, IsMajor (a x) (2 ^ j) r)) →
    windowNorm X (fun x => annulus f x (2 ^ j) (a x)) ≤ c j * windowNorm f.support f := by
  let t := (2 : ℝ) ^ ((5000 : ℕ) : ℝ)⁻¹
  have ht : 1 < t := Real.one_lt_rpow (by norm_num) (by positivity)
  refine ⟨fun j => gain (t ^ j), gain_summable ht, ?_⟩
  intro j X a f ha
  let N := (2 : ℕ) ^ j
  let D := t ^ j
  have hn : 0 < (N : ℝ) := by unfold N; positivity
  have hd : 1 ≤ D := one_le_pow₀ ht.le
  have hd' : 0 < D := by linarith
  have he : D ^ 5000 = (N : ℝ) := by
    unfold D N t
    rw [pow_right_comm, Real.rpow_inv_natCast_pow (by norm_num) (by decide : 5000 ≠ 0)]
    push_cast
    rfl
  have hsize (k : ℕ) (hk : k ≤ 5000) : D ^ k ≤ N := (pow_le_pow_right₀ hd hk).trans_eq he
  apply separated_bound D X (fun _ => N) a hd (fun _ _ => hsize 21 (by decide))
  intro hD x hx
  refine ⟨a x, D ^ 8 / N, by positivity, ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hn.ne']
    linarith [pow_nonneg hd'.le 8]
  · intro r hr hb
    apply ha x hx
    have hn₆ : 64 ≤ (N : ℝ) := by linarith [hsize 1 (by decide)]
    refine ⟨by exact_mod_cast hn₆, r, ?_, ?_⟩
    · have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 100
      rw [← pow_mul] at h
      exact_mod_cast h.trans (hsize _ (by decide))
    · have hb' : |a x - r| * (N : ℝ) ^ 2 ≤ D ^ 13 := by
        calc
          _ = |a x - r| * N * (N : ℝ) := by ring
          _ ≤ 8 * (D ^ 8 / N) * D ^ 4 * (N : ℝ) := mul_le_mul_of_nonneg_right hb hn.le
          _ = 8 * D ^ 12 := by field_simp
          _ ≤ D * D ^ 12 := by gcongr; linarith
          _ = _ := (pow_succ' D 12).symm
      have h := pow_le_pow_left₀ (by positivity) hb' 100
      rw [← pow_mul] at h
      exact h.trans (hsize _ (by decide))
  · intro y _ _ _ h
    obtain ⟨_, q, hq, hq', _, hc⟩ := h
    exact ⟨q, hq, hq', (le_div_iff₀ hn).mpr hc⟩

/-! ### Stability on major arcs -/

private lemma close_rat {L V : ℝ} (hL : 1000 ≤ L) (hv : L ^ 100 ≤ V) (r s : ℚ)
    (hr : (r.den : ℝ) ≤ 4 * L ^ 2) (hs : (s.den : ℝ) ≤ L)
    (hh : |(r : ℝ) - s| * V ≤ 40 * L ^ 2) : r = s := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hv' : 0 < V := (by positivity : 0 < L ^ 100).trans_le hv
  have ht : ((r - s).den : ℝ) ≤ 4 * L ^ 2 * L := by
    have h := Nat.le_of_dvd (Nat.mul_pos r.den_pos s.den_pos) (Rat.sub_den_dvd r s)
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul]
    gcongr
  have he : ((r - s).den : ℝ) * ((r : ℝ) - s) = (r - s).num := by
    rw [← Rat.cast_sub]; exact_mod_cast Rat.den_mul_eq_num (r - s)
  have hn : |((r - s).num : ℝ)| < 1 := by
    apply lt_of_mul_lt_mul_right _ hv'.le
    rw [← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, one_mul]
    calc
      _ ≤ 4 * L ^ 2 * L * (40 * L ^ 2) := mul_le_mul ht hh (by positivity) (by positivity)
      _ = 160 * L ^ 5 := by ring
      _ < L * L ^ 5 := by gcongr; linarith
      _ = L ^ 6 := (pow_succ' _ _).symm
      _ ≤ _ := (pow_le_pow_right₀ hl (by decide : 6 ≤ 100)).trans hv
  exact sub_eq_zero.mp (Rat.zero_of_num_zero (Int.abs_lt_one_iff.mp (by exact_mod_cast hn)))

private lemma force_integral {L M N : ℝ} (hl : 1000 ≤ L) (hm : L ^ 100 ≤ M)
    (hmn : M ≤ N) (a : ℝ) (r : ℚ) (hr : (r.den : ℝ) ≤ 2 * L)
    (ha : |a - r| * N ^ 2 ≤ 2 * L) (k : ℤ) (hk : |(k : ℝ)| ≤ 8 * N * L)
    (hd : distToNearestInt (k * a) * M ≤ L) : distToNearestInt (k * r) = 0 := by
  have hp : 0 < L := by linarith
  have hm' : 0 < M := (by positivity : 0 < L ^ 100).trans_le hm
  have hn : 0 < N := hm'.trans_le hmn
  let v := round (k * a)
  have he : (k : ℚ) * r = v := by
    apply close_rat hl hm
    · have ht := Nat.le_of_dvd (Nat.mul_pos (k : ℚ).den_pos r.den_pos) (Rat.mul_den_dvd (k : ℚ) r)
      rw [Rat.den_intCast, one_mul] at ht
      exact (Nat.cast_le.mpr ht).trans (by nlinarith)
    · rw [Rat.den_intCast]; push_cast; linarith
    · push_cast
      have h₁ : |(k : ℝ) * r - k * a| * M ≤ 16 * L ^ 2 := by
        rw [← mul_sub, abs_mul, abs_sub_comm (r : ℝ)]
        calc
          _ ≤ 8 * N * L * |a - r| * N := by gcongr
          _ = 8 * L * (|a - r| * N ^ 2) := by ring
          _ ≤ 8 * L * (2 * L) := by gcongr
          _ = _ := by ring
      have h₂ : |(k : ℝ) * a - v| * M ≤ L := hd
      have h₃ := mul_le_mul_of_nonneg_right
        (abs_sub_le ((k : ℝ) * r) (k * a) (v : ℝ)) hm'.le
      rw [add_mul] at h₃
      nlinarith
  have he' : (k : ℝ) * r = v := by exact_mod_cast he
  rw [he']
  simp [distToNearestInt]

private lemma force_difference {L M N : ℝ} (hl : 1000 ≤ L) (hm : L ^ 100 ≤ M)
    (hmn : M ≤ N) (a b : ℝ) (r s : ℚ) (hr : (r.den : ℝ) ≤ 2 * L)
    (hs : (s.den : ℝ) ≤ 2 * L) (ha : |a - r| * N ^ 2 ≤ 2 * L)
    (hb : |b - s| * M ^ 2 ≤ 2 * L) (p : ℤ) (q : ℕ) (hq : 0 < q) (hq' : (q : ℝ) ≤ L)
    (he : |a - b - p / (q : ℝ)| * M ^ 2 ≤ L / 2) : N ≥ 4 * M → |b - s| * M ^ 2 < L := by
  have hp : 0 < L := by linarith
  have hm' : 1 ≤ M := (one_le_pow₀ (by linarith : 1 ≤ L)).trans hm
  have hm₂ : L ^ 100 ≤ M ^ 2 := hm.trans (by nlinarith)
  have hr' : ((r - s).den : ℝ) ≤ 4 * L ^ 2 := by
    have h := Nat.le_of_dvd (Nat.mul_pos r.den_pos s.den_pos) (Rat.sub_den_dvd r s)
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul]
    exact (mul_le_mul hr hs (by positivity) (by positivity)).trans_eq (by ring)
  have hq'' : (((p : ℚ) / q).den : ℝ) ≤ L := by
    have h := div_den_bound (p : ℚ) hq
    rw [Rat.den_intCast, one_mul] at h
    exact (Nat.cast_le.mpr h).trans hq'
  have h₁ : |a - r| * M ^ 2 ≤ 2 * L := le_trans (by gcongr) ha
  have hd : (r : ℝ) - s = p / (q : ℝ) := by
    have ht := close_rat hl hm₂ (r - s) (p / (q : ℚ)) hr' hq'' (by
      push_cast
      have hv : |(r : ℝ) - s - p / (q : ℝ)| ≤
          |a - r| + |b - s| + |a - b - p / (q : ℝ)| := by
        calc
          _ = |((b - s) - (a - r)) + (a - b - p / (q : ℝ))| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left
            ((abs_sub _ _).trans_eq (add_comm _ _)) _)
      have ht := mul_le_mul_of_nonneg_right hv (sq_nonneg M)
      simp only [add_mul] at ht
      nlinarith)
    exact_mod_cast ht
  rw [← hd, show a - b - ((r : ℝ) - s) = (a - r) - (b - s) by ring] at he
  intro hN
  have h₂ : |a - r| * (4 * M) ^ 2 ≤ 2 * L := le_trans (by gcongr) ha
  have h₃ := abs_sub_abs_le_abs_sub (b - s) (a - r)
  rw [abs_sub_comm (b - s) (a - r)] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg M)
  nlinarith

private lemma major_gain (D L : ℝ) (X : Finset ℤ) (a : ℤ → ℝ) (r : ℤ → ℚ) (R : ℤ → ℕ)
    (f : ℤ →₀ ℂ) (hd : 1 ≤ D) (hl : D ^ 21 ≤ L) (hR : ∀ x ∈ X, L ^ 100 ≤ R x)
    (hr : ∀ x ∈ X, ((r x).den : ℝ) ≤ 2 * L)
    (ha : ∀ x ∈ X, |a x - r x| * (R x : ℝ) ^ 2 ≤ 2 * L)
    (hc : (∀ x ∈ X, L ≤ (r x).den) ∨ (∀ x ∈ X, L ≤ |a x - r x| * (R x : ℝ) ^ 2)) :
    windowNorm X (fun x => annulus f x (R x) (a x)) ≤ gain D * windowNorm f.support f := by
  have hl' : 1 ≤ L := (one_le_pow₀ hd).trans hl
  have hl₁ : L ≤ L ^ 100 := by
    simpa using pow_le_pow_right₀ hl' (by decide : 1 ≤ 100)
  have hsize (x : ℤ) (hx : x ∈ X) : D ^ 21 ≤ R x := hl.trans (hl₁.trans (hR x hx))
  apply separated_bound D X R a hd hsize
  intro hD x hx
  have hd' : 0 < D := by linarith
  have hL : 1000 ≤ L := by
    have h : D ≤ D ^ 21 := by simpa using pow_le_pow_right₀ hd (by decide : 1 ≤ 21)
    linarith
  have hn : 1 ≤ (R x : ℝ) := hl'.trans (hl₁.trans (hR x hx))
  have hn' : 0 < (R x : ℝ) := by linarith
  have h₃ := pow_le_pow_right₀ hd (by decide : 3 ≤ 8)
  have h₅ := pow_le_pow_right₀ hd (by decide : 5 ≤ 8)
  have h₈ := pow_le_pow_right₀ hd (by decide : 8 ≤ 12)
  have h₁₂ : 32 * D ^ 12 < L := by
    calc
      _ < D * D ^ 12 := by gcongr; linarith
      _ = D ^ 13 := (pow_succ' _ _).symm
      _ ≤ L := (pow_le_pow_right₀ hd (by decide : 13 ≤ 21)).trans hl
  rcases hc with hq | he
  · refine ⟨r x, 0, le_rfl, by rw [zero_mul]; positivity, ?_, ?_⟩
    · intro s hs ht
      have hu : |(r x : ℝ) - s| ≤ 0 := by
        apply le_of_mul_le_mul_right _ hn'
        simpa using ht
      have hj : r x = s := Rat.cast_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hu))
      rw [← hj] at hs
      linarith [hq x hx]
    · intro y hy hyx hh hres
      obtain ⟨p, q, hq₁, hq₂, _, hv⟩ := hres
      refine ⟨q, hq₁, hq₂, le_of_eq ?_⟩
      let k := (x - y) * (2 * q : ℤ)
      have hk : |(k : ℝ)| ≤ 8 * (R x : ℝ) * L := by
        have ht : |((x - y : ℤ) : ℝ)| ≤ 4 * R x := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact_mod_cast hh
        unfold k
        rw [Int.cast_mul, abs_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
          abs_of_nonneg (by positivity : 0 ≤ 2 * (q : ℝ))]
        calc
          _ ≤ 4 * (R x : ℝ) * (2 * L) := by gcongr; linarith
          _ = _ := by ring
      have hke (t : ℝ) : (k : ℝ) * t = ((x - y : ℤ) : ℝ) * (2 * q * t) := by
        unfold k; push_cast; ring
      rw [← hke]
      exact force_integral hL (hR y hy) (Nat.cast_le.mpr hyx) (a x) (r x) (hr x hx) (ha x hx)
        k hk (by rw [hke]; exact hv.trans (by linarith))
  · refine ⟨a x, 4 * D ^ 8 / R x, by positivity, (div_mul_cancel₀ _ hn'.ne').le, ?_, ?_⟩
    · intro s hs ht
      have hv : |a x - s| * (R x : ℝ) ^ 2 ≤ 32 * D ^ 12 := by
        calc
          _ = |a x - s| * R x * (R x : ℝ) := by ring
          _ ≤ 8 * (4 * D ^ 8 / R x) * D ^ 4 * (R x : ℝ) := by gcongr
          _ = _ := by field_simp; ring
      have heq : r x = s := by
        apply close_rat hL ((hR x hx).trans (by nlinarith : (R x : ℝ) ≤ (R x : ℝ) ^ 2))
          _ _ (by nlinarith [hr x hx]) (by linarith)
        have ht' := mul_le_mul_of_nonneg_right (abs_sub_le (r x : ℝ) (a x) s)
          (sq_nonneg (R x : ℝ))
        rw [abs_sub_comm _ (a x), add_mul] at ht'
        nlinarith [ha x hx]
      rw [← heq] at hv
      linarith [he x hx]
    · intro y hy hyx _ hres
      obtain ⟨p, q, hq₁, hq₂, hdiff, hv⟩ := hres
      have hcomp : (R x : ℝ) < 4 * R y := by
        by_contra! ht
        exact (force_difference hL (hR y hy) (Nat.cast_le.mpr hyx)
          (a x) (a y) (r x) (r y) (hr x hx) (hr y hy) (ha x hx) (ha y hy)
          p q hq₁ (by linarith) (hdiff.trans (by linarith)) ht).not_ge (he y hy)
      refine ⟨q, hq₁, hq₂, (le_div_iff₀ hn').mpr ?_⟩
      have hpos : 0 ≤ distToNearestInt (((x - y : ℤ) : ℝ) * (2 * q * a x)) := abs_nonneg _
      linarith [mul_le_mul_of_nonneg_left hcomp.le hpos]

private lemma kernel_difference {N : ℕ} (a b B : ℝ) (k : ℤ) (hB : 0 ≤ B)
    (ha : |a - b| * (N : ℝ) ^ 2 ≤ 2 * B) :
    ‖kernel N a k - kernel N b k‖ ≤
      100 * B * (if k.natAbs ≤ 2 * N then 1 / (((2 * N : ℕ) : ℝ) + 1) else 0) := by
  unfold kernel
  by_cases hk : N ≤ k.natAbs ∧ k.natAbs < 2 * N
  · have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hk' : 0 < |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast (show 0 < k.natAbs by omega)
    have hk₂ : |(k : ℝ)| ≤ 2 * N := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hk.2.le
    have he : phase (a * k ^ 2) - phase (b * k ^ 2) =
        (phase ((a - b) * k ^ 2) - 1) * phase (b * k ^ 2) := by
      rw [sub_mul, one_mul, ← AddChar.map_add_eq_mul, sub_mul, sub_add_cancel]
    rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk.2.le, ← sub_div, norm_div,
      Complex.norm_intCast, he, norm_mul, norm_phase, mul_one]
    push_cast
    refine (div_le_div_of_nonneg_right (norm_phase_sub_one _) hk'.le).trans ?_
    rw [abs_mul, abs_pow, div_le_iff₀ hk', ← mul_div_assoc, mul_one, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    calc
      _ = 8 * |a - b| * |(k : ℝ)| * (2 * N + 1) * |(k : ℝ)| := by ring
      _ ≤ 8 * |a - b| * (2 * N) * (3 * (N : ℝ)) * |(k : ℝ)| := by gcongr; linarith
      _ = 48 * (|a - b| * (N : ℝ) ^ 2) * |(k : ℝ)| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hk'.le
  · rw [ite_eq_right hk, ite_eq_right hk, sub_self, norm_zero]
    split <;> positivity

private lemma small_difference (X : Finset ℤ) (R : ℤ → ℕ) (a b : ℤ → ℝ) (f : ℤ →₀ ℂ)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x ∈ X, |a x - b x| * (R x : ℝ) ^ 2 ≤ 2 * B) :
    windowNorm X (fun x => annulus f x (R x) (a x) - annulus f x (R x) (b x)) ≤
      1000 * B * windowNorm f.support f := by
  let K (x z : ℤ) := kernel (R x) (a x) (x - z) - kernel (R x) (b x) (x - z)
  have he (x : ℤ) : annulus f x (R x) (a x) - annulus f x (R x) (b x) =
      ∑ z ∈ f.support, K x z * f z := by
    unfold annulus K
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  simp_rw [he]
  refine (windowNorm_mul X f.support K f).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [show 1000 * B = 10 * (100 * B) by ring]
  apply norm_le_average X f.support (fun x => 2 * R x) _ (by positivity)
  exact fun x z => kernel_difference (a x) (b x) B (x - z) hB (ha x x.property)

private def base := (2 : ℝ) ^ ((50 : ℕ) : ℝ)⁻¹

private def ratio := base ^ (-(1 / 8 : ℝ))

private lemma base_gt_one : 1 < base := Real.one_lt_rpow (by norm_num) (by positivity)

private lemma base_pow : base ^ 50 = 2 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by decide : 50 ≠ 0)

private lemma ratio_pos : 0 < ratio := Real.rpow_pos_of_pos (by linarith [base_gt_one]) _

private lemma ratio_lt_one : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg base_gt_one (by norm_num)

private lemma gain_base (i : ℕ) : gain (base ^ i) = gain 1 * (ratio ^ i) ^ 2 := by
  have h : 0 ≤ base := by linarith [base_gt_one]
  unfold gain ratio
  rw [Real.div_rpow (by positivity) (by positivity), div_one, pow_right_comm _ i 2,
    ← Real.rpow_mul_natCast h _ 2]
  rw [show -(1 / 8 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 4) by norm_num, Real.rpow_neg h, inv_pow,
    ← Real.rpow_mul_natCast h, ← Real.rpow_natCast_mul h, mul_comm (i : ℝ)]
  ring

private lemma neg_scale {j : ℤ} (hj : j < 0) : (2 : ℝ) ^ j ≤ (ratio ^ j.natAbs) ^ 2 := by
  have h : 0 ≤ base := by linarith [base_gt_one]
  have he : (2 : ℝ)⁻¹ ≤ ratio ^ 2 := by
    unfold ratio
    rw [← Real.rpow_mul_natCast h]
    unfold base
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc
    _ = ((2 : ℝ)⁻¹) ^ j.natAbs := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, show -(j.natAbs : ℤ) = j by omega]
    _ ≤ (ratio ^ 2) ^ j.natAbs := pow_le_pow_left₀ (by positivity) he _
    _ = _ := pow_right_comm _ _ _

private lemma scale_control (i : ℕ) (j : ℤ) :
    (base ^ (i + j.toNat)) ^ 21 ≤ max ((2 : ℝ) ^ i) (2 ^ j) := by
  let L := max ((2 : ℝ) ^ i) (2 ^ j)
  have hh : 1 ≤ base ^ (i + j.toNat) := one_le_pow₀ base_gt_one.le
  have h₁ : (2 : ℝ) ^ i ≤ L := le_max_left _ _
  have h₂ : (2 : ℝ) ^ j.toNat ≤ L := by
    by_cases hj : 0 ≤ j
    · rw [← zpow_natCast, Int.toNat_of_nonneg hj]
      exact le_max_right _ _
    · rw [show j.toNat = 0 by omega, pow_zero]
      exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans h₁
  have hl : 0 ≤ L := le_trans (by positivity) h₁
  change _ ≤ L
  apply (sq_le_sq₀ (by positivity) hl).mp
  rw [← pow_mul]
  refine (pow_le_pow_right₀ hh (by decide : 21 * 2 ≤ 50)).trans ?_
  rw [pow_right_comm, base_pow, pow_add, sq]
  exact mul_le_mul h₁ h₂ (by positivity) hl

/-- For `i : ℕ` and `j : ℤ`, at each output of a finite window choose a radius `R`, a real
phase `a`, and an `IsMajor` approximation `r` with denominator in `[2^i, 2^(i+1))` and
`|a - r| R²` in `[2^j, 2^(j+1))`. The ℓ² bounds for the annulus with phase `a`, minus the
annulus with phase `r` when `j < 0`, are summable in `(i, j)` uniformly over these choices
and all finitely supported inputs. -/
lemma perturbation_bound : ∃ c : ℕ × ℤ → ℝ, Summable c ∧
    ∀ (i : ℕ) (j : ℤ) (X : Finset ℤ) (a : ℤ → ℝ) (r : ℤ → ℚ) (R : ℤ → ℕ) (f : ℤ →₀ ℂ),
      (∀ x ∈ X, InBand (2 ^ i) (r x) ∧ IsMajor (a x) (R x) (r x) ∧
        |a x - r x| * (R x : ℝ) ^ 2 ∈ Set.Ico ((2 : ℝ) ^ j) (2 * 2 ^ j)) →
      windowNorm X (fun x => annulus f x (R x) (a x) -
        if j < 0 then annulus f x (R x) (r x) else 0) ≤
        c (i, j) * windowNorm f.support f := by
  have hρ := ratio_pos
  have hg : 0 ≤ gain 1 := by unfold gain; positivity
  let C := 1000 + 2 * gain 1
  have hC : 1000 ≤ C := by unfold C; linarith
  have hC' : 2 * gain 1 ≤ C := by unfold C; linarith
  have h₁ := summable_geometric_of_lt_one hρ.le ratio_lt_one
  have h₂ : Summable fun j : ℤ => ratio ^ j.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro h₁ h₁
  have h₃ := h₁.mul_of_nonneg h₂ (fun i => pow_nonneg hρ.le i)
    (fun j => pow_nonneg hρ.le j.natAbs)
  refine ⟨_, h₃.mul_left C, ?_⟩
  intro i j X a r R f h
  let L := max ((2 : ℝ) ^ i) (2 ^ j)
  let D := base ^ (i + j.toNat)
  let F := windowNorm f.support f
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hq : (2 : ℝ) ^ i ≤ L := le_max_left _ _
  have hb : (2 : ℝ) ^ j ≤ L := le_max_right _ _
  have hl : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hq
  have hd : 1 ≤ D := one_le_pow₀ base_gt_one.le
  have hs : D ^ 21 ≤ L := scale_control i j
  have hR (x : ℤ) (hx : x ∈ X) : L ^ 100 ≤ R x := by
    obtain ⟨hband, hmaj, hβ⟩ := h x hx
    rcases max_choice ((2 : ℝ) ^ i) (2 ^ j) with he | he
    · unfold L
      rw [he]
      exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le _) hband.1 100).trans hmaj.1
    · unfold L
      rw [he]
      exact (pow_le_pow_left₀ (by positivity) hβ.1 100).trans hmaj.2
  have hr (x : ℤ) (hx : x ∈ X) : ((r x).den : ℝ) ≤ 2 * L := by
    have hv : ((r x).den : ℝ) < 2 * (2 : ℝ) ^ i := by exact_mod_cast (h x hx).1.2
    linarith
  have he (x : ℤ) (hx : x ∈ X) : |a x - r x| * (R x : ℝ) ^ 2 ≤ 2 * L :=
    (h x hx).2.2.2.le.trans (by linarith)
  have hden (x : ℤ) (hx : x ∈ X) : (2 : ℝ) ^ i ≤ (r x).den := by
    exact_mod_cast (h x hx).1.1
  have hgain : windowNorm X (fun x => annulus f x (R x) (a x)) ≤ gain D * F := by
    apply major_gain D L X a r R f hd hs hR hr he
    rcases max_choice ((2 : ℝ) ^ i) (2 ^ j) with ht | ht
    · exact Or.inl (by unfold L; rw [ht]; exact hden)
    · exact Or.inr (by unfold L; rw [ht]; exact fun x hx => (h x hx).2.2.1)
  have hi0 : 0 ≤ ratio ^ i := by positivity
  have hj0 : 0 ≤ ratio ^ j.natAbs := by positivity
  change _ ≤ C * (ratio ^ i * ratio ^ j.natAbs) * F
  by_cases hj : j < 0
  · simp only [ite_eq_left hj]
    have hL : L = (2 : ℝ) ^ i := max_eq_left ((zpow_le_one_of_nonpos₀ (by norm_num) hj.le).trans
      (one_le_pow₀ (by norm_num)))
    rcases le_total (ratio ^ i) (ratio ^ j.natAbs) with hle | hle
    · have hr' : windowNorm X (fun x => annulus f x (R x) (r x)) ≤ gain D * F := by
        apply major_gain D L X (fun x => r x) r R f hd hs hR hr
        · intro x _
          simp only [sub_self, abs_zero, zero_mul]
          linarith
        · exact Or.inl (by rw [hL]; exact hden)
      refine (windowNorm_sub X (fun x => annulus f x (R x) (a x))
        (fun x => annulus f x (R x) (r x))).trans ((add_le_add hgain hr').trans ?_)
      rw [show D = base ^ i by simp [D, show j.toNat = 0 by omega], gain_base,
        ← add_mul, ← two_mul, ← mul_assoc, sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hC' (mul_le_mul_of_nonneg_left hle hi0) (by positivity) (by linarith)) hF
    · refine (small_difference X R a (fun x => r x) f
        (by positivity : (0 : ℝ) ≤ 2 ^ j) (fun x hx => (h x hx).2.2.2.le)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul hC ?_ (by positivity) (by linarith)) hF
      exact (neg_scale hj).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hle hj0)
  · simp only [ite_eq_right hj, sub_zero]
    refine hgain.trans (mul_le_mul_of_nonneg_right ?_ hF)
    unfold D
    rw [gain_base, pow_add, show j.toNat = j.natAbs by omega]
    have ht : ratio ^ i * ratio ^ j.natAbs ≤ 1 := by
      rw [← pow_add]
      exact pow_le_one₀ hρ.le ratio_lt_one.le
    exact mul_le_mul (by linarith) (by rw [sq]; exact mul_le_of_le_one_right (by positivity) ht)
      (by positivity) (by linarith)

end

end MathlibExt.Analysis.DiscreteQuadratic
