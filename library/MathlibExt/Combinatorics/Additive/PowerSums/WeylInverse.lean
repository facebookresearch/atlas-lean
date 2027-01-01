/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathlibExt.Quantum.PhaseEstimationAnalytic
import Mathlib.Algebra.Order.Round
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform inverse estimate for polynomial exponential sums

Differencing reduces the degree and gives a dense set of good shifts. A short gap fixes
one common multiplier for all these shifts. Two widely separated shifts with the same
integer error then give the extra factor of `N` needed for the next degree.
-/

open Finset Polynomial Filter
open scoped ComplexConjugate

namespace MathlibExt.Combinatorics.Additive.PowerSums

@[expose] public noncomputable section

/-- `Real.fourierChar`, viewed as a complex-valued character with argument `2πx`. -/
def phase : AddChar ℝ ℂ := Circle.coeHom.compAddChar Real.fourierChar

/-- The value of the complex Fourier character at any real argument has norm one,
by `Circle.norm_coe`. -/
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Circle.norm_coe (Real.fourierChar x)

/-- `Real.fourierChar_apply` with the imaginary unit on the left. -/
private theorem phase_apply (x : ℝ) : phase x = Complex.exp (Complex.I * ↑(2 * Real.pi * x)) := by
  rw [mul_comm Complex.I]
  exact Real.fourierChar_apply x

private def corr (z : ℕ → ℂ) (N h : ℕ) := ∑ j ∈ range (N - h), z (j + h) * conj (z j)

private theorem triangle (z : ℕ → ℂ) (N : ℕ) :
    ‖∑ j ∈ range N, z j‖ ^ 2 ≤ 2 * ∑ h ∈ range N, (corr z N h).re := by
  induction N with
  | zero => simp
  | succ N ih =>
    have recu (h : ℕ) (hh : h ∈ range (N + 1)) :
        corr z (N + 1) h = corr z N h + z N * conj (z (N - h)) := by
      have hle := Nat.le_of_lt_succ (mem_range.mp hh)
      unfold corr
      rw [show N + 1 - h = N - h + 1 by omega, sum_range_succ, Nat.sub_add_cancel hle]
    have e : (∑ h ∈ range (N + 1), (corr z (N + 1) h).re) =
        (∑ h ∈ range N, (corr z N h).re) + (z N * conj (∑ j ∈ range (N + 1), z j)).re := by
      rw [sum_congr rfl (fun h hh => congrArg Complex.re (recu h hh))]
      simp only [Complex.add_re, sum_add_distrib]
      congr 1
      · rw [sum_range_succ, show corr z N N = 0 by simp [corr]]; simp
      · rw [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_range_reflect z (N + 1)]
        simp
    rw [e, sum_range_succ, add_comm _ (z N), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, map_add, mul_add (z N), Complex.mul_conj, Complex.add_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    linarith [sq_nonneg ‖z N‖]

private theorem shifts {δ : ℝ} {N : ℕ} (hd : 0 < δ) (hN : 0 < N) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (h : δ * N ≤ ‖∑ j ∈ range N, z j‖) :
    ∃ s ⊆ range N, δ ^ 2 / 8 * N ≤ s.card ∧
      ∀ j ∈ s, δ ^ 2 / 8 * N ≤ ((N - j : ℕ) : ℝ) ∧ δ ^ 2 / 8 * N ≤ ‖corr z N j‖ := by
  let ρ := δ ^ 2 / 8
  let s := (range N).filter fun j => ρ * N ≤ ‖corr z N j‖
  have hb (j) : ‖corr z N j‖ ≤ ((N - j : ℕ) : ℝ) :=
    (norm_sum_le ..).trans (by simp [hz])
  refine ⟨s, filter_subset .., ?_, fun j hj => ⟨(mem_filter.mp hj).2.trans (hb _),
    (mem_filter.mp hj).2⟩⟩
  have hu : (∑ j ∈ range N, (corr z N j).re) ≤ (s.card : ℝ) * N + (N : ℝ) * (ρ * N) := by
    calc
      _ ≤ ∑ j ∈ range N, ((if ρ * N ≤ ‖corr z N j‖ then (N : ℝ) else 0) + ρ * N) := by
        apply sum_le_sum
        intro j hj
        apply (Complex.re_le_norm _).trans
        split
        · exact (hb j).trans ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_add_of_nonneg_right
            (by unfold ρ; positivity)))
        · rw [zero_add]; exact le_of_not_ge (by assumption)
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [s]
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht := (pow_le_pow_left₀ (by positivity) h 2).trans (triangle z N)
  change ρ * N ≤ s.card
  apply le_of_mul_le_mul_right _ hp
  have he : δ ^ 2 = 8 * ρ := by unfold ρ; ring
  rw [mul_pow, he] at ht
  linarith [show 0 ≤ ρ * (N : ℝ) ^ 2 by unfold ρ; positivity]

/-- For a real polynomial of degree at most one, `Polynomial.eval_eq_sum_range'` has two terms. -/
private theorem affine_eval {F : ℝ[X]} (hF : F.natDegree ≤ 1) (x : ℝ) :
    F.eval x = F.coeff 0 + F.coeff 1 * x := by
  rw [eval_eq_sum_range' (show F.natDegree < 2 by omega)]
  simp [sum_range_succ]

private theorem diff_top {F : ℝ[X]} {d : ℕ} (hF : F.natDegree ≤ d + 1) (a : ℝ) :
    (taylor a F - F).natDegree ≤ d ∧
      (taylor a F - F).coeff d = a * ((d : ℝ) + 1) * F.coeff (d + 1) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_sub, sub_eq_zero]
    by_cases he : F.natDegree = n
    · subst n; exact coeff_taylor_natDegree ..
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [coeff_sub, taylor_coeff,
      affine_eval (show (hasseDeriv d F).natDegree ≤ 1 from
        (natDegree_hasseDeriv_le ..).trans (by omega)), hasseDeriv_coeff, hasseDeriv_coeff]
    simp [add_comm 1 d, Nat.choose_succ_self_right]
    ring

private theorem corr_diff (F : ℝ[X]) (N h : ℕ) :
    corr (fun j => phase (F.eval (j : ℝ))) N h =
      ∑ j ∈ range (N - h), phase ((taylor (h : ℝ) F - F).eval (j : ℝ)) := by
  simp [corr, taylor_eval, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_phase _)]

/-- For real `x`, the distance from the phase to `1` is at most `2π |x|`, by
`Real.norm_exp_I_mul_ofReal_sub_one_le`. -/
theorem phase_bound (x : ℝ) : ‖phase x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [phase_apply x]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]

/-- Apply `MathlibExt.Quantum.PhaseEstimationAnalytic.norm_one_sub_exp_ge` to the
representative of `x` closest to zero, measured in radians. -/
private theorem chord (x : ℝ) : 4 * |x - round x| ≤ ‖phase x - 1‖ := by
  have he : phase x = phase (x - round x) := by
    rw [phase_apply, phase_apply]
    rw [show Complex.I * ↑(2 * Real.pi * x) = Complex.I * ↑(2 * Real.pi * (x - round x)) +
      (round x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let t := x - round x
  have hm : |2 * Real.pi * t| = 2 * Real.pi * |t| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hu : |2 * Real.pi * t| ≤ Real.pi := by
    rw [hm]
    have hh : |t| ≤ 1 / 2 := abs_sub_round x
    nlinarith [Real.pi_pos]
  have h := MathlibExt.Quantum.PhaseEstimationAnalytic.norm_one_sub_exp_ge _ hu
  rw [hm, norm_sub_rev] at h
  rw [he, phase_apply]
  change 4 * |t| ≤ _
  exact (le_of_eq (by field_simp; ring)).trans h

private theorem geo (x : ℝ) (N : ℕ) : 4 * |x - round x| * ‖∑ i ∈ range N, phase x ^ i‖ ≤ 2 := by
  have hu := norm_phase x
  apply (mul_le_mul_of_nonneg_right (chord x) (norm_nonneg _)).trans
  rw [mul_comm, ← norm_mul, geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow, hu, one_pow, norm_one]; norm_num

private theorem spread {s : Finset ℕ} {g : ℕ → ℤ} {L K N : ℕ}
    (hK : 0 < K) (hN : 2 * K * (2 * L + 1) < N) (hs : N ≤ K * s.card)
    (bound : ∀ x ∈ s, g x ∈ Icc (-(L : ℤ)) L) :
    ∃ x ∈ s, ∃ y ∈ s, x ≤ y ∧ g x = g y ∧ N ≤ 3 * K * (2 * L + 1) * (y - x) := by
  let T := Icc (-(L : ℤ)) L
  have hT : T.card = 2 * L + 1 := by unfold T; rw [Int.card_Icc]; omega
  have hp : 0 < T.card := by omega
  obtain ⟨z, _, hz⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (t := T) (f := g) bound (Finset.card_pos.mp hp) (Nat.mul_div_le s.card T.card)
  let u := s.filter fun x => g x = z
  have hn : N < K * T.card * (u.card + 1) := by
    have hg : s.card < T.card * (u.card + 1) := by
      rw [mul_comm, ← Nat.div_lt_iff_lt_mul hp]; exact Nat.lt_succ_of_le hz
    exact lt_of_le_of_lt hs (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hg hK)
  rw [hT] at hn
  have h2 : 2 ≤ u.card := by
    by_contra! hh
    have := Nat.mul_le_mul_left (K * (2 * L + 1)) (show u.card + 1 ≤ 2 by omega)
    nlinarith
  have hu : u.Nonempty := card_pos.mp (by omega)
  let x := u.min' hu
  let y := u.max' hu
  have hx := mem_filter.mp (u.min'_mem hu)
  have hy := mem_filter.mp (u.max'_mem hu)
  have hxy : x ≤ y := u.min'_le _ (u.max'_mem hu)
  have hle : u.card ≤ (Icc x y).card :=
    card_le_card (fun i hi => mem_Icc.mpr ⟨u.min'_le _ hi, u.le_max' _ hi⟩)
  rw [Nat.card_Icc] at hle
  refine ⟨x, hx.1, y, hy.1, hxy, hx.2.trans hy.2.symm, ?_⟩
  have h3 := Nat.mul_le_mul_left (K * (2 * L + 1)) (show u.card + 1 ≤ 3 * (y - x) by omega)
  nlinarith

private theorem closePair {s : Finset ℕ} {K N : ℕ} (hK : 0 < K) (hN : 2 * K < N)
    (hs : N ≤ K * s.card) (sub : s ⊆ range N) :
    ∃ x ∈ s, ∃ y ∈ s, x < y ∧ y - x ≤ 2 * K := by
  let r := 2 * K
  have hr : 0 < r := by unfold r; omega
  have he : (range (N / r + 1)).card < s.card := by
    rw [card_range]
    have h := Nat.mul_div_le N r
    unfold r at *
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    nlinarith
  have hh : Set.MapsTo (fun i => i / r) (↑s : Set ℕ) ↑(range (N / r + 1)) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (sub hi)).le))
  obtain ⟨x, hx, y, hy, hne, hq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to he hh
  have ex := Nat.div_add_mod x r
  have ey := Nat.div_add_mod y r
  rw [hq] at ex
  have h1 := Nat.mod_lt x hr
  have h2 := Nat.mod_lt y hr
  change 0 < r at hr
  change ∃ x ∈ s, ∃ y ∈ s, x < y ∧ y - x ≤ r
  rcases lt_or_gt_of_ne hne with l | l
  · exact ⟨x, hx, y, hy, l, by omega⟩
  · exact ⟨y, hy, x, hx, l, by omega⟩

private theorem dense {d : ℕ} (hd : 0 < d) {ρ B : ℝ} (hr : 0 < ρ) (hb : 0 < B) :
    ∃ U : ℕ, 0 < U ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ θ : ℝ, ∀ s ⊆ range N,
      ρ * N ≤ s.card → (∀ h ∈ s, ∃ a : ℤ, |h * θ - a| * (N : ℝ) ^ d ≤ B) →
        ∃ a : ℤ, |U * θ - a| * (N : ℝ) ^ (d + 1) ≤ C := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ρ)
  have hk : 0 < K := by exact_mod_cast (lt_trans (by positivity : 0 < 1 / ρ) hK)
  let U := (2 * K).factorial
  have hu : 0 < U := Nat.factorial_pos _
  let L := ⌈3 * (U : ℝ) * B⌉₊
  let J := 3 * K * (2 * L + 1)
  refine ⟨U, hu, 2 * (U : ℝ) * B * J, by unfold J; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * K * (2 * L + 1)), eventually_gt_atTop (2 * K)]
    with N hN hN' θ s hs hc ha
  have hp : 0 < N := by omega
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hp
  have hnd : (N : ℝ) ≤ N ^ d := le_self_pow₀ hn hd.ne'
  have hs' : N ≤ K * s.card := by
    have ht := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K)
    rw [← mul_assoc] at ht
    have hg := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr).mp hK).le (Nat.cast_nonneg N)
    rw [one_mul] at hg
    exact_mod_cast hg.trans ht
  choose! a h using ha
  obtain ⟨x, hx, y, hy, hxy, hg⟩ := closePair hk hN' hs' hs
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hxy) hg
  have hmu : m ≤ U := by
    change U = (y - x) * m at hm
    have : 1 ≤ y - x := by omega
    exact hm ▸ Nat.le_mul_of_pos_left _ this
  let z : ℤ := m * (a y - a x)
  let β := U * θ - (z : ℝ)
  have he : |β| * (N : ℝ) ^ d ≤ 2 * U * B := by
    have hz : β = (m : ℝ) * ((y * θ - a y) - (x * θ - a x)) := by
      unfold β z U
      rw [hm, Nat.cast_mul, Nat.cast_sub hxy.le]
      push_cast; ring
    rw [hz, abs_mul, Nat.abs_cast, mul_assoc]
    have hh := mul_le_mul_of_nonneg_right (abs_sub (y * θ - a y : ℝ) (x * θ - a x : ℝ))
      (by positivity : 0 ≤ (N : ℝ) ^ d)
    rw [add_mul] at hh
    apply (mul_le_mul (Nat.cast_le.mpr hmu) (hh.trans (add_le_add (h y hy) (h x hx)))
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  let g := fun j : ℕ => (U : ℤ) * a j - j * z
  have approx (j : ℕ) (hj : j ∈ s) : |j * β - g j| * (N : ℝ) ^ d ≤ U * B := by
    have eq : j * β - g j = (U : ℝ) * (j * θ - a j) := by unfold g β; push_cast; ring
    rw [eq, abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h j hj) (by positivity)
  have bound (j : ℕ) (hj : j ∈ s) : g j ∈ Icc (-(L:ℤ)) L := by
    have hle : (j : ℝ) ≤ (N : ℝ) ^ d := (Nat.cast_le.mpr (mem_range.mp (hs hj)).le).trans hnd
    have hh : |j * β| ≤ 2 * U * B := by
      rw [abs_mul, Nat.abs_cast, mul_comm]
      exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans he
    have hf : |j * β - g j| ≤ U * B :=
      (le_mul_of_one_le_right (abs_nonneg _) (hn.trans hnd)).trans (approx j hj)
    have ht : |(g j : ℝ)| ≤ L := by
      have hg := abs_sub_le (g j : ℝ) (j * β) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at hg
      apply le_trans _ (Nat.le_ceil (3 * (U : ℝ) * B))
      linarith
    rw [mem_Icc]
    exact_mod_cast abs_le.mp ht
  obtain ⟨u, hu', v, hv, huv, hsame, hdif⟩ := spread hk hN hs' bound
  have hh : (v - u : ℕ) * |β| * (N : ℝ) ^ d ≤ 2 * U * B := by
    have ht := mul_le_mul_of_nonneg_right (abs_sub (v * β - g v : ℝ) (u * β - g u : ℝ))
      (by positivity : 0 ≤ (N : ℝ) ^ d)
    rw [add_mul, show (v * β - g v : ℝ) - (u * β - g u) = (v - u : ℕ) * β by
      rw [Nat.cast_sub huv, hsame]; ring, abs_mul, Nat.abs_cast] at ht
    exact ht.trans ((add_le_add (approx v hv) (approx u hu')).trans (le_of_eq (by ring)))
  refine ⟨z, ?_⟩
  have hdiff : (N : ℝ) ≤ (J : ℝ) * (v - u : ℕ) := by exact_mod_cast hdif
  rw [pow_succ, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ |β| * (N : ℝ) ^ d)).trans
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg J))

/-- For fixed positive degree bound `d` and density `δ > 0`, there are a positive integer
`Q` and positive real `C` such that, for all sufficiently large `N`, every real polynomial
of degree at most `d` with phase sum of norm at least `δ N` on `[0,N)` has `Q` times its
coefficient of degree `d` within `C / N^d` of an integer. Both constants are independent
of all the coefficients. -/
theorem inverse (d : ℕ) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ F : ℝ[X], F.natDegree ≤ d →
      δ * N ≤ ‖∑ j ∈ range N, phase (F.eval (j : ℝ))‖ →
        ∃ a : ℤ, |Q * F.coeff d - a| * (N : ℝ) ^ d ≤ C := by
  induction d, hd using Nat.le_induction generalizing δ with
  | base =>
    refine ⟨1, by decide, 1 / δ, by positivity, Eventually.of_forall fun N F hf hh => ?_⟩
    have he : (∑ j ∈ range N, phase (F.eval (j : ℝ))) =
        phase (F.coeff 0) * ∑ j ∈ range N, phase (F.coeff 1) ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [affine_eval hf, AddChar.map_add_eq_mul, mul_comm (F.coeff 1), ← nsmul_eq_mul,
        AddChar.map_nsmul_eq_pow]
    rw [he, norm_mul, norm_phase, one_mul] at hh
    refine ⟨round (F.coeff 1), ?_⟩
    rw [Nat.cast_one, one_mul, pow_one, le_div_iff₀ hδ]
    have ht := (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 4 * |F.coeff 1 - round (F.coeff 1)|)).trans (geo _ _)
    linarith
  | succ d hd ih =>
    let ρ := δ ^ 2 / 8
    have hr : 0 < ρ := by unfold ρ; positivity
    obtain ⟨q, hq, C, hc, ht⟩ := ih hr
    obtain ⟨N₀, hn⟩ := eventually_atTop.1 ht
    obtain ⟨U, hu, A, ha, he⟩ := dense hd hr (by positivity : 0 < C / ρ ^ d)
    obtain ⟨M, hM⟩ := exists_nat_gt (N₀ / ρ)
    refine ⟨U * q * (d + 1), by positivity, A, ha, ?_⟩
    filter_upwards [he, eventually_gt_atTop M] with N hN hNM F hf hh
    obtain ⟨s, hs, hcard, good⟩ := shifts hδ (by omega : 0 < N) _ (fun _ => norm_phase _) hh
    let θ : ℝ := q * (d + 1 : ℕ) * F.coeff (d + 1)
    have heq : (↑(U * q * (d + 1)) : ℝ) * F.coeff (d + 1) = U * θ := by
      unfold θ; push_cast; ring
    rw [heq]
    apply hN θ s hs hcard
    intro j hj
    obtain ⟨hsize, hc⟩ := good j hj
    rw [corr_diff] at hc
    obtain ⟨hdeg, hcoef⟩ := diff_top hf (j : ℝ)
    have hlen : N₀ ≤ N - j := by
      have hlarge : (N₀ : ℝ) < ρ * N := by
        rw [mul_comm, ← div_lt_iff₀ hr]
        exact hM.trans (by exact_mod_cast hNM)
      exact_mod_cast hlarge.le.trans hsize
    obtain ⟨a, happrox⟩ := hn (N - j) hlen _ hdeg
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le N j)) hr.le).trans hc)
    rw [hcoef, show (q : ℝ) * ((j : ℝ) * (d + 1 : ℝ) * F.coeff (d + 1)) = j * θ by
      unfold θ; push_cast; ring] at happrox
    refine ⟨a, (le_div_iff₀ (by positivity : 0 < ρ ^ d)).mpr ?_⟩
    rw [mul_assoc, mul_comm ((N : ℝ) ^ d), ← mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize d)
      (abs_nonneg _)).trans happrox

end

end MathlibExt.Combinatorics.Additive.PowerSums
