/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Cyclic

/-! # Large polynomial sums and small denominators -/

@[expose] public noncomputable section

open Filter Finset Polynomial

namespace PolynomialAverages

structure Poly where
  P : Polynomial ℤ
  nonneg : ∀ i : ℕ, 0 ≤ P.eval (i : ℤ)
  deg : 0 < P.natDegree

def Poly.seq (a : Poly) (i : ℕ) := (a.P.eval (i : ℤ)).toNat

def Poly.height (a : Poly) (n : ℕ) := a.P.leadingCoeff.natAbs * n ^ a.P.natDegree

def Poly.complete (a : Poly) (q : ℕ) (θ : ℝ) := symbol (avg a.seq q) θ

theorem Poly.leading_pos (a : Poly) : 0 < a.P.leadingCoeff := by
  by_contra! h
  let Q := -(a.P.map (Int.castRingHom ℝ))
  have hdeg : 0 < Q.degree := by
    dsimp [Q]
    rw [← Polynomial.natDegree_pos_iff_degree_pos, natDegree_neg,
      natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ))]
    exact a.deg
  have hl : 0 ≤ Q.leadingCoeff := by
    dsimp [Q]
    rw [leadingCoeff_neg, leadingCoeff_map_of_injective (Int.cast_injective (α := ℝ))]
    simpa using h
  obtain ⟨n, hn⟩ := ((Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_gt_atTop 0) |>.exists
  have hle : (0 : ℝ) ≤ (a.P.eval (n : ℤ) : ℤ) := by exact_mod_cast a.nonneg n
  have he : (a.P.map (Int.castRingHom ℝ)).eval (n : ℝ) = (a.P.eval (n : ℤ) : ℤ) := by
    simp
  change 0 < Q.eval (n : ℝ) at hn
  simp only [Q, eval_neg, he] at hn
  linarith

private theorem fiber_bound (s : Finset ℕ) {x E : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E)
    (j : ℤ) (h : ∀ i ∈ s, |i * x - (j : ℝ)| ≤ E) :
    s.card * x ≤ 2 * E + x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [card_empty, Nat.cast_zero, zero_mul]; positivity
  have hl := (abs_le.mp (h _ (min'_mem s hs))).1
  have hu := (abs_le.mp (h _ (max'_mem s hs))).2
  have hcard : s.card + s.min' hs ≤ s.max' hs + 1 := by
    have hh := card_le_card (show s ⊆ Icc (s.min' hs) (s.max' hs) from
      fun i hi => mem_Icc.mpr ⟨min'_le s i hi, le_max' s i hi⟩)
    rw [Nat.card_Icc] at hh
    have := hs.card_pos
    omega
  have hh : (s.card : ℝ) + s.min' hs ≤ (s.max' hs : ℝ) + 1 := by exact_mod_cast hcard
  linarith [mul_le_mul_of_nonneg_right hh hx]

private theorem count_returns {s : Finset ℕ} {n : ℕ} (hs : s ⊆ range n)
    {x E : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (h : ∀ i ∈ s, gap (i * x) ≤ E) :
    s.card * x ≤ (n * x + 2) * (2 * E + x) := by
  let T := Icc (0 : ℤ) (⌊n * x⌋ + 1)
  let f (i : ℕ) := round (i * x)
  have hm : Set.MapsTo f ↑s ↑T := by
    intro i hi
    have hn : (i : ℝ) ≤ n := by exact_mod_cast (mem_range.mp (hs hi)).le
    change f i ∈ Icc (0 : ℤ) (⌊n * x⌋ + 1)
    rw [mem_Icc]
    unfold f
    rw [round_eq]
    refine ⟨Int.floor_nonneg.mpr (by positivity), ?_⟩
    rw [← Int.floor_add_one]
    exact Int.floor_le_floor (by linarith [mul_le_mul_of_nonneg_right hn hx])
  have hc : (T.card : ℝ) ≤ n * x + 2 := by
    have hn : 0 ≤ ⌊n * x⌋ := Int.floor_nonneg.mpr (by positivity)
    unfold T
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (n * x)]
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, sum_mul]
  refine (sum_le_card_nsmul _ _ (2 * E + x) ?_).trans ?_
  · intro j _
    apply fiber_bound _ hx hE j
    intro i hi
    obtain ⟨hi', rfl⟩ := mem_filter.mp hi
    exact h i hi'
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem small_gap {s : Finset ℕ} {n B : ℕ} (hB : 0 < B) (hn : 2 * B < n)
    (hs : s ⊆ range n) (hc : n ≤ B * s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a < b ∧ b - a ≤ 2 * B := by
  let d := 2 * B
  have hd : 0 < d := by unfold d; positivity
  have hc' : (range (n / d + 1)).card < s.card := by
    rw [card_range]
    have hh := Nat.div_mul_le_self n d
    unfold d at *
    nlinarith
  have hf : Set.MapsTo (fun i => i / d) ↑s ↑(range (n / d + 1)) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hs hi)).le))
  obtain ⟨a, ha, b, hb, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc' hf
  have aux (i j : ℕ) (hij : i / d = j / d) : j - i ≤ d := by
    have h₁ := Nat.div_mul_le_self i d
    have h₂ := Nat.lt_div_mul_add (a := j) hd
    rw [hij] at h₁
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, ha, b, hb, h, aux a b heq⟩
  · exact ⟨b, hb, a, ha, h, aux b a heq.symm⟩

private theorem many_returns (b : ℕ) :
    ∃ c : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (n : ℕ), t ^ c ≤ n → ∀ (θ ε : ℝ),
      0 ≤ ε → ε ≤ (t : ℝ) ^ b / n → ∀ s ⊆ range n, n ≤ t ^ b * s.card →
      (∀ h ∈ s, gap (h * θ) ≤ ε) →
      ∃ q : ℕ, 0 < q ∧ q ≤ t ^ c ∧ n * gap (q * θ) ≤ (t : ℝ) ^ c * ε := by
  refine ⟨3 * b + 1, ?_⟩
  filter_upwards [eventually_ge_atTop 25] with t ht
  intro n hn θ ε hε hε' s hs hc h
  let B := t ^ b
  have ht' : 0 < t := by omega
  have hB : 0 < B := by unfold B; positivity
  have hb : 24 * B ^ 3 ≤ t ^ (3 * b + 1) := by
    rw [pow_succ' t, mul_comm 3 b, pow_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hbb : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
  have hN : 2 * B < n := by omega
  obtain ⟨i, hi, j, hj, hij, hq⟩ := small_gap hB hN hs hc
  let q := j - i
  have hq₀ : 0 < q := by unfold q; omega
  refine ⟨q, hq₀, by unfold q; omega, ?_⟩
  let x := gap (q * θ)
  have hx : 0 ≤ x := abs_nonneg _
  have hx' : x ≤ 2 * ε := by
    apply le_trans (round_le _ (round (j * θ) - round (i * θ)))
    rw [Int.cast_sub, show (q : ℝ) = j - (i : ℝ) from Nat.cast_sub hij.le, sub_mul,
      sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (h j hj) (h i hi))
  have good (k : ℕ) (hk : k ∈ s) : gap (k * x) ≤ q * ε := by
    let z := (q : ℤ) * round (k * θ) - (k : ℤ) * round (q * θ)
    have hz : |(k : ℝ) * (q * θ - round (q * θ)) - z| ≤ q * ε := by
      dsimp only [z]
      push_cast
      rw [show (k : ℝ) * (q * θ - round (q * θ)) -
        (q * (round (k * θ) : ℝ) - k * (round (q * θ) : ℝ)) =
          q * (k * θ - (round (k * θ) : ℝ)) by ring, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (h k hk) (Nat.cast_nonneg _)
    unfold x gap
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), ← abs_mul]
    rcases le_total 0 ((k : ℝ) * (q * θ - round (q * θ))) with hp | hp
    · rw [abs_of_nonneg hp]; exact (round_le _ z).trans hz
    · rw [abs_of_nonpos hp]
      apply le_trans (round_le _ (-z))
      rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]; exact hz
  have hcount := count_returns hs hx (by positivity) good
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hq' : (q : ℝ) ≤ 2 * B := by exact_mod_cast hq
  have hn' : 24 * (B : ℝ) ^ 3 ≤ n := by exact_mod_cast hb.trans hn
  have hc' : (n : ℝ) ≤ B * (s.card : ℝ) := by exact_mod_cast hc
  have hb' : 24 * (B : ℝ) ^ 3 ≤ (t : ℝ) ^ (3 * b + 1) := by exact_mod_cast hb
  have hsmall : 12 * (B : ℝ) ^ 2 * ε ≤ 1 := by
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply le_of_mul_le_mul_right _ hn₀
    have hh : ε * n ≤ B := by simpa [B] using (le_div_iff₀ hn₀).mp hε'
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 12 * (B : ℝ) ^ 2 by positivity)]
  have hsum : n * x ≤ (n * x + 2) * (6 * (B : ℝ) ^ 2 * ε) := by
    apply (mul_le_mul_of_nonneg_right hc' hx).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg B)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he' : 2 * q * ε + x ≤ 6 * (B : ℝ) * ε := by
      nlinarith [mul_le_mul_of_nonneg_right hq' hε, mul_le_mul_of_nonneg_right hB' hε]
    nlinarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have hc₀ : 24 * (B : ℝ) ^ 2 ≤ (t : ℝ) ^ (3 * b + 1) := by
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB' (by decide : 2 ≤ 3))
      (by norm_num)) hb'
  change n * x ≤ _
  nlinarith only [hsum, mul_le_mul_of_nonneg_right hsmall (show 0 ≤ n * x by positivity),
    mul_le_mul_of_nonneg_right hc₀ hε]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl

private theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  change _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj, phase, map_mul (starRingEnd ℂ), Complex.conj_ofReal,
    Complex.conj_I, mul_neg, mul_neg, Complex.ofReal_neg, neg_mul]

theorem phase_int (z : ℤ) : phase z = 1 := by
  rw [phase, ← Complex.exp_int_mul_two_pi_mul_I z]
  congr 1
  push_cast
  ring

private theorem phase_mul_nat (j : ℕ) (x : ℝ) : phase (j * x) = phase x ^ j := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem chord (x : ℝ) : 4 * gap x ≤ ‖phase x - 1‖ ∧ ‖phase x - 1‖ ≤ 2 * Real.pi * gap x := by
  have he : ‖phase x - 1‖ = ‖phase (gap x) - 1‖ := by
    have h : phase (x - round x) = phase x := by
      rw [sub_eq_add_neg, phase_add, phase_neg, phase_int, star_one, mul_one]
    unfold gap
    rcases le_total 0 (x - round x) with hp | hp
    · rw [abs_of_nonneg hp, h]
    · rw [abs_of_nonpos hp, phase_neg, h, ← star_one (R := ℂ), ← star_sub, norm_star, star_one]
  rw [he, phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * gap x / 2 = Real.pi * gap x by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ := Real.pi_pos
  have hg : 0 ≤ gap x := abs_nonneg _
  have hh : Real.pi * gap x ≤ Real.pi / 2 := by
    unfold gap
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round x) h₁.le]
  have hlow := Real.mul_le_sin (mul_nonneg h₁.le hg) hh
  rw [← mul_assoc, div_mul_cancel₀ _ h₁.ne'] at hlow
  have hu : |Real.sin (Real.pi * gap x)| ≤ |Real.pi * gap x| := Real.abs_sin_le_abs
  rw [abs_of_nonneg (mul_nonneg h₁.le hg)] at hu
  constructor <;> linarith [le_abs_self (Real.sin (Real.pi * gap x))]

theorem linear_sum (x : ℝ) (n : ℕ) :
    ‖∑ j ∈ range n, phase (j * x)‖ * gap x ≤ 1 := by
  simp_rw [phase_mul_nat]
  have h := congrArg norm (geom_sum_mul (phase x) n)
  rw [norm_mul] at h
  have hh := norm_sub_le (phase x ^ n) 1
  rw [norm_pow, phase_norm, one_pow, norm_one] at hh
  nlinarith [mul_le_mul_of_nonneg_left (chord x).1 (norm_nonneg (∑ j ∈ range n, phase x ^ j))]

private theorem diff_phase {P : Polynomial ℝ} {d : ℕ} (hd : P.natDegree ≤ d + 1) (h : ℝ) :
    (taylor h P - P).natDegree ≤ d ∧
      (taylor h P - P).coeff d = h * (d + 1 : ℝ) * P.coeff (d + 1) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_sub, taylor_coeff]
    have he : (hasseDeriv n P).natDegree < 1 :=
      (P.natDegree_hasseDeriv_le n).trans_lt (by omega)
    rw [eval_eq_sum_range' he]
    simp [hasseDeriv_coeff]
  · have he : (hasseDeriv d P).natDegree < 2 :=
      (P.natDegree_hasseDeriv_le d).trans_lt (by omega)
    rw [coeff_sub, taylor_coeff, eval_eq_sum_range' he]
    simp [Finset.sum_range_succ, hasseDeriv_coeff, add_comm 1 d]
    ring

private def phaseSum (P : Polynomial ℝ) (n : ℕ) :=
  ∑ j ∈ range n, phase (P.eval (j : ℝ))

private theorem phaseSum_bound (P : Polynomial ℝ) (n : ℕ) : ‖phaseSum P n‖ ≤ n := by
  unfold phaseSum
  exact (norm_sum_le _ _).trans (by simp [phase_norm])

private theorem pair_sum (F : ℕ → ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, F i j) + (∑ i ∈ range n, F i i) =
      ∑ h ∈ range n, ∑ j ∈ range (n - h), (F (j + h) j + F j (j + h)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : (∑ h ∈ range (n + 1), ∑ j ∈ range (n + 1 - h), (F (j + h) j + F j (j + h))) =
        (∑ h ∈ range n, ∑ j ∈ range (n - h), (F (j + h) j + F j (j + h))) +
        ∑ h ∈ range (n + 1), (F n (n - h) + F (n - h) n) := by
      rw [sum_range_succ _ n, sum_range_succ (fun h => F n (n - h) + F (n - h) n),
        ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun h hh => ?_
        have ht := (mem_range.mp hh).le
        rw [show n + 1 - h = n - h + 1 by omega, sum_range_succ, Nat.sub_add_cancel ht]
      · simp
    have ht := sum_range_reflect (fun j => F n j + F j n) (n + 1)
    simp only [Nat.add_sub_cancel] at ht
    rw [hr, ht, ← ih, sum_range_succ _ n, sum_range_succ (fun i => F i i) n, sum_add_distrib]
    simp only [sum_range_succ (fun j => F n j), sum_range_succ (fun j => F j n)]
    simp_rw [sum_range_succ (fun j => F _ j) n, sum_add_distrib]
    ring

private theorem correlations (P : Polynomial ℝ) (n : ℕ) :
    ‖phaseSum P n‖ ^ 2 ≤
      2 * ∑ h ∈ range n, ‖phaseSum (taylor (h : ℝ) P - P) (n - h)‖ := by
  let F (i j : ℕ) := phase (P.eval (i : ℝ)) * star (phase (P.eval (j : ℝ)))
  have hF (i j : ℕ) : F i j = phase (P.eval (i : ℝ) - P.eval (j : ℝ)) := by
    rw [sub_eq_add_neg, phase_add, phase_neg]
  have hd : ∑ i ∈ range n, F i i = (n : ℂ) := by
    simp [hF, phase]
  have hs : ∑ i ∈ range n, ∑ j ∈ range n, F i j = ((‖phaseSum P n‖ ^ 2 : ℝ) : ℂ) := by
    change (∑ i ∈ range n, ∑ j ∈ range n,
      phase (P.eval (i : ℝ)) * (starRingEnd ℂ) (phase (P.eval (j : ℝ)))) = _
    simp only [← mul_sum, ← map_sum, ← sum_mul, phaseSum, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hv := pair_sum F n
  rw [hd, hs] at hv
  have h := norm_sum_le (range n) (fun h => ∑ j ∈ range (n - h), (F (j + h) j + F j (j + h)))
  rw [← hv, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h
  apply (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans (h.trans _)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have he (j : ℕ) : F (j + k) j = phase ((taylor (k : ℝ) P - P).eval (j : ℝ)) := by
    rw [hF, eval_sub, taylor_eval, Nat.cast_add]
  have hc (j : ℕ) : F j (j + k) = star (F (j + k) j) := by
    unfold F
    rw [star_mul, star_star]
  simp_rw [hc, he, sum_add_distrib, ← star_sum, two_mul]
  exact (norm_add_le _ _).trans (by rw [norm_star]; exact le_rfl)

private theorem dense_shifts (P : Polynomial ℝ) {n B K : ℕ} (hn : 0 < n)
    (hB : (n : ℝ) ≤ B * ‖phaseSum P n‖) (hK : 4 * B ^ 2 ≤ K) :
    ∃ S ⊆ range n, n ≤ K * S.card ∧ ∀ h ∈ S,
      (n : ℝ) ≤ K * ‖phaseSum (taylor (h : ℝ) P - P) (n - h)‖ := by
  let f (i : ℕ) := ‖phaseSum (taylor (i : ℝ) P - P) (n - i)‖
  let S := (range n).filter fun i => (n : ℝ) ≤ K * f i
  refine ⟨S, filter_subset _ _, ?_, fun i hi => (mem_filter.mp hi).2⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsum : (K : ℝ) * ∑ i ∈ range n, f i ≤ (n : ℝ) ^ 2 + (S.card : ℝ) * (K * (n : ℝ)) := by
    have hu (i : ℕ) : f i ≤ n := (phaseSum_bound _ _).trans (by exact_mod_cast Nat.sub_le n i)
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ range n, ((n : ℝ) + if (n : ℝ) ≤ K * f i then K * (n : ℝ) else 0) := by
        refine sum_le_sum fun i _ => ?_
        split
        · exact le_add_of_nonneg_of_le hn'.le (mul_le_mul_of_nonneg_left (hu i) (by positivity))
        · linarith
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
                    nsmul_eq_mul, nsmul_eq_mul, sq]
  have hK' : 4 * (B : ℝ) ^ 2 ≤ K := by exact_mod_cast hK
  have hl : 2 * (n : ℝ) ^ 2 ≤ K * ∑ i ∈ range n, f i := by
    have hh := pow_le_pow_left₀ hn'.le hB 2
    rw [mul_pow] at hh
    have hc : ‖phaseSum P n‖ ^ 2 ≤ 2 * ∑ i ∈ range n, f i := correlations P n
    nlinarith only [hh, mul_le_mul_of_nonneg_right hK' (sq_nonneg ‖phaseSum P n‖),
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h : (n : ℝ) ≤ K * (S.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hn'
    nlinarith only [hl, hsum]
  exact_mod_cast h

private theorem pigeon {S : Finset ℕ} {R : ℕ} (hR : 0 < R) {P : ℕ → ℕ → Prop}
    (h : ∀ i ∈ S, ∃ q, 0 < q ∧ q ≤ R ∧ P i q) :
    ∃ q, 0 < q ∧ q ≤ R ∧ ∃ s ⊆ S, S.card ≤ R * s.card ∧ ∀ i ∈ s, P i q := by
  classical
  let f (q : ℕ) := S.filter fun i => P i q
  have hr : (Icc 1 R).Nonempty := nonempty_Icc.mpr hR
  obtain ⟨q, hq, hmax⟩ := exists_max_image (Icc 1 R) (fun q => (f q).card) hr
  refine ⟨q, (mem_Icc.mp hq).1, (mem_Icc.mp hq).2, f q, filter_subset _ _, ?_,
    fun i hi => (mem_filter.mp hi).2⟩
  calc
    _ ≤ ∑ i ∈ S, ∑ r ∈ Icc 1 R, if P i r then 1 else 0 := by
      apply le_trans (b := ∑ _i ∈ S, (1 : ℕ)) (by simp)
      refine sum_le_sum fun i hi => ?_
      obtain ⟨r, hr₀, hr₁, hi'⟩ := h i hi
      exact le_trans (by simp [hi'] : 1 ≤ if P i r then (1 : ℕ) else 0)
        (single_le_sum (f := fun j => if P i j then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _)
          (mem_Icc.mpr ⟨hr₀, hr₁⟩))
    _ = ∑ r ∈ Icc 1 R, (f r).card := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp [f]
    _ ≤ _ := by simpa using sum_le_card_nsmul (Icc 1 R) (fun i => (f i).card) (f q).card hmax

private theorem inverse_phase (d b : ℕ) (hd : 0 < d) :
    ∃ c : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (n : ℕ), t ^ c ≤ n →
      ∀ P : Polynomial ℝ, P.natDegree ≤ d →
        (n : ℝ) ≤ t ^ b * ‖∑ j ∈ range n, phase (P.eval j)‖ →
        ∃ q : ℕ, 0 < q ∧ q ≤ t ^ c ∧
          (n : ℝ) ^ d * gap (q * P.coeff d) ≤ (t : ℝ) ^ c := by
  induction d using Nat.strong_induction_on generalizing b with
  | ind d ih =>
    obtain _ | d := d
    · omega
    by_cases hd₁ : d = 0
    · subst d
      refine ⟨b, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with t ht
      intro n hn P hP h
      have he : ‖∑ j ∈ range n, phase (P.eval (j : ℝ))‖ =
          ‖∑ j ∈ range n, phase (j * P.coeff 1)‖ := by
        have hs (j : ℕ) : phase (P.eval (j : ℝ)) =
            phase (P.coeff 0) * phase (j * P.coeff 1) := by
          rw [eval_eq_sum_range' (show P.natDegree < 2 by omega), ← phase_add]
          simp [Finset.sum_range_succ, mul_comm]
        simp_rw [hs, ← mul_sum, norm_mul, phase_norm, one_mul]
      rw [he] at h
      refine ⟨1, by omega, Nat.one_le_pow _ _ ht, ?_⟩
      rw [Nat.cast_one, one_mul, pow_one]
      have h' : (n : ℝ) ≤ (t : ℝ) ^ b * ‖∑ j ∈ range n, phase (j * P.coeff 1)‖ := by
        exact_mod_cast h
      apply (mul_le_mul_of_nonneg_right h' (show 0 ≤ gap (P.coeff 1) from abs_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (linear_sum _ _)
    let a := 2 * b + 1
    obtain ⟨r, hr⟩ := ih d (Nat.lt_succ_self d) a (Nat.pos_of_ne_zero hd₁)
    let u := a + r + a * d
    obtain ⟨v, hv⟩ := many_returns u
    let c := v + u + 1
    refine ⟨c, ?_⟩
    filter_upwards [hr, hv, eventually_ge_atTop 4, eventually_ge_atTop (d + 1)] with t hr hv ht hdt
    intro n hn P hP h
    have ht₀ : 0 < t := by omega
    have h₁ : (t ^ (a + r) : ℕ) ≤ n := (Nat.pow_le_pow_right ht₀ (by unfold c u; omega)).trans hn
    have hn₀ : 0 < n := (pow_pos ht₀ c).trans_le hn
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht₀
    have hn' : (0 : ℝ) < n := by positivity
    have hK : 4 * (t ^ b) ^ 2 ≤ t ^ a := by
      unfold a
      rw [pow_succ' t, mul_comm 2 b, pow_mul]
      exact Nat.mul_le_mul_right _ ht
    have hh : (n : ℝ) ≤ ((t ^ b : ℕ) : ℝ) * ‖phaseSum P n‖ := by
      simpa [phaseSum] using h
    obtain ⟨S, hS, hcard, hcorr⟩ := dense_shifts P hn₀ hh hK
    let θ := (d + 1 : ℝ) * P.coeff (d + 1)
    let E := (t : ℝ) ^ u / (n : ℝ) ^ d
    have hgood (j : ℕ) (hj : j ∈ S) : ∃ q : ℕ, 0 < q ∧ q ≤ t ^ r ∧
        gap (j * (q * θ)) ≤ E := by
      let Q := taylor (j : ℝ) P - P
      have hc : (n : ℝ) ≤ (t : ℝ) ^ a * ‖phaseSum Q (n - j)‖ := by
        simpa [Q] using hcorr j hj
      have hj' : n ≤ t ^ a * (n - j) := by
        exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left (phaseSum_bound Q _) (by positivity))
      have hr' : t ^ r ≤ n - j := by
        rw [pow_add] at h₁
        exact le_of_mul_le_mul_left (h₁.trans hj') (pow_pos ht₀ a)
      obtain ⟨hd', he⟩ := diff_phase hP (j : ℝ)
      have hq : ((n - j : ℕ) : ℝ) ≤ (t : ℝ) ^ a * ‖phaseSum Q (n - j)‖ :=
        le_trans (by exact_mod_cast Nat.sub_le n j) hc
      obtain ⟨q, hq₀, hq₁, hq₂⟩ := hr (n - j) hr' Q hd' (by simpa [phaseSum] using hq)
      refine ⟨q, hq₀, hq₁, ?_⟩
      have he' : (q : ℝ) * Q.coeff d = j * (q * θ) := by unfold Q θ; rw [he]; ring
      rw [← he']
      apply (le_div_iff₀ (pow_pos hn' d)).mpr
      rw [mul_comm]
      have hu : (n : ℝ) ≤ (t : ℝ) ^ a * ((n - j : ℕ) : ℝ) := by exact_mod_cast hj'
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le hu d) (abs_nonneg _)).trans
      rw [mul_pow, mul_assoc]
      apply (mul_le_mul_of_nonneg_left hq₂ (by positivity)).trans
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ ht' (by unfold u; omega)
    obtain ⟨q, hq, hq', s, hs, hs', hs''⟩ := pigeon (pow_pos ht₀ r) hgood
    have hsize : n ≤ t ^ u * s.card := by
      apply hcard.trans
      apply (Nat.mul_le_mul_left (t ^ a) hs').trans
      rw [← mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht₀ (by unfold u; omega))
    have hE : E ≤ (t : ℝ) ^ u / n := div_le_div_of_nonneg_left (by positivity) hn'
      (le_self_pow₀ (by exact_mod_cast hn₀ : (1 : ℝ) ≤ n) hd₁)
    obtain ⟨z, hz, hz', hz''⟩ := hv n ((Nat.pow_le_pow_right ht₀ (by unfold c; omega)).trans hn)
      (q * θ) E (by unfold E; positivity) hE s (hs.trans hS) hsize hs''
    refine ⟨z * q * (d + 1), by positivity, ?_, ?_⟩
    · unfold c
      rw [pow_succ t, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul hz' (hq'.trans
        (Nat.pow_le_pow_right ht₀ (by unfold u; omega)))) hdt
    · have he : (↑(z * q * (d + 1) : ℕ) : ℝ) * P.coeff (d + 1) = z * (q * θ) := by
        unfold θ
        push_cast
        ring
      rw [he, pow_succ, mul_assoc]
      apply (mul_le_mul_of_nonneg_left hz'' (pow_nonneg hn'.le d)).trans
      unfold E
      rw [← mul_div_assoc, mul_comm ((n : ℝ) ^ d), div_mul_cancel₀ _ (pow_ne_zero d hn'.ne'),
        ← pow_add]
      exact pow_le_pow_right₀ ht' (by unfold c; omega)

theorem symbol_poly (a : ℕ → ℕ) (n : ℕ) (θ : ℝ) :
    symbol (avg a n) θ = (n : ℂ)⁻¹ * ∑ j ∈ range n, phase (a j * θ) := by
  have he (w : Kernel) : symbol w θ =
      Finsupp.linearCombination ℝ (fun j : ℕ => phase (j * θ)) w := by
    simp only [symbol, Finsupp.linearCombination_apply, Complex.real_smul]
  rw [he, avg, map_smul, map_sum]
  simp only [Finsupp.linearCombination_single, one_smul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem Poly.cast_seq (a : Poly) (n : ℕ) : (a.seq n : ℤ) = a.P.eval (n : ℤ) :=
  Int.toNat_of_nonneg (a.nonneg n)

theorem Poly.height_ge (a : Poly) (n : ℕ) : n ≤ a.height n :=
  (Nat.le_self_pow a.deg.ne' n).trans
    (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr a.leading_pos.ne'))

theorem large_sum (a : Poly) (b : ℕ) :
    ∃ c : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (n : ℕ), t ^ c ≤ n → ∀ θ : ℝ,
      ((t : ℝ) ^ b)⁻¹ ≤ ‖symbol (avg a.seq n) θ‖ →
      ∃ r : ℚ, r.den ≤ t ^ c ∧ (a.height n : ℝ) * gap (θ - r) ≤ (t : ℝ) ^ c := by
  obtain ⟨c, h⟩ := inverse_phase _ b a.deg
  let d := a.P.leadingCoeff.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr a.leading_pos.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨c + 1, ?_⟩
  filter_upwards [h, eventually_ge_atTop d] with t ht htd
  intro n hn θ hsum
  have ht₀ := hd.trans_le htd
  have hn₀ : 0 < n := (pow_pos ht₀ _).trans_le hn
  let Q := C θ * a.P.map (Int.castRingHom ℝ)
  have hQ : Q.natDegree ≤ a.P.natDegree := (natDegree_C_mul_le _ _).trans natDegree_map_le
  have hval (j : ℕ) : Q.eval (j : ℝ) = a.seq j * θ := by
    rw [show (a.seq j : ℝ) = ((a.P.eval (j : ℤ) : ℤ) : ℝ) by exact_mod_cast a.cast_seq j]
    simp [Q, mul_comm]
  have hcoeff : Q.coeff a.P.natDegree = θ * d := by
    rw [show (d : ℝ) = (a.P.leadingCoeff : ℝ) by
      rw [← Int.cast_natCast, show (d : ℤ) = a.P.leadingCoeff from
        Int.natAbs_of_nonneg a.leading_pos.le]]
    simp [Q, coeff_C_mul, coeff_map]
  rw [symbol_poly, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at hsum
  obtain ⟨q, hq, hq', hq''⟩ := ht n ((Nat.pow_le_pow_right ht₀ (Nat.le_succ _)).trans hn)
    Q hQ (by simpa only [hval, Nat.cast_pow] using hsum)
  let z := round (q * (θ * d))
  let r := Rat.divInt z (q * d : ℕ)
  have hden : 0 < q * d := Nat.mul_pos hq hd
  refine ⟨r, ?_, ?_⟩
  · rw [pow_succ]
    exact (Nat.le_of_dvd hden (Int.natCast_dvd_natCast.mp (Rat.den_dvd z (q * d : ℕ)))).trans
      (Nat.mul_le_mul hq' htd)
  · rw [hcoeff] at hq''
    have he : ((q : ℝ) * d) * |θ - r| = gap (q * (θ * d)) := by
      rw [← abs_of_pos (show 0 < (q : ℝ) * d by positivity), ← abs_mul, mul_sub,
        show (r : ℝ) = (z : ℝ) / ((q : ℝ) * d) by
          unfold r
          rw [Rat.cast_divInt, Int.cast_natCast, Nat.cast_mul],
        mul_div_cancel₀ _ (by positivity), mul_assoc, mul_comm (d : ℝ) θ]
      rfl
    have hg : gap (θ - r) ≤ |θ - r| := by simpa [gap] using round_le (θ - (r : ℝ)) 0
    apply (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (a.height n))).trans
    apply le_trans (b := (n : ℝ) ^ a.P.natDegree * gap (q * (θ * d)))
    · rw [← he, Poly.height]
      push_cast
      change (d : ℝ) * _ * _ ≤ _
      have h₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
      have hh := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (d : ℝ) * (n : ℝ) ^ a.P.natDegree *
        |θ - (r : ℝ)| by positivity)
      linarith only [hh]
    · exact hq''.trans (pow_le_pow_right₀ (by exact_mod_cast ht₀ : (1 : ℝ) ≤ t) (Nat.le_succ _))

def Decay (a : Poly) (e : ℕ) :=
  ∀ᶠ t : ℕ in atTop, ∀ (r : ℚ), t ^ e < r.den → ‖a.complete r.den r‖ ≤ (t : ℝ)⁻¹

private theorem phase_periodic (a : Poly) (r : ℚ) :
    Function.Periodic (fun j => phase (a.seq j * (r : ℝ))) r.den := by
  intro j
  have : NeZero r.den := ⟨r.den_pos.ne'⟩
  have hcast (n : ℕ) : (a.seq n : ZMod r.den) =
      (a.P.map (Int.castRingHom (ZMod r.den))).eval (n : ZMod r.den) := by
    rw [← Int.cast_natCast, a.cast_seq]
    simp
  have h : (((a.seq j) : ℤ) : ZMod r.den) = (((a.seq (j + r.den)) : ℤ) : ZMod r.den) := by
    simp only [Int.cast_natCast, hcast, Nat.cast_add, ZMod.natCast_self, add_zero]
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp h)
  have he : (a.seq (j + r.den) : ℝ) - a.seq j = (r.den : ℝ) * z := by exact_mod_cast hz
  have hr : (r.den : ℝ) * r = r.num := by exact_mod_cast Rat.den_mul_eq_num r
  have heq : a.seq (j + r.den) * (r : ℝ) = a.seq j * (r : ℝ) + ((z * r.num : ℤ) : ℝ) := by
    rw [Int.cast_mul, ← hr, ← sub_eq_iff_eq_add', ← sub_mul, he]
    ring
  dsimp only
  rw [heq, phase_add, phase_int, mul_one]

theorem complete_eq (a : Poly) (r : ℚ) {n : ℕ} (hn : 0 < n) (hd : r.den ∣ n) :
    a.complete n r = a.complete r.den r := by
  let f (j : ℕ) := phase (a.seq j * (r : ℝ))
  have hf := phase_periodic a r
  have he (k : ℕ) : ∑ j ∈ range (r.den * k), f j = (k : ℂ) * ∑ j ∈ range r.den, f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      exact sum_congr rfl fun i _ => by rw [Nat.mul_comm, add_comm]; exact hf.nat_mul k i
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  have hq := r.den_pos
  unfold Poly.complete
  rw [symbol_poly, symbol_poly]
  change _ * (∑ j ∈ range (r.den * k), f j) = _ * (∑ j ∈ range r.den, f j)
  rw [he, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')]

private theorem rational_sep (r s : ℚ) (h : r.den * (s.den : ℝ) * gap (r - s) < 1) :
    r.den = s.den := by
  let z := round ((r : ℝ) - s)
  let a := r.num * s.den - s.num * r.den - (r.den : ℤ) * s.den * z
  have he : (a : ℝ) = r.den * (s.den : ℝ) * ((r : ℝ) - s - z) := by
    have hr : (r.den : ℝ) * r = r.num := by exact_mod_cast Rat.den_mul_eq_num r
    have hs : (s.den : ℝ) * s = s.num := by exact_mod_cast Rat.den_mul_eq_num s
    unfold a
    push_cast
    rw [← hr, ← hs]
    ring
  have ha : |(a : ℝ)| < 1 := by
    rw [he, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r.den * (s.den : ℝ))]
    exact h
  have ha' : |a| < 1 := by exact_mod_cast ha
  have h0 : a = 0 := by rw [abs_lt] at ha'; omega
  have h₀ : (r : ℝ) - s - z = 0 := by
    rw [h0, Int.cast_zero] at he
    have := r.den_pos
    have := s.den_pos
    exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  have heq : r = s + (z : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith
  rw [heq, Rat.add_intCast_den]

theorem complete_small (a : Poly) : ∃ e : ℕ, 0 < e ∧ Decay a e := by
  obtain ⟨c, hc⟩ := large_sum a 1
  refine ⟨c + 1, by omega, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with t ht ht₀
  intro r hr
  by_contra! h
  let n := r.den * (t ^ c * t ^ c + 1)
  have hq := r.den_pos
  have hn : 0 < n := by unfold n; positivity
  have hrt : t ^ c < r.den := lt_of_le_of_lt (Nat.pow_le_pow_right ht₀ (Nat.le_succ _)) hr
  have hge : t ^ c ≤ n := hrt.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨s, hs, hh⟩ := ht n hge r (by
    rw [← Poly.complete, complete_eq a r hn (dvd_mul_right _ _), pow_one]
    exact h.le)
  have hg : r.den * s.den * t ^ c < a.height n := by
    apply lt_of_lt_of_le _ (a.height_ge n)
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hs)) hq
  have hm : (r.den : ℝ) * s.den * (t : ℝ) ^ c < (a.height n : ℝ) := by exact_mod_cast hg
  have he : r.den * (s.den : ℝ) * gap (r - s) < 1 := by
    have hp : (0 : ℝ) < a.height n := by exact_mod_cast hn.trans_le (a.height_ge n)
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith only [mul_le_mul_of_nonneg_left hh
      (show (0 : ℝ) ≤ r.den * (s.den : ℝ) by positivity), hm]
  rw [rational_sep r s he] at hrt
  omega

end PolynomialAverages
