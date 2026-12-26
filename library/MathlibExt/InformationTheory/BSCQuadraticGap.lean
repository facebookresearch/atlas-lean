/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBallVolume
public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.Probability.BernoulliProductTail
import MathlibExt.InformationTheory.RandomCodingBound
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

/-!
# A quadratic achievable BSC error exponent in the gap to capacity

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.3, p. 129. The exercise asks for a quadratic
achievable error exponent at a small gap below binary symmetric channel capacity. Here a finite
random-coding estimate gives such a maximal-error bound for fixed interior crossover
probability.
-/

public section

namespace MathlibExt.InformationTheory.BSCQuadraticGap

open Finset Real MeasureTheory Filter Topology
open MathlibExt.Probability.Combinatorics.RandomSubset MathlibExt.Probability.BernoulliProductTail

private abbrev W (n : ℕ) := Fin n → Bool
variable {n M : ℕ}

/-- **BSC output for a flip mask.** For a binary word $x$ and a same-length Boolean mask $z$,
negate the coordinates selected by $z$. An iid Bernoulli-$p$ mask thus realizes the binary
symmetric channel with crossover $p$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.3, p. 129 (noise model). -/
def received (x z : Fin n → Bool) (i : Fin n) : Bool := if z i then !(x i) else x i

/-- **Unique-ball decoding.** For a binary length-$n$ encoding table with $M$ labels and natural
radius $e$, return the unique label within Hamming distance $e$ of the received word. Report
failure when there are no such labels or when more than one qualifies.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.3, p. 129. The exercise asks for a capacity-gap
achievability bound. Here the chosen decoder returns a label only if it is the unique one in an
integer-radius ball; that decoder convention is part of this proof. -/
def decode (C : Fin M → Fin n → Bool) (e : ℕ) (y : Fin n → Bool) : Option (Fin M) :=
  let S := univ.filter fun i ↦ hammingDist y (C i) ≤ e
  if h : S.Nonempty then if S.card = 1 then some (S.min' h) else none else none

private def weight (z : W n) := (univ.filter fun i ↦ z i = true).card

private theorem dist_self (x z : W n) : hammingDist (received x z) x = weight z := by
  unfold hammingDist weight; congr 1; apply filter_congr; intro i _
  cases hz : z i <;> cases hx : x i <;> simp [received, hz, hx]

private theorem correct (C : Fin M → W n) (m : Fin M) (e : ℕ) (z : W n) (hw : weight z ≤ e)
    (hu : ∀ j ≠ m, e < hammingDist (received (C m) z) (C j)) :
    decode C e (received (C m) z) = some m := by
  have hs : (univ.filter fun i ↦ hammingDist (received (C m) z) (C i) ≤ e) = {m} := by
    ext i; by_cases h : i = m
    · simp [h, dist_self, hw]
    · simp [h, not_le.mpr (hu i h)]
  simp [decode, hs]

private theorem single (C : Fin M → W n) (e : ℕ) (y : W n) {m : Fin M} (h : decode C e y = some m) :
    (univ.filter fun j ↦ hammingDist y (C j) ≤ e) = {m} := by
  unfold decode at h; dsimp only at h; split_ifs at h with hn hc
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  simpa [hi] using congrArg (fun x : Option (Fin M) ↦ x.map (fun i ↦ ({i} : Finset (Fin M)))) h

private def volume (n e : ℕ) := ∑ i ∈ range (e + 1), n.choose i

private theorem pair_count (m j : Fin M) (hne : j ≠ m) (z : W n) (e : ℕ) :
    univ.expect (fun C : Fin M → W n ↦ if hammingDist (received (C m) z) (C j) ≤ e then (1 : ℝ)
      else 0) = volume n e / (2 : ℝ) ^ n := by
  let E := Equiv.piSplitAt j (fun _ : Fin M ↦ W n)
  let f (C : Fin M → W n) : ℝ := if hammingDist (received (C m) z) (C j) ≤ e then 1 else 0
  have row (r : {i : Fin M // i ≠ j} → W n) : (∑ v, f (E.symm (v,r))) = volume n e := by
    simp only [f, E, Equiv.piSplitAt_symm_apply, dite_eq_right hne.symm, ↓reduceDIte, sum_boole]
    have he (y : W n) : (univ.filter fun v ↦ hammingDist y v ≤ e) = Hamming.ball y e := by ext; simp
    simp [he, volume]
  change univ.expect f = _
  rw [expect_eq_sum_div_card, ← Equiv.sum_comp E.symm f, Fintype.sum_prod_type_right]
  simp_rw [row]
  rw [card_univ, Fintype.card_congr E, Fintype.card_prod]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, Fintype.card_pi_const,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [Fintype.card_ne_zero]

private def penalty (C : Fin M → W n) (m : Fin M) (e : ℕ) (z : W n) : ℝ :=
  (if e < weight z then 1 else 0) + ∑ j ∈ univ.erase m,
    if hammingDist (received (C m) z) (C j) ≤ e then 1 else 0

private theorem smaller {K : ℕ} (C : Fin K → W n) (g : Fin M → Fin K) (hg : Function.Injective g)
    (m : Fin M) (e : ℕ) (z : W n) :
    (if decode (C ∘ g) e (received (C (g m)) z) ≠ some m then (1 : ℝ) else 0) ≤
      penalty C (g m) e z := by
  let Y := received (C (g m)) z
  have nonneg : 0 ≤ ∑ j ∈ univ.erase (g m), (if hammingDist Y (C j) ≤ e then (1 : ℝ) else 0) :=
    sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  by_cases hw : e < weight z
  · unfold penalty; rw [ite_eq_left hw]; split_ifs <;> linarith
  · by_cases hu : ∃ j, j ≠ m ∧ hammingDist Y (C (g j)) ≤ e
    · obtain ⟨j, hj, hd⟩ := hu
      have hle := single_le_sum (f := fun i ↦ if hammingDist Y (C i) ≤ e then (1 : ℝ) else 0)
        (fun _ _ ↦ ite_nonneg zero_le_one le_rfl) (mem_erase.mpr ⟨hg.ne hj, mem_univ _⟩)
      rw [ite_eq_left hd] at hle
      unfold penalty; rw [ite_eq_right hw, zero_add]; split_ifs <;> linarith
    · push Not at hu
      have hdec := correct (C ∘ g) m e z (le_of_not_gt hw) hu
      change decode (C ∘ g) e (received (C (g m)) z) = some m at hdec
      rw [hdec]; simp [penalty, hw]

private theorem finite_code (ν : Measure (W n)) [IsProbabilityMeasure ν] (e M : ℕ) :
    ∃ C : Fin M → W n, ∀ m, ν.real {z | decode C e (received (C m) z) ≠ some m} ≤
      2 * (ν.real {z | e < weight z} + 2 * M * (volume n e / (2 : ℝ) ^ n)) := by
  let w (z : W n) := ν.real {z}
  let risk (C : Fin (2*M) → W n) (m : Fin (2*M)) := ∑ z, w z * penalty C m e z
  let v := (volume n e : ℝ) / (2 : ℝ) ^ n
  let b := ν.real {z | e < weight z} + 2 * M * v
  have atoms (P : W n → Prop) [DecidablePred P] :
      (∑ z, if P z then w z else 0) = ν.real {z | P z} := by
    rw [← sum_filter]; dsimp [w]; rw [sum_measureReal_singleton]; congr 1; ext; simp
  have total : ∑ z, w z = 1 := by simp [w]
  have hmean (m : Fin (2*M)) : univ.expect (fun C ↦ risk C m) ≤ b := by
    simp only [risk, expect_sum_comm, ← mul_expect, penalty, expect_add_distrib,
      expect_const univ_nonempty]
    have hsum (z : W n) : (∑ j ∈ univ.erase m, univ.expect (fun C : Fin (2*M) → W n ↦
        if hammingDist (received (C m) z) (C j) ≤ e then (1 : ℝ) else 0)) ≤ 2 * M * v := by
      rw [sum_congr rfl (fun j hj ↦ pair_count m j (ne_of_mem_erase hj) z e), sum_const,
        nsmul_eq_mul]
      change ((univ.erase m).card : ℝ) * v ≤ _
      apply mul_le_mul_of_nonneg_right _ (by dsimp [v]; positivity)
      exact_mod_cast ((card_le_univ (univ.erase m)).trans_eq (Fintype.card_fin _))
    calc _ ≤ ∑ z, w z * ((if e < weight z then 1 else 0) + 2 * M * v) :=
           sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsum z))
             measureReal_nonneg
         _ = b := by simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, ← sum_mul,
                              atoms, total, one_mul, b]
  obtain ⟨C, _, hc⟩ := univ.exists_min_image (fun C ↦ ∑ m, risk C m) univ_nonempty
  have htot := (le_expect univ_nonempty hc).trans_eq (expect_sum_comm ..) |>.trans
    (sum_le_sum fun m _ ↦ hmean m)
  have h0 (m) : 0 ≤ risk C m := by
    apply sum_nonneg; intro z _
    exact mul_nonneg measureReal_nonneg (by dsimp [penalty]; positivity)
  obtain ⟨g,hg,hkept⟩ := RandomCodingBound.exists_injective_le_two_mul (risk C)
    (A := b) (by dsimp [b,v]; positivity) (by simpa using htot) h0
  refine ⟨C ∘ g, fun m ↦ (le_trans ?_ (hkept m))⟩
  rw [← atoms]; unfold risk
  apply sum_le_sum; intro z _
  simpa [mul_ite] using mul_le_mul_of_nonneg_left (smaller C g hg m e z)
    (show 0 ≤ w z from measureReal_nonneg)

private theorem tail (p : unitInterval) {r : ℝ} (hr : (p : ℝ) < r) (n : ℕ) (hn : 0 < n) :
    (randomSubsetLaw (fun _ : Fin n ↦ p)).real {z | ⌊r * n⌋₊ < weight z} ≤
      exp (-2 * (r - p) ^ 2 * n) := by
  have hb := measureReal_sum_ge_le_exp (fun _ : Fin n ↦ p) p (r*n) (fun _ ↦ le_rfl)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (Nat.cast_nonneg n)])
  apply (measureReal_mono (s₂ := {z : W n | r*n ≤ ∑ i, coordVar i z}) ?_).trans (hb.trans_eq ?_)
  · intro z hz
    have hw : (∑ i, coordVar i z) = (weight z : ℝ) := sum_boole ..
    rw [Set.mem_ofPred_eq, hw]
    exact le_of_lt (lt_of_not_ge (fun h ↦ (not_le.mpr hz) (Nat.le_floor h)))
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1; field_simp

/-- **Finite random-coding bound with a decoding radius.** Fix a length $n>0$, $M$ message
labels and a BSC crossover $0\le p<r\le1/2$. A binary table with $M$ labels and a decoder of
radius $\lfloor rn\rfloor$ has maximal error at most twice the sum of the displayed noise-tail
and collision bounds. The channel independently flips each bit with probability $p$; $h(r)$
is binary entropy in nats. The factor two outside the sum comes from retaining half the labels.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.3, p. 129. The exercise asks for an asymptotic
exponent. Here the proof bounds finite maximal error using a noise tail and a random-code
collision term, with the outer factor two from expurgation; h in this estimate is entropy in
nats. -/
theorem exists_bsc_radius (n M : ℕ) (hn : 0 < n) (p : unitInterval) {r : ℝ}
    (hpr : (p : ℝ) < r) (hr : r ≤ 1 / 2) : ∃ C : Fin M → Fin n → Bool, ∀ m,
    (randomSubsetLaw fun _ : Fin n ↦ p).real
      {z | decode C ⌊r * n⌋₊ (received (C m) z) ≠ some m} ≤
      2 * (exp (-2 * (r - p) ^ 2 * n) + 2 * M * exp (n * (binEntropy r - log 2))) := by
  let e := ⌊r * n⌋₊
  obtain ⟨C, hc⟩ := finite_code (randomSubsetLaw fun _ : Fin n ↦ p) e M
  have hw := HammingBallVolume.sum_choose_mul_pow_le_exp (q := 2) (n := n) (e := e)
    (by decide) (p.2.1.trans hpr.le) (by norm_num; exact hr)
    (Nat.floor_le (mul_nonneg (p.2.1.trans hpr.le) (Nat.cast_nonneg _)))
  have hv : (volume n e : ℝ) / 2 ^ n ≤ exp (n * (binEntropy r - log 2)) := by
    rw [mul_sub, exp_sub, exp_natCast_mul n (log 2), exp_log (by norm_num : (0 : ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [volume] using hw
  refine ⟨C, fun m ↦ (hc m).trans ?_⟩
  have htail := tail p hpr n hn
  gcongr

private theorem tangent {p r : ℝ} (hp : 0 < p) (hpr : p < r) (hr : r ≤ 1 / 2) :
    binEntropy r ≤ binEntropy p + (log (1 - p) - log p) * (r - p) := by
  have h := strictConcave_binEntropy.concaveOn.slope_le_deriv ⟨hp.le, by linarith⟩
    ⟨by linarith, by linarith⟩ hpr (differentiableAt_binEntropy hp.ne' (by linarith))
  rw [slope_def_field, deriv_binEntropy, div_le_iff₀ (sub_pos.mpr hpr)] at h; linarith

private theorem inj_of_small (ν : Measure (W n)) [IsProbabilityMeasure ν] (C : Fin M → W n)
    (e : ℕ) (h : ∀ m, ν.real {z | decode C e (received (C m) z) ≠ some m} < 1) :
    Function.Injective C := by
  intro i j hij; by_contra ne
  have hall : {z | decode C e (received (C i) z) ≠ some i} = Set.univ := by
    apply Set.eq_univ_of_forall; intro z hdec
    have hs := single C e _ hdec
    have hi : i ∈ univ.filter (fun l ↦ hammingDist (received (C i) z) (C l) ≤ e) :=
      hs ▸ mem_singleton_self i
    have hj := (mem_filter.mp hi).2
    rw [hij] at hj
    have hj' : j ∈ univ.filter (fun l ↦ hammingDist (received (C i) z) (C l) ≤ e) := by
      apply mem_filter.mpr; exact ⟨mem_univ _, by simpa [hij] using hj⟩
    rw [hs, mem_singleton] at hj'; exact ne hj'.symm
  have hi := h i; rw [hall, probReal_univ] at hi; exact hi.false

/-- **Quadratic reliability in the gap below BSC capacity.** Fix $0<p<1/2$. There exist
constants $c,a,\varepsilon_0>0$ depending only on $p$. For every $0<\varepsilon\le\varepsilon_0$
and every sufficiently large $n$ (the cutoff may depend on the gap), an injective encoding of
rate at least $1-h(p)/\ln2-\varepsilon$ has error at most $\exp(-c\varepsilon^2 n)$ on **every**
message under iid bit flips. The decoder radius is $\lfloor(p+a\varepsilon)n\rfloor$; rate is
measured in bits per use and $h$ in nats. This is an achievable exponent, not a matching converse.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.3, p. 129. The exercise asks for achievability
with a quadratic gap exponent for 0≤p<1/2 and small gaps. Here for fixed 0<p<1/2, bit rate at
least 1−h(p)/ln 2−ε and a rounded radius give error at most exp(−cε²n) on each message for
sufficiently large n, not a sharp converse exponent.
-/
theorem capacity_gap_quadratic (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1 / 2) :
    ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N : ℕ, ∀ n ≥ N, ∃ M : ℕ, ∃ C : Fin M → Fin n → Bool, Function.Injective C ∧
        (2 : ℝ) ^ (n * (1 - binEntropy p / log 2 - ε)) ≤ M ∧ ∀ m,
        (randomSubsetLaw fun _ : Fin n ↦ p).real
          {z | decode C ⌊((p : ℝ) + a * ε) * n⌋₊ (received (C m) z) ≠ some m} ≤
          exp (-c * ε ^ 2 * n) := by
  let D := log (1 - (p : ℝ)) - log p
  have hD : 0 < D := sub_pos.mpr (log_lt_log hp (by linarith))
  have hl : 0 < log 2 := log_pos one_lt_two
  let a := log 2 / (2 * D)
  have ha : 0 < a := div_pos hl (by positivity)
  let K := 1 - binEntropy p / log 2
  have hK : 0 < K := sub_pos.mpr ((div_lt_one hl).mpr (binEntropy_lt_log_two.mpr (by linarith)))
  let d := min (2 * a ^ 2) (log 2 / 2)
  have hd : 0 < d := lt_min (by positivity) (half_pos hl)
  refine ⟨d / 2, half_pos hd, a, ha, min 1 (min K ((1 / 2 - p) / a)),
    lt_min zero_lt_one (lt_min hK (div_pos (sub_pos.mpr hp') ha)), fun ε hε hsmall ↦ ?_⟩
  obtain ⟨hε₁, hεK, hεp⟩ := le_min_iff.mp hsmall |>.imp_right le_min_iff.mp
  let r := (p : ℝ) + a * ε
  have hpr : (p : ℝ) < r := lt_add_of_pos_right _ (mul_pos ha hε)
  have hr : r ≤ 1 / 2 := by have := (le_div_iff₀ ha).mp hεp; dsimp [r]; linarith
  have hDa : D * a = log 2 / 2 := by dsimp [a]; field_simp
  have hH : binEntropy r ≤ binEntropy p + ε * log 2 / 2 := by
    apply (tangent hp hpr hr).trans_eq
    change binEntropy p + D * (r - p) = _; dsimp [r]; nlinarith [congrArg (· * ε) hDa]
  let c := d / 2
  obtain ⟨N,hN⟩ := exists_nat_gt (log 10 / (c * ε ^ 2))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  let R := K - ε
  let x := (2 : ℝ) ^ (n * R)
  let M := ⌈x⌉₊
  have hx : 1 ≤ x := one_le_rpow one_le_two (mul_nonneg hnR.le (sub_nonneg.mpr hεK))
  have hM : (M : ℝ) ≤ 2 * x := by dsimp [M]; linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  obtain ⟨C,hC⟩ := exists_bsc_radius n M hn' p hpr hr
  have h₁ : exp (-2 * (r - p) ^ 2 * n) ≤ exp (-d * ε ^ 2 * n) := by
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left (2 * a ^ 2) (log 2 / 2)) (sq_nonneg ε)
    apply mul_le_mul_of_nonneg_right _ hnR.le; dsimp [r, d]; nlinarith only [h]
  have hlin : d * ε ^ 2 ≤ ε * log 2 / 2 := by
    calc _ ≤ log 2 / 2 * ε ^ 2 := mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)
         _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hε₁) hε.le) hl.le]
  have hR : R * log 2 = log 2 - binEntropy p - ε * log 2 := by dsimp [R,K]; field_simp
  have h₂ : x * exp (n * (binEntropy r - log 2)) ≤ exp (-d * ε ^ 2 * n) := by
    dsimp [x]; rw [rpow_def_of_pos (by norm_num), ← exp_add]; apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hH hnR.le,
      mul_le_mul_of_nonneg_right hlin hnR.le, congrArg (· * (n : ℝ)) hR]
  have hlen := (div_lt_iff₀ (show 0 < c * ε ^ 2 by dsimp [c]; positivity)).mp
    (hN.trans_le (Nat.cast_le.mpr (le_of_max_le_left hn)))
  have hten : 10 ≤ exp (n * (c * ε ^ 2)) := ((log_lt_iff_lt_exp (by norm_num)).mp hlen).le
  have herr (m) := calc
    _ ≤ _ := hC m
    _ ≤ 10 * exp (-d * ε ^ 2 * n) := by
      nlinarith only [h₁, h₂,
        mul_le_mul_of_nonneg_right hM (exp_pos (n * (binEntropy r - log 2))).le]
    _ ≤ exp (n * (c * ε ^ 2)) * exp (-d * ε ^ 2 * n) :=
      mul_le_mul_of_nonneg_right hten (exp_pos _).le
    _ = exp (-c * ε ^ 2 * n) := by rw [← exp_add]; congr 1; dsimp [c]; ring
  refine ⟨M,C, inj_of_small _ C _ (fun m ↦ (herr m).trans_lt ?_), Nat.le_ceil x, herr⟩
  exact exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr
    (half_pos hd)) (sq_pos_of_pos hε)) hnR)

end MathlibExt.InformationTheory.BSCQuadraticGap
