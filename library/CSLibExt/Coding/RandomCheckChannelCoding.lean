/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BoundedDistanceBSC
public import MathlibExt.InformationTheory.HammingBallVolume
public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Algebra.BigOperators.Expect
import MathlibExt.Probability.HoeffdingBounded
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-!
# Random-check linear codes for the binary symmetric channel

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks for linear codes achieving BSC
capacity. Here rates strictly below capacity are achieved by a random-check existence proof
with explicit finite error bounds; no efficient decoder is claimed.
-/

public section

namespace Cslib.CodingTheory.RandomCheckChannelCoding

open Finset Matrix Module MeasureTheory ProbabilityTheory LinearCode BoundedDistanceBSC Real

private abbrev W (n : ℕ) := Fin n → ZMod 2
private abbrev Mat (h n : ℕ) := Matrix (Fin h) (Fin n) (ZMod 2)
variable {h n : ℕ}

/-- **Unique-candidate syndrome decoder.** Given a binary $h\times n$ check matrix $H$, a
finite set $T$ of allowed error words and received word $y$, retain those $e\in T$ satisfying
$He=Hy$. Return $y-e$ if exactly one candidate remains, and report failure otherwise. The sum
used in the successful branch simply extracts the sole element; no tie is broken arbitrarily.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks for linear-code achievability
without prescribing a decoder. The unique-candidate syndrome search with failure on a tie is
defined here. -/
def decode (H : Matrix (Fin h) (Fin n) (ZMod 2)) (T : Finset (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) : Option (Fin n → ZMod 2) :=
  let S := T.filter fun e ↦ syndrome H e = syndrome H y
  if S.card = 1 then some (y - ∑ u ∈ S, u) else none

private theorem translate (H : Mat h n) (T : Finset (W n)) {c : W n} (hc : c ∈ ofParityCheck H)
    (e : W n) : decode H T (c + e) = some c ↔ decode H T e = some 0 := by
  simp only [decode, syndrome_add_of_mem hc]; split <;> simp [add_sub_assoc]

/-- **A pair collides with probability two to the minus the row count.** Let $e,f$ be distinct
length-$n$ binary errors. For a uniformly sampled $h\times n$ binary matrix, the fraction of
matrices giving the same syndrome to $e,f$ is $2^{-h}$; no full-rank condition is imposed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks for capacity achievability. The
exact pair-collision fraction $2^{-h}$ for uniform binary check matrices is an auxiliary
calculation here. -/
theorem collision_fraction (h : ℕ) {e f : Fin n → ZMod 2} (hne : e ≠ f) :
    ((univ.filter (fun H : Matrix (Fin h) (Fin n) (ZMod 2) ↦ syndrome H e = syndrome H f)).card :
      ℝ) / Fintype.card (Matrix (Fin h) (Fin n) (ZMod 2)) = 1 / (2 : ℝ) ^ h := by
  classical
  let L : Mat h n →+ W h := { toFun := fun H ↦ H *ᵥ (e - f), map_zero' := zero_mulVec _,
                                map_add' := fun H G ↦ add_mulVec H G _ }
  have onto : Function.Surjective L := by
    have solve (v : W n) (hv : v ≠ 0) (y : W h) : ∃ H : Mat h n, H *ᵥ v = y := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      change v j ≠ 0 at hj
      exact ⟨vecMulVec y (Pi.single j (v j)⁻¹), by simp [vecMulVec_mulVec, single_dotProduct, hj]⟩
    exact fun y ↦ solve (e - f) (sub_ne_zero.mpr hne) y
  let K := Fintype.card L.ker
  have fib (s : W h) : Fintype.card {H // L H = s} = K :=
    Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective onto s)
  have total : Fintype.card (Mat h n) = 2 ^ h * K := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv L), Fintype.card_sigma]; simp [fib, ZMod.card]
  have hf : (univ.filter (fun H : Mat h n ↦ syndrome H e = syndrome H f)) =
      univ.filter (fun H ↦ L H = 0) := by
    apply filter_congr; intro H _
    change H *ᵥ e = H *ᵥ f ↔ H *ᵥ (e - f) = 0
    rw [mulVec_sub, sub_eq_zero]
  rw [hf, ← Fintype.card_subtype, fib, total]; push_cast
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := L.ker))
  field_simp

private def miss (H : Mat h n) (T : Finset (W n)) (e : W n) : ℝ :=
  if decode H T e = some 0 then 0 else 1

private theorem mean_miss (T : Finset (W n)) {e : W n} (he : e ∈ T) (h : ℕ) :
    univ.expect (fun H : Mat h n ↦ miss H T e) ≤ ((T.card - 1 : ℕ) : ℝ) / 2 ^ h := by
  classical
  let B := univ.filter fun H : Mat h n ↦ decode H T e ≠ some 0
  let U (f : W n) := univ.filter fun H : Mat h n ↦ syndrome H f = syndrome H e
  have sub : B ⊆ (T.erase e).biUnion U := by
    intro H hH
    by_contra h
    have hs : (T.filter fun f ↦ syndrome H f = syndrome H e) = {e} := by
      ext f; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hf, hc⟩
        by_contra ne
        exact h (mem_biUnion.mpr ⟨f, mem_erase.mpr ⟨ne, hf⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩)
      · rintro rfl; exact ⟨he,rfl⟩
    exact (mem_filter.mp hH).2 (by simp [decode, hs])
  have heq : univ.expect (fun H : Mat h n ↦ miss H T e) =
      (B.card : ℝ) / Fintype.card (Mat h n) := by
    rw [expect_eq_sum_div_card, card_univ]; congr 1
    rw [← sum_boole (fun H : Mat h n ↦ decode H T e ≠ some 0) univ]; simp [miss, ite_not]
  rw [heq]
  have hcount := (card_le_card sub).trans card_biUnion_le
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (Nat.cast_nonneg _)).trans
  rw [Nat.cast_sum, sum_div]
  have hf (f : W n) (hf : f ∈ T.erase e) : ((U f).card : ℝ) / Fintype.card (Mat h n) =
      1 / (2 : ℝ) ^ h := collision_fraction h (ne_of_mem_erase hf)
  rw [sum_congr rfl hf, sum_const, nsmul_eq_mul, card_erase_of_mem he]; simp [div_eq_mul_inv]

private theorem atom_sum (ν : Measure (W n)) [IsProbabilityMeasure ν] (P : W n → Prop)
    [DecidablePred P] : (∑ e, if P e then ν.real {e} else 0) = ν.real {e | P e} := by
  rw [← sum_filter, sum_measureReal_singleton]; congr 1; ext; simp

/-- **One check matrix works for every transmitted codeword.** For any probability law $\nu$
on additive length-$n$ binary noise, a finite candidate set $T$, and $h$ rows, there is a
single matrix with kernel dimension at least $\max\{n-h,0\}$ whose decoder has messagewise error
at most $\nu(T^c)+\max\{|T|-1,0\}/2^h$. Returning `none` counts as an error. The same independent
noise law is used for every codeword; within a noise word no independence is required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks about the BSC. The finite bound
for arbitrary additive noise, using one matrix for every transmitted kernel word and allowing
dependencies within the noise, is proved here. -/
theorem exists_check (ν : Measure (Fin n → ZMod 2)) [IsProbabilityMeasure ν]
    (T : Finset (Fin n → ZMod 2)) (h : ℕ) : ∃ H : Matrix (Fin h) (Fin n) (ZMod 2),
    n - h ≤ finrank (ZMod 2) (ofParityCheck H) ∧ ∀ c ∈ ofParityCheck H,
      ν.real {e | decode H T (c + e) ≠ some c} ≤
        ν.real {e | e ∉ T} + ((T.card - 1 : ℕ) : ℝ) / 2 ^ h := by
  classical
  let b := ((T.card - 1 : ℕ) : ℝ) / 2 ^ h
  let w (e : W n) := ν.real {e}
  let risk (H : Mat h n) := ∑ e, w e * miss H T e
  have hbound (e : W n) : univ.expect (fun H : Mat h n ↦ miss H T e) ≤
      (if e ∉ T then 1 else 0) + b := by
    by_cases he : e ∈ T
    · simpa [he, b] using mean_miss T he h
    · have hb : 0 ≤ b := by dsimp [b]; positivity
      apply (expect_le univ_nonempty (a := (1 : ℝ)) (fun H _ ↦ ?_)).trans
      · simp [he, hb]
      · dsimp [miss]; split <;> norm_num
  have hmean : univ.expect risk ≤ ν.real {e | e ∉ T} + b := by
    unfold risk; rw [expect_sum_comm]
    simp_rw [← mul_expect]
    calc _ ≤ ∑ e, w e * ((if e ∉ T then 1 else 0) + b) :=
           sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hbound e) measureReal_nonneg
         _ = _ := by
           simp only [mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero, w]
           rw [atom_sum, sum_measureReal_singleton]; simp
  obtain ⟨H,_,hmin⟩ := univ.exists_min_image risk univ_nonempty
  refine ⟨H, ?_, fun c hc ↦ ?_⟩
  · rw [finrank_ofParityCheck, Fintype.card_fin]
    exact Nat.sub_le_sub_left (by simpa using H.rank_le_card_height) _
  · have herr : ν.real {e | decode H T (c + e) ≠ some c} = risk H := by
      rw [← atom_sum]; unfold risk
      apply sum_congr rfl; intro e _
      by_cases hg : decode H T e = some 0 <;> simp [miss, w, translate H T hc e, hg]
    rw [herr]; exact (le_expect univ_nonempty hmin).trans hmean

private theorem bsc_tail {n : ℕ} (hn : 0 < n) (p : unitInterval) {r : ℝ} (hr : (p : ℝ) < r) :
    (bscMeasure n p p.2.1 p.2.2).real {e | e ∉ Hamming.ball (0 : W n) ⌊r * n⌋₊} ≤
      exp (-2 * n * (r - p) ^ 2) := by
  let ν := bscMeasure n p p.2.1 p.2.2
  let _ : IsProbabilityMeasure ν := by dsimp [ν, bscMeasure]; infer_instance
  let g (b : ZMod 2) : ℝ := if b ≠ 0 then 1 else 0
  let X (i : Fin n) (e : W n) := g (e i)
  have hind : iIndepFun X ν := iIndepFun_pi (X := fun _ b ↦ g b)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hm (i : Fin n) : (∫ e, X i e ∂ν) = p := by
    dsimp [ν, bscMeasure, X]; rw [integral_comp_eval Measurable.of_discrete.aestronglyMeasurable,
      integral_bernoulliMeasure]; simp [g]
  have hb := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hind
    (fun i ↦ Measurable.of_discrete.aemeasurable) (a := 0) (b := 1)
    (fun i ↦ Filter.Eventually.of_forall fun e ↦ by dsimp [X, g]; split <;> simp)
    (sub_nonneg.mpr hr.le)
  apply (measureReal_mono (μ := ν) (s₂ := {e | r - p ≤
    1 / (n : ℝ) * ∑ i, X i e - 1 / (n : ℝ) * ∑ i, ∫ e, X i e ∂ν}) ?_ (measure_ne_top _ _)).trans
    (by simpa using hb)
  intro e he
  have hg : (∑ i, X i e) = (hammingNorm e : ℝ) := sum_boole ..
  have hp : 0 ≤ r * n := mul_nonneg (p.2.1.trans hr.le) (Nat.cast_nonneg _)
  have ht : r * n < (hammingNorm e : ℝ) := by
    apply lt_of_not_ge; intro h
    exact he (Hamming.mem_ball.mpr (by rw [hammingDist_zero_left]; exact Nat.le_floor h))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change r - p ≤ _
  rw [hg]; simp only [hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, ← div_eq_inv_mul, ← div_eq_inv_mul, mul_div_cancel_left₀ _ hn'.ne']
  linarith [(lt_div_iff₀ hn').mpr ht]

/-- **Finite error bound for a binary linear code.**
Fix length $n>0$, check budget $h$ and independent bit flips with probability $0\le
p<r\le1/2$. Put $h_b(r)$ for binary entropy in nats. If $h\ln2\ge n(h_b(r)+g)$ for a real $g$,
some binary check matrix has kernel dimension at least $\max\{n-h,0\}$. Its decoder searches
the ball of radius $\lfloor rn\rfloor$ for a unique error with the received syndrome. For
every transmitted kernel word the failure probability is at most $\exp(-2n(r-p)^2)+\exp(-gn)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks for linear-code capacity
achievability. The ball-radius decoder and its explicit finite sum of two exponential error
terms are proved here. -/
theorem exists_bsc_check (n h : ℕ) (hn : 0 < n) (p : unitInterval) {r g : ℝ}
    (hpr : (p : ℝ) < r) (hr : r ≤ 1 / 2) (hs : n * (binEntropy r + g) ≤ h * log 2) :
    let T := Hamming.ball (0 : Fin n → ZMod 2) ⌊r * n⌋₊
    ∃ H : Matrix (Fin h) (Fin n) (ZMod 2), n - h ≤ finrank (ZMod 2) (ofParityCheck H) ∧
      ∀ c ∈ ofParityCheck H, (bscMeasure n p p.2.1 p.2.2).real {e | decode H T (c + e) ≠ some c} ≤
        exp (-2 * n * (r - p) ^ 2) + exp (-g * n) := by
  let T := Hamming.ball (0 : W n) ⌊r * n⌋₊
  let ν := bscMeasure n p p.2.1 p.2.2
  let _ : IsProbabilityMeasure ν := by dsimp [ν, bscMeasure]; infer_instance
  obtain ⟨H,hH,hc⟩ := exists_check ν T h
  refine ⟨H, hH, fun c hcx ↦ (hc c hcx).trans (add_le_add (bsc_tail hn p hpr) ?_)⟩
  have hv : (T.card : ℝ) ≤ exp (n * binEntropy r) := by
    have hw := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
      (q := 2) (n := n) (by decide) (p.2.1.trans hpr.le) (by norm_num; exact hr)
      (Nat.floor_le (mul_nonneg (p.2.1.trans hpr.le) (Nat.cast_nonneg n)))
    simpa [T, ZMod.card] using hw
  calc _ ≤ exp (n * binEntropy r) / (2 : ℝ) ^ h := by
         gcongr; exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hv
       _ = exp (n * binEntropy r - h * log 2) := by
         rw [exp_sub, exp_natCast_mul h (log 2), exp_log (by norm_num)]
       _ ≤ _ := exp_le_exp.mpr (by linarith)

open Filter Topology

/-- **All rates strictly below BSC capacity are achievable by linear codes.** Fix iid bit
flips with crossover $0\le p<1/2$ and a target binary rate $0\le R<1-h_b(p)/\ln2$, where
$h_b$ is entropy in nats. Some fixed radius fraction $p<r<1/2$, exponent $a>0$, and cutoff
$N$ work for every length $n\ge N$: a check matrix has kernel dimension at least $Rn$, and
the syndrome decoder using the ball of radius $\lfloor rn\rfloor$ has error at most
$2\exp(-an)$ for every word of that kernel. No message expurgation or efficient search is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks for existence of
capacity-achieving linear codes. Here every strictly subcapacity rate is obtained at all
sufficiently large lengths with a uniform messagewise exponential error bound; no efficient
search is established. -/
theorem linear_bsc_capacity (p : unitInterval) (hp : (p : ℝ) < 1 / 2) {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : R < 1 - binEntropy p / log 2) :
    ∃ r ∈ Set.Ioo (p : ℝ) (1 / 2), ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ h : ℕ,
      ∃ H : Matrix (Fin h) (Fin n) (ZMod 2), R * n ≤ finrank (ZMod 2) (ofParityCheck H) ∧
      ∀ c ∈ ofParityCheck H, (bscMeasure n p p.2.1 p.2.2).real
        {e | decode H (Hamming.ball 0 ⌊r * n⌋₊) (c + e) ≠ some c} ≤ 2 * exp (-a * n) := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have hgap : binEntropy p < (1 - R) * log 2 := (div_lt_iff₀ hl).mp (by linarith)
  have hcont := binEntropy_continuous.continuousAt.eventually_lt_const hgap
  obtain ⟨r, hpr, hr, hrR⟩ := ((gt_mem_nhds hp).and hcont).exists_gt
  let g := ((1 - R) * log 2 - binEntropy r) / 2
  have hg : 0 < g := half_pos (sub_pos.mpr hrR)
  let a := min (2 * (r - p) ^ 2) g
  have ha : 0 < a := lt_min (by positivity [sub_pos.mpr hpr]) hg
  obtain ⟨N, hN⟩ := exists_nat_gt (log 2 / g)
  refine ⟨r, ⟨hpr, hr⟩, a, ha, max N 1, fun n hn ↦ ?_⟩
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hbuf := (div_lt_iff₀ hg).mp (hN.trans_le (Nat.cast_le.mpr (le_of_max_le_left hn)))
  let k := ⌈R * n⌉₊
  have hR₁ : R ≤ 1 := by
    have := div_nonneg (binEntropy_nonneg p.2.1 p.2.2) hl.le; linarith
  have hk : k ≤ n := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hR₁ hn₀)
  have hk' : (k : ℝ) < R * n + 1 := Nat.ceil_lt_add_one (mul_nonneg hR₀ hn₀)
  have hs : n * (binEntropy r + g) ≤ (n - k : ℕ) * log 2 := by
    rw [Nat.cast_sub hk]; dsimp [g] at *
    nlinarith only [hbuf, mul_lt_mul_of_pos_right hk' hl]
  obtain ⟨H, hdim, hdec⟩ := exists_bsc_check n (n - k) hn' p hpr hr.le hs
  refine ⟨n - k, H, (Nat.le_ceil (R * n)).trans (Nat.cast_le.mpr ?_), fun c hc ↦ ?_⟩
  · omega
  · apply (hdec c hc).trans
    rw [two_mul]
    apply add_le_add <;> apply exp_le_exp.mpr
    · nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (2 * (r - p) ^ 2) g) hn₀]
    · nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (2 * (r - p) ^ 2) g) hn₀]

end Cslib.CodingTheory.RandomCheckChannelCoding
