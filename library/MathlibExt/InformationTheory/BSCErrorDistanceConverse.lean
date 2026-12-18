/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# A pairwise converse for decoding over the binary symmetric channel

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.4 and §6.5, Exercise 6.5, pp. 128–129.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.BSCErrorDistanceConverse

open MeasureTheory ProbabilityTheory Real Finset

variable {n : ℕ} {M : Type*}

/-- **Conditional BSC output law.** Given a binary input word $x$ of length $n$ and a crossover
parameter $p\in[0,1]$, the output coordinates are independent. At position $i$, the output is
$x_i$ with probability $1-p$ and its opposite with probability $p$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.2, binary symmetric channel, p. 117, and §6.5, Exercise 6.5, p.
129. The exercise asks about communication over the BSC. This definition realizes the
independent flips as a finite product measure. -/
noncomputable def outputLaw (p : unitInterval) (x : Fin n → Bool) : Measure (Fin n → Bool) :=
  Measure.pi fun i ↦ bernoulliMeasure (!x i) (x i) p

/-- **Error probability for one message.** For any message type, binary encoder of length $n$,
deterministic decoder, and $p\in[0,1]$, this is the probability that decoding the BSC output
does not return the transmitted message. The encoder need not be injective.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§6.4–6.5, Exercise 6.5, pp. 128–129 (messagewise error). -/
noncomputable def errorProb (p : unitInterval) (enc : M → Fin n → Bool)
    (dec : (Fin n → Bool) → M) (a : M) : ℝ := (outputLaw p (enc a)).real {y | dec y ≠ a}

private def bitMass (p : ℝ) (a b : Bool) := if a = b then 1 - p else p

private theorem atom (p : unitInterval) (x y : Fin n → Bool) :
    (outputLaw p x).real {y} = ∏ i, bitMass p (x i) (y i) := by
  rw [outputLaw, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  change (bernoulliMeasure (!(x i)) (x i) p).real {y i} = _
  cases x i <;> cases y i <;> simp [bitMass]

open scoped Classical in
private theorem error_sum (p : unitInterval) (enc : M → Fin n → Bool)
    (dec : (Fin n → Bool) → M) (a : M) : errorProb p enc dec a =
      ∑ y : Fin n → Bool, if dec y ≠ a then ∏ i, bitMass p (enc a i) (y i) else 0 := by
  classical
  let E := univ.filter fun y ↦ dec y ≠ a
  have hE : (E : Set (Fin n → Bool)) = {y | dec y ≠ a} := by ext; simp [E]
  let μ := outputLaw p (enc a)
  let _ : IsProbabilityMeasure μ := by dsimp [μ, outputLaw]; infer_instance
  change μ.real _ = _
  rw [← hE, ← sum_measureReal_singleton E]
  simp only [E, μ, sum_filter, atom]

/-- **Two-message BSC error bound.** Let $0\le p\le1/2$, and let $a,b$ be distinct messages
with encoded Hamming distance $d$ at blocklength $n$. For every deterministic decoder their two
messagewise BSC error probabilities sum to at least $(2p)^d$. Even coincident encodings are
allowed: when $d=0$ the lower bound is one, including at $p=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.5, p. 129, asks for positive relative distance
from exponential maximum error. The two-message lower bound (2p)^d on the sum of errors is
proved here for 0≤p≤1/2, including d=0.
-/
theorem pow_distance_le_add_error (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2)
    (enc : M → Fin n → Bool) (dec : (Fin n → Bool) → M) {a b : M} (hab : a ≠ b) :
    (2 * (p : ℝ)) ^ hammingDist (enc a) (enc b) ≤
      errorProb p enc dec a + errorProb p enc dec b := by
  classical
  let f (i : Fin n) (z : Bool) : ℝ :=
    if enc a i ≠ enc b i then p else bitMass p (enc a i) z
  have nn (x z : Bool) : 0 ≤ bitMass p x z := ite_nonneg (sub_nonneg.mpr p.2.2) p.2.1
  have lo (x z : Bool) : (p : ℝ) ≤ bitMass p x z := by unfold bitMass; split <;> linarith
  have total : (∑ y : Fin n → Bool, ∏ i, f i (y i)) =
      (2 * (p : ℝ)) ^ hammingDist (enc a) (enc b) := by
    rw [← Fintype.prod_sum f]
    have hrow (i : Fin n) : ∑ z, f i z = if enc a i ≠ enc b i then 2 * (p : ℝ) else 1 := by
      cases ha : enc a i <;> cases hb : enc b i <;> simp [f, ha, hb, bitMass]
    simp only [hrow, prod_ite, prod_const, one_pow, mul_one, hammingDist]
  rw [← total, error_sum, error_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have hnon (i : Fin n) : 0 ≤ f i (y i) := ite_nonneg p.2.1 (nn _ _)
  have h₁ : (∏ i, f i (y i)) ≤ ∏ i, bitMass p (enc a i) (y i) := by
    apply prod_le_prod₀ (fun i _ ↦ hnon i)
    intro i _
    dsimp [f]; split <;> first | exact lo _ _ | rfl
  have h₂ : (∏ i, f i (y i)) ≤ ∏ i, bitMass p (enc b i) (y i) := by
    apply prod_le_prod₀ (fun i _ ↦ hnon i)
    intro i _
    by_cases he : enc a i = enc b i
    · simp [f, he]
    · simpa [f, he] using lo (enc b i) (y i)
  by_cases h : dec y = a
  · simpa [h, hab] using h₂
  · have hrest : 0 ≤ (if dec y ≠ b then ∏ i, bitMass p (enc b i) (y i) else 0) :=
      ite_nonneg (prod_nonneg fun _ _ ↦ nn _ _) le_rfl
    rw [ite_eq_left h]
    exact h₁.trans (le_add_of_nonneg_right hrest)

/-- **Distance forced by exponential reliability.** Fix $0<p<1/2$ and real $\gamma$. Suppose every
message in a length-$n$ binary encoder has error probability at most $2^{-\gamma n}$ under a
fixed deterministic decoder for the BSC with crossover $p$. Then every distinct pair of messages
has encoded distance at least $(\gamma n-1)/\log_2(1/(2p))$. The numerator is a real difference;
it can be negative at short lengths. No injectivity or finiteness of the message type is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.5, p. 129. The exercise asks for some positive
relative distance; it gives no finite constant. Here the explicit bound (γn−1)/log₂(1/(2p)) is
derived for 0<p<1/2. -/
theorem distance_of_error_le (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2)
    {γ : ℝ} (enc : M → Fin n → Bool) (dec : (Fin n → Bool) → M)
    (h : ∀ a, errorProb p enc dec a ≤ (2 : ℝ) ^ (-(γ * n))) {a b : M} (hab : a ≠ b) :
    (γ * n - 1) / logb 2 (1 / (2 * (p : ℝ))) ≤ hammingDist (enc a) (enc b) := by
  let d := hammingDist (enc a) (enc b)
  have hx : 0 < 2 * (p : ℝ) := by positivity
  have hx₁ : 2 * (p : ℝ) < 1 := by linarith
  have hl := log_le_log (pow_pos hx d) ((pow_distance_le_add_error p hp₁.le enc dec hab).trans
    ((add_le_add (h a) (h b)).trans_eq (two_mul _).symm))
  rw [log_pow, log_mul (by norm_num) (rpow_pos_of_pos (by norm_num) _).ne',
    log_rpow (by norm_num)] at hl
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hd : 0 < log (1 / (2 * (p : ℝ))) := log_pos ((one_lt_div hx).2 hx₁)
  apply (div_le_iff₀ (div_pos hd hlog)).2
  rw [← mul_div_assoc, le_div_iff₀ hlog, log_div one_ne_zero hx.ne', log_one]; linarith

/-- **Positive relative distance for all sufficiently large blocklengths.** For a fixed
crossover $0<p<1/2$ and error exponent $\gamma>0$, some $\delta>0$ and $N$ work simultaneously
for every length $n\ge N$, every message type and every binary encoder and deterministic decoder:
if the maximum messagewise error is at most $2^{-\gamma n}$, the distance of each distinct
message pair is at least $\delta n$. The noiseless endpoint is excluded.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.4, p. 128, and §6.5, Exercise 6.5, p. 129. The exercise asks for
the qualitative converse. Here it is proved for all sufficiently large n with fixed γ>0 and
0<p<1/2, excluding the noiseless case. -/
theorem eventually_linear_distance (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1 / 2) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (M : Type*) (enc : M → Fin n → Bool)
      (dec : (Fin n → Bool) → M),
      (∀ a, errorProb p enc dec a ≤ (2 : ℝ) ^ (-(γ * n))) →
      ∀ a b, a ≠ b → δ * n ≤ hammingDist (enc a) (enc b) := by
  let L := logb 2 (1 / (2 * (p : ℝ)))
  have hx : 0 < 2 * (p : ℝ) := by positivity
  have hL : 0 < L := div_pos (log_pos ((one_lt_div hx).2 (by linarith))) (log_pos one_lt_two)
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / γ)
  refine ⟨γ / 2 / L, by positivity, N, fun n hn M enc dec h a b hab ↦ ?_⟩
  have hn' := (div_lt_iff₀ hγ).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have bound := distance_of_error_le p hp₀ hp₁ enc dec h hab
  calc γ / 2 / L * n = (γ * n / 2) / L := by ring
       _ ≤ (γ * n - 1) / L := div_le_div_of_nonneg_right (by linarith) hL.le
       _ ≤ _ := bound

end MathlibExt.InformationTheory.BSCErrorDistanceConverse
