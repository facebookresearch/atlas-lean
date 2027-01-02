/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import Mathlib.Tactic

/-!
# How strong can a cycle of win rates among many independent models be?

Model 1 usually beats model 2, model 2 usually beats model 3, and so on around a cycle of $m$
models back to model 1. Each model gets a real score, the scores of consecutive models are
independent, a win is a strictly higher score, and a tie is a loss for both. How large can the
smallest win rate of the cycle be? For every $m \ge 2$ it is at most $3/4$. Explicit independent
two-point scores reach $1 - 1/(4\cos^2(\pi/(m + 2)))$, a number that increases with $m$ and tends
to $3/4$, so that $3/4$ is the least bound valid for every $m$.

* `exists_winRate_le_three_quarters`: for $m \ge 2$ models whose consecutive scores are
  independent, some model beats the next one with probability at most $3/4$.
* `chainProb`, `chainValue`: the numbers $\sin((k + 2)\theta)/(2\cos\theta \sin((k + 1)\theta))$
  and $1 - 1/(4\cos^2\theta)$ with $\theta = \pi/(m + 2)$.
* `chainValue_strictMono_tendsto`: the chain value increases strictly with $m$ and tends to $3/4$.
* `chainValue_values`: the chain value is $1/2$, $2/3$ and $\sqrt 2/2$ for $m = 2$, $4$ and $6$.
* `winRate_eq_chainValue`: independent two-point scores, one constant, with every win rate of the
  cycle equal to the chain value.
* `isLeast_three_quarters`: $3/4$ is the least number that bounds the smallest win rate of every
  cycle of $m \ge 2$ models with independent consecutive scores.

**Reading.** With independent draws, cycles can still be strong: four models reach the win rate
$2/3$ all around the cycle, six models reach $\sqrt 2/2 \approx 0.707$, and long cycles come as
close to $3/4$ as one wishes, without exceeding it. The bound needs only the independence of each
model's score from the next model's score.

## References

* H. Steinhaus and S. Trybuła, *On a paradox in applied probabilities*, Bulletin de l'Académie
  Polonaise des Sciences 7 (1959).
* Z. Usiskin, *Max-min probabilities in the voting paradox*, Annals of Mathematical Statistics 35
  (1964).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace ProbabilityTheory.ManyModelCycles

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- One threshold bounds the win rate of an independent pair.
private lemma winRate_le_one_sub {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (t : ℝ) :
    P.real {ω | Y ω < X ω} ≤ 1 - P.real {ω | X ω ≤ t} * P.real {ω | t ≤ Y ω} := by
  have hmul : P.real (X ⁻¹' Iic t ∩ Y ⁻¹' Ici t) =
      P.real (X ⁻¹' Iic t) * P.real (Y ⁻¹' Ici t) := by
    simp only [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic
      measurableSet_Ici, ENNReal.toReal_mul]
  have hsub : {ω | Y ω < X ω} ⊆ (X ⁻¹' Iic t ∩ Y ⁻¹' Ici t)ᶜ := by
    intro ω h h'
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici] at h'
    exact absurd (lt_of_lt_of_le (lt_of_le_of_lt h'.2 h) h'.1) (lt_irrefl _)
  have hm : MeasurableSet (X ⁻¹' Iic t ∩ Y ⁻¹' Ici t) :=
    (hX measurableSet_Iic).inter (hY measurableSet_Ici)
  have := measureReal_mono hsub (measure_ne_top P _)
  rw [probReal_compl_eq_one_sub hm, hmul] at this
  exact this

/-- **For $m \ge 2$ models whose consecutive scores are independent, some model of the cycle beats
the next one with probability at most $3/4$.** Let $m = n + 2$ with $n$ a natural number, and let
$X_0, \dots, X_{m-1}$ be measurable real random variables on a probability space, the scores of $m$
models, such that $X_i$ and $X_{i+1}$ are independent for every $i$, the index $i + 1$ being taken
modulo $m$; nothing is assumed on models that are not consecutive. Model $i$ beats model $i + 1$
when $X_{i+1} < X_i$, so that a tie is a loss for both. Then some $i$ satisfies
$P(X_{i+1} < X_i) \le 3/4$.

Source: in substance, the bound follows for independent random variables from the values of Z.
Usiskin, *Max-min probabilities in the voting paradox*, Annals of Mathematical Statistics 35 (1964),
which are below $3/4$ for every $m$. Derived here: this proof, with independence of consecutive
scores only. -/
theorem exists_winRate_le_three_quarters {n : ℕ} (X : Fin (n + 2) → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : ∀ i, IndepFun (X i) (X (i + 1)) P) :
    ∃ i, P.real {ω | X (i + 1) ω < X i ω} ≤ 3 / 4 := by
  by_contra hcon
  push Not at hcon
  set F : Fin (n + 2) → StieltjesFunction ℝ := fun i => cdf (P.map (X i)) with hF
  have hFeq : ∀ i t, F i t = P.real {ω | X i ω ≤ t} := fun i t => by
    rw [hF, cdf_eq_real, map_measureReal_apply (hX i) measurableSet_Iic]
    rfl
  set S : Set ℝ := {t | ∃ i, 1 / 2 ≤ F i t} with hS
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := ((tendsto_cdf_atTop (μ := P.map (X 0))).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).exists
    exact ⟨t, 0, ht.le⟩
  have hbdd : BddBelow S := by
    have hev : ∀ᶠ t in atBot, ∀ i, F i t < 1 / 2 := by
      rw [eventually_all]
      intro i
      exact (tendsto_cdf_atBot (μ := P.map (X i))).eventually (gt_mem_nhds (by norm_num))
    obtain ⟨t₀, ht₀⟩ := hev.exists
    refine ⟨t₀, fun t ⟨i, hi⟩ => ?_⟩
    by_contra h
    push Not at h
    have := monotone_cdf (P.map (X i)) h.le
    linarith [ht₀ i]
  set τ := sInf S with hτ
  have hbelow : ∀ t < τ, ∀ i, F i t < 1 / 2 := by
    intro t ht i
    by_contra h
    push Not at h
    have := csInf_le hbdd ⟨i, h⟩
    linarith
  obtain ⟨j, hj⟩ : ∃ j, 1 / 2 ≤ F j τ := by
    by_contra h
    push Not at h
    have hev : ∀ᶠ t in 𝓝[>] τ, ∀ i, F i t < 1 / 2 := by
      rw [eventually_all]
      intro i
      exact (((F i).right_continuous τ).mono Ioi_subset_Ici_self).eventually
        (gt_mem_nhds (h i))
    obtain ⟨s, hs, hsτ⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨u, ⟨i, hi⟩, hu⟩ := exists_lt_of_csInf_lt hne hsτ
    have := monotone_cdf (P.map (X i)) hu.le
    linarith [hs i]
  have hleft : P.real {ω | X (j + 1) ω < τ} ≤ 1 / 2 := by
    have hlim := (monotone_cdf (P.map (X (j + 1)))).tendsto_leftLim τ
    have hle : Function.leftLim (F (j + 1)) τ ≤ 1 / 2 :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall
        (fun t (ht : t < τ) => (hbelow t ht (j + 1)).le))
    have hmeas : P.real {ω | X (j + 1) ω < τ} = Function.leftLim (F (j + 1)) τ := by
      have h1 := (F (j + 1)).measure_Iio (tendsto_cdf_atBot (μ := P.map (X (j + 1)))) τ
      rw [hF, measure_cdf] at h1
      have h2 : P.real {ω | X (j + 1) ω < τ} = (P.map (X (j + 1))).real (Iio τ) := by
        rw [map_measureReal_apply (hX _) measurableSet_Iio]
        rfl
      rw [h2, measureReal_def, h1, sub_zero, ENNReal.toReal_ofReal]
      exact le_trans (cdf_nonneg _ (τ - 1)) ((monotone_cdf _).le_leftLim (by linarith))
    rw [hmeas]
    exact hle
  have h1 := winRate_le_one_sub (hX j) (hX (j + 1)) (hind j) τ
  have h2 : P.real {ω | τ ≤ X (j + 1) ω} = 1 - P.real {ω | X (j + 1) ω < τ} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_lt (hX _) measurable_const)]
    congr 1
    ext ω
    simp [not_lt]
  rw [← hFeq] at h1
  have h4 : 1 / 4 ≤ F j τ * P.real {ω | τ ≤ X (j + 1) ω} := by
    rw [h2]
    nlinarith
  linarith [hcon j]

/-- **The number $\sin((k + 2)\theta)/(2\cos\theta \sin((k + 1)\theta))$ with
$\theta = \pi/(n + 4)$.** For natural numbers $n$ and $k$, with $m = n + 2$ and
$\theta = \pi/(m + 2)$, the quotient of $\sin((k + 2)\theta)$ by $2\cos\theta \sin((k + 1)\theta)$,
read as $0$ when $\sin((k + 1)\theta) = 0$. For $k \le m - 1$ it lies in $[0, 1]$.

Source: introduced here as notation. -/
noncomputable def chainProb (n k : ℕ) : ℝ :=
  sin ((k + 2) * (π / (n + 4))) / (2 * cos (π / (n + 4)) * sin ((k + 1) * (π / (n + 4))))

/-- **The number $1 - 1/(4\cos^2(\pi/(n + 4)))$.** For a natural number $n$, with $m = n + 2$,
this is $1 - 1/(4\cos^2(\pi/(m + 2)))$.

Source: the number of Z. Usiskin, *Max-min probabilities in the voting paradox*, Annals of
Mathematical Statistics 35 (1964), who shows, in substance, that it is the largest possible value of
the smallest win rate of $m$ independent random variables in a cycle; written here as notation. -/
noncomputable def chainValue (n : ℕ) : ℝ := 1 - 1 / (4 * cos (π / (n + 4)) ^ 2)

-- The angle of the chain lies in `(0, π/4]`, so its cosine is positive.
private lemma angle_pos (n : ℕ) : 0 < π / (n + 4) := by positivity

-- The cosine of the angle of the chain is positive.
private lemma cos_angle_pos (n : ℕ) : 0 < cos (π / (n + 4)) := by
  apply cos_pos_of_mem_Ioo
  constructor
  · linarith [angle_pos n, pi_pos]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

-- `sin (j θ) > 0` for `1 ≤ j ≤ n + 3`.
private lemma sin_mul_angle_pos (n : ℕ) {j : ℝ} (hj0 : 0 < j) (hj : j < n + 4) :
    0 < sin (j * (π / (n + 4))) := by
  apply sin_pos_of_pos_of_lt_pi
  · exact mul_pos hj0 (angle_pos n)
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]

-- `sin (j θ) ≥ 0` for `0 ≤ j ≤ n + 4`.
private lemma sin_mul_angle_nonneg (n : ℕ) {j : ℝ} (hj0 : 0 ≤ j) (hj : j ≤ n + 4) :
    0 ≤ sin (j * (π / (n + 4))) := by
  apply sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg hj0 (angle_pos n).le
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]

-- The sum formula `sin (a + θ) + sin (a - θ) = 2 sin a cos θ`.
private lemma sin_add_add_sin_sub (a θ : ℝ) : sin (a + θ) + sin (a - θ) = 2 * sin a * cos θ := by
  rw [sin_add, sin_sub]
  ring

-- For `k ≤ n + 1` the chain probability lies in `[0, 1]`.
private lemma chainProb_mem (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    0 ≤ chainProb n k ∧ chainProb n k ≤ 1 := by
  set θ := π / (n + 4)
  have hc : 0 < cos θ := cos_angle_pos n
  have hs1 : 0 < sin ((k + 1) * θ) := sin_mul_angle_pos n (by positivity)
    (by have : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
        linarith)
  have hs2 : 0 ≤ sin ((k + 2) * θ) := sin_mul_angle_nonneg n (by positivity)
    (by have : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
        linarith)
  have hs0 : 0 ≤ sin (k * θ) := sin_mul_angle_nonneg n (by positivity)
    (by have : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
        linarith)
  have hden : 0 < 2 * cos θ * sin ((k + 1) * θ) := by positivity
  have hsum := sin_add_add_sin_sub ((k + 1) * θ) θ
  refine ⟨div_nonneg hs2 hden.le, (div_le_one hden).2 ?_⟩
  have e1 : (k + 1) * θ + θ = (k + 2) * θ := by ring
  have e2 : (k + 1) * θ - θ = k * θ := by ring
  rw [e1, e2] at hsum
  linarith

-- The first chain probability is the common win rate.
private lemma chainProb_one (n : ℕ) : chainProb n 1 = chainValue n := by
  unfold chainProb chainValue
  set θ := π / (n + 4)
  have hc : 0 < cos θ := cos_angle_pos n
  have hs : 0 < sin θ := by
    have := sin_mul_angle_pos n (j := 1) one_pos
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simpa using this
  have h3 : sin ((((1 : ℕ) : ℝ) + 2) * θ) = sin θ * (4 * cos θ ^ 2 - 1) := by
    push_cast
    rw [show ((1 : ℝ) + 2) * θ = 3 * θ by ring, sin_three_mul, cos_sq' θ]
    ring
  have h2 : sin ((((1 : ℕ) : ℝ) + 1) * θ) = 2 * sin θ * cos θ := by
    push_cast
    rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, sin_two_mul]
  rw [h3, h2]
  field_simp
  ring

-- The last chain probability is one minus the common win rate.
private lemma chainProb_last (n : ℕ) : chainProb n (n + 1) = 1 - chainValue n := by
  unfold chainProb chainValue
  set θ := π / (n + 4)
  have hc : 0 < cos θ := cos_angle_pos n
  have hs : 0 < sin θ := by
    have := sin_mul_angle_pos n (j := 1) one_pos
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simpa using this
  have hπ : ((n : ℝ) + 4) * θ = π := by
    simp only [θ]
    field_simp
  have h1 : sin ((((n + 1 : ℕ) : ℝ) + 2) * θ) = sin θ := by
    push_cast
    rw [show ((n : ℝ) + 1 + 2) * θ = π - θ by linarith, sin_pi_sub]
  have h2 : sin ((((n + 1 : ℕ) : ℝ) + 1) * θ) = 2 * sin θ * cos θ := by
    push_cast
    rw [show ((n : ℝ) + 1 + 1) * θ = π - 2 * θ by linarith, sin_pi_sub, sin_two_mul]
  rw [h1, h2]
  field_simp
  ring

-- The recursion `α_k (1 - α_{k+1}) = 1/(4 cos² θ)` of the chain.
private lemma chainProb_mul (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    chainProb n k * (1 - chainProb n (k + 1)) = 1 - chainValue n := by
  unfold chainProb chainValue
  set θ := π / (n + 4)
  have hc : 0 < cos θ := cos_angle_pos n
  have hkr : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hs1 : 0 < sin ((k + 1) * θ) := sin_mul_angle_pos n (by positivity) (by linarith)
  have hs2 : 0 < sin ((k + 2) * θ) := sin_mul_angle_pos n (by positivity) (by linarith)
  have hsum := sin_add_add_sin_sub ((k + 2) * θ) θ
  have e1 : (k + 2) * θ + θ = ((k + 1 : ℕ) + 2 : ℝ) * θ := by push_cast; ring
  have e2 : (k + 2) * θ - θ = (k + 1) * θ := by ring
  have e3 : (((k + 1 : ℕ) : ℝ) + 1) * θ = (k + 2) * θ := by push_cast; ring
  rw [e1, e2] at hsum
  rw [e3]
  have hS3 : sin ((((k + 1 : ℕ) : ℝ) + 2) * θ) =
      2 * sin ((k + 2) * θ) * cos θ - sin ((k + 1) * θ) := by
    linarith
  rw [hS3]
  have hs1' := hs1.ne'
  have hs2' := hs2.ne'
  have hc' := hc.ne'
  generalize sin ((k + 1) * θ) = A at hs1' ⊢
  generalize sin ((k + 2) * θ) = B at hs2' ⊢
  generalize cos θ = C at hc' ⊢
  field_simp
  ring

/-- **The number $1 - 1/(4\cos^2(\pi/(n + 4)))$ increases strictly with $n$ and tends to $3/4$.**
For natural numbers $a < b$ the number at $b$ is larger than the number at $a$, and the numbers tend
to $3/4$ as $n$ tends to infinity.

Source: derived here. -/
theorem chainValue_strictMono_tendsto :
    StrictMono chainValue ∧ Tendsto chainValue atTop (𝓝 (3 / 4)) := by
  constructor
  · intro a b hab
    unfold chainValue
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hθ : π / ((b : ℝ) + 4) < π / ((a : ℝ) + 4) :=
      div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
    have hcos : cos (π / ((a : ℝ) + 4)) < cos (π / ((b : ℝ) + 4)) := by
      apply cos_lt_cos_of_nonneg_of_le_pi (angle_pos b).le _ hθ
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    have ha := cos_angle_pos a
    have hsq : cos (π / ((a : ℝ) + 4)) ^ 2 < cos (π / ((b : ℝ) + 4)) ^ 2 := by
      nlinarith
    have : 1 / (4 * cos (π / ((b : ℝ) + 4)) ^ 2) < 1 / (4 * cos (π / ((a : ℝ) + 4)) ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  · have h0 : Tendsto (fun n : ℕ => π / ((n : ℝ) + 4)) atTop (𝓝 0) := by
      have hg : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
        tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hg
    have hc : Tendsto (fun n : ℕ => cos (π / ((n : ℝ) + 4))) atTop (𝓝 1) := by
      have := (continuous_cos.tendsto 0).comp h0
      simpa [Function.comp_def] using this
    have := ((hc.pow 2).const_mul 4).inv₀ (by norm_num)
    have h2 := this.const_sub 1
    unfold chainValue
    convert h2 using 2
    · simp [one_div]
    · norm_num

/-- **For $m = 2$, $4$ and $6$ models the chain value is $1/2$, $2/3$ and $\sqrt 2/2$.** The number
$1 - 1/(4\cos^2(\pi/(n + 4)))$ equals $1/2$ for $n = 0$, $2/3$ for $n = 2$ and $\sqrt 2/2$ for
$n = 4$.

Source: derived here. -/
theorem chainValue_values :
    chainValue 0 = 1 / 2 ∧ chainValue 2 = 2 / 3 ∧ chainValue 4 = √2 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold chainValue
    rw [show π / ((0 : ℕ) + 4 : ℝ) = π / 4 by norm_num, cos_pi_div_four]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, h2]
    norm_num
  · unfold chainValue
    rw [show π / ((2 : ℕ) + 4 : ℝ) = π / 6 by norm_num, cos_pi_div_six]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [div_pow, h3]
    norm_num
  · unfold chainValue
    rw [show π / ((4 : ℕ) + 4 : ℝ) = π / 8 by norm_num, cos_pi_div_eight]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h22 : √(2 + √2) ^ 2 = 2 + √2 := Real.sq_sqrt (by positivity)
    rw [div_pow, h22]
    field_simp
    nlinarith [h2]

-- The two-point law of the chain is a probability measure.
private lemma isProbabilityMeasure_twoPoint {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac true +
      ENNReal.ofReal (1 - a) • Measure.dirac false) := by
  constructor
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- **Chain laws: for $m = n + 2 \ge 2$ independent scores with at most two values, every win rate
of the cycle equals $1 - 1/(4\cos^2(\pi/(m + 2)))$.** Let $n$ be a natural number, $m = n + 2$,
$\theta = \pi/(m + 2)$ and $\alpha_k = \sin((k + 2)\theta)/(2\cos\theta \sin((k + 1)\theta))$ for
$k = 0, \dots, m - 1$. Let $\mu_k$ be the law on $\{\mathrm{true}, \mathrm{false}\}$ with mass
$\alpha_k$ at true and $1 - \alpha_k$ at false, and $P$ the product of $\mu_0, \dots, \mu_{m-1}$ on
the families $\omega = (\omega_0, \dots, \omega_{m-1})$. Put $X_0 = 0$ and, for $1 \le k \le m - 1$,
$X_k(\omega) = -k$ if $\omega_k$ is true and $X_k(\omega) = m - k$ otherwise. Then $P$ is a
probability measure, $X_0, \dots, X_{m-1}$ are mutually independent under $P$, and
$P(X_{i+1} < X_i) = 1 - 1/(4\cos^2\theta)$ for every $i$, the index $i + 1$ being taken modulo $m$.

Source: in substance, that this value is attained by $m$ independent random variables is in Z.
Usiskin, *Max-min probabilities in the voting paradox*, Annals of Mathematical Statistics 35 (1964).
Derived here: these laws and the computation. -/
theorem winRate_eq_chainValue (n : ℕ) (μ : Fin (n + 2) → Measure Bool)
    (X : Fin (n + 2) → (Fin (n + 2) → Bool) → ℝ)
    (hμ : ∀ k, μ k = ENNReal.ofReal (chainProb n k) • Measure.dirac true +
      ENNReal.ofReal (1 - chainProb n k) • Measure.dirac false)
    (hX : ∀ k ω, X k ω = if k = 0 then 0 else if ω k then -((k : ℕ) : ℝ) else n + 2 - (k : ℕ)) :
    IsProbabilityMeasure (Measure.pi μ) ∧ iIndepFun X (Measure.pi μ) ∧
      ∀ i, (Measure.pi μ).real {ω | X (i + 1) ω < X i ω} = chainValue n := by
  have hmem : ∀ k : Fin (n + 2), 0 ≤ chainProb n k ∧ chainProb n k ≤ 1 :=
    fun k => chainProb_mem n (by omega)
  have hprob : ∀ k, IsProbabilityMeasure (μ k) := fun k => by
    rw [hμ k]
    exact isProbabilityMeasure_twoPoint (hmem k).1 (hmem k).2
  set P := Measure.pi μ with hP
  have htrue : ∀ k, μ k {true} = ENNReal.ofReal (chainProb n k) := fun k => by
    rw [hμ k]; simp
  have hfalse : ∀ k, μ k {false} = ENNReal.ofReal (1 - chainProb n k) := fun k => by
    rw [hμ k]; simp
  have hcoord : ∀ (k : Fin (n + 2)) (b : Bool), P {ω | ω k = b} = μ k {b} := by
    intro k b
    rw [← (measurePreserving_eval μ k).map_eq,
      Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton b)]
    rfl
  have hcoordind : iIndepFun (fun k (ω : Fin (n + 2) → Bool) => ω k) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  set g : (k : Fin (n + 2)) → Bool → ℝ := fun k b =>
    if k = 0 then 0 else if b then -((k : ℕ) : ℝ) else n + 2 - (k : ℕ) with hg
  have hXg : X = fun k ω => g k (ω k) := by
    funext k ω
    rw [hX]
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [hXg]
    exact iIndepFun_pi (X := g) (fun _ => (measurable_of_countable _).aemeasurable)
  · have h1ne : (1 : Fin (n + 2)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hcoordind2 : ∀ a b : Fin (n + 2), a ≠ b → ∀ s t : Set Bool,
        P ({ω | ω a ∈ s} ∩ {ω | ω b ∈ t}) = P {ω | ω a ∈ s} * P {ω | ω b ∈ t} := by
      intro a b hab s t
      exact (hcoordind.indepFun hab).measure_inter_preimage_eq_mul s t
        ((Set.toFinite s).measurableSet) ((Set.toFinite t).measurableSet)
    intro i
    rcases Nat.lt_or_ge (i : ℕ) 1 with hi0 | hi1
    · have hi : i = 0 := by
        ext
        simp only [Fin.val_zero]
        omega
      subst hi
      have hs : {ω : Fin (n + 2) → Bool | X (0 + 1) ω < X 0 ω} = {ω | ω 1 = true} := by
        ext ω
        simp only [zero_add, mem_ofPred_eq, hX, h1ne, Fin.val_one]
        cases ω 1
        · simp
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        · simp
      rw [hs, measureReal_def, hcoord, htrue, ENNReal.toReal_ofReal (hmem 1).1]
      simpa [Fin.val_one] using chainProb_one n
    · rcases Nat.lt_or_ge (i : ℕ) (n + 1) with hin | hin
      · have hlt : i < Fin.last (n + 1) := by
          rw [Fin.lt_def]; simp; omega
        have hval : ((i + 1 : Fin (n + 2)) : ℕ) = (i : ℕ) + 1 := Fin.val_add_one_of_lt hlt
        have hi0 : i ≠ 0 := by intro h; rw [h] at hi1; simp at hi1
        have hj0 : i + 1 ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          rw [hval] at this
          simp at this
        have hij : i ≠ i + 1 := by intro h; have := congrArg Fin.val h; rw [hval] at this; omega
        have hs : {ω : Fin (n + 2) → Bool | X (i + 1) ω < X i ω} =
            ({ω | ω i ∈ ({true} : Set Bool)} ∩ {ω | ω (i + 1) ∈ ({false} : Set Bool)})ᶜ := by
          ext ω
          simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_singleton_iff, hX,
            hi0, hj0, hval]
          have hin' : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : (i : ℕ) ≤ n)
          cases ω i <;> cases ω (i + 1) <;> simp <;> linarith
        have hmeas : MeasurableSet ({ω : Fin (n + 2) → Bool | ω i ∈ ({true} : Set Bool)} ∩
            {ω | ω (i + 1) ∈ ({false} : Set Bool)}) := (Set.toFinite _).measurableSet
        rw [hs, probReal_compl_eq_one_sub hmeas, measureReal_def, hcoordind2 i (i + 1) hij]
        have e1 : P {ω | ω i ∈ ({true} : Set Bool)} = μ i {true} := hcoord i true
        have e2 : P {ω | ω (i + 1) ∈ ({false} : Set Bool)} = μ (i + 1) {false} :=
          hcoord (i + 1) false
        rw [e1, e2, htrue, hfalse, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hmem i).1,
          ENNReal.toReal_ofReal (by linarith [(hmem (i + 1)).2]), hval]
        have := chainProb_mul n (k := (i : ℕ)) (by omega)
        linarith
      · have hi : i = Fin.last (n + 1) := Fin.ext (by simp; omega)
        subst hi
        have hlast0 : Fin.last (n + 1) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hs : {ω : Fin (n + 2) → Bool | X (Fin.last (n + 1) + 1) ω < X (Fin.last (n + 1)) ω} =
            {ω | ω (Fin.last (n + 1)) = false} := by
          ext ω
          simp only [Fin.last_add_one, mem_ofPred_eq, hX, hlast0, Fin.val_last]
          cases ω (Fin.last (n + 1))
          · simp
          · simp
            linarith
        rw [hs, measureReal_def, hcoord, hfalse,
          ENNReal.toReal_ofReal (by linarith [(hmem (Fin.last (n + 1))).2])]
        have := chainProb_last n
        simp only [Fin.val_last]
        linarith

/-- **$3/4$ is the least number that bounds, for every $m \ge 2$, the smallest win rate of $m$
models whose consecutive scores are independent.** Consider the set of real numbers $c$ such that,
for every probability space (on a type of the lowest universe), every natural number $n$ and all
measurable real random variables $X_0, \dots, X_{n+1}$ with $X_i$ and $X_{i+1}$ independent for
every $i$ (index modulo $n + 2$), some $i$ satisfies $P(X_{i+1} < X_i) \le c$. Then $3/4$ belongs
to this set and is at most every number of it.

Source: in substance, this follows for independent random variables from the values of Z. Usiskin,
*Max-min probabilities in the voting paradox*, Annals of Mathematical Statistics 35 (1964). Derived
here: this proof.
-/
theorem isLeast_three_quarters :
    IsLeast {c : ℝ | ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (X : Fin (n + 2) → Ω → ℝ), (∀ i, Measurable (X i)) →
      (∀ i, IndepFun (X i) (X (i + 1)) P) → ∃ i, P.real {ω | X (i + 1) ω < X i ω} ≤ c}
      (3 / 4) := by
  refine ⟨fun Ω _ P _ n X hX hind => exists_winRate_le_three_quarters X hX hind, fun c hc => ?_⟩
  have hle : ∀ n, chainValue n ≤ c := by
    intro n
    obtain ⟨hP, hind, hwin⟩ := winRate_eq_chainValue n
      (fun k => ENNReal.ofReal (chainProb n k) • Measure.dirac true +
        ENNReal.ofReal (1 - chainProb n k) • Measure.dirac false)
      (fun k ω => if k = 0 then 0 else if ω k then -((k : ℕ) : ℝ) else n + 2 - (k : ℕ))
      (fun k => rfl) (fun k ω => rfl)
    have hne : ∀ i : Fin (n + 2), i ≠ i + 1 := by
      intro i h
      have h1 : (1 : Fin (n + 2)) = 0 := by
        have := congrArg (· - i) h
        simpa using this.symm
      have := congrArg Fin.val h1
      simp at this
    obtain ⟨i, hi⟩ := hc (Fin (n + 2) → Bool) _ n _ (fun i => measurable_of_countable _)
      (fun i => hind.indepFun (hne i))
    rw [hwin i] at hi
    exact hi
  exact le_of_tendsto' chainValue_strictMono_tendsto.2 hle

end ProbabilityTheory.ManyModelCycles
