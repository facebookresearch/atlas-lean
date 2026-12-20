/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# When a decoding threshold meets a rival's mean distance

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160. The exercise asks for exponentially likely uniqueness under its
stated distance and rate assumptions. This work checks the inclusive threshold, gives a boundary
obstruction, and separates it from a corrected strict-margin sufficient condition. The obstruction
and corrected estimate are not attributed to the source.
-/

open Finset MeasureTheory ProbabilityTheory Real

namespace InformationTheory.ThresholdRivalNoise

/-- **Independent flip-mask law.** On $n$ Boolean coordinates, independently put a flip at
each position with probability $p∈[0,1]$. Words and masks use the same coordinate order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, uses a binary flip channel at $p=1/2-2ε$. Here the channel is a
product measure for arbitrary crossover probability. -/
@[expose] public noncomputable def noise (n : ℕ) (p : unitInterval) : Measure (Fin n → Bool) :=
  Measure.pi fun _ ↦ bernoulliMeasure true false p

private instance {n : ℕ} {p : unitInterval} : IsProbabilityMeasure (noise n p) := by
  unfold noise; infer_instance

private abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

/-- **Closed-ball failure event.** Send binary word $c$ of length $n$ and flip precisely the
positions selected by $z$. Failure at absolute radius $R$ means either $c$ itself is outside
the ball or some rival in the finite code $C$ is in it. Intended for $c∈C$; the erased set
$C∖\{c\}$ excludes the transmitted word even when there is no rival.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, asks for the transmitted word to be unique within relative radius
$1/2-ε$. Here the event uses a real threshold in bit positions. -/
public def failure (C : Finset (Fin n → Bool)) (c : Fin n → Bool) (R : ℝ) : Set (Fin n → Bool) :=
  {z | R < (hammingDist (fun i ↦ c i ^^ z i) c : ℝ)} ∪
    ⋃ w ∈ C.erase c, {z | (hammingDist (fun i ↦ c i ^^ z i) w : ℝ) ≤ R}

private def bit (a b z : Bool) : ℝ := if (a ^^ z) = b then 0 else 1
private abbrev dist (c w z : Word n) : ℝ := hammingDist (fun i ↦ c i ^^ z i) w
private def avg (p : unitInterval) (c w : Word n) : ℝ :=
  n * (p : ℝ) + (1 - 2 * p) * hammingDist c w

private theorem sum_bits (c w z : Word n) : ∑ i, bit (c i) (w i) (z i) = dist c w z := by
  simp only [dist, hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  apply sum_congr rfl; intro i _; by_cases he : (c i ^^ z i) = w i <;> simp [bit, he]

private theorem coord (p : unitInterval) (c w : Word n) (i : Fin n) :
    ∫ z, bit (c i) (w i) (z i) ∂noise n p =
      (p : ℝ) + (1 - 2 * p) * (if c i ≠ w i then 1 else 0) := by
  let f := bit (c i) (w i)
  have he := measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false p) i
  have hi := integral_map (μ := Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false p))
    he.measurable.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [he.map_eq, integral_bernoulliMeasure] at hi
  change (∫ z, f (z i) ∂noise n p) = _
  refine hi.symm.trans ?_; dsimp [f]; cases c i <;> cases w i <;> simp [bit] <;> ring

private theorem sum_means (p : unitInterval) (c w : Word n) :
    ∑ i, (∫ z, bit (c i) (w i) (z i) ∂noise n p) = avg p c w := by
  simp_rw [coord, sum_add_distrib, ← mul_sum]; simp only [avg, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

/-- **Mean received distance to a fixed candidate.** In a length-$n$ binary symmetric
channel with crossover $p$, a candidate differing from the transmitted word at $d$ places
has mean received distance $np+(1-2p)d$. In particular $d=0$ gives mean $np$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, sets the distance and noise parameters. This identity is computed
here to check the candidate's margin relative to the threshold. -/
public theorem mean_distance (p : unitInterval) (c w : Fin n → Bool) :
    (∫ z, (hammingDist (fun i ↦ c i ^^ z i) w : ℝ) ∂noise n p) =
      n * (p : ℝ) + (1 - 2 * p) * hammingDist c w := by
  change (∫ z, dist c w z ∂noise n p) = avg p c w
  simp_rw [← sum_bits]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, sum_means]

/-- **Exact mean margin at the printed radius.** For $p=1/2-2ε$ and two words at absolute
Hamming distance $d$, the rival's mean received distance minus $(1/2-ε)n$ is exactly
$4ε(d-n/4)$. Thus a rival at relative distance $1/4$ has zero margin, at every length
where that distance is integral and every admissible $0≤ε≤1/4$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, specifies the radius and crossover. The mean-margin identity here
explains why equality of relative distance is a boundary case. -/
public theorem mean_margin (c w : Fin n → Bool) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1 / 4) :
    let p : unitInterval := ⟨1 / 2 - 2 * ε, by constructor <;> linarith⟩
    (∫ z, (hammingDist (fun i ↦ c i ^^ z i) w : ℝ) ∂noise n p) - (1 / 2 - ε) * n =
      4 * ε * ((hammingDist c w : ℝ) - n / 4) := by
  intro p; rw [mean_distance]; dsimp [p]; ring

private theorem centered (p : unitInterval) (c w : Word n) :
    HasSubgaussianMGF (fun z ↦ dist c w z - avg p c w) (n / 4) (noise n p) := by
  let P := noise n p
  let f i := bit (c i) (w i)
  let m (i : Fin n) := ∫ z, f i (z i) ∂P
  have hind : iIndepFun (fun i (z : Word n) ↦ f i (z i) - m i) P :=
    iIndepFun_pi (μ := fun _ ↦ bernoulliMeasure true false p)
      (X := fun i z ↦ f i z - m i) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hsub (i : Fin n) : HasSubgaussianMGF (fun (z : Word n) ↦ f i (z i) - m i) (1 / 4) P := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := (0 : ℝ)) (b := 1)
      (X := fun z : Word n ↦ f i (z i)) Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun z ↦ by dsimp [f, bit]; split_ifs <;> constructor <;> norm_num)
    convert h using 1; norm_num
  have h := HasSubgaussianMGF.sum_of_iIndepFun hind (s := univ) (fun i _ ↦ hsub i)
  simpa only [sum_sub_distrib, f, m, P, sum_bits, sum_means, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one_div] using h

/-- **Finite threshold bound with separate positive margins.** For a word $c∈C$ and an
absolute radius $R$, let $t,s≥0$ be margins in positions: the true mean is at most $R-t$,
and every other mean is at least $R+s$. The failure probability is at most one upper-tail
term plus one lower-tail term per other codeword. Zero margins give no decay in those terms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, asks for an exponential conclusion at a particular radius. Here the
finite Hoeffding bound states the margin it actually requires. -/
public theorem margin_bound (hn : 0 < n) (p : unitInterval) (C : Finset (Fin n → Bool))
    {c : Fin n → Bool} (hc : c ∈ C) (R t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (htrue : n * (p : ℝ) + t ≤ R)
    (hrival : ∀ w ∈ C.erase c, R + s ≤ n * (p : ℝ) + (1 - 2 * p) * hammingDist c w) :
    (noise n p).real (failure C c R) ≤
      exp (-2 * t ^ 2 / n) + (C.card - 1) * exp (-2 * s ^ 2 / n) := by
  let P := noise n p
  have simp_exp (x : ℝ) : -x ^ 2 / (2 * ((n : ℝ) / 4)) = -2 * x ^ 2 / n := by field_simp; ring
  have trueH := (centered p c c).measure_ge_le ht
  have rivalH (w : Word n) := (centered p c w).neg.measure_ge_le hs
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · refine (measureReal_mono ?_).trans (trueH.trans_eq ?_)
    · intro z hz; change R < dist c c z at hz
      change t ≤ dist c c z - avg p c c; simp [avg]; linarith
    · simp [simp_exp]
  · refine (measureReal_biUnion_finset_le _ _).trans
      ((sum_le_sum (g := fun _ ↦ exp (-2 * s ^ 2 / n)) (fun w hw ↦ ?_)).trans_eq ?_)
    · refine (measureReal_mono ?_).trans ((rivalH w).trans_eq ?_)
      · intro z hz; change dist c w z ≤ R at hz
        change s ≤ -(dist c w z - avg p c w); dsimp [avg]; linarith [hrival w hw]
      · simp [simp_exp]
    · simp [hc, card_erase_of_mem, Nat.cast_sub (card_pos.mpr ⟨c, hc⟩ : 1 ≤ C.card)]

/-- **Corrected exponential bound with distance slack.** At length $n>0$ let
$0<ε≤1/4$, $p=1/2-2ε$, and $γ>0$. If each rival differs from $c∈C$ in at least
$(1/4+γ)n$ positions and $|C|≤\exp(16ε^2γ^2n)$, threshold failure at the original radius
$(1/2-ε)n$ is bounded by two negative exponentials. The code-size condition uses natural
exponentials; in bits per position its sufficient rate is $16ε^2γ^2/\ln 2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, asks for exponential uniqueness with no distance slack. This
repaired theorem assumes $γ>0$ and derives its own finite constants. -/
public theorem distance_slack (hn : 0 < n) (C : Finset (Fin n → Bool)) {c : Fin n → Bool}
    (hc : c ∈ C) {ε γ : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 4) (hg : 0 < γ)
    (hd : ∀ w ∈ C.erase c, (1 / 4 + γ) * n ≤ hammingDist c w)
    (hC : C.card ≤ exp (16 * ε ^ 2 * γ ^ 2 * n)) :
    let p : unitInterval := ⟨1 / 2 - 2 * ε, by constructor <;> linarith⟩
    (noise n p).real (failure C c ((1 / 2 - ε) * n)) ≤
      exp (-2 * ε ^ 2 * n) + exp (-16 * ε ^ 2 * γ ^ 2 * n) := by
  intro p
  have h := margin_bound hn p C hc ((1 / 2 - ε) * n) (ε * n) (4 * ε * γ * n)
    (by positivity) (by positivity)
    (by dsimp [p]; linarith) (fun w hw ↦ by
      dsimp [p]; nlinarith [mul_le_mul_of_nonneg_left (hd w hw) (show 0 ≤ 4 * ε by positivity)])
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show -2 * (ε * n) ^ 2 / n = -2 * ε ^ 2 * n by field_simp,
    show -2 * (4 * ε * γ * n) ^ 2 / n = -32 * ε ^ 2 * γ ^ 2 * n by field_simp; ring] at h
  refine h.trans (add_le_add_right ?_ _)
  calc _ ≤ exp (16 * ε ^ 2 * γ ^ 2 * n) * exp (-32 * ε ^ 2 * γ ^ 2 * n) := by gcongr; linarith
       _ = _ := by rw [← exp_add]; congr 1; ring

/-- **Repair at the original minimum distance by shrinking the radius.** Keep relative
distance at least $1/4$ from the sent codeword $c$, with crossover $1/2-2ε$, $0<ε≤1/4$.
At relative radius $1/2-3ε/2$ both means have a margin of at least $εn/2$ on the correct
side. For $|C|≤\exp(ε^2n/4)$, the closed-ball failure probability is at most $\exp(-ε^2n/4)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, asks about the larger relative radius $1/2-ε$. This midpoint
threshold, rate condition and exponent are proved here instead. -/
public theorem narrower_radius (hn : 0 < n) (C : Finset (Fin n → Bool)) {c : Fin n → Bool}
    (hc : c ∈ C) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 4)
    (hd : ∀ w ∈ C.erase c, (n : ℝ) / 4 ≤ hammingDist c w) (hC : C.card ≤ exp (ε ^ 2 * n / 4)) :
    let p : unitInterval := ⟨1 / 2 - 2 * ε, by constructor <;> linarith⟩
    (noise n p).real (failure C c ((1 / 2 - 3 * ε / 2) * n)) ≤ exp (-ε ^ 2 * n / 4) := by
  intro p
  have h := margin_bound hn p C hc ((1 / 2 - 3 * ε / 2) * n) (ε * n / 2) (ε * n / 2)
    (by positivity) (by positivity)
    (by dsimp [p]; linarith) (fun w hw ↦ by
      dsimp [p]; nlinarith [mul_le_mul_of_nonneg_left (hd w hw) he.le])
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show -2 * (ε * n / 2) ^ 2 / n = -ε ^ 2 * n / 2 by field_simp] at h
  calc _ ≤ C.card * exp (-ε ^ 2 * n / 2) := h.trans_eq (by ring)
       _ ≤ exp (ε ^ 2 * n / 4) * exp (-ε ^ 2 * n / 2) := by gcongr
       _ = _ := by rw [← exp_add]; congr 1; ring

/-- **Mass at or below an integer mean.** On a finite probability space a nonnegative
integer-valued variable $D$ of mean $m∈ℕ$ satisfies $\Pr[D≤m]≥1/(m+1)$. Above $m$ it
contributes at least $m+1$ to the mean. No independence or symmetry is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, motivates the closed-threshold question. This elementary lattice
bound used to refute the boundary case is derived here. -/
public theorem integer_mean {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ℕ) (m : ℕ) (hm : (∫ z, (D z : ℝ) ∂P) = m) :
    1 / ((m : ℝ) + 1) ≤ P.real {z | D z ≤ m} := by
  let S := {z | D z ≤ m}
  have hs : MeasurableSet S := Set.Finite.measurableSet (Set.toFinite _)
  have hi : ∫ z, Sᶜ.indicator (fun _ ↦ (m : ℝ) + 1) z ∂P ≤ ∫ z, (D z : ℝ) ∂P := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro z; by_cases hz : z ∈ S
    · simp [hz]
    · have h : m + 1 ≤ D z := Nat.lt_of_not_ge hz
      simpa [hz] using (show (m : ℝ) + 1 ≤ D z by exact_mod_cast h)
  rw [integral_indicator_const _ hs.compl, measureReal_compl hs, probReal_univ,
    smul_eq_mul, hm] at hi
  change 1 / _ ≤ P.real S
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **Boundary family with polynomial failure.** For $k≥1$ there are two distinct binary
words $c,w$ of length $8k$ at Hamming distance $2k$, so that the code $\{c,w\}$ has exactly
two words, such that, at crossover $1/4$ (that is, $ε=1/8$) and closed radius $3k$, the
closed-ball failure probability when $c$ is sent is at least $1/(3k+1)$. Failure means that
the received word is at distance more than $3k$ from $c$ or at most $3k$ from $w$; no
assertion about nearest-neighbor decoding is needed. The rate of this two-word code is
precisely one bit per $8k$ positions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, asks for exponentially small failure at relative distance at least
$1/4$. This family at equality is a counterexample, not a construction given by the exercise. -/
public theorem boundary (k : ℕ) (hk : 0 < k) :
    let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    ∃ c w : Fin (8 * k) → Bool, c ≠ w ∧ hammingDist c w = 2 * k ∧
      ({c, w} : Finset _).card = 2 ∧ 1 / ((3 * k : ℕ) + 1 : ℝ) ≤
        (noise (8 * k) p).real (failure {c, w} c (3 * k)) := by
  intro p
  obtain ⟨T, _, hT⟩ := (univ : Finset (Fin (8 * k))).exists_subset_card_eq
    (show 2 * k ≤ univ.card by rw [card_univ, Fintype.card_fin]; omega)
  let c (_ : Fin (8 * k)) := false
  let w (i : Fin (8 * k)) := decide (i ∈ T)
  have hd : hammingDist c w = 2 * k := by simpa [hammingDist, c, w] using hT
  have hne : c ≠ w := fun h ↦ by rw [h, hammingDist_self] at hd; omega
  refine ⟨c, w, hne, hd, by simp [hne], ?_⟩
  let D (z : Word (8 * k)) := hammingDist (fun i ↦ c i ^^ z i) w
  have hh := mean_distance p c w
  change (∫ z, (D z : ℝ) ∂noise _ p) = _ at hh
  rw [hd] at hh
  have hm : (∫ z, (D z : ℝ) ∂noise _ p) = ((3 * k : ℕ) : ℝ) := by
    rw [hh]; dsimp [p]; push_cast; ring
  refine (integer_mean _ D (3 * k) hm).trans (measureReal_mono ?_)
  intro z hz; apply Or.inr
  exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨by simp [hne.symm], by
    change (D z : ℝ) ≤ 3 * k; exact_mod_cast hz⟩⟩

private theorem large_length (α A b : ℝ) (ha : 0 < α) (hA : 0 < A) (hb : 0 < b) (n₀ : ℕ) :
    ∃ k : ℕ, 0 < k ∧ n₀ ≤ 8 * k ∧ 1 / (8 * (k : ℝ)) ≤ α / 64 ∧
      A * exp (-(b * (8 * k))) < 1 / (3 * k + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (n₀ : ℝ) 1) (max (8 / α) (A / (8 * b ^ 2))))
  have h1 : (1 : ℝ) < k := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hk)
  have h0 : 0 < (k : ℝ) := by linarith
  have hN : n₀ < k := by exact_mod_cast (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hk)
  have hα := (div_lt_iff₀ ha).mp ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hk))
  have hβ := (div_lt_iff₀ (show 0 < 8 * b ^ 2 by positivity)).mp
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hk))
  refine ⟨k, by exact_mod_cast h0, by omega, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · rw [exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos _) (by positivity), one_mul]
    have hex := pow_div_factorial_le_exp (b * (8 * k)) (by positivity) 2
    norm_num at hex
    nlinarith [mul_lt_mul_of_pos_right hβ h0, mul_le_mul_of_nonneg_left h1.le hA.le]

/-- **No exponential failure guarantee at the printed boundary.** Fix $ε=1/8$. For every
rate prefactor $α>0$, constants $A,b>0$ and minimum length $n₀$, some two-word code of
length $n=8k≥n₀$ and distance $2k=n/4$ has rate $1/n≤αε^2$ and closed-radius failure
probability greater than $A\exp(-bn)$ when one of its words is sent. Exponential smallness
therefore fails even with arbitrarily small positive rate prefactor and fixed crossover $1/4$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3(1), p. 160, asks for an exponential error bound. This counterexample disproves
the requested closed-ball conclusion as printed; it is not a counterexample to reliable unique
decoding by other rules. -/
public theorem no_exponential (α A b : ℝ) (ha : 0 < α) (hA : 0 < A) (hb : 0 < b) (n₀ : ℕ) :
    let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    ∃ k : ℕ, 0 < k ∧ n₀ ≤ 8 * k ∧ 1 / (8 * (k : ℝ)) ≤ α * (1 / 8) ^ 2 ∧
      ∃ c w : Fin (8 * k) → Bool, c ≠ w ∧ hammingDist c w = 2 * k ∧ ({c, w} : Finset _).card = 2 ∧
        A * exp (-(b * (8 * k))) < (noise (8 * k) p).real (failure {c, w} c (3 * k)) := by
  intro p
  obtain ⟨k, hk, hn, hr, he⟩ := large_length α A b ha hA hb n₀
  obtain ⟨c, w, hd, hdist, hcard, hp⟩ := boundary k hk
  refine ⟨k, hk, hn, by linarith, c, w, hd, hdist, hcard, he.trans_le ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp

end InformationTheory.ThresholdRivalNoise
