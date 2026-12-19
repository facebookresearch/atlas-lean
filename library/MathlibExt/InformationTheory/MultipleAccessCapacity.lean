/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RandomCodingBound
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Two-user discrete memoryless multiple-access channels

A channel `W : α × β → PMF γ` takes one input from each sender, with finite input alphabets
`α` and `β` and a finite output alphabet `γ`. Block probabilities multiply the single-use
probabilities, using `RandomCodingBound.blockTransition` on paired inputs.

The two encoders in `MACCode` see their own messages only. The decoder estimates both messages;
`MACCode.averageError` averages the probability of at least one wrong estimate over independent
uniform messages. `macBlockAchievableRates` uses nonnegative rates in bits per channel use and
lower bounds on the two message sizes. `macCapacityRegion` intersects, over positive error
tolerances, the closures of the corresponding sets of rates achievable for all large lengths.
`convex_macCapacityRegion` proves that this region is convex, by time sharing: a code on the
first `⌊a n⌋₊` letters followed by a code on the remaining letters.

## References

* Yury Polyanskiy and Yihong Wu, *Lecture Notes on Information Theory*, MIT 6.441,
  Spring 2016, Definition 26.1, pp. 268–269. The channel is specialized to the memoryless
  case, and the two integer message sizes are bounded below by the corresponding real powers.
  Section 26.3, step 1 of the proof of Theorem 26.1, p. 272, gives the time-sharing argument
  for equal weights.
  <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>
* `MathlibExt.InformationTheory.RandomCodingBound.blockTransition` gives the block law;
  its `sum_blockInputProb` uses the same product normalization as the success formula here.
-/

namespace InformationTheory

open Filter
open MathlibExt.InformationTheory.RandomCodingBound
open scoped BigOperators

/-- **Two-user block code.** For finite input and output alphabets, positive block length `n`,
and positive message sizes `M₁` and `M₂`, each encoder maps its own message to a word of length
`n` over its input alphabet. The joint decoder maps an output word of length `n` to a pair of
messages. The encoders need not be injective.
See Polyanskiy and Wu, Definition 26.1, pp. 268–269. -/
structure MACCode (α β γ : Type*) [Finite α] [Finite β] [Finite γ] (n M₁ M₂ : ℕ) where
  /-- The block length is positive. -/
  blocklength_pos : 0 < n
  /-- The first sender has at least one message. -/
  messages₁_pos : 0 < M₁
  /-- The second sender has at least one message. -/
  messages₂_pos : 0 < M₂
  /-- The first sender's encoder, which sees only its own message. -/
  encode₁ : Fin M₁ → Fin n → α
  /-- The second sender's encoder, which sees only its own message. -/
  encode₂ : Fin M₂ → Fin n → β
  /-- The joint decoder, which sees the full output word. -/
  decode : (Fin n → γ) → Fin M₁ × Fin M₂

variable {α β γ : Type*} [Finite α] [Finite β] [Fintype γ]

namespace MACCode

/-- **Average error probability of a two-user code.** For a memoryless channel with finite
input and output alphabets, sum the block probabilities of the output words decoded to a
wrong pair for each message pair, then average over the `M₁ * M₂` equally likely pairs
(independent uniform messages). See Polyanskiy and Wu, Definition 26.1, pp. 268–269. -/
noncomputable def averageError {n M₁ M₂ : ℕ} (c : MACCode α β γ n M₁ M₂)
    (W : α × β → PMF γ) : ℝ :=
  (∑ m : Fin M₁ × Fin M₂, ∑ y : Fin n → γ,
      if c.decode y = m then 0
      else blockTransition W (fun i => (c.encode₁ m.1 i, c.encode₂ m.2 i)) y) /
    ((M₁ : ℝ) * M₂)

/-- **Average error from the decoder's success probabilities.** For a code on a channel with
finite input and output alphabets, each output word contributes to correct decoding only for
the pair the decoder returns on that word. Average error is one minus the sum of these pairs'
block probabilities for the corresponding output words, divided by `M₁ * M₂`. -/
theorem averageError_eq_one_sub {n M₁ M₂ : ℕ} (c : MACCode α β γ n M₁ M₂)
    (W : α × β → PMF γ) :
    c.averageError W = 1 - (∑ y : Fin n → γ, ∏ i,
      ((W (c.encode₁ (c.decode y).1 i, c.encode₂ (c.decode y).2 i)) (y i)).toReal) /
      ((M₁ : ℝ) * M₂) := by
  classical
  let P (m : Fin M₁ × Fin M₂) (y : Fin n → γ) : ℝ :=
    blockTransition W (fun i => (c.encode₁ m.1 i, c.encode₂ m.2 i)) y
  have htotal (m : Fin M₁ × Fin M₂) : ∑ y, P m y = 1 := by
    dsimp only [P, blockTransition]
    rw [← Fintype.prod_sum (fun (i : Fin n) (z : γ) =>
      ((W (c.encode₁ m.1 i, c.encode₂ m.2 i)) z).toReal)]
    simp only [MathlibExt.InformationTheory.GallagerExponent.sum_toReal_eq_one,
      Finset.prod_const_one]
  have herror (m : Fin M₁ × Fin M₂) :
      (∑ y, if c.decode y = m then 0 else P m y) =
        1 - ∑ y, if c.decode y = m then P m y else 0 := by
    rw [← htotal m, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have hsuccess :
      (∑ m : Fin M₁ × Fin M₂, ∑ y : Fin n → γ, if c.decode y = m then P m y else 0) =
        ∑ y, P (c.decode y) y := by
    rw [Finset.sum_comm]
    simp
  have hsize : (M₁ : ℝ) * M₂ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr c.messages₁_pos.ne')
      (Nat.cast_ne_zero.mpr c.messages₂_pos.ne')
  change (∑ m, ∑ y, if c.decode y = m then 0 else P m y) / ((M₁ : ℝ) * M₂) =
    1 - (∑ y, P (c.decode y) y) / ((M₁ : ℝ) * M₂)
  simp_rw [herror]
  simp only [Finset.sum_sub_distrib, hsuccess, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, sub_div,
    div_self hsize]

end MACCode

/-- **Finite-block achievable rate pairs.** For a two-user memoryless channel `W` with finite
input and output alphabets, `R = (R₁, R₂)` is in this set at length `n` and error tolerance `ε`
if both rates are nonnegative and there is a code of length `n` with positive integer message
sizes `M₁ ≥ 2^(n R₁)` and `M₂ ≥ 2^(n R₂)` and average error at most `ε`. Codes require `n > 0`,
so the set is empty at length zero. See Polyanskiy and Wu, Definition 26.1, pp. 268–269. -/
def macBlockAchievableRates (W : α × β → PMF γ) (n : ℕ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ (M₁ M₂ : ℕ) (c : MACCode α β γ n M₁ M₂),
    (2 : ℝ) ^ ((n : ℝ) * r.1) ≤ (M₁ : ℝ) ∧
    (2 : ℝ) ^ ((n : ℝ) * r.2) ≤ (M₂ : ℝ) ∧ c.averageError W ≤ ε}

/-- **Membership in the finite-block rate set.** Both rates must be nonnegative and a code at
length `n` must meet both message-size lower bounds and the average-error upper bound. -/
theorem mem_macBlockAchievableRates_iff {W : α × β → PMF γ} {n : ℕ} {ε : ℝ} {r : ℝ × ℝ} :
    r ∈ macBlockAchievableRates W n ε ↔
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ (M₁ M₂ : ℕ) (c : MACCode α β γ n M₁ M₂),
        (2 : ℝ) ^ ((n : ℝ) * r.1) ≤ (M₁ : ℝ) ∧
        (2 : ℝ) ^ ((n : ℝ) * r.2) ≤ (M₂ : ℝ) ∧ c.averageError W ≤ ε :=
  Iff.rfl

/-- **Downward closure of finite-block achievable rates in the nonnegative quadrant.** A
coordinatewise smaller pair of nonnegative rates uses the same code at the same length and
error tolerance. -/
theorem macBlockAchievableRates_downward {W : α × β → PMF γ} {n : ℕ} {ε : ℝ} {r s : ℝ × ℝ}
    (hr : r ∈ macBlockAchievableRates W n ε) (hs₁ : 0 ≤ s.1) (hs₂ : 0 ≤ s.2)
    (h₁ : s.1 ≤ r.1) (h₂ : s.2 ≤ r.2) : s ∈ macBlockAchievableRates W n ε := by
  obtain ⟨_, _, M₁, M₂, c, hM₁, hM₂, he⟩ := mem_macBlockAchievableRates_iff.mp hr
  have hpow {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ ((n : ℝ) * x) ≤ 2 ^ ((n : ℝ) * y) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  exact mem_macBlockAchievableRates_iff.mpr ⟨hs₁, hs₂, M₁, M₂, c,
    (hpow h₁).trans hM₁, (hpow h₂).trans hM₂, he⟩

/-- **Operational capacity region of a two-user discrete memoryless channel.** For finite
input and output alphabets, take for every real `ε > 0` the set of rate pairs in
`macBlockAchievableRates W n ε` for all sufficiently large natural `n`, then take its closure
in `ℝ × ℝ`. Intersect these closures. See Polyanskiy and Wu, Definition 26.1, pp. 268–269. -/
def macCapacityRegion (W : α × β → PMF γ) : Set (ℝ × ℝ) :=
  ⋂ ε > (0 : ℝ), closure {r | ∀ᶠ n in atTop, r ∈ macBlockAchievableRates W n ε}

/-- **Capacity-region membership.** At every strictly positive error tolerance, a capacity
rate pair lies in the closure of the rates achievable at all sufficiently large block lengths. -/
theorem mem_macCapacityRegion_iff {W : α × β → PMF γ} {r : ℝ × ℝ} :
    r ∈ macCapacityRegion W ↔
      ∀ ε > 0, r ∈ closure {s | ∀ᶠ n in atTop, s ∈ macBlockAchievableRates W n ε} := by
  simp only [macCapacityRegion, Set.mem_iInter]


/-! ### Time sharing -/

namespace MACCode

/-- Time sharing of two codes: the first code on the first `n₁` letters, the second on the
last `n₂`, with messages paired through `finProdFinEquiv`. -/
private def timeShare {n₁ n₂ M₁ M₂ M₁' M₂' : ℕ} (c : MACCode α β γ n₁ M₁ M₂)
    (c' : MACCode α β γ n₂ M₁' M₂') : MACCode α β γ (n₁ + n₂) (M₁ * M₁') (M₂ * M₂') where
  blocklength_pos := Nat.add_pos_left c.blocklength_pos n₂
  messages₁_pos := Nat.mul_pos c.messages₁_pos c'.messages₁_pos
  messages₂_pos := Nat.mul_pos c.messages₂_pos c'.messages₂_pos
  encode₁ m := Fin.append (c.encode₁ (finProdFinEquiv.symm m).1)
    (c'.encode₁ (finProdFinEquiv.symm m).2)
  encode₂ m := Fin.append (c.encode₂ (finProdFinEquiv.symm m).1)
    (c'.encode₂ (finProdFinEquiv.symm m).2)
  decode y :=
    (finProdFinEquiv ((c.decode fun i => y (Fin.castAdd n₂ i)).1,
        (c'.decode fun i => y (Fin.natAdd n₁ i)).1),
      finProdFinEquiv ((c.decode fun i => y (Fin.castAdd n₂ i)).2,
        (c'.decode fun i => y (Fin.natAdd n₁ i)).2))

/-- The summed success probability of a time-shared code is the product of the two codes'
summed success probabilities. -/
private theorem success_timeShare {n₁ n₂ M₁ M₂ M₁' M₂' : ℕ}
    (c : MACCode α β γ n₁ M₁ M₂) (c' : MACCode α β γ n₂ M₁' M₂') (W : α × β → PMF γ) :
    (∑ y : Fin (n₁ + n₂) → γ, ∏ i,
        ((W ((c.timeShare c').encode₁ ((c.timeShare c').decode y).1 i,
          (c.timeShare c').encode₂ ((c.timeShare c').decode y).2 i)) (y i)).toReal) =
      (∑ y : Fin n₁ → γ, ∏ i,
        ((W (c.encode₁ (c.decode y).1 i, c.encode₂ (c.decode y).2 i)) (y i)).toReal) *
      (∑ y : Fin n₂ → γ, ∏ i,
        ((W (c'.encode₁ (c'.decode y).1 i, c'.encode₂ (c'.decode y).2 i)) (y i)).toReal) := by
  rw [← (Fin.appendEquiv (α := γ) n₁ n₂).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Fin.prod_univ_add]
  simp only [timeShare, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply]

private theorem averageError_nonneg {n M₁ M₂ : ℕ}
    (c : MACCode α β γ n M₁ M₂) (W : α × β → PMF γ) : 0 ≤ c.averageError W := by
  unfold averageError blockTransition
  refine div_nonneg (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun y _ => ?_)
    (by positivity)
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- The average error of a time-shared code is at most the sum of the two average errors. -/
private theorem averageError_timeShare_le {n₁ n₂ M₁ M₂ M₁' M₂' : ℕ}
    (c : MACCode α β γ n₁ M₁ M₂) (c' : MACCode α β γ n₂ M₁' M₂') (W : α × β → PMF γ) :
    (c.timeShare c').averageError W ≤ c.averageError W + c'.averageError W := by
  have h := averageError_eq_one_sub (c.timeShare c') W
  rw [success_timeShare, Nat.cast_mul, Nat.cast_mul,
    show ((M₁ : ℝ) * M₁' * (M₂ * M₂')) = (M₁ * M₂) * (M₁' * M₂') by ring,
    mul_div_mul_comm] at h
  have h₁ := averageError_eq_one_sub c W
  have h₂ := averageError_eq_one_sub c' W
  have e₁ := averageError_nonneg c W
  have e₂ := averageError_nonneg c' W
  rw [h]
  nlinarith [mul_nonneg e₁ e₂]

end MACCode

/-- Concatenating codes in the finite-block rate sets at lengths `n₁` and `n₂` gives the rate
pairs `t` with `(n₁ + n₂) t ≤ n₁ s + n₂ s'` in each coordinate, at the summed tolerance. -/
private theorem mem_macBlockAchievableRates_add {W : α × β → PMF γ} {n₁ n₂ : ℕ}
    {e₁ e₂ : ℝ} {s s' t : ℝ × ℝ} (hs : s ∈ macBlockAchievableRates W n₁ e₁)
    (hs' : s' ∈ macBlockAchievableRates W n₂ e₂) (ht₁ : 0 ≤ t.1) (ht₂ : 0 ≤ t.2)
    (h₁ : ((n₁ + n₂ : ℕ) : ℝ) * t.1 ≤ n₁ * s.1 + n₂ * s'.1)
    (h₂ : ((n₁ + n₂ : ℕ) : ℝ) * t.2 ≤ n₁ * s.2 + n₂ * s'.2) :
    t ∈ macBlockAchievableRates W (n₁ + n₂) (e₁ + e₂) := by
  obtain ⟨_, _, M₁, M₂, c, hM₁, hM₂, he⟩ := hs
  obtain ⟨_, _, M₁', M₂', c', hM₁', hM₂', he'⟩ := hs'
  have hsize {x y z : ℝ} {M M' : ℕ} (h : ((n₁ + n₂ : ℕ) : ℝ) * x ≤ n₁ * y + n₂ * z)
      (hM : (2 : ℝ) ^ ((n₁ : ℝ) * y) ≤ M) (hM' : (2 : ℝ) ^ ((n₂ : ℝ) * z) ≤ M') :
      (2 : ℝ) ^ (((n₁ + n₂ : ℕ) : ℝ) * x) ≤ ((M * M' : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (((n₁ + n₂ : ℕ) : ℝ) * x)
        ≤ 2 ^ ((n₁ : ℝ) * y + n₂ * z) := Real.rpow_le_rpow_of_exponent_le one_le_two h
      _ = 2 ^ ((n₁ : ℝ) * y) * 2 ^ ((n₂ : ℝ) * z) := Real.rpow_add two_pos _ _
      _ ≤ ((M * M' : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact mul_le_mul hM hM' (Real.rpow_nonneg zero_le_two _) (Nat.cast_nonneg _)
  exact ⟨ht₁, ht₂, M₁ * M₁', M₂ * M₂', c.timeShare c', hsize h₁ hM₁ hM₁', hsize h₂ hM₂ hM₂',
    (MACCode.averageError_timeShare_le c c' W).trans (add_le_add he he')⟩

private theorem macBlockAchievableRates_mono {W : α × β → PMF γ} {n : ℕ} {e e' : ℝ}
    (h : e ≤ e') : macBlockAchievableRates W n e ⊆ macBlockAchievableRates W n e' :=
  fun _ ⟨h₁, h₂, M₁, M₂, c, hM₁, hM₂, hc⟩ => ⟨h₁, h₂, M₁, M₂, c, hM₁, hM₂, hc.trans h⟩

/-- A convex combination of rate pairs achievable for all large lengths at tolerances `e₁` and
`e₂` is a limit of rate pairs achievable for all large lengths at tolerance `e₁ + e₂`. -/
private theorem combination_mem_closure {W : α × β → PMF γ} {e₁ e₂ a b : ℝ} {s s' : ℝ × ℝ}
    (hs : ∀ᶠ n in atTop, s ∈ macBlockAchievableRates W n e₁)
    (hs' : ∀ᶠ n in atTop, s' ∈ macBlockAchievableRates W n e₂) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • s + b • s' ∈ closure {t | ∀ᶠ n in atTop, t ∈ macBlockAchievableRates W n (e₁ + e₂)} := by
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp only [zero_smul, one_smul, zero_add]
    exact subset_closure (hs'.mono fun n hn =>
      macBlockAchievableRates_mono (by linarith) hn)
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp only [zero_smul, one_smul, add_zero]
    exact subset_closure (hs.mono fun n hn =>
      macBlockAchievableRates_mono (by linarith) hn)
  obtain ⟨n₀, hn₀⟩ := hs.exists
  obtain ⟨n₀', hn₀'⟩ := hs'.exists
  have hs₁ := hn₀.1
  have hs₂ := hn₀.2.1
  have hs₁' := hn₀'.1
  have hs₂' := hn₀'.2.1
  set p := a • s + b • s' with hp
  have hp₁ : p.1 = a * s.1 + b * s'.1 := rfl
  have hp₂ : p.2 = a * s.2 + b * s'.2 := rfl
  have hp₁0 : 0 ≤ p.1 := by rw [hp₁]; positivity
  have hp₂0 : 0 ≤ p.2 := by rw [hp₂]; positivity
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hd : 0 < δ / 2 := half_pos hδ
  refine ⟨(max 0 (p.1 - δ / 2), max 0 (p.2 - δ / 2)), ?_, ?_⟩
  · have hf : Tendsto (fun n : ℕ => ⌊a * n⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha')
    have hg : Tendsto (fun n : ℕ => n - ⌊a * n⌋₊) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_)
        (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb'))
      refine Nat.le_sub_of_add_le ?_
      have h : ((⌊b * n⌋₊ + ⌊a * n⌋₊ : ℕ) : ℝ) ≤ n := by
        push_cast
        have := Nat.floor_le (by positivity : 0 ≤ b * (n : ℝ))
        have := Nat.floor_le (by positivity : 0 ≤ a * (n : ℝ))
        nlinarith
      exact_mod_cast h
    obtain ⟨K, hK⟩ := exists_nat_ge ((s.1 + s'.1 + s.2 + s'.2) / (δ / 2))
    filter_upwards [hf.eventually hs, hg.eventually hs', eventually_ge_atTop K] with n h₁ h₂ hn
    have hle : ⌊a * n⌋₊ ≤ n := by
      have : (⌊a * n⌋₊ : ℝ) ≤ n := by
        have := Nat.floor_le (by positivity : 0 ≤ a * (n : ℝ))
        nlinarith
      exact_mod_cast this
    have hsum : ⌊a * n⌋₊ + (n - ⌊a * n⌋₊) = n := Nat.add_sub_cancel' hle
    have hsumR : (⌊a * n⌋₊ : ℝ) + ((n - ⌊a * n⌋₊ : ℕ) : ℝ) = n := by exact_mod_cast hsum
    have hfl : (⌊a * n⌋₊ : ℝ) ≤ a * n := Nat.floor_le (by positivity)
    have hfl' : a * n < ⌊a * n⌋₊ + 1 := Nat.lt_floor_add_one _
    have hK' : (s.1 + s'.1 + s.2 + s'.2) ≤ n * (δ / 2) := by
      rw [div_le_iff₀ hd] at hK
      have : (K : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hrate {x x' q : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (hq : q = a * x + b * x')
        (hsmall : x ≤ n * (δ / 2)) :
        ((⌊a * n⌋₊ + (n - ⌊a * n⌋₊) : ℕ) : ℝ) * max 0 (q - δ / 2) ≤
          ⌊a * n⌋₊ * x + ((n - ⌊a * n⌋₊ : ℕ) : ℝ) * x' := by
      rw [hsum]
      rcases le_total (q - δ / 2) 0 with h | h
      · rw [max_eq_left h, mul_zero]
        positivity
      · rw [max_eq_right h, hq]
        have hb'' : b = 1 - a := by linarith
        subst hb''
        have hx0 : 0 ≤ a * n - ⌊a * n⌋₊ := by linarith
        have hx1 : 0 ≤ 1 - (a * n - ⌊a * n⌋₊) := by linarith
        nlinarith [mul_nonneg hx0 hx', mul_nonneg hx1 hx]
    have := mem_macBlockAchievableRates_add (t := (max 0 (p.1 - δ / 2), max 0 (p.2 - δ / 2)))
      h₁ h₂ (le_max_left _ _) (le_max_left _ _)
      (hrate hs₁ hs₁' hp₁ (by linarith)) (hrate hs₂ hs₂' hp₂ (by linarith))
    rwa [hsum] at this
  · have hclose {q : ℝ} (hq : 0 ≤ q) : dist q (max 0 (q - δ / 2)) < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor
      · linarith [le_max_right 0 (q - δ / 2)]
      · linarith [max_le hq (by linarith : q - δ / 2 ≤ q)]
    rw [Prod.dist_eq]
    exact max_lt (hclose hp₁0) (hclose hp₂0)

/-- **Time-sharing convexity of the capacity region.** For a two-user memoryless channel `W`
with finite input and output alphabets, the operational capacity region `macCapacityRegion W`
is convex: for rate pairs `r` and `r'` in it and real weights `a, b ≥ 0` with `a + b = 1`
(rational weights included), the pair `a r + b r'` is in it.

Sources: [Y. Polyanskiy and Y. Wu, *Lecture Notes on Information Theory*, MIT 6.441,
Spring 2016 (Definition 26.1, pp. 268–269; Section 26.3, step 1 of the proof of Theorem 26.1,
p. 272)][polyanskiy2016notes], for the capacity region (Definition 26.1; the channel is
specialized to a memoryless one, and the integer message sizes bounded below by `2 ^ (n R)`
are this definition's convention) and for its convexity (step 1), which the source argues by
time sharing two codes of error `ε/2` on two blocks of equal length. The proof for weights
other than `1/2`, through block lengths `⌊a n⌋₊` and `n - ⌊a n⌋₊` with the rounding loss
absorbed by the closure, is derived here. -/
theorem convex_macCapacityRegion (W : α × β → PMF γ) : Convex ℝ (macCapacityRegion W) := by
  intro r hr r' hr' a b ha hb hab
  rw [mem_macCapacityRegion_iff] at hr hr' ⊢
  intro ε hε
  set A := {s | ∀ᶠ n in atTop, s ∈ macBlockAchievableRates W n (ε / 2)}
  have hcont : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => a • q.1 + b • q.2 := by fun_prop
  have hmem : (r, r') ∈ closure (A ×ˢ A) := by
    rw [closure_prod_eq]
    exact ⟨hr (ε / 2) (half_pos hε), hr' (ε / 2) (half_pos hε)⟩
  refine closure_minimal ?_ isClosed_closure
    (image_closure_subset_closure_image hcont ⟨(r, r'), hmem, rfl⟩)
  rintro _ ⟨⟨s, s'⟩, ⟨hs, hs'⟩, rfl⟩
  have h := combination_mem_closure hs hs' (half_pos hε).le (half_pos hε).le ha hb hab
  rwa [add_halves] at h

end InformationTheory
