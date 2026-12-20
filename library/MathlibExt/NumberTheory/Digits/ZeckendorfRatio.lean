/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.NumberTheory.Digits.ZeckendorfReversal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear

/-!
# Steep increments of the Zeckendorf ratio

Reversed integer blocks give admissible finite prefixes. This bounds the evaluation of the
barred reversal by one. It also orders the first weights strictly: otherwise approximating one
with the smaller collection's maximal word would force both maximal words to coincide.
The generic exponent then gives a strict slope bound, and Bernoulli's inequality controls
the change in the denominator.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Evaluation of a coefficient function at a real sequence.** For a real sequence $Q$ and a
coefficient function $\varepsilon \colon \mathbb{N} \to \mathbb{N}$, not necessarily finitely
supported, the evaluation $\sum \varepsilon Q$ is the sum of the series
$\sum_{k \ge 0} \varepsilon_k Q_k$, taken to be $0$ when the series is not absolutely summable.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Section 2.1. -/
public noncomputable def zeckendorfRealEval (Q : ℕ → ℝ) (ε : ℕ → ℕ) : ℝ :=
  ∑' k, (ε k : ℝ) * Q k

/-- **Evaluating the zero coefficient function.** For every real sequence $Q$, the evaluation of
the zero coefficient function at $Q$ is $0$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Section 2.1. -/
public theorem zeckendorfRealEval_zero (Q : ℕ → ℝ) : zeckendorfRealEval Q 0 = 0 := by
  simp [zeckendorfRealEval]

/-- **Fundamental sequence of an $L^\ast$-collection.** Let $L$ be a list of natural numbers with
$L^*$-collection $E^*$. A real sequence $(Q_n)_{n \ge 0}$ is a fundamental sequence of $E^*$ if
it is strictly decreasing, $0 < Q_n < 1$ for every $n$, and the map
$\varepsilon \mapsto \sum_k \varepsilon_k Q_k$ is a bijection from $E^*$ onto the open interval
$(0, 1)$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 6 and Definition 18. -/
public structure IsLStarFundamentalSequence (L : List ℕ) (Q : ℕ → ℝ) : Prop where
  strictAnti : StrictAnti Q
  mem_Ioo : ∀ n, Q n ∈ Set.Ioo (0 : ℝ) 1
  bijOn : Set.BijOn (zeckendorfRealEval Q) (lStarCollection L) (Set.Ioo 0 1)

/-- **Fundamental sequences of $E^*$ are positive.** Let $L$ be a list of natural numbers and let
$Q$ be a fundamental sequence of the collection $E^*$ determined by $L$. Then $Q_n > 0$ for every
$n$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 6. -/
public theorem IsLStarFundamentalSequence.pos {L : List ℕ} {Q : ℕ → ℝ}
    (h : IsLStarFundamentalSequence L Q) (n : ℕ) : 0 < Q n :=
  (h.mem_Ioo n).1

/-- **The generic exponent.** Let $Q$ and $\tilde Q$ be real sequences with first terms $\omega$
and $\tilde\omega$, and put $\gamma = \log_{\tilde\omega} \omega$. The generic exponent $p$ of $Q$
and $\tilde Q$ is the smallest positive integer $p$ with $\gamma \tilde\omega^{p-1} < \omega^p$,
and $p = 0$ if no positive integer satisfies this inequality.

In the paper, $p$ is the exponent of the generic upper bound of the function $\delta^*$
(Definition 25).

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 25. -/
public noncomputable def zeckendorfGenericExponent (Q Q' : ℕ → ℝ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ Real.logb (Q' 0) (Q 0) * Q' 0 ^ (p - 1) < Q 0 ^ p}

/-- **The generic exponent satisfies its defining inequality.** Let $Q$ and $\tilde Q$ be real
sequences with first terms $\omega$ and $\tilde\omega$, put $\gamma = \log_{\tilde\omega} \omega$,
and let $p$ be the generic exponent of $Q$ and $\tilde Q$. If some positive integer $q$ satisfies
$\gamma \tilde\omega^{q-1} < \omega^q$, then $p$ is positive and
$\gamma \tilde\omega^{p-1} < \omega^p$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 25. -/
public theorem zeckendorfGenericExponent_spec {Q Q' : ℕ → ℝ}
    (h : ∃ p : ℕ, 0 < p ∧ Real.logb (Q' 0) (Q 0) * Q' 0 ^ (p - 1) < Q 0 ^ p) :
    0 < zeckendorfGenericExponent Q Q' ∧
      Real.logb (Q' 0) (Q 0) * Q' 0 ^ (zeckendorfGenericExponent Q Q' - 1) <
        Q 0 ^ zeckendorfGenericExponent Q Q' :=
  Nat.sInf_mem (s := .ofPred _) h

end

open Finset Filter

namespace ZeckendorfRatio

variable {L L' : List ℕ} {Q Q' : ℕ → ℝ}

private theorem theta_eq_rev (L : List ℕ) (n : ℕ) :
    periodicTheta L n = zeckendorfRev n (maxLStarBlock L 0) := by
  simp [periodicTheta, zeckendorfRev, maxLStarBlock]

-- The maximal word determines every finite block and hence the integer collection.
private theorem max_ne (hp : IsPeriodicZeckendorfPair L L') :
    maxLStarBlock L 0 ≠ maxLStarBlock L' 0 := by
  intro h
  have ht : periodicTheta L = periodicTheta L' := by
    funext n
    rw [theta_eq_rev, theta_eq_rev, h]
  apply hp.ssubset.2
  rintro μ ⟨blocks, hb, hd, rfl⟩
  exact ⟨blocks, fun b hmem => by simpa only [IsLBlock, ht] using hb b hmem, hd, rfl⟩

private theorem prefix_le (hQ : IsLStarFundamentalSequence L Q) {η : ℕ → ℕ}
    (hη : η ∈ lStarCollection L) (b : ℕ) :
    ∑ i ∈ range b, (η i : ℝ) * Q i ≤ zeckendorfRealEval Q η := by
  have hs : Summable fun i => (η i : ℝ) * Q i := by
    by_contra h
    exact (hQ.bijOn.mapsTo hη).1.ne' (tsum_eq_zero_of_not_summable h)
  exact hs.sum_le_tsum _ fun i _ => mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le

-- If the larger collection had at least as large a first weight, the prefixes of the
-- smaller maximal word would have values arbitrarily close to one in both systems.
private theorem first_lt (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q') :
    Q' 0 < Q 0 := by
  by_contra! hle
  obtain ⟨hpow, hmax⟩ := geometric_of_bijOn_lStarCollection hp.two_le_length hp.head_ne_zero
    hQ.strictAnti hQ.mem_Ioo hQ.bijOn
  have hpow' := (geometric_of_bijOn_lStarCollection hp.two_le_length' hp.head_ne_zero'
    hQ'.strictAnti hQ'.mem_Ioo hQ'.bijOn).1
  have hsum : HasSum (fun k => (maxLStarBlock L 0 k : ℝ) * Q k) 1 := by
    have h := hmax 0
    rw [pow_zero] at h
    have hs : Summable fun k => (maxLStarBlock L 0 k : ℝ) * Q k := by
      by_contra hn
      exact zero_ne_one ((tsum_eq_zero_of_not_summable hn).symm.trans h)
    exact hs.hasSum_iff.mpr h
  apply max_ne hp
  funext m
  obtain ⟨δ, hδ, _, hnear⟩ := exists_eq_maxLStarBlock_of_near_one hp.two_le_length'
    hp.head_ne_zero' hQ'.strictAnti hQ'.mem_Ioo hQ'.bijOn m
  obtain ⟨b, hmb, hb⟩ := ((eventually_gt_atTop m).and
    (hsum.tendsto_sum_nat.eventually_const_lt (show 1 - δ < 1 by linarith))).exists
  obtain ⟨I, hI⟩ := exists_lStarBlockSum_reverse_prefix hp.two_le_length' hp.head_ne_zero'
    (hp.subset (periodicTheta_mem (Nat.succ_pos b))) (b := b) (fun j hj => by
      rw [periodicTheta_apply, ite_eq_right (by omega)])
  let η := fun i => if i < b then periodicTheta L (b + 1) (b - i) else 0
  have heq (i : ℕ) (hi : i < b) : η i = maxLStarBlock L 0 i := by
    simp only [η, ite_eq_left hi, theta_eq_rev, zeckendorfRev_apply,
      ite_eq_left (by omega : b - i < b + 1), Nat.add_sub_cancel, Nat.sub_sub_self hi.le]
  have hη : η ∈ lStarCollection L' := by
    refine ⟨fun hz => hp.head_ne_zero ?_, I, hI⟩
    simpa [hz, maxLStarBlock] using (heq 0 (by omega)).symm
  have hval : 1 - δ < zeckendorfRealEval Q' η := by
    refine hb.trans_le ((sum_le_sum ?_).trans (prefix_le hQ' hη b))
    intro i hi
    rw [heq i (mem_range.mp hi), hpow, hpow']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hQ.pos 0).le hle _) (Nat.cast_nonneg _)
  exact (heq m hmb).symm.trans (hnear η hη hval m le_rfl)

-- Once a differing digit is visible, the maximal integer block bounds the bar from
-- above: it is already a candidate above the immediate predecessor.
open subcollectionLT_eval_eq_eval_bar in
private theorem bar_supported {ε : ℕ → ℕ} (hlt : DescLexLT ε (maxLStarBlock L 0)) :
    ∀ᶠ n in atTop, let μ := zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε)
    μ ∈ periodicZeckendorfCollection L ∧ ∀ j, n ≤ j → μ j = 0 := by
  classical
  obtain ⟨d, hd, hbefore⟩ := hlt
  filter_upwards [eventually_gt_atTop d] with n hn
  let θ := periodicTheta L n
  have ht : θ ∈ periodicZeckendorfCollection L := periodicTheta_mem (by omega)
  have hz (j : ℕ) (hj : n ≤ j) : θ j = 0 := by
    simp only [θ, periodicTheta_apply, ite_eq_right (not_lt.mpr hj)]
  have hrev : AscLexLT (zeckendorfRev n ε) θ := by
    refine ⟨n - 1 - d, ?_, ?_⟩
    · simp only [θ, theta_eq_rev, zeckendorfRev_apply, ite_eq_left (by omega : n - 1 - d < n),
        Nat.sub_sub_self (by omega : d ≤ n - 1)]
      exact hd
    · intro j hj
      simp only [θ, theta_eq_rev, zeckendorfRev_apply]
      split_ifs with h
      · exact hbefore _ (by omega)
      · rfl
  dsimp only
  rw [zeckendorfBar]
  split_ifs with h
  · obtain ⟨ν, hpre, hsuc⟩ := h.choose_spec
    have hν : AscLexLT ν θ := asc_iff.mpr ((asc_iff.mp hpre.2.1).trans (asc_iff.mp hrev))
    refine ⟨hsuc.1, fun j hj => ?_⟩
    rcases hsuc.2.2 θ ht hν with heq | ⟨k, hk, habove⟩
    · exact heq.symm ▸ hz j hj
    · have hkn : k < n := by
        by_contra! hnk
        rw [hz k hnk] at hk
        omega
      exact (habove j (by omega)).trans (hz j hj)
  · exact ⟨⟨[], by simp, by simp, by simp⟩, fun _ _ => rfl⟩

private theorem revBar_le_one (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (ε : ℕ → ℕ) :
    zeckendorfRealEval Q (zeckendorfRevBar L ε) ≤ 1 := by
  classical
  by_cases hlt : DescLexLT ε (maxLStarBlock L 0)
  · let μ := fun n => zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε)
    have hevent (i : ℕ) : ∀ᶠ n in atTop, zeckendorfRevBar L ε i ≤ zeckendorfRev n (μ n) i := by
      rw [zeckendorfRevBar, ite_eq_left hlt]
      split_ifs with h
      · exact h.choose_spec.mono fun n hn => hn.ge
      · exact Eventually.of_forall fun _ => Nat.zero_le _
    have hsum (b : ℕ) : ∑ i ∈ range b, (zeckendorfRevBar L ε i : ℝ) * Q i ≤ 1 := by
      obtain ⟨n, hbn, ⟨hμ, hz⟩, hall⟩ := ((eventually_gt_atTop b).and
        ((bar_supported hlt).and ((eventually_all_finset (range b)).mpr
          (fun i _ => hevent i)))).exists
      let η := fun i => if i < n - 1 then μ n (n - 1 - i) else 0
      obtain ⟨I, hI⟩ := exists_lStarBlockSum_reverse_prefix hL he hμ (b := n - 1)
        (fun j hj => hz j (by omega))
      have hval : ∑ i ∈ range b, (η i : ℝ) * Q i ≤ 1 := by
        by_cases hη : η = 0
        · simp [hη]
        · have hm : η ∈ lStarCollection L := ⟨hη, I, hI⟩
          exact (prefix_le hQ hm b).trans (hQ.bijOn.mapsTo hm).2.le
      refine le_trans (sum_le_sum fun i hi => ?_) hval
      have hib := mem_range.mp hi
      have hi' := hall i hi
      rw [zeckendorfRev_apply, ite_eq_left (by omega : i < n)] at hi'
      simp only [η, ite_eq_left (by omega : i < n - 1)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') (hQ.pos i).le
    exact (summable_of_sum_range_le (fun i => mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le)
      hsum).tsum_le_of_sum_range_le hsum
  · rw [zeckendorfRevBar_of_not_descLexLT L hlt, zeckendorfRealEval,
      (geometric_of_bijOn_lStarCollection hL he hQ.strictAnti hQ.mem_Ioo hQ.bijOn).2 0, pow_zero]

-- Unbounded powers of the ratio ensure that the infimum is attained at a positive index.
private theorem slope (hpos : 0 < Q' 0) (hlt : Q' 0 < Q 0) :
    Real.logb (Q' 0) (Q 0) / Q' 0 < (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' := by
  let γ := Real.logb (Q' 0) (Q 0)
  have equiv (n : ℕ) (hn : 0 < n) :
      γ / Q' 0 < (Q 0 / Q' 0) ^ n ↔ γ * Q' 0 ^ (n - 1) < Q 0 ^ n := by
    rw [div_pow, div_lt_div_iff₀ hpos (pow_pos hpos n)]
    conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [← mul_assoc, mul_lt_mul_iff_left₀ hpos]
  have hr := (one_lt_div hpos).mpr hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (γ / Q' 0) hr
  have hex : ∃ p : ℕ, 0 < p ∧ γ * Q' 0 ^ (p - 1) < Q 0 ^ p :=
    ⟨k + 1, Nat.succ_pos _, (equiv _ (Nat.succ_pos k)).mp
      (hk.trans (pow_lt_pow_right₀ hr (Nat.lt_succ_self k)))⟩
  obtain ⟨hn, hbound⟩ := zeckendorfGenericExponent_spec (Q := Q) (Q' := Q') hex
  exact (equiv _ hn).mpr hbound

-- Bernoulli's inequality bounds the relative change of the denominator. No lower bound
-- on y is necessary: if y is nonpositive the ratio already increases for any positive Δy.
private theorem ratio_lt {x y γ Δx Δy : ℝ} (hx : 0 < x) (hy : y ≤ 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hs : γ / x < Δy / Δx) :
    y / x ^ γ < (y + Δy) / (x + Δx) ^ γ := by
  have ht := div_pos hΔx hx
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (by positivity) _),
    ← div_lt_iff₀ (Real.rpow_pos_of_pos hx _), mul_div_assoc,
    ← Real.div_rpow (by positivity) hx.le, add_div, div_self hx.ne']
  rcases le_total y 0 with hy0 | hy0
  · have hpow := Real.one_le_rpow (show 1 ≤ 1 + Δx / x by linarith) hγ.le
    have h := mul_le_mul_of_nonpos_left hpow hy0
    rw [mul_one] at h
    exact h.trans_lt (lt_add_of_pos_right _ hΔy)
  have hinc : γ * (Δx / x) < Δy := by
    rw [show γ * (Δx / x) = γ / x * Δx by ring]
    exact (lt_div_iff₀ hΔx).mp hs
  calc
    _ ≤ y * (1 + γ * (Δx / x)) := mul_le_mul_of_nonneg_left
      (rpow_one_add_le_one_add_mul_self (by linarith) hγ.le hγ') hy0
    _ = y + y * (γ * (Δx / x)) := by ring
    _ < y + Δy := add_lt_add_right
      ((mul_le_of_le_one_left (mul_pos hγ ht).le hy).trans_lt hinc) _

end ZeckendorfRatio

open ZeckendorfRatio in
/-- **Monotonicity of the ratio under steep increments.** Let $L$ and $\tilde L$ form a periodic
Zeckendorf pair, let $Q$ be a fundamental sequence of the collection $E^*$ determined by $L$, and
let $\tilde Q$ be a fundamental sequence of the collection $\tilde E^*$ determined by $\tilde L$.
Put $\omega = Q_0$, $\tilde\omega = \tilde Q_0$ and $\gamma = \log_{\tilde\omega} \omega$, and let
$p$ be the generic exponent of $Q, \tilde Q$. Let $\varepsilon \in \tilde E^*$ with
$x = \sum_k \varepsilon_k \tilde Q_k \ge \tilde\omega$, and put
$y = \sum_k \overline{\mathrm{rev}}(\varepsilon)_k Q_k$, with $\overline{\mathrm{rev}}$ taken
with respect to $L$. If $\Delta x > 0$, $\Delta y > 0$ and
$(\omega / \tilde\omega)^p \le \Delta y / \Delta x$, then
$y / x^\gamma < (y + \Delta y) / (x + \Delta x)^\gamma$.

The hypothesis $x \ge \tilde\omega$ follows the reading of Lemma 17. As printed (for all
$\varepsilon \in \tilde E^*$) the lemma fails for $L = (1, 0)$, $\tilde L = (1, 1)$, $\varepsilon$
the coefficient function with a single $1$ at index $3$ ($x = 1/16$, $y = \omega^4$,
$y / x^\gamma = 1$), $\Delta x = 10^{-8}$ and $\Delta y = (\omega / \tilde\omega)^2 \Delta x$: the
right side is $0.99999999364\ldots$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 18 (`integers-2025-A25-lem-18`). -/
public theorem div_rpow_lt_add_div_add_rpow_of_genericBound {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L')
    (hx : Q' 0 ≤ zeckendorfRealEval Q' ε) {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (hΔ : (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' ≤ Δy / Δx) :
    zeckendorfRealEval Q (zeckendorfRevBar L ε) /
        zeckendorfRealEval Q' ε ^ Real.logb (Q' 0) (Q 0) <
      (zeckendorfRealEval Q (zeckendorfRevBar L ε) + Δy) /
        (zeckendorfRealEval Q' ε + Δx) ^ Real.logb (Q' 0) (Q 0) := by
  have hω := hQ'.pos 0
  have hlo := (hQ'.mem_Ioo 0).2
  have hlt := first_lt hp hQ hQ'
  have hγ := Real.logb_pos_of_base_lt_one hω hlo (hQ.pos 0) (hQ.mem_Ioo 0).2
  have hγ' : Real.logb (Q' 0) (Q 0) < 1 := by
    rw [Real.logb, div_lt_iff_of_neg (Real.log_neg hω hlo), one_mul]
    exact Real.log_lt_log hω hlt
  exact ratio_lt (hQ'.bijOn.mapsTo hε).1 (revBar_le_one hp.two_le_length hp.head_ne_zero hQ ε)
    hγ hγ'.le hΔx hΔy ((div_le_div_of_nonneg_left hγ.le hω hx).trans_lt
      ((slope (Q := Q) (Q' := Q') hω hlt).trans_le hΔ))

end MetaMathlibExt
