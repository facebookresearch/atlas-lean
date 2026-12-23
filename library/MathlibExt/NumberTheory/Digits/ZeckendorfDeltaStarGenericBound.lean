/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStar
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.Finsupp.WellFounded

/-!
# Generic upper bound for the Zeckendorf ratio

For a periodic Zeckendorf pair with first weights $\omega$ and $\tilde\omega$, put
$\gamma = \log_{\tilde\omega} \omega$ and let $p$ be the generic exponent.
`MetaMathlibExt.zeckendorfDeltaStar_lt_genericBound` bounds $\delta^*$ by
$(\omega / \tilde\omega)^p / \gamma$. The same bound holds for the evaluation of the barred reversal
of an expansion divided by the evaluation of the expansion, when the latter is at least
$\tilde\omega$.
-/

namespace MetaMathlibExt

open Finset Filter subcollectionLT_eval_eq_eval_bar

variable {L L' : List ℕ} {Q Q' : ℕ → ℝ} {ε x y : ℕ → ℕ} {n k : ℕ}

private theorem theta_eq_rev (L : List ℕ) (n : ℕ) :
    periodicTheta L n = zeckendorfRev n (maxLStarBlock L 0) :=
  Finsupp.ext fun _ => by
    rw [periodicTheta_apply, zeckendorfRev_apply, maxLStarBlock_of_le (Nat.zero_le _), Nat.sub_zero]

private theorem rev_rev_apply (x : ℕ → ℕ) (n i : ℕ) :
    zeckendorfRev n (zeckendorfRev n x) i = if i < n then x i else 0 := by
  simp only [zeckendorfRev_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega)

private theorem rev_ne_zero (hk : k < n) (hx : x k ≠ 0) : zeckendorfRev n x ≠ 0 := fun h => hx <| by
  simpa [h, hk, zeckendorfRev_apply] using (rev_rev_apply x n k).symm

/-- Reversed prefixes compare in colex order at the first digit where the two words differ. -/
private theorem rev_lt_iff : toColex (zeckendorfRev n x) < toColex (zeckendorfRev n y) ↔
    ∃ i < n, x i < y i ∧ ∀ j < i, x j = y j := by
  simp only [← asc_iff, AscLexLT, zeckendorfRev_apply]
  constructor
  · rintro ⟨k, hk, h⟩
    have hkn : k < n := by by_contra hn; simp [hn] at hk
    refine ⟨n - 1 - k, by omega, by simpa [hkn] using hk, fun j hj => ?_⟩
    simpa [show n - 1 - j < n by omega, show n - 1 - (n - 1 - j) = j by omega] using
      h (n - 1 - j) (by omega)
  · rintro ⟨i, hi, hlt, h⟩
    refine ⟨n - 1 - i, ?_, fun j hj => ?_⟩
    · simpa [show n - 1 - i < n by omega, show n - 1 - (n - 1 - i) = i by omega] using hlt
    · split
      · exact h _ (by omega)
      · rfl

/-- The words of `E` at or above `μ` in colex order. -/
private abbrev above (E : Set (ℕ →₀ ℕ)) (μ : ℕ →₀ ℕ) : Set (Colex (ℕ →₀ ℕ)) :=
  {c | ofColex c ∈ E ∧ toColex μ ≤ c}

/-- If `E` has at least one but only finitely many words below `μ`, and a word at or above `μ`, then
the bar of `μ` is the least word of `E` at or above `μ`. -/
private theorem isLeast_bar {E : Set (ℕ →₀ ℕ)} {μ : ℕ →₀ ℕ}
    (hfin : {z | z ∈ E ∧ toColex z < toColex μ}.Finite)
    (hne : {z | z ∈ E ∧ toColex z < toColex μ}.Nonempty) (hμ : (above E μ).Nonempty) :
    IsLeast (above E μ) (toColex (zeckendorfBar E μ)) := by
  obtain ⟨θ, hθE, hμθ⟩ := hμ
  obtain ⟨p, ⟨hpE, hpμ⟩, hp⟩ := Set.exists_max_image _ toColex hfin hne
  have hpred : IsImmediatePredecessor E μ p := ⟨hpE, asc_iff.mpr hpμ, fun z hz h =>
    (hp z ⟨hz, asc_iff.mp h⟩).eq_or_lt.imp (fun h => toColex.injective h) asc_iff.mpr⟩
  obtain ⟨c, ⟨hcE, hpc⟩, hc⟩ := wellFounded_lt.has_min {c | ofColex c ∈ E ∧ toColex p < c}
    ⟨θ, hθE, hpμ.trans_le hμθ⟩
  have hsucc : IsImmediateSuccessor E p (ofColex c) := ⟨hcE, asc_iff.mpr hpc, fun z hz h =>
    (not_lt.mp (hc (toColex z) ⟨hz, asc_iff.mp h⟩)).eq_or_lt.imp
      (fun h => (congrArg ofColex h).symm) asc_iff.mpr⟩
  obtain ⟨q, hq, hbE, hqb, hb⟩ := zeckendorfBar_spec ⟨_, p, hpred, hsucc⟩
  refine ⟨⟨hbE, not_lt.mp fun h => ((below_pred hq hbE).mp h).not_gt (asc_iff.mp hqb)⟩, ?_⟩
  rintro c ⟨hcE, hμc⟩
  exact (hb (ofColex c) hcE (asc_iff.mpr ((asc_iff.mp hq.2.1).trans_le hμc))).elim
    (fun h => (congrArg toColex h).ge) fun h => (asc_iff.mp h).le

/-- The bar of a reversed prefix below the maximal block is the least word of the collection at or
above it, and is the reversal of the barred reversal of that prefix. -/
private theorem bar_rev (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hx : zeckendorfRev n x ≠ 0)
    (hθ : toColex (zeckendorfRev n x) < toColex (periodicTheta L n)) :
    let E := periodicZeckendorfCollection L
    IsLeast (above E (zeckendorfRev n x)) (toColex (zeckendorfBar E (zeckendorfRev n x))) ∧
      zeckendorfBar E (zeckendorfRev n x) =
        zeckendorfRev n (zeckendorfRevBar L (zeckendorfRev n (zeckendorfRev n x))) := by
  intro E
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => hx (by simp [h, zeckendorfRev])
  have hθE : periodicTheta L n ∈ E := periodicTheta_mem hn
  have hzero {z : ℕ →₀ ℕ} (hz : toColex z ≤ toColex (periodicTheta L n)) (j : ℕ) (hj : n ≤ j) :
      z j = 0 := by
    have h0 (j : ℕ) (hj : n ≤ j) : periodicTheta L n j = 0 := by
      rw [periodicTheta_apply, ite_eq_right (not_lt.mpr hj)]
    rcases hz.eq_or_lt with h | h
    · rw [toColex.injective h, h0 j hj]
    · obtain ⟨i, hi, hgt⟩ := asc_iff.mpr h
      have : i < n := by by_contra! hin; rw [h0 i hin] at hi; omega
      rw [hgt j (by omega), h0 j hj]
  have hleast : IsLeast (above E (zeckendorfRev n x))
      (toColex (zeckendorfBar E (zeckendorfRev n x))) := by
    -- Below the maximal block, words of `E` have finitely many possible positions and digits.
    refine isLeast_bar (((range n).finsupp fun _ => range (L.sum + 1)).finite_toSet.subset
      fun z hz => mem_coe.mpr (mem_finsupp_iff.mpr ⟨fun j hj => ?_, fun j _ => ?_⟩))
      ⟨0, ⟨[], by simp⟩, bot_lt_iff_ne_bot.mpr (toColex.injective.ne hx)⟩ ⟨_, hθE, hθ.le⟩
    · by_contra hjn
      exact Finsupp.mem_support_iff.mp hj (hzero (hz.2.trans hθ).le j (by simpa using hjn))
    · exact mem_range_succ_iff.mpr (periodicZeckendorfCollection_digit_le_sum hz.1 j)
  refine ⟨hleast, Finsupp.ext fun j => ?_⟩
  rw [(zeckendorfRevBar_zeckendorfRev_of_support hL he hx hn fun j hj => by
    rw [zeckendorfRev_apply, ite_eq_right (not_lt.mpr hj)]).1 (Or.inr (asc_iff.mpr hθ)),
    rev_rev_apply]
  split
  · rfl
  · exact hzero (hleast.2 ⟨hθE, hθ.le⟩) j (by omega)

/-- If the bars of the reversed prefixes of a word are eventually the reversed prefixes of `y`, then
its barred reversal is `y`. -/
private theorem revBar_eq (hlt : DescLexLT ε (maxLStarBlock L 0)) (h : ∀ᶠ n in atTop,
    zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε) = zeckendorfRev n y) :
    zeckendorfRevBar L ε = y := by
  funext i
  have hy : ∀ᶠ n in atTop, zeckendorfRev n
      (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε)) i = y i := by
    filter_upwards [h, eventually_gt_atTop i] with n hn hi
    rw [hn, rev_rev_apply, ite_eq_left hi]
  have hv : ∃ v, ∀ᶠ n in atTop, zeckendorfRev n
      (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε)) i = v := ⟨_, hy⟩
  obtain ⟨n, hn, hn'⟩ := (hv.choose_spec.and hy).exists
  rw [zeckendorfRevBar, ite_eq_left hlt]
  exact (dite_eq_left hv).trans (hn.symm.trans hn')

/-- For all large `n`, the first `n` digits of a barred reversal reverse to a word of the
collection which is at least the reversal of the first `n` digits of the word itself. -/
private theorem rev_revBar (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hε : ε ≠ 0)
    (hlt : DescLexLT ε (maxLStarBlock L 0)) :
    ∀ᶠ n in atTop, zeckendorfRev n (zeckendorfRevBar L ε) ∈ periodicZeckendorfCollection L ∧
      toColex (zeckendorfRev n ε) ≤ toColex (zeckendorfRev n (zeckendorfRevBar L ε)) := by
  let E := periodicZeckendorfCollection L
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hε
  obtain ⟨m, hm, hpre⟩ := id hlt
  have hθ (n : ℕ) (hn : max k m < n) :
      toColex (zeckendorfRev n ε) < toColex (periodicTheta L n) := by
    rw [theta_eq_rev]
    exact rev_lt_iff.mpr ⟨m, by omega, hm, hpre⟩
  have hbar (n : ℕ) (hn : max k m < n) := bar_rev hL he (rev_ne_zero (by omega) hk) (hθ n hn)
  -- The barred reversal of `ε` is `y` once the reversed prefixes of `y` are the least bounds.
  have key {y : ℕ → ℕ} (h : ∀ᶠ n in atTop, max k m < n ∧
      IsLeast (above E (zeckendorfRev n ε)) (toColex (zeckendorfRev n y))) :
      ∀ᶠ n in atTop, zeckendorfRev n (zeckendorfRevBar L ε) ∈ E ∧
        toColex (zeckendorfRev n ε) ≤ toColex (zeckendorfRev n (zeckendorfRevBar L ε)) := by
    rw [revBar_eq hlt (h.mono fun n hn => toColex.injective ((hbar n hn.1).1.unique hn.2))]
    exact h.mono fun n hn => hn.2.1
  by_cases hE : ∀ n > max k m, zeckendorfRev n ε ∈ E
  · exact key ((eventually_gt_atTop _).mono fun n hn => ⟨hn, ⟨hE n hn, le_rfl⟩, fun _ hc => hc.2⟩)
  push Not at hE
  obtain ⟨t, ht, hnot⟩ := hE
  let w : ℕ → ℕ := zeckendorfRev t (zeckendorfRev t ε)
  have hwi (i : ℕ) : w i = if i < t then ε i else 0 := rev_rev_apply ε t i
  -- Rounding up the first `t` digits raises one of them, and later digits cannot undo this.
  obtain ⟨j, hj, hjε⟩ : ∃ j < t, ε j < zeckendorfRevBar L w j ∧
      ∀ i < j, ε i = zeckendorfRevBar L w i := by
    obtain ⟨⟨⟨hmem, hle⟩, -⟩, h⟩ := hbar t ht
    rw [h] at hmem hle
    exact rev_lt_iff.mp (hle.lt_of_ne fun h => hnot (toColex.injective h ▸ hmem))
  refine key (y := zeckendorfRevBar L w) ((eventually_ge_atTop t).mono fun n hn => ⟨by omega, ?_⟩)
  have hwε : toColex (zeckendorfRev n w) ≤ toColex (zeckendorfRev n ε) := not_lt.mp fun h => by
    obtain ⟨i, -, h, -⟩ := rev_lt_iff.mp h
    rw [hwi] at h
    split_ifs at h <;> omega
  obtain ⟨hleast, h⟩ := bar_rev (n := n) (x := w) hL he
    (rev_ne_zero (k := k) (by omega) (by rwa [hwi, ite_eq_left (by omega)]))
    (hwε.trans_lt (hθ n (by omega)))
  rw [h, show ⇑(zeckendorfRev n (zeckendorfRev n w)) = w by
    funext i; rw [rev_rev_apply, hwi]; split_ifs <;> omega] at hleast
  exact ⟨⟨hleast.1.1, (rev_lt_iff.mpr ⟨j, by omega, hjε⟩).le⟩,
    fun c hc => hleast.2 ⟨hc.1, hwε.trans hc.2⟩⟩

/-- The barred reversal of a nonzero word has positive value at most `1`. -/
private theorem eval_revBar_mem (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (hε : ε ≠ 0) :
    zeckendorfRealEval Q (zeckendorfRevBar L ε) ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨hs, hb⟩ := hQ.maxBlock hL he 0
  rw [pow_zero] at hs hb
  by_cases hlt : DescLexLT ε (maxLStarBlock L 0)
  swap
  · rw [zeckendorfRevBar_of_not_descLexLT L hlt, zeckendorfRealEval, hs.tsum_eq]
    exact ⟨one_pos, le_rfl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (rev_revBar hL he hε hlt)
  have hnn (i : ℕ) : 0 ≤ (zeckendorfRevBar L ε i : ℝ) * Q i :=
    mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le
  have hle (r : ℕ) : ∑ i ∈ range r, (zeckendorfRevBar L ε i : ℝ) * Q i ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right N r)) fun i _ _ =>
      hnn i).trans ((sum_reversed_word_le hL he hQ (hN _ (le_max_left N r)).1 (d := max N r)
        (fun j hj => ?_) (fun i hi => ?_) fun h => (lt_irrefl _ h).elim).trans (hb _).le)
    · rw [zeckendorfRev_apply, ite_eq_right (not_lt.mpr hj)]
    · rw [zeckendorfRev_apply, ite_eq_left (by omega),
        show max N r - 1 - (max N r - 1 - i) = i by omega]
  obtain ⟨i, hi⟩ : ∃ i, zeckendorfRevBar L ε i ≠ 0 := by
    by_contra! h0
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hε
    have h := (hN (max N (k + 1)) (le_max_left _ _)).2
    rw [show zeckendorfRev _ (zeckendorfRevBar L ε) = 0 by
      ext; simp [zeckendorfRev_apply, h0]] at h
    exact rev_ne_zero (by omega) hk (toColex.injective (le_bot_iff.mp h))
  exact ⟨(summable_of_sum_range_le hnn hle).tsum_pos hnn i
    (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hQ.pos i)),
    Real.tsum_le_of_sum_range_le hnn hle⟩

/-- The larger collection has the smaller first weight. -/
private theorem weight_lt (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q') :
    Q' 0 < Q 0 := by
  obtain ⟨d, hd⟩ : ∃ d, maxLStarBlock L 0 d ≠ maxLStarBlock L' 0 d := by
    refine Function.ne_iff.mp fun h => hp.ssubset.ne ?_
    simp only [periodicZeckendorfCollection, IsLBlock, theta_eq_rev, h]
  by_contra! hle
  have hs := (hQ.maxBlock hp.two_le_length hp.head_ne_zero 0).1
  have hd' := (hQ'.maxBlock hp.two_le_length' hp.head_ne_zero' 0).2 (d + 1)
  rw [pow_zero] at hs hd'
  refine hd'.not_ge (le_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr hs.tendsto_sum_nat)
    fun n => ?_)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans
    (sum_reversed_word_le hp.two_le_length' hp.head_ne_zero' hQ'
      (hp.subset (periodicTheta_mem n.succ_pos)) (fun j hj => ?_) (fun i hi => ?_) fun _ => hd)
  · rw [hQ.eq_pow hp.two_le_length hp.head_ne_zero, hQ'.eq_pow hp.two_le_length' hp.head_ne_zero']
    exact pow_le_pow_left₀ (hQ.pos 0).le hle _
  · rw [periodicTheta_apply, ite_eq_right (not_lt.mpr hj)]
  · rw [periodicTheta_apply, ite_eq_left (by omega), maxLStarBlock_of_le (Nat.zero_le _),
      show n + 1 - 1 - (n + 1 - 1 - i) = i - 0 by omega]

/-- The generic bound exceeds the inverse of the smaller first weight. -/
private theorem inv_lt_genericBound (ha : 0 < Q 0) (hb : 0 < Q' 0) (hba : Q' 0 < Q 0)
    (hg : 0 < Real.logb (Q' 0) (Q 0)) :
    1 / Q' 0 < (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' / Real.logb (Q' 0) (Q 0) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha hg) ((div_lt_one ha).mpr hba)
  obtain ⟨hp, h⟩ := zeckendorfGenericExponent_spec (Q := Q) (Q' := Q') ⟨n + 1, n.succ_pos, by
    rw [div_pow, div_lt_div_iff₀ (pow_pos ha n) hg] at hn
    rwa [Nat.add_sub_cancel, mul_comm, pow_succ']⟩
  rw [div_pow, div_div, div_lt_div_iff₀ hb (mul_pos (pow_pos hb _) hg), one_mul]
  generalize zeckendorfGenericExponent Q Q' = p at hp h ⊢
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one.mpr hp
  rw [Nat.add_sub_cancel] at h
  rw [pow_succ (Q' 0), mul_right_comm]
  exact mul_lt_mul_of_pos_right (by rwa [mul_comm]) hb

/-- **Generic upper bound for $\delta^*$ (Lemma 17).** Let $L$ and $\tilde L$ be lists of length at
least $2$ with nonzero first entries whose periodic Zeckendorf collections satisfy
$E \subsetneq \tilde E$, and let $Q$ and $\tilde Q$ be fundamental sequences of the collections
$E^*$ and $\tilde E^*$ of $L$ and $\tilde L$. Write $\omega$ and $\tilde\omega$ for the first terms
of $Q$ and $\tilde Q$, $\gamma = \log_{\tilde\omega} \omega$, $p$ for the generic exponent of $Q$
and $\tilde Q$, $\delta^*$ for the function $\delta^*$ of $L$, $\tilde L$, $Q$, $\tilde Q$,
$\overline{\mathrm{rev}}$ for the reversal map of $L$ (Definition 23), $\varepsilon_k$ for the
$k$th entry of a coefficient function $\varepsilon$ ($k \ge 1$), and
$\sum \varepsilon Q = \sum_{k \ge 1} \varepsilon_k Q_k$ (so that $Q_1 = \omega$). Then
$\delta^*(\sum \varepsilon \tilde Q) < (\omega / \tilde\omega)^p / \gamma$ for every
$\varepsilon \in \tilde E^*$, and every $\varepsilon \in \tilde E^*$ with
$\sum \varepsilon \tilde Q \ge \tilde\omega$ satisfies
$\delta^*(\sum \varepsilon \tilde Q) <
\sum \overline{\mathrm{rev}}(\varepsilon) Q / \sum \varepsilon \tilde Q <
(\omega / \tilde\omega)^p / \gamma$.

Without $\sum \varepsilon \tilde Q \ge \tilde\omega$ (the normalization $\varepsilon_1 \ge 1$ that
the proof of Lemma 17 assumes) the middle bound fails: for $L = (1, 0)$, $\tilde L = (1, 1)$ (so
$p = 2$) and $\varepsilon = \beta^4$ (a single $1$ in the fourth entry),
$\overline{\mathrm{rev}}(\varepsilon) = \varepsilon$ and the middle quotient is
$16 \omega^4 = 2.33436\ldots$, while $(\omega / \tilde\omega)^2 / \gamma = 2.20076\ldots$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 17 (`integers-2025-A25-lem-17`). -/
public theorem zeckendorfDeltaStar_lt_genericBound {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') :
    (∀ ε ∈ lStarCollection L', zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' ε) <
      (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' / Real.logb (Q' 0) (Q 0)) ∧
    ∀ ε ∈ lStarCollection L', Q' 0 ≤ zeckendorfRealEval Q' ε →
      zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' ε) <
          zeckendorfRealEval Q (zeckendorfRevBar L ε) / zeckendorfRealEval Q' ε ∧
        zeckendorfRealEval Q (zeckendorfRevBar L ε) / zeckendorfRealEval Q' ε <
          (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' / Real.logb (Q' 0) (Q 0) := by
  obtain ⟨ha, ha'⟩ := hQ.mem_Ioo 0
  obtain ⟨hb, hb'⟩ := hQ'.mem_Ioo 0
  have hba := weight_lt hp hQ hQ'
  have hg := Real.logb_pos_of_base_lt_one hb hb' ha ha'
  have hg' : Real.logb (Q' 0) (Q 0) < 1 :=
    (Real.logb_lt_iff_lt_rpow_of_base_lt_one hb hb' ha).mpr (by rwa [Real.rpow_one])
  have hB := inv_lt_genericBound ha hb hba hg
  refine (and_iff_right_of_imp fun h ε _ => ?_).mpr fun ε hε hx => ?_
  · -- `δ*` reduces its argument to `[Q' 0, 1)`, where the second part applies.
    generalize zeckendorfRealEval Q' ε = z
    unfold zeckendorfDeltaStar
    split
    · rename_i hm
      have hpos := pow_pos hb hm.choose
      have hv : Q' 0 ≤ z / Q' 0 ^ hm.choose :=
        (le_div_iff₀ hpos).mpr (by simpa only [pow_succ'] using hm.choose_spec.1)
      have hv1 : z / Q' 0 ^ hm.choose < 1 := (div_lt_one hpos).mpr hm.choose_spec.2
      obtain ⟨ζ, hζ, heq⟩ := hQ'.bijOn.surjOn ⟨hb.trans_le hv, hv1⟩
      rw [← zeckendorfDeltaStar_of_mem_Ico hb hb' hv hv1, ← heq]
      exact (h ζ hζ (heq ▸ hv)).1.trans (h ζ hζ (heq ▸ hv)).2
    · exact (one_div_pos.mpr hb).trans hB
  · obtain ⟨hx0, hx1⟩ := hQ'.bijOn.mapsTo hε
    obtain ⟨hy0, hy1⟩ := eval_revBar_mem hp.two_le_length hp.head_ne_zero hQ hε.1
    refine ⟨?_, (div_le_div₀ zero_le_one hy1 hb hx).trans_lt hB⟩
    rw [(zeckendorfDeltaStar_lt_add_fundamental hp hQ hQ' hε hx (Nat.le_succ _)).1]
    refine div_lt_div_of_pos_left hy0 hx0 ?_
    simpa using Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 hg'

end MetaMathlibExt
