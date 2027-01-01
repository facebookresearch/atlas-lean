/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutations
import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsDerangementPolynomial
import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsDistribution
import MathlibExt.Combinatorics.Enumerative.NewtonInequalitiesRealRoots
import MathlibExt.Combinatorics.Sequences.NewtonInequalities

/-!
# Unimodality of fixed-point counts at a given cycle count

For natural numbers `n` and `k` with `0 < k ≤ n`, the real-rooted fixed-point
polynomial has coefficients that are positive on an interval. After removing the initial
zero coefficients, Newton's inequalities give a peak with at most two consecutive
maximizing indices. The formalisation handles `k = 0` separately: the index interval
is then a singleton.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Corollary 2 (not read; unverified), for `1 ≤ k ≤ n` only.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

private lemma product_support (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≤ 0) :
    ∃ l ≤ s.card,
      (∀ j, 0 ≤ ((s.map (X - C ·)).prod : ℝ[X]).coeff j) ∧
      (∀ j, j < l → ((s.map (X - C ·)).prod : ℝ[X]).coeff j = 0) ∧
      (∀ j, l ≤ j → j ≤ s.card → 0 < ((s.map (X - C ·)).prod : ℝ[X]).coeff j) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, by simp, ?_, ?_, ?_⟩
    · intro j
      simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
      split_ifs <;> positivity
    · intro j hj
      omega
    · intro j _ hj
      have : j = 0 := by simpa using hj
      subst j
      simp
  | cons r s ih =>
    obtain ⟨l, hl, hnonneg, hzero, hpos⟩ := ih (fun a ha => hs a (by simp [ha]))
    have hr : r ≤ 0 := hs r (by simp)
    let q : ℝ[X] := (s.map (X - C ·)).prod
    have hcoeff (j : ℕ) :
        (((r ::ₘ s).map (X - C ·)).prod : ℝ[X]).coeff (j + 1) =
          q.coeff j + (-r) * q.coeff (j + 1) := by
      simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub,
        coeff_X_mul, coeff_C_mul, q]
      ring
    have hcoeff0 : (((r ::ₘ s).map (X - C ·)).prod : ℝ[X]).coeff 0 =
        (-r) * q.coeff 0 := by
      simp [q, sub_mul, neg_mul]
    have hnn (j : ℕ) : 0 ≤ (((r ::ₘ s).map (X - C ·)).prod : ℝ[X]).coeff j := by
      cases j with
      | zero => rw [hcoeff0]; exact mul_nonneg (neg_nonneg.mpr hr) (hnonneg 0)
      | succ j =>
        rw [hcoeff]
        exact add_nonneg (hnonneg j) (mul_nonneg (neg_nonneg.mpr hr) (hnonneg _))
    rcases hr.eq_or_lt with rfl | hr
    · refine ⟨l + 1, by simp; omega, hnn, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simp
        | succ j => simpa [hcoeff] using hzero j (by omega)
      · intro j hj hjs
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simpa [hcoeff] using hpos j (by omega) (by simpa using hjs)
    · refine ⟨l, by simp; omega, hnn, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => rw [hcoeff0, hzero 0 hj, mul_zero]
        | succ j => rw [hcoeff, hzero j (by omega), hzero (j + 1) hj]; simp
      · intro j hj hjs
        cases j with
        | zero => rw [hcoeff0]; exact mul_pos (neg_pos.mpr hr) (hpos 0 hj (by omega))
        | succ j =>
          rw [hcoeff]
          by_cases hj' : j + 1 ≤ s.card
          · exact add_pos_of_nonneg_of_pos (hnonneg j)
              (mul_pos (neg_pos.mpr hr) (hpos _ hj hj'))
          · have hjc : j = s.card := by simp only [Multiset.card_cons] at hjs; omega
            exact add_pos_of_pos_of_nonneg (hpos j (by omega) (by omega))
              (mul_nonneg (neg_nonneg.mpr hr.le) (hnonneg _))

private lemma polynomial_support {p : ℝ[X]} (hp : p.Splits) (hp0 : p ≠ 0)
    (hnonneg : ∀ j, 0 ≤ p.coeff j) :
    ∃ l ≤ p.natDegree, (∀ j, j < l → p.coeff j = 0) ∧
      (∀ j, l ≤ j → j ≤ p.natDegree → 0 < p.coeff j) := by
  have hlc : 0 < p.leadingCoeff :=
    lt_of_le_of_ne (hnonneg p.natDegree) (leadingCoeff_ne_zero.mpr hp0).symm
  have hroots : ∀ r ∈ p.roots, r ≤ 0 := by
    intro r hr
    by_contra h
    have hrpos : 0 < r := lt_of_not_ge h
    have heval : 0 < p.eval r := by
      rw [eval_eq_sum_range]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hnonneg j) (pow_nonneg hrpos.le _))
        ⟨p.natDegree, by simp, mul_pos hlc (pow_pos hrpos _)⟩
    exact heval.ne' ((mem_roots hp0).mp hr)
  obtain ⟨l, hl, _, hzero, hpos⟩ := product_support p.roots hroots
  have hcard : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
  refine ⟨l, hcard ▸ hl, ?_, ?_⟩
  · intro j hj
    conv_lhs => rw [hp.eq_prod_roots]
    rw [coeff_C_mul, hzero j hj, mul_zero]
  · intro j hj hjp
    conv_rhs => rw [hp.eq_prod_roots]
    rw [coeff_C_mul]
    exact mul_pos hlc (hpos j hj (hcard ▸ hjp))

private lemma extend_peak {a : ℕ → ℝ} {l d k t : ℕ} (hbound : l + d ≤ k) (ht : t ≤ d)
    (hnonneg : ∀ j, 0 ≤ a j) (hpos : 0 < a (l + t))
    (hzero : ∀ j, j < l ∨ l + d < j → a j = 0)
    (hmono : StrictMonoOn (fun j => a (l + j)) (Set.Icc 0 t))
    (hanti : StrictAntiOn (fun j => a (l + j)) (Set.Icc t d) ∨
      (t < d ∧ a (l + t) = a (l + (t + 1)) ∧
        StrictAntiOn (fun j => a (l + j)) (Set.Icc (t + 1) d))) :
    ∃ m ≤ k, MonotoneOn a (Set.Icc 0 m) ∧ AntitoneOn a (Set.Icc m k) ∧
      ∀ i ≤ k, a i = a m → i = m ∨ i = m + 1 := by
  have hweak : AntitoneOn (fun j => a (l + j)) (Set.Icc t d) := by
    rcases hanti with h | ⟨htd, heq, h⟩
    · exact h.antitoneOn
    · intro i hi j hj hij
      simp only [Set.mem_Icc] at hi hj
      change a (l + j) ≤ a (l + i)
      by_cases hit : i = t
      · subst i
        by_cases hjt : j = t
        · subst j; exact le_rfl
        · rw [heq]
          exact h.antitoneOn ⟨le_rfl, by omega⟩ ⟨by omega, hj.2⟩ (by omega)
      · exact h.antitoneOn ⟨by omega, hi.2⟩ ⟨by omega, hj.2⟩ hij
  refine ⟨l + t, by omega, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Set.mem_Icc] at hi hj
    by_cases hil : i < l
    · rw [hzero i (Or.inl hil)]
      exact hnonneg j
    · have hil' : l ≤ i := by omega
      have hjl : l ≤ j := by omega
      have h := hmono.monotoneOn (a := i - l) (b := j - l)
        ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.sub_le_sub_right hij l)
      simpa only [Nat.add_sub_of_le hil', Nat.add_sub_of_le hjl] using h
  · intro i hi j hj hij
    simp only [Set.mem_Icc] at hi hj
    by_cases hjd : l + d < j
    · rw [hzero j (Or.inr hjd)]
      exact hnonneg i
    · have hil : l ≤ i := by omega
      have hjl : l ≤ j := by omega
      have h := hweak (a := i - l) (b := j - l)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Nat.sub_le_sub_right hij l)
      simpa only [Nat.add_sub_of_le hil, Nat.add_sub_of_le hjl] using h
  · intro i _ heq
    have hil : l ≤ i := by
      by_contra h
      have hz := hzero i (Or.inl (by omega))
      rw [hz] at heq
      exact hpos.ne' heq.symm
    have hid : i ≤ l + d := by
      by_contra h
      have hz := hzero i (Or.inr (by omega))
      rw [hz] at heq
      exact hpos.ne' heq.symm
    have heq' : a (l + (i - l)) = a (l + t) := by
      simpa only [Nat.add_sub_of_le hil] using heq
    have hti : t ≤ i - l := by
      by_contra h
      exact (hmono (a := i - l) (b := t)
        ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ (by omega)).ne heq'
    rcases hanti with h | ⟨_, hplateau, h⟩
    · have hit : i - l ≤ t := by
        by_contra h'
        exact (h (a := t) (b := i - l) ⟨le_rfl, ht⟩ ⟨by omega, by omega⟩ (by omega)).ne heq'
      left
      omega
    · have hit : i - l ≤ t + 1 := by
        by_contra h'
        have hlt := h (a := t + 1) (b := i - l)
          ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)
        change a (l + (i - l)) < a (l + (t + 1)) at hlt
        rw [← hplateau] at hlt
        exact hlt.ne heq'
      omega

private lemma coefficients_unimodal {p : ℝ[X]} {k : ℕ} (hp : p.Splits) (hp0 : p ≠ 0)
    (hnonneg : ∀ j, 0 ≤ p.coeff j) (hdegree : p.natDegree ≤ k) :
    ∃ m ≤ k, MonotoneOn (p.coeff ·) (Set.Icc 0 m) ∧
      AntitoneOn (p.coeff ·) (Set.Icc m k) ∧
      ∀ i ≤ k, p.coeff i = p.coeff m → i = m ∨ i = m + 1 := by
  obtain ⟨l, hl, hzero, hpos⟩ := polynomial_support hp hp0 hnonneg
  let d := p.natDegree - l
  let q : ℝ[X] := ∑ j ∈ Finset.range (d + 1), C (p.coeff (j + l)) * X ^ j
  have hcoeff (j : ℕ) : q.coeff j = p.coeff (j + l) := by
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rfl
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by dsimp [d] at hj; omega)
  have hfactor : X ^ l * q = p := by
    ext j
    rw [coeff_X_pow_mul', hcoeff]
    split_ifs with hj
    · rw [Nat.sub_add_cancel hj]
    · exact (hzero j (by omega)).symm
  have hq : q.Splits := hp.of_dvd hp0 ⟨X ^ l, by rw [mul_comm, hfactor]⟩
  have hqdegree : q.natDegree = d := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [hcoeff]
      exact coeff_eq_zero_of_natDegree_lt (by dsimp [d] at hj; omega)
    · apply le_natDegree_of_ne_zero
      rw [hcoeff]
      exact (hpos (d + l) (by omega) (by dsimp [d]; omega)).ne'
  have hqpos (j : ℕ) (hj : j ≤ d) : 0 < q.coeff j := by
    rw [hcoeff]
    exact hpos (j + l) (by omega) (by dsimp [d] at hj; omega)
  obtain ⟨t, ht, hmono, hanti⟩ := unimodal_of_newton_inequalities hqpos (by
    intro j hj hjd
    exact newton_inequality_of_real_roots (by omega) hqdegree hq hj hjd)
  have hshift (j : ℕ) : q.coeff j = p.coeff (l + j) := by rw [hcoeff, Nat.add_comm]
  have hshift' : (q.coeff : ℕ → ℝ) = fun j => p.coeff (l + j) := funext hshift
  rw [hshift'] at hmono hanti
  apply extend_peak (l := l) (d := d) (t := t) (by dsimp [d]; omega) ht hnonneg
    (hpos (l + t) (by omega) (by dsimp [d] at ht; omega)) ?_ hmono hanti
  intro j hj
  rcases hj with hj | hj
  · exact hzero j hj
  · exact coeff_eq_zero_of_natDegree_lt (by dsimp [d] at hj; omega)

/-- **Unimodality of fixed-point counts for permutations with a given number of cycles.** Write
$a(n, k, j)$ for the number of permutations of an $n$-element set with exactly $k$ cycles (fixed
points counted as cycles of length one) and exactly $j$ fixed points. If $k \le n$, then there is
an $m \le k$ such that $j \mapsto a(n, k, j)$ is weakly increasing on $\{0, \dots, m\}$ and weakly
decreasing on $\{m, \dots, k\}$, and every $i \le k$ with $a(n, k, i) = a(n, k, m)$ is $m$ or
$m + 1$.

The paper's "SLC" conclusion is not stated (the abbreviation is not defined in the extracted
statement).

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Corollary 2 (`integers-2024-A54-cor-2`) (not read; unverified),
for $1 \le k \le n$ only. The case $k = 0$ is proved separately here. -/
public theorem kPermFixedPointCount_unimodal {n k : ℕ} (hkn : k ≤ n) :
    ∃ m ≤ k, MonotoneOn (kPermFixedPointCount n k ·) (Set.Icc 0 m) ∧
      AntitoneOn (kPermFixedPointCount n k ·) (Set.Icc m k) ∧
      ∀ i ≤ k, kPermFixedPointCount n k i = kPermFixedPointCount n k m → i = m ∨ i = m + 1
    := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, le_rfl, ?_, ?_, ?_⟩
    · intro i hi j hj _
      have hij : i = j := by simp only [Set.mem_Icc] at hi hj; omega
      subst j
      exact le_rfl
    · intro i hi j hj _
      have hij : i = j := by simp only [Set.mem_Icc] at hi hj; omega
      subst j
      exact le_rfl
    · intro i hi _
      left
      omega
  let p : ℝ[X] := ∑ j ∈ Finset.range (k + 1),
    C (kPermFixedPointCount n k j : ℝ) * X ^ j
  have hcoeff (j : ℕ) : p.coeff j = kPermFixedPointCount n k j := by
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rfl
    · rw [kPermFixedPointCount_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hperm : ∃ σ : Equiv.Perm (Fin n), cycleQuotientCount σ = k := by
    clear hcoeff p
    induction n, hkn using Nat.le_induction with
    | base =>
      refine ⟨1, ?_⟩
      rw [cycleQuotientCount_eq]
      simp
    | succ n hn ih =>
      obtain ⟨σ, hσ⟩ := ih
      let q : Fin n := ⟨0, by omega⟩
      exact ⟨Equiv.Perm.decomposeFin.symm (q.succ, σ),
        (cycleQuotientCount_decomposeFin_succ q σ).trans hσ⟩
  obtain ⟨σ, hσ⟩ := hperm
  let j := Fintype.card (Function.fixedPoints σ)
  have hcount : 0 < kPermFixedPointCount n k j :=
    Fintype.card_pos_iff.mpr ⟨⟨σ, hσ, rfl⟩⟩
  have hp0 : p ≠ 0 := by
    intro h
    have hj := hcoeff j
    rw [h, coeff_zero] at hj
    exact (Nat.cast_ne_zero.mpr hcount.ne') hj.symm
  have hp : p.Splits := kPermFixedPointPolynomial_real_roots hk hkn
  obtain ⟨m, hm, hmono, hanti, hmax⟩ := coefficients_unimodal (k := k) hp hp0
    (fun j => by rw [hcoeff]; positivity) (by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [hcoeff, kPermFixedPointCount_eq_zero_of_lt hj, Nat.cast_zero])
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    simpa only [hcoeff, Nat.cast_le] using hmono hi hj hij
  · intro i hi j hj hij
    simpa only [hcoeff, Nat.cast_le] using hanti hi hj hij
  · intro i hi heq
    apply hmax i hi
    rw [hcoeff, hcoeff, heq]

end

end MetaMathlibExt
