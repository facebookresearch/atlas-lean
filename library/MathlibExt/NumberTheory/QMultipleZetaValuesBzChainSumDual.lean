/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.List.Zip
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.MultipleZeta.OOZDuality

/-!
# Combinatorial Bradley–Zhao duality

At target $N ≥ 1$ and bound $N + 1$, the weighted chain sum is invariant under reversing
a nonempty list of positive blocks and exchanging the length and weight in each block.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Weighted chain sums.** Let $o_1, \dots, o_\ell$ be a word of markers, each either a natural
number (a weighted position) or a blank (an unweighted position); let $W$ be the set of weighted
positions and $k_t$ the number at position $t \in W$. For natural numbers $M$ and $R$, the
weighted chain sum of the word at bound $M$ and target $R$ is the natural number
$$\sum \prod_{t \in W} \binom{j_t}{k_t},$$
the sum running over strictly decreasing chains $M > a_1 > a_2 > \dots > a_\ell > 0$ of natural
numbers and multiplicities $j_1, \dots, j_\ell \ge 0$ with $a_1 j_1 + \dots + a_\ell j_\ell = R$.
For the empty word ($\ell = 0$) the sum has a single empty term, so the value is $1$ if $R = 0$
and $0$ otherwise, whatever $M$ is.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 1 (the sums over `m₁ > n₁ > ⋯ > m_r > ⋯ > 0` with multiplicities `j, i ≥ 0`). -/
public def bzChainSum : List (Option ℕ) → ℕ → ℕ → ℕ
  | [], _, R => if R = 0 then 1 else 0
  | o :: os, M, R => ∑ m ∈ Finset.Ioo 0 M, ∑ j ∈ Finset.range (R / m + 1),
      (match o with
        | some k => j.choose k
        | none => 1) * bzChainSum os m (R - m * j)

/-- **Marker word of a list of blocks.** A marker is either a weight $k \in \mathbb{N}$ (a weighted
position) or a blank (an unweighted position). The marker word of a list of blocks
$(s_1, k_1), \dots, (s_r, k_r)$ of natural numbers is the concatenation, in order, of the words
consisting of the weight $k_t$ followed by $s_t - 1$ blanks (no blanks when $s_t \le 1$).

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 1 (block `t` of the chain is `m_t > n > ⋯ > n` with `d_t - 1` entries `n`). -/
public def bzChainWord (b : List (ℕ × ℕ)) : List (Option ℕ) :=
  b.flatMap fun sk => some sk.2 :: List.replicate (sk.1 - 1) none

end

open PowerSeries Finset

namespace BZChain

noncomputable section

/-- **Geometric denominator series.** For any $m \in \mathbb{N}$, `denom m` is the formal power
series $(1 - q^m)^{-1} \in \mathbb{Q}[[q]]$ (equal to the multiplicative inverse of $1 - q^m$ for
$m > 0$, and $0$ when $m = 0$ because $1 - q^0 = 0$). -/
@[expose] public def denom (m : ℕ) : ℚ⟦X⟧ := (1 - X ^ m)⁻¹

/-- **Bradley–Zhao step ratio series.** For any $m \in \mathbb{N}$, `ratio m` is the formal power
series $q^m (1 - q^m)^{-1} \in \mathbb{Q}[[q]]$ (equal to $0$ when $m = 0$). -/
@[expose] public def ratio (m : ℕ) : ℚ⟦X⟧ := X ^ m * denom m

/-- **Denominator cancellation.** For every positive $m \in \mathbb{N}$,
$(1 - q^m) \cdot (1 - q^m)^{-1} = 1$ in $\mathbb{Q}[[q]]$. -/
public lemma cancel_denom {m : ℕ} (hm : 0 < m) : (1 - X ^ m) * denom m = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [hm.ne'])

-- A blank has weight zero, so it contributes the same series as a marker labelled zero.
private abbrev series (os : List (Option ℕ)) :=
  qMZVPartial (os.map fun o => (o.getD 0 + 1, Polynomial.X ^ o.getD 0))

private lemma series_cons (o : Option ℕ) (os : List (Option ℕ)) (M : ℕ) :
    series (o :: os) M = ∑ m ∈ Ico 1 M, denom m * (ratio m ^ o.getD 0 * series os m) := by
  have hi : Ioo 0 M = Ico 1 M := by ext; simp; omega
  simp only [series, List.map_cons, qMZVPartial_cons, map_pow, Polynomial.aeval_X, hi]
  apply sum_congr rfl
  intro m _
  rw [ratio, mul_pow, pow_succ]
  unfold denom
  ac_rfl

-- Substituting X^m into X^k/(1-X)^(k+1) puts the coefficient j.choose k in degree m*j.
private lemma coeff_weight {m : ℕ} (hm : 0 < m) (k R : ℕ) (f : ℚ⟦X⟧) :
    coeff R (denom m * (ratio m ^ k * f)) =
      ∑ j ∈ range (R / m + 1), (j.choose k : ℚ) * coeff (R - m * j) f := by
  have he : expand m hm.ne' (PowerSeries.mk 1 : ℚ⟦X⟧) = denom m := by
    symm
    rw [denom, PowerSeries.inv_eq_iff_mul_eq_one (by simp [hm.ne'])]
    simpa using congrArg (expand m hm.ne') (mk_one_mul_one_sub_eq_one ℚ)
  have hw : denom m * ratio m ^ k =
      expand m hm.ne' (X ^ k * (PowerSeries.mk 1 : ℚ⟦X⟧) ^ (k + 1)) := by
    rw [map_mul, map_pow, expand_X, map_pow, he, pow_succ, ratio, mul_pow]
    ac_rfl
  rw [← mul_assoc, hw, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  refine sum_of_injOn (m * ·) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hm h) ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm] at hj ⊢
    rwa [Nat.mul_comm]
  · intro i hi h
    have hnd : ¬m ∣ i := by
      rintro ⟨j, rfl⟩
      apply h
      refine ⟨j, ?_, rfl⟩
      simp only [mem_coe, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm] at hi ⊢
      rwa [Nat.mul_comm]
    rw [coeff_expand_of_not_dvd _ _ _ hnd, zero_mul]
  · intro j _
    rw [coeff_expand_mul, coeff_X_pow_mul', mk_one_pow_eq_mk_choose_add]
    by_cases h : k ≤ j
    · rw [ite_eq_left h, coeff_mk, Nat.add_sub_of_le h]
    · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma coeff_series (os : List (Option ℕ)) (M R : ℕ) :
    coeff R (series os M) = (bzChainSum os M R : ℚ) := by
  induction os generalizing M R with
  | nil => simp [series, qMZVPartial_nil, coeff_one, bzChainSum, apply_ite Nat.cast]
  | cons o os ih =>
    rw [series_cons, map_sum, bzChainSum, Nat.cast_sum,
      show Ioo 0 M = Ico 1 M by ext; simp; omega]
    apply sum_congr rfl
    intro m hm
    rw [coeff_weight (mem_Ico.mp hm).1, Nat.cast_sum]
    cases o <;> simp [ih]

-- The symmetric connector is X^(mn) (X;X)_m (X;X)_n / (X;X)_(m+n).
private def connector (m n : ℕ) : ℚ⟦X⟧ :=
  X ^ (m * n) * ((∏ i ∈ range m, (1 - X ^ (i + 1))) *
    (∏ i ∈ range n, (1 - X ^ (i + 1))) * ∏ i ∈ range (m + n), denom (i + 1))

private lemma connector_zero (m : ℕ) : connector m 0 = 1 := by
  simp only [connector, Nat.mul_zero, Nat.add_zero, pow_zero, range_zero, prod_empty,
    mul_one, ← prod_mul_distrib, cancel_denom (Nat.succ_pos _), prod_const_one]

private lemma connector_swap (m n : ℕ) : connector m n = connector n m := by
  unfold connector
  rw [Nat.mul_comm m n, Nat.add_comm m n, mul_comm (∏ i ∈ range m, (1 - X ^ (i + 1) : ℚ⟦X⟧))]

private lemma connector_step {m : ℕ} (hm : 0 < m) (n : ℕ) :
    connector m (n + 1) * denom (n + 1) = (connector m n - connector m (n + 1)) * ratio m := by
  let z := connector m n * X ^ m * denom (m + (n + 1))
  have hn : connector m (n + 1) = z * (1 - X ^ (n + 1)) := by
    unfold z connector
    rw [Nat.mul_succ, pow_add, ← Nat.add_assoc, prod_range_succ, prod_range_succ]
    ac_rfl
  have hz : z * (1 - X ^ (m + (n + 1))) = connector m n * X ^ m := by
    unfold z
    rw [mul_assoc, mul_comm (denom _), cancel_denom (by omega), mul_one]
  rw [hn, mul_assoc, cancel_denom (Nat.succ_pos _), mul_one, ratio, ← mul_assoc]
  calc
    z = z * ((1 - X ^ m) * denom m) := by rw [cancel_denom hm, mul_one]
    _ = _ := by
      rw [← mul_assoc, sub_mul, ← hz, pow_add]
      ring

-- After taking the N-th coefficient, the far endpoint of the telescoping sum vanishes.
private lemma transport {N m n : ℕ} (hm : 0 < m) (hn : n ≤ N) (f : ℚ⟦X⟧) :
    (∑ j ∈ Ico (n + 1) (N + 1), coeff N (connector m j * denom j * f)) =
      coeff N (connector m n * ratio m * f) := by
  let t (j : ℕ) := coeff N (connector m j * ratio m * f)
  have htop : t N = 0 := by
    have h : N < m * N + m := by rw [← Nat.mul_succ]; exact Nat.le_mul_of_pos_left _ hm
    unfold t connector ratio
    rw [mul_mul_mul_comm (X ^ (m * N)) _ (X ^ m), ← pow_add, mul_assoc,
      coeff_X_pow_mul', ite_eq_right h.not_ge]
  rw [← sum_Ico_add' (fun j => coeff N (connector m j * denom j * f)) n N 1]
  calc
    _ = ∑ j ∈ Ico n N, ((-t (j + 1)) - (-t j)) := by
      apply sum_congr rfl
      intro j _
      rw [connector_step hm, sub_mul, sub_mul, map_sub]
      simp [t, sub_eq_add_neg, add_comm]
    _ = _ := by rw [sum_Ico_sub (fun j => -t j) hn, htop, neg_zero, zero_sub, neg_neg]

private def step : Bool → (ℕ → ℚ⟦X⟧) → ℕ → ℚ⟦X⟧
  | true, f, m => ratio m * f m
  | false, f, m => ∑ j ∈ Ico 1 m, denom j * f j

private def link (N : ℕ) (f g : ℕ → ℚ⟦X⟧) : ℚ :=
  ∑ m ∈ Ico 1 (N + 1), ∑ n ∈ Ico 1 (N + 1),
    coeff N (connector m n * denom n * (denom m * f m * g n))

private lemma link_swap (N : ℕ) (f g : ℕ → ℚ⟦X⟧) : link N f g = link N g f := by
  unfold link
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [connector_swap m n]
  congr 1
  ac_rfl

private lemma link_step (N : ℕ) (f g : ℕ → ℚ⟦X⟧) :
    link N (step true f) g = link N f (step false g) := by
  apply sum_congr rfl
  intro m hm
  simp only [step, mul_sum, map_sum]
  rw [← sum_Ico_Ico_comm']
  apply sum_congr rfl
  intro n hn
  have ht := transport (N := N) (m := m) (n := n) (mem_Ico.mp hm).1
    (Nat.lt_succ_iff.mp (mem_Ico.mp hn).2) (denom m * f m * (denom n * g n))
  rw [ht]
  congr 1
  ac_rfl

private lemma link_word (N : ℕ) (w : List Bool) (f g : ℕ → ℚ⟦X⟧) :
    link N (w.foldr step f) g = link N f ((w.reverse.map not).foldr step g) := by
  induction w generalizing g with
  | nil => rfl
  | cons b w ih =>
    simp only [List.foldr_cons, List.reverse_cons, List.map_append, List.map_singleton,
      List.foldr_append, List.foldr_nil, ← ih]
    cases b with
    | true => exact link_step N _ _
    | false => rw [Bool.not_false, link_swap, ← link_step, link_swap]

private lemma link_start (N : ℕ) (f : ℕ → ℚ⟦X⟧) :
    coeff N (step false (step true f) (N + 1)) = link N f 1 := by
  simp only [step, map_sum, link, Pi.one_apply, mul_one]
  apply sum_congr rfl
  intro m hm
  rw [transport (n := 0) (mem_Ico.mp hm).1 (Nat.zero_le N), connector_zero, one_mul]
  congr 1
  ac_rfl

-- A marker of weight k is a run of k multiplications followed by a summation.
private def encode (os : List (Option ℕ)) : List Bool :=
  szWord (os.map (·.getD 0))

private lemma run_true (k : ℕ) (f : ℕ → ℚ⟦X⟧) (m : ℕ) :
    (List.replicate k true).foldr step f m = ratio m ^ k * f m := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.foldr_cons, step, ih, pow_succ', mul_assoc]

private lemma encode_cons (o : Option ℕ) (os : List (Option ℕ)) :
    ∃ w, encode (o :: os) = w ++ [false] ∧ series (o :: os) = step false (w.foldr step 1) := by
  induction os generalizing o with
  | nil =>
    refine ⟨List.replicate (o.getD 0) true, by simp [encode, szWord], ?_⟩
    funext M
    simp only [series_cons, step, run_true, series, List.map_nil, qMZVPartial_nil, Pi.one_apply]
  | cons a os ih =>
    obtain ⟨w, hw, hs⟩ := ih a
    refine ⟨List.replicate (o.getD 0) true ++ false :: w, ?_, ?_⟩
    · change (_ ++ [false]) ++ encode (a :: os) = _
      rw [hw]
      simp [List.append_assoc]
    · funext M
      rw [series_cons, hs, List.foldr_append, List.foldr_cons]
      simp only [step, run_true]

private lemma chain_link {os : List (Option ℕ)} {w : List Bool}
    (hw : encode os = true :: (w ++ [false])) (N : ℕ) :
    (bzChainSum os (N + 1) N : ℚ) = link N (w.foldr step 1) 1 := by
  cases os with
  | nil => simp [encode, szWord] at hw
  | cons o os =>
    obtain ⟨u, hu, hs⟩ := encode_cons o os
    have h : u = true :: w := List.append_cancel_right (hu.symm.trans hw)
    rw [← coeff_series, hs, h, List.foldr_cons, link_start]

private lemma encode_blocks (b : List (ℕ × ℕ)) :
    encode (bzChainWord b) = szWord (szBlockIndex (b.map Prod.swap)) := by
  simp [encode, bzChainWord, szBlockIndex, List.flatMap_def, List.map_flatten, Function.comp_def]

private lemma blocks_dual (b : List (ℕ × ℕ)) (hne : b ≠ [])
    (hb : ∀ p ∈ b, 1 ≤ p.1 ∧ 1 ≤ p.2) (N : ℕ) :
    bzChainSum (bzChainWord b) (N + 1) N =
      bzChainSum (bzChainWord (b.reverse.map Prod.swap)) (N + 1) N := by
  have hr : (encode (bzChainWord b)).reverse.map not =
      encode (bzChainWord (b.reverse.map Prod.swap)) := by
    have h : ∀ p ∈ b.map Prod.swap, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (hb q hq).symm
    rw [encode_blocks, encode_blocks, szWord_szBlockIndex_dual _ h, ← List.map_reverse]
  obtain ⟨p, b, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hp := (hb p List.mem_cons_self).2
  let os := List.replicate (p.1 - 1) (none : Option ℕ) ++ bzChainWord b
  obtain ⟨w, hw, _⟩ := encode_cons (some (p.2 - 1)) os
  have h : encode (bzChainWord (p :: b)) = true :: (w ++ [false]) := by
    rw [← hw]
    change (List.replicate p.2 true ++ [false]) ++ encode os =
      true :: ((List.replicate (p.2 - 1) true ++ [false]) ++ encode os)
    rw [← List.cons_append, ← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hp]
  have hdual : encode (bzChainWord ((p :: b).reverse.map Prod.swap)) =
      true :: (w.reverse.map not ++ [false]) := hr.symm.trans (by simp [h])
  apply Nat.cast_injective (R := ℚ)
  rw [chain_link h, chain_link hdual, link_word, link_swap]

end

end BZChain

open BZChain

/-- **Combinatorial form of Bradley–Zhao duality.** For a list of blocks
$(s_1, w_1), \dots, (s_r, w_r)$ of positive integers and an integer $N \ge 1$, let
$S_N((s_1, w_1), \dots, (s_r, w_r))$ be the sum of $\binom{j_1}{w_1} \cdots \binom{j_r}{w_r}$
over all strictly decreasing chains $N + 1 > a_1 > \dots > a_n > 0$ of length
$n = s_1 + \dots + s_r$ and all multiplicities $c_1, \dots, c_n \ge 0$ with
$a_1 c_1 + \dots + a_n c_n = N$, where the chain is cut into consecutive blocks of lengths
$s_1, \dots, s_r$ and $j_t$ is the multiplicity of the first entry of block $t$. Let $r \ge 1$
and $k_1, \dots, k_r, d_1, \dots, d_r \ge 1$. Then

$$S_N((d_1, k_1), \dots, (d_r, k_r)) = S_N((k_r, d_r), \dots, (k_1, d_1)).$$

The bound $N + 1$ loses nothing: since $w_1 \ge 1$, a nonzero term has $j_1 \ge 1$ and hence
$a_1 \le N$.

Source: arXiv:2111.00051, Theorem 4.18; the record's formula is garbled and is read from there,
and the paper's closing remark (equivalence with BZ duality) is not part of this statement.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 1 (`integers-2024-A6-thm-1`). -/
public theorem bzChainSum_dual (k d : List ℕ) (hlen : k.length = d.length)
    (hr : k ≠ []) (hk : ∀ x ∈ k, 1 ≤ x) (hd : ∀ x ∈ d, 1 ≤ x) (N : ℕ) (hN : 1 ≤ N) :
    bzChainSum (bzChainWord (d.zip k)) (N + 1) N =
      bzChainSum (bzChainWord (k.zip d).reverse) (N + 1) N := by
  have hne : d.zip k ≠ [] := by
    have hdne : d ≠ [] := by simpa [← List.length_pos_iff, ← hlen] using hr
    simp [List.zip_eq_nil_iff, hdne, hr]
  have hpos : ∀ p ∈ d.zip k, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    rintro ⟨a, b⟩ h
    exact ⟨hd a (List.of_mem_zip h).1, hk b (List.of_mem_zip h).2⟩
  -- Specialise the all-degree identity to the positive degrees of the statement.
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  simpa only [List.map_reverse, List.zip_swap] using blocks_dual (d.zip k) hne hpos (n + 1)

end MetaMathlibExt
