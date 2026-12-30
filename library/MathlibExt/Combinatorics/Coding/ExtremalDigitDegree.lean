/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Sharp ordinary degree from a bound on exponent digit sums

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.10(4), pp. 285–286.
-/

public section

namespace Polynomial

-- Lists in `Nat.ofDigits` start at the units place.
private def greedy (q l t s : ℕ) : List ℕ :=
  List.replicate l 0 ++ [t] ++ List.replicate s (q - 1)

private lemma greedy_length (q l t s : ℕ) : (greedy q l t s).length = l + 1 + s := by
  simp [greedy]; omega

private lemma greedy_succ (q l t s : ℕ) : greedy q l t (s + 1) = greedy q l t s ++ [q - 1] := by
  simp only [greedy, List.replicate_succ', List.append_assoc]

private lemma greedy_complement {q t : ℕ} (hq : 1 < q) (ht : t < q - 1) (l s : ℕ) :
    Nat.ofDigits q (greedy q l t s) + (q - t) * q ^ l = q ^ (l + 1 + s) := by
  induction s with
  | zero =>
    simp only [greedy, List.replicate_zero, List.append_nil, Nat.ofDigits_append,
      Nat.ofDigits_replicate_zero, List.length_replicate, Nat.ofDigits_singleton,
      zero_add, add_zero,
      pow_succ]
    rw [mul_comm (q-t), ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  | succ s ih =>
    rw [greedy_succ, Nat.ofDigits_append, Nat.ofDigits_singleton, greedy_length,
      show l + 1 + (s + 1) = (l + 1 + s) + 1 by omega, pow_succ q (l+1+s)]
    have h := Nat.mul_add (q ^ (l + 1 + s)) (q - 1) 1
    rw [Nat.sub_add_cancel (by omega), Nat.mul_one] at h
    omega

private lemma split_last {L : List ℕ} {n : ℕ} (h : L.length = n + 1) :
    ∃ (lo : List ℕ) (d : ℕ), L = lo ++ [d] ∧ lo.length = n := by
  have hne : L ≠ [] := by rintro rfl; simp at h
  refine ⟨L.dropLast, L.getLast hne, (List.dropLast_append_getLast hne).symm, ?_⟩
  simp [h]

private lemma smaller_top_digit {q d h : ℕ} (hq : 1 < q) (hd : d < h) {lo : List ℕ}
    (hlo : ∀ v ∈ lo, v < q) : Nat.ofDigits q (lo ++ [d]) < q ^ lo.length * h := by
  have hu := Nat.ofDigits_lt_base_pow_length hq hlo
  have hm := Nat.mul_le_mul_left (q ^ lo.length) hd
  rw [Nat.mul_succ] at hm
  rw [Nat.ofDigits_append, Nat.ofDigits_singleton]
  omega

private lemma greedy_upper {q t : ℕ} (hq : 1 < q) (l s : ℕ) (L : List ℕ)
    (hL : L.length = l + 1 + s) (hb : ∀ d ∈ L, d < q) (hw : L.sum ≤ s * (q - 1) + t) :
    Nat.ofDigits q L ≤ Nat.ofDigits q (greedy q l t s) := by
  induction s generalizing L with
  | zero =>
    obtain ⟨lo, d, rfl, hl⟩ := split_last hL
    simp only [List.sum_append, List.sum_singleton, Nat.zero_mul, zero_add] at hw
    simp only [greedy, List.replicate_zero, List.append_nil, Nat.ofDigits_append,
      Nat.ofDigits_replicate_zero, Nat.ofDigits_singleton, List.length_replicate, zero_add]
    by_cases h : d < t
    · have := smaller_top_digit hq h (lo := lo) (fun v hv ↦ hb v (List.mem_append_left _ hv))
      simpa [Nat.ofDigits_append, hl] using this.le
    · have h₀ : lo.sum = 0 := by omega
      have he : lo = List.replicate l 0 :=
        List.eq_replicate_iff.mpr ⟨hl, List.sum_eq_zero_iff.mp h₀⟩
      simp [he, show d = t by omega]
  | succ s ih =>
    obtain ⟨lo, d, rfl, hl⟩ := split_last hL
    have hlo : ∀ v ∈ lo, v < q := fun v hv ↦ hb v (List.mem_append_left _ hv)
    have hd : d < q := hb d (by simp)
    rw [greedy_succ, Nat.ofDigits_append (l1 := greedy ..), Nat.ofDigits_singleton, greedy_length]
    by_cases h : d < q-1
    · have hlt := smaller_top_digit hq h hlo
      rw [hl] at hlt
      exact hlt.le.trans (Nat.le_add_left _ _)
    · have he : d = q - 1 := by omega
      simp only [List.sum_append, List.sum_singleton, he, Nat.succ_mul] at hw
      have hi := ih lo hl hlo (by omega)
      rw [Nat.ofDigits_append, Nat.ofDigits_singleton, he, hl]
      exact Nat.add_le_add_right hi _

/-- **Largest exponent with a digit budget.** Choose integers $q\ge2$, $m,s,t\ge0$ with $t<q-1$
and $r=s(q-1)+t<m(q-1)$. Put $L=\max\{m-s-1,0\}$ and $B=\max\{q^m-(q-t)q^L,0\}$. Among the
natural numbers below $q^m$ whose base-$q$ digit sum is at most $r$, the greatest is $B$. Its
$m$ padded digits in increasing place order consist of $L$ zeros, the digit $t$, and $s$
copies of $q-1$; their sum is $r$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.10(4), pp. 285–286. This states the
exponent optimization used for its degree bound. -/
theorem greatest_exponent_of_digitSum_le {q m s t : ℕ} (hq : 1 < q) (ht : t < q - 1)
    (hr : s * (q - 1) + t < m * (q - 1)) :
    let r := s * (q - 1) + t
    let l := m - s - 1
    let B := q ^ m - (q - t) * q ^ l
    IsGreatest {e : ℕ | e < q ^ m ∧ (q.digits e).sum ≤ r} B ∧ (q.digits B).sum = r ∧
      Nat.digitsAppend q m B = List.replicate l 0 ++ [t] ++ List.replicate s (q-1) := by
  intro r l B
  have hs : s < m := Nat.lt_of_mul_lt_mul_right (by omega : s*(q-1) < m*(q-1))
  have hm : l + 1 + s = m := by dsimp [l]; omega
  let G := greedy q l t s
  have hG : ∀ v ∈ G, v < q := by
    intro v hv
    simp only [G, greedy, List.mem_append, List.mem_singleton, List.mem_replicate] at hv
    rcases hv with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
  have hval : Nat.ofDigits q G = B := Nat.eq_sub_of_add_eq (hm ▸ greedy_complement hq ht l s)
  have hsmall : Nat.ofDigits q G < q ^ m := by
    simpa [G, greedy_length, hm] using Nat.ofDigits_lt_base_pow_length hq hG
  have hweight : (q.digits (Nat.ofDigits q G)).sum = r := by
    rw [Nat.sum_digits_ofDigits_eq_sum hq (l := G.length) ⟨rfl, hG⟩]
    simp [G, greedy, r, add_comm]
  have hpadded : Nat.digitsAppend q m (Nat.ofDigits q G) = G :=
    (Nat.setInvOn_digitsAppend_ofDigits hq m).1 ⟨(greedy_length ..).trans hm, hG⟩
  refine ⟨⟨⟨hval ▸ hsmall, hval ▸ hweight.le⟩, fun e he ↦ ?_⟩, hval ▸ hweight, hval ▸ hpadded⟩
  have hlen := Nat.length_digitsAppend hq m he.1
  have hsum := Nat.digitsAppend_sum_eq_digits_sum q m e
  have hu := greedy_upper hq l s (Nat.digitsAppend q m e) (hlen.trans hm.symm)
    (fun d hd ↦ Nat.lt_of_mem_digitsAppend hq m d hd) (hsum.le.trans he.2)
  have hback := (Nat.setInvOn_digitsAppend_ofDigits hq m).2 he.1
  exact hback ▸ hu.trans_eq hval

/-- **Ordinary degree from an exponent digit bound.** For a polynomial $P$ over a semiring and
integers $q\ge2$, $m,s,t\ge0$, let $r=s(q-1)+t<m(q-1)$ with $t<q-1$. Suppose the natural
degree of $P$ is below $q^m$ and every exponent with nonzero coefficient has base-$q$ digit
sum at most $r$. Then its natural degree, which is zero for the zero polynomial, is at most
$\max\{q^m-(q-t)q^{\max\{m-s-1,0\}},0\}$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.10(4), pp. 285–286. Only exponent support
is used, so a finite-field coefficient hypothesis is unnecessary. -/
theorem natDegree_le_of_support_digitSum_le {R : Type*} [Semiring R] {q m s t : ℕ} (p : R[X])
    (hq : 1 < q) (ht : t < q - 1) (hr : s * (q - 1) + t < m * (q - 1))
    (hp : p.natDegree < q ^ m)
    (hw : ∀ e ∈ p.support, (q.digits e).sum ≤ s * (q - 1) + t) :
    p.natDegree ≤ q^m - (q-t)*q^(m-s-1) := by
  by_cases h : p = 0
  · simp [h]
  · exact (greatest_exponent_of_digitSum_le hq ht hr).1.2
      ⟨hp, hw _ (natDegree_mem_support_of_ne_zero h)⟩

end Polynomial
