/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Schroder
public import MathlibExt.Combinatorics.Enumerative.MotzkinNumber
public import MathlibExt.Combinatorics.Enumerative.ZagierNumber
public import MathlibExt.NumberTheory.ArithmeticFunction.BinomialPowerRealizability
public import MathlibExt.NumberTheory.ArithmeticFunction.MoebiusGeometricGrowth
public import MathlibExt.NumberTheory.DoldPrimePowerCongruences
public import MathlibExt.NumberTheory.HelouTerjanianLargePrime
public import MathlibExt.NumberTheory.HelouTerjanianThree
public import MathlibExt.NumberTheory.HelouTerjanianTwo
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.RealizableCombinatorialSequencesNotIsAlmostRealizableSeqCatalanMotzkinSchroder

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Even-binomial-type sums are Dold realizable

This module proves `MetaMathlibExt.doldRealizable_evenBinomialTypeSum`: for $r \ge 1$ and
$t + u \ge 1$, the sequence
$T(n) = \sum_{k} \binom{n}{2k}^r \binom{n+k}{k}^s \binom{2k}{k}^t \binom{2(n-k)}{n-k}^u$
is Dold realizable.

The Dold congruences are reduced to the prime-power congruences
$T(p M) \equiv T(M) \pmod{p^m}$ whenever $p^m \mid p M$. Terms with $p \nmid k$ vanish modulo
$p^m$ because $N \mid 2k \binom{N}{2k}$, and terms with $k = p j$ are compared factor by factor
via the congruence $\binom{n}{\lambda p} \equiv \binom{n/p}{\lambda}$. Non-negativity of the
Möbius transform follows from geometric growth when $u \ge 1$, and from the bound
$T(n) \ge \lfloor n/2 \rfloor \, T(\lfloor n/2 \rfloor)$ when $t \ge 1$.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset

private def term (r s t u n k : ℕ) : ℕ :=
  n.choose (2 * k) ^ r * (n + k).choose k ^ s * (2 * k).choose k ^ t *
    (2 * (n - k)).choose (n - k) ^ u

private def total (r s t u n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), term r s t u n k

private def transform (r s t u n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (total r s t u (n / d) : ℤ)

private theorem total_one (r s t u : ℕ) (hr : 1 ≤ r) :
    total r s t u 1 = 2 ^ u := by
  have hr0 : r ≠ 0 := by omega
  simp [total, term, Finset.sum_range_succ, hr0]

private theorem transform_one (r s t u : ℕ) (hr : 1 ≤ r) :
    transform r s t u 1 = (2 : ℤ) ^ u := by
  simp [transform, total_one r s t u hr]

private theorem central_double (a : ℕ) :
    2 * (2 * a).choose a ≤ (2 * (a + 1)).choose (a + 1) := by
  have h1 : (2 * a).choose a ≤ (2 * a + 1).choose a := Nat.choose_le_succ _ _
  have h2 : (2 * a).choose a ≤ (2 * a + 1).choose (a + 1) := by
    rw [Nat.choose_succ_succ']
    omega
  rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, Nat.choose_succ_succ']
  omega

private theorem pow_double (a b u : ℕ) (hu : 1 ≤ u) (h : 2 * a ≤ b) :
    2 * a ^ u ≤ b ^ u := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have hab : a ≤ b := by omega
  calc
    2 * a ^ (v + 1) = (2 * a) * a ^ v := by rw [pow_succ]; ring
    _ ≤ b * b ^ v := Nat.mul_le_mul h (Nat.pow_le_pow_left hab v)
    _ = b ^ (v + 1) := (pow_succ' b v).symm

private theorem term_double_of_u_pos (r s t u n k : ℕ) (hu : 1 ≤ u) (hk : k ≤ n) :
    2 * term r s t u n k ≤ term r s t u (n + 1) k := by
  have h1 : n.choose (2 * k) ^ r ≤ (n + 1).choose (2 * k) ^ r :=
    Nat.pow_le_pow_left (Nat.choose_le_succ _ _) r
  have h2 : (n + k).choose k ^ s ≤ (n + 1 + k).choose k ^ s :=
    Nat.pow_le_pow_left (Nat.choose_le_choose k (by omega)) s
  have h3 : 2 * (2 * (n - k)).choose (n - k) ^ u ≤
      (2 * (n + 1 - k)).choose (n + 1 - k) ^ u := by
    rw [show n + 1 - k = (n - k) + 1 by omega]
    exact pow_double _ _ u hu (central_double _)
  have h12 := Nat.mul_le_mul h1 h2
  have h123 := Nat.mul_le_mul_right ((2 * k).choose k ^ t) h12
  have h1234 := Nat.mul_le_mul h123 h3
  simpa only [term, mul_left_comm, mul_assoc, mul_comm] using h1234

private theorem total_double_of_u_pos (r s t u n : ℕ) (hu : 1 ≤ u) :
    2 * total r s t u n ≤ total r s t u (n + 1) := by
  unfold total
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), term r s t u (n + 1) k := by
      apply Finset.sum_le_sum
      intro k hk
      exact term_double_of_u_pos r s t u n k hu (by simpa using hk)
    _ ≤ ∑ k ∈ Finset.range (n + 1 + 1), term r s t u (n + 1) k := by
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private theorem transform_nonneg_of_u_pos (r s t u : ℕ) (hu : 1 ≤ u) (n : ℕ)
    (hn : 0 < n) : 0 ≤ transform r s t u n := by
  have h := moebius_conv_nonneg_of_geometric_growth
    (fun n => (total r s t u n : ℝ)) (fun _ _ => Nat.cast_nonneg _) 2 (by norm_num)
    (fun n _ => by exact_mod_cast total_double_of_u_pos r s t u n hu) n hn
  have hreindex : (∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : ℝ) * (total r s t u d : ℝ)) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * (total r s t u (n / d) : ℝ) := by
    exact (Nat.sum_divisorsAntidiagonal' (fun d e =>
      (ArithmeticFunction.moebius d : ℝ) * (total r s t u e : ℝ))).symm.trans
        (Nat.sum_divisorsAntidiagonal (fun d e =>
          (ArithmeticFunction.moebius d : ℝ) * (total r s t u e : ℝ)))
  rw [hreindex] at h
  exact_mod_cast h

private theorem total_monotone (r s t u : ℕ) : Monotone (total r s t u) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold total
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), term r s t u (n + 1) k := by
      apply Finset.sum_le_sum
      intro k _
      have h1 := Nat.pow_le_pow_left (Nat.choose_le_succ n (2 * k)) r
      have h2 := Nat.pow_le_pow_left (Nat.choose_le_choose k
        (show n + k ≤ n + 1 + k by omega)) s
      have h4 : (2 * (n - k)).choose (n - k) ≤
          (2 * (n + 1 - k)).choose (n + 1 - k) := by
        simpa only [Nat.centralBinom_eq_two_mul_choose] using
          Nat.centralBinom_strictMono.monotone (show n - k ≤ n + 1 - k by omega)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2))
        (Nat.pow_le_pow_left h4 u)
    _ ≤ ∑ k ∈ Finset.range (n + 1 + 1), term r s t u (n + 1) k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private theorem transform_eq (r s t u n : ℕ) (hn : 0 < n) :
    transform r s t u n = ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : ℤ) * (total r s t u d : ℤ) := by
  rw [transform, ← Nat.sum_div_divisors n
    (fun d => (ArithmeticFunction.moebius (n / d) : ℤ) * (total r s t u d : ℤ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne']

/-- The index times a binomial coefficient is divisible by the top argument:
$N \mid k\binom{N}{k}$ for all natural numbers $N,k$. -/
theorem dvd_mul_choose (N k : ℕ) : N ∣ k * N.choose k := by
  rcases N with _ | n
  · rcases k with _ | k <;> simp
  · rcases k with _ | k
    · simp
    · exact ⟨n.choose k, by rw [Nat.add_one_mul_choose_eq]; ring⟩

private theorem pow_sub_dvd {p m e w A : ℕ} (hp : p.Prime) (hw : ¬p ∣ w)
    (h : p ^ m ∣ p ^ e * w * A) : p ^ (m - e) ∣ A := by
  by_cases hme : m ≤ e
  · rw [Nat.sub_eq_zero_of_le hme, pow_zero]
    exact one_dvd A
  · have h' : p ^ e * p ^ (m - e) ∣ p ^ e * (w * A) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega), ← mul_assoc]
      exact h
    have h'' := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) h'
    exact (((Nat.Prime.coprime_iff_not_dvd hp).mpr hw).pow_left (m - e)).dvd_of_dvd_mul_left h''

/-- For a prime $p$, $n' > 0$ and $l \ne n'$, scaling both arguments of $\binom{n'}{l}$
by $p$ preserves it modulo $p^e$ if $p^e$ divides $pn'$ or if $l \le n'$ and $p^e$ divides
$p(n'-l)$. -/
theorem choose_mul_modEq {p n' l e : ℕ} (hp : p.Prime) (hn : 0 < n') (hl : l ≠ n')
    (he : p ^ e ∣ p * n' ∨ (l ≤ n' ∧ p ^ e ∣ p * (n' - l))) :
    ((p * n').choose (p * l) : ℤ) ≡ (n'.choose l : ℤ) [ZMOD (p : ℤ) ^ e] := by
  have hp0 := hp.pos
  have h := choose_mul_prime_modEq_choose_div (p * n') p l hp (dvd_mul_right p n')
    (Nat.mul_pos hp0 hn) (fun h => hl (Nat.eq_of_mul_eq_mul_left hp0 (by linarith)))
  rw [Nat.mul_div_cancel_left n' hp0, mul_comm l p] at h
  refine h.of_dvd (pow_dvd_pow _ ?_)
  rcases he with he | ⟨hle, he⟩
  · refine le_max_of_le_left ?_
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.mul_pos hp0 hn).ne').mp he
  · refine le_max_of_le_right ?_
    have hne : p * (n' - l) ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
    have hcast : ((p * n' : ℕ) : ℤ) - (l : ℤ) * (p : ℤ) = ((p * (n' - l) : ℕ) : ℤ) := by
      push_cast [hle]
      ring
    rw [hcast, padicValInt.of_nat]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hne).mp he

private theorem combine {P A A' B B' C C' D D' : ℤ} {r s t u m K L : ℕ} (hr : 1 ≤ r)
    (hKL : m ≤ K + L) (hA : A ≡ A' [ZMOD P ^ m]) (hB : B ≡ B' [ZMOD P ^ m])
    (hC : C ≡ C' [ZMOD P ^ L]) (hD : D ≡ D' [ZMOD P ^ L]) (hK : P ^ K ∣ A) :
    A ^ r * B ^ s * C ^ t * D ^ u ≡ A' ^ r * B' ^ s * C' ^ t * D' ^ u [ZMOD P ^ m] := by
  have h1 : P ^ L ∣ C' ^ t * D' ^ u - C ^ t * D ^ u := ((hC.pow t).mul (hD.pow u)).dvd
  have h2 : P ^ K ∣ A ^ r := dvd_pow hK (by omega)
  have h3 : P ^ m ∣ A ^ r * B ^ s * C' ^ t * D' ^ u - A ^ r * B ^ s * C ^ t * D ^ u := by
    have h4 : P ^ (K + L) ∣ A ^ r * B ^ s * (C' ^ t * D' ^ u - C ^ t * D ^ u) := by
      rw [pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_left h2 _) h1
    exact (pow_dvd_pow P hKL).trans (by convert h4 using 1; ring)
  exact (Int.modEq_iff_dvd.mpr h3).trans
    ((((hA.pow r).mul (hB.pow s)).mul_right _).mul_right _)

private theorem term_modEq (r s t u p m M j : ℕ) (hr : 1 ≤ r) (hp : p.Prime) (hM : 0 < M)
    (hN : p ^ m ∣ p * M) (hj : j ≤ M) :
    (term r s t u (p * M) (p * j) : ℤ) ≡ term r s t u M j [ZMOD (p : ℤ) ^ m] := by
  have hp0 := hp.pos
  have hA : ((p * M).choose (2 * (p * j)) : ℤ) ≡ (M.choose (2 * j) : ℤ)
      [ZMOD (p : ℤ) ^ m] := by
    rw [show 2 * (p * j) = p * (2 * j) by ring]
    by_cases h : 2 * j = M
    · unfold Int.ModEq
      rw [h, Nat.choose_self, Nat.choose_self]
    · exact choose_mul_modEq hp hM h (Or.inl hN)
  have hB : ((p * M + p * j).choose (p * j) : ℤ) ≡ ((M + j).choose j : ℤ)
      [ZMOD (p : ℤ) ^ m] := by
    rw [← mul_add]
    exact choose_mul_modEq hp (by omega) (by omega)
      (Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel]⟩)
  have hC : ∀ L, p ^ L ∣ p * (2 * j) →
      ((2 * (p * j)).choose (p * j) : ℤ) ≡ ((2 * j).choose j : ℤ) [ZMOD (p : ℤ) ^ L] := by
    intro L h
    rw [show 2 * (p * j) = p * (2 * j) by ring]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · unfold Int.ModEq
      simp
    · exact choose_mul_modEq hp (by omega) (by omega) (Or.inl h)
  have hD : ∀ L, p ^ L ∣ p * M → p ^ L ∣ p * (2 * j) →
      ((2 * (p * M - p * j)).choose (p * M - p * j) : ℤ) ≡
        ((2 * (M - j)).choose (M - j) : ℤ) [ZMOD (p : ℤ) ^ L] := by
    intro L h1 h2
    rw [← Nat.mul_sub, show 2 * (p * (M - j)) = p * (2 * (M - j)) by ring]
    by_cases hjM : j = M
    · subst hjM
      unfold Int.ModEq
      simp
    · refine choose_mul_modEq hp (by omega) (by omega) (Or.inl ?_)
      have hsum : p * (2 * j) + p * (2 * (M - j)) = 2 * (p * M) := by
        rw [← mul_add, show 2 * j + 2 * (M - j) = 2 * M by omega]
        ring
      exact (Nat.dvd_add_right h2).mp (hsum ▸ dvd_mul_of_dvd_right h1 2)
  obtain ⟨K, L, hKL, hL1, hL2, hK⟩ : ∃ K L : ℕ, m ≤ K + L ∧ p ^ L ∣ p * M ∧
      p ^ L ∣ p * (2 * j) ∧ p ^ K ∣ (p * M).choose (2 * (p * j)) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨0, m, by omega, hN, by simp, by simp⟩
    · obtain ⟨e, w, hw, hwe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := 2 * (p * j))
        (Nat.mul_pos two_pos (Nat.mul_pos hp0 hj0)).ne' p hp.ne_one
      refine ⟨m - e, min m e, by omega, (pow_dvd_pow p (min_le_left _ _)).trans hN,
        (pow_dvd_pow p (min_le_right _ _)).trans ?_, pow_sub_dvd hp hw ?_⟩
      · rw [show p * (2 * j) = 2 * (p * j) by ring, hwe]
        exact dvd_mul_right _ _
      · rw [← hwe]
        exact hN.trans (dvd_mul_choose _ _)
  have hKz : (p : ℤ) ^ K ∣ ((p * M).choose (2 * (p * j)) : ℤ) := by exact_mod_cast hK
  simp only [term, Nat.cast_mul, Nat.cast_pow]
  exact combine hr hKL hA hB (hC L hL2) (hD L hL1 hL2) hKz

private theorem term_dvd_of_not_dvd (r s t u p m N k : ℕ) (hr : 1 ≤ r) (htu : 1 ≤ t + u)
    (hp : p.Prime) (hm : 1 ≤ m) (hN : p ^ m ∣ N) (hk : ¬p ∣ k) :
    p ^ m ∣ term r s t u N k := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk (dvd_zero p)
  have hdiv : p ^ m ∣ 2 * k * N.choose (2 * k) := hN.trans (dvd_mul_choose N (2 * k))
  by_cases hNk : N < 2 * k
  · rw [term, Nat.choose_eq_zero_of_lt hNk, zero_pow (by omega : r ≠ 0)]
    simp
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : 2 ^ m' ∣ k * N.choose (2 * k) := by
      rw [pow_succ', mul_assoc] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left two_pos hdiv
    have h2 : 2 ^ m' ∣ N.choose (2 * k) :=
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk).pow_left m').dvd_of_dvd_mul_left h1
    have h3 : 2 ^ m' ∣ N.choose (2 * k) ^ r := dvd_pow h2 (by omega)
    rcases Nat.eq_zero_or_pos t with ht | ht
    · have h4 : 2 ∣ (2 * (N - k)).choose (N - k) ^ u := by
        refine dvd_pow ?_ (by omega)
        rw [← Nat.centralBinom_eq_two_mul_choose]
        exact Nat.two_dvd_centralBinom_of_one_le (by omega)
      rw [term, pow_succ]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) h4
    · have h4 : 2 ∣ (2 * k).choose k ^ t := by
        refine dvd_pow ?_ ht.ne'
        rw [← Nat.centralBinom_eq_two_mul_choose]
        exact Nat.two_dvd_centralBinom_of_one_le (by omega)
      rw [term, pow_succ]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left h3 _) h4) _
  · have hcop : Nat.Coprime (p ^ m) (2 * k) := by
      refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_)
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact hk h
    have h := hcop.dvd_of_dvd_mul_left hdiv
    rw [term]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow h (by omega)) _) _) _

private theorem total_congr (r s t u p m M : ℕ) (hr : 1 ≤ r) (htu : 1 ≤ t + u)
    (hp : p.Prime) (hm : 1 ≤ m) (hM : 0 < M) (hN : p ^ m ∣ p * M) :
    (p : ℤ) ^ m ∣ (total r s t u M : ℤ) - total r s t u (p * M) := by
  have hp0 := hp.pos
  have hsub : (range (M + 1)).image (p * ·) ⊆ range (p * M + 1) := by
    intro x hx
    simp only [mem_image, mem_range] at hx ⊢
    obtain ⟨j, hj, rfl⟩ := hx
    have := Nat.mul_le_mul_left p (show j ≤ M by omega)
    omega
  rw [total, total, ← Finset.sum_sdiff hsub,
    Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
  simp only [Nat.cast_add, Nat.cast_sum]
  rw [show ∀ a b c : ℤ, a - (b + c) = (a - c) - b from fun a b c => by ring,
    ← Finset.sum_sub_distrib]
  apply dvd_sub
  · refine Finset.dvd_sum fun j hj => ?_
    exact (term_modEq r s t u p m M j hr hp hM hN (by simpa [Nat.lt_succ_iff] using hj)).dvd
  · refine Finset.dvd_sum fun k hk => ?_
    rw [mem_sdiff, mem_range, mem_image] at hk
    have hpk : ¬p ∣ k := by
      rintro ⟨j, rfl⟩
      refine hk.2 ⟨j, mem_range.mpr ?_, rfl⟩
      have := Nat.le_of_mul_le_mul_left (show p * j ≤ p * M by omega) hp0
      omega
    exact_mod_cast term_dvd_of_not_dvd r s t u p m (p * M) k hr htu hp hm hN hpk

private theorem transform_dvd (r s t u : ℕ) (hr : 1 ≤ r) (htu : 1 ≤ t + u) (n : ℕ)
    (hn : 0 < n) : (n : ℤ) ∣ transform r s t u n := by
  rw [transform_eq r s t u n hn]
  refine (prime_power_congruence_iff_dold (fun n => (total r s t u n : ℤ))).mp ?_ n hn
  intro a m p ha hm hp
  have hM : 0 < a * p ^ (m - 1) := Nat.mul_pos ha (pow_pos hp.pos _)
  have heq : p * (a * p ^ (m - 1)) = a * p ^ m := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  have h := total_congr r s t u p m (a * p ^ (m - 1)) hr htu hp hm hM
    (by rw [heq]; exact dvd_mul_left _ _)
  rw [heq] at h
  exact Int.modEq_iff_dvd.mpr h

private theorem choose_two_mul_ge (m k : ℕ) :
    m.choose (2 * k) * m.choose 2 ≤ (2 * m).choose (2 * (k + 1)) := by
  rw [two_mul m, Nat.add_choose_eq]
  have hmem : (2 * k, 2) ∈ antidiagonal (2 * (k + 1)) := mem_antidiagonal.mpr (by ring)
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => m.choose ij.1 * m.choose ij.2)
    (fun _ _ => Nat.zero_le _) hmem

private theorem le_self_pow_nat (y r : ℕ) (hr : r ≠ 0) : y ≤ y ^ r := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact Nat.zero_le _
  · exact le_self_pow hy hr

private theorem term_shift_ge (r s t u m k : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (hk : k ≤ m) :
    2 * m.choose 2 * term r s t u m k ≤ term r s t u (2 * m) (k + 1) := by
  have h1 : m.choose (2 * k) ^ r * m.choose 2 ≤ (2 * m).choose (2 * (k + 1)) ^ r :=
    calc m.choose (2 * k) ^ r * m.choose 2 ≤ m.choose (2 * k) ^ r * m.choose 2 ^ r :=
          Nat.mul_le_mul_left _ (le_self_pow_nat _ r (by omega))
      _ = (m.choose (2 * k) * m.choose 2) ^ r := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left (choose_two_mul_ge m k) r
  have h2 : (m + k).choose k ^ s ≤ (2 * m + (k + 1)).choose (k + 1) ^ s := by
    apply Nat.pow_le_pow_left
    calc (m + k).choose k ≤ (m + k + 1).choose (k + 1) := by
          rw [Nat.choose_succ_succ']
          omega
      _ ≤ _ := Nat.choose_le_choose _ (by omega)
  have h3 : 2 * (2 * k).choose k ^ t ≤ (2 * (k + 1)).choose (k + 1) ^ t :=
    pow_double _ _ t ht (central_double k)
  have h4 : (2 * (m - k)).choose (m - k) ^ u ≤
      (2 * (2 * m - (k + 1))).choose (2 * m - (k + 1)) ^ u := by
    apply Nat.pow_le_pow_left
    simpa only [Nat.centralBinom_eq_two_mul_choose] using
      Nat.centralBinom_strictMono.monotone (show m - k ≤ 2 * m - (k + 1) by omega)
  calc 2 * m.choose 2 * term r s t u m k
      = m.choose (2 * k) ^ r * m.choose 2 * (m + k).choose k ^ s *
          (2 * (2 * k).choose k ^ t) * (2 * (m - k)).choose (m - k) ^ u := by
        unfold term
        ring
    _ ≤ _ := by
        unfold term
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

private theorem total_shift_ge (r s t u m : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 1 ≤ m) :
    2 * m.choose 2 * total r s t u m ≤ total r s t u (2 * m) := by
  unfold total
  rw [Finset.mul_sum, Finset.sum_range_succ' _ (2 * m)]
  calc ∑ k ∈ range (m + 1), 2 * m.choose 2 * term r s t u m k
      ≤ ∑ k ∈ range (m + 1), term r s t u (2 * m) (k + 1) :=
        Finset.sum_le_sum fun k hk =>
          term_shift_ge r s t u m k hr ht (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ ≤ ∑ k ∈ range (2 * m), term r s t u (2 * m) (k + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ ≤ _ := Nat.le_add_right _ _

private theorem le_two_mul_choose_two (m : ℕ) (hm : 2 ≤ m) : m ≤ 2 * m.choose 2 := by
  have h : m.choose 2 = (m - 1).choose 1 + (m - 1).choose 2 := by
    have h' := Nat.choose_succ_succ' (m - 1) 1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h'
  rw [Nat.choose_one_right] at h
  omega

private theorem total_half_ge (r s t u m n : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hmn : 2 * m ≤ n) : m * total r s t u m ≤ total r s t u n := by
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · obtain rfl : m = 1 := by omega
    rw [one_mul]
    exact total_monotone r s t u (by omega)
  · calc m * total r s t u m ≤ 2 * m.choose 2 * total r s t u m :=
          Nat.mul_le_mul_right _ (le_two_mul_choose_two m hge)
      _ ≤ total r s t u (2 * m) := total_shift_ge r s t u m hr ht hm
      _ ≤ total r s t u n := total_monotone r s t u hmn

private theorem le_half_of_mem_properDivisors {n d : ℕ} (hd : d ∈ n.properDivisors) :
    d ≤ n / 2 := by
  obtain ⟨⟨c, rfl⟩, hlt⟩ := Nat.mem_properDivisors.mp hd
  rw [Nat.le_div_iff_mul_le two_pos]
  rcases c with _ | _ | c
  · simp at hlt
  · simp at hlt
  · exact Nat.mul_le_mul_left d (by omega)

private theorem card_properDivisors_le (n : ℕ) : n.properDivisors.card ≤ n / 2 := by
  have hsub : n.properDivisors ⊆ Finset.Icc 1 (n / 2) := by
    intro d hd
    have hd' := Nat.mem_properDivisors.mp hd
    refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ?_, le_half_of_mem_properDivisors hd⟩
    rintro rfl
    rw [zero_dvd_iff] at hd'
    omega
  simpa using Finset.card_le_card hsub

private theorem transform_nonneg_of_t_pos (r s t u n : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hn : 2 ≤ n) : 0 ≤ transform r s t u n := by
  rw [transform_eq r s t u n (by omega), ← Nat.cons_self_properDivisors (by omega : n ≠ 0),
    Finset.sum_cons, Nat.div_self (by omega), ArithmeticFunction.moebius_apply_one, one_mul]
  have hbound : ∀ d ∈ n.properDivisors, -(total r s t u (n / 2) : ℤ) ≤
      (ArithmeticFunction.moebius (n / d) : ℤ) * (total r s t u d : ℤ) := by
    intro d hd
    have hT : (total r s t u d : ℤ) ≤ total r s t u (n / 2) := by
      exact_mod_cast total_monotone r s t u (le_half_of_mem_properDivisors hd)
    have hμ := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n / d))
    have h0 : (0 : ℤ) ≤ total r s t u d := by positivity
    nlinarith [hμ.1, hμ.2]
  have hsum := Finset.sum_le_sum hbound
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (n.properDivisors.card : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := by
    exact_mod_cast card_properDivisors_le n
  have hhalf : ((n / 2 : ℕ) : ℤ) * total r s t u (n / 2) ≤ total r s t u n := by
    exact_mod_cast total_half_ge r s t u (n / 2) n hr ht (by omega) (by omega)
  have h0 : (0 : ℤ) ≤ total r s t u (n / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hcard h0]

end Helpers

/-- **Even-binomial-type sums are Dold realizable.** Let $r \ge 1$, $s$, $t$ and $u$ be natural
numbers with $t + u \ge 1$, and let

$$T(n) = \sum_{k=0}^{n} \binom{n}{2k}^r \binom{n+k}{k}^s \binom{2k}{k}^t \binom{2(n-k)}{n-k}^u.$$

Then the integer sequence $(T(n))_{n \ge 0}$ is Dold realizable.

The hypothesis $t + u \ge 1$ is added to the source: for $t = u = 0$ the Möbius transform at
$n = 2$ is $T(2) - T(1) = 3^s$, which is odd, so the sequence is not Dold realizable.

Source: Geng-Rui Zhang, *Realizability of Some Combinatorial Sequences*, Journal of Integer
Sequences 27 (2024), Article 24.3.3, Theorem 18 (`jis-2024-24.3.3-thm-18`). -/
public theorem doldRealizable_evenBinomialTypeSum (r s t u : ℕ) (hr : 1 ≤ r)
    (htu : 1 ≤ t + u) :
    doldRealizable fun n => ((∑ k ∈ Finset.range (n + 1),
      n.choose (2 * k) ^ r * (n + k).choose k ^ s * (2 * k).choose k ^ t *
        (2 * (n - k)).choose (n - k) ^ u : ℕ) : ℤ)
    := by
  intro n hn
  change (n : ℤ) ∣ transform r s t u n ∧ 0 ≤ transform r s t u n
  refine ⟨transform_dvd r s t u hr htu n hn, ?_⟩
  by_cases hu : 1 ≤ u
  · exact transform_nonneg_of_u_pos r s t u hu n hn
  by_cases h1 : n = 1
  · subst n
    rw [transform_one r s t u hr]
    positivity
  exact transform_nonneg_of_t_pos r s t u n hr (by omega) (by omega)

end

end MetaMathlibExt
