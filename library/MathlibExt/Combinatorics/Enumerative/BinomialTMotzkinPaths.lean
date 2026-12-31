/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import MathlibExt.RingTheory.PowerSeries.LagrangeSolutionCoefficients

@[expose] public section

section
open scoped BigOperators
namespace MetaMathlibExt
private abbrev binomialTMotzkinStep (t : ℕ) := Σ k : Fin (t + 1), Fin (Nat.choose t k)
private abbrev binomialTMotzkinHeight (t : ℕ) : binomialTMotzkinStep t → ℤ :=
  fun s => 1 - (s.1 : ℤ)
private noncomputable def binomialTMotzkinCount (t n : ℕ) (h : ℤ) : ℕ :=
  Fintype.card {p : Fin n → binomialTMotzkinStep t //
    (∀ m : Fin (n + 1),
      0 ≤ ∑ i : Fin n, if i.1 < m.1 then binomialTMotzkinHeight t (p i) else 0) ∧
    ∑ i : Fin n, binomialTMotzkinHeight t (p i) = h}

private theorem binomialTMotzkinCount_zero (t : ℕ) (h : ℤ) :
    binomialTMotzkinCount t 0 h = if h = 0 then 1 else 0 := by
  unfold binomialTMotzkinCount
  by_cases hh : h = 0
  · subst hh; simp
  · simp [hh, eq_comm]

private theorem binomialTMotzkinCount_of_neg (t n : ℕ) (h : ℤ) (hh : h < 0) :
    binomialTMotzkinCount t n h = 0 := by
  unfold binomialTMotzkinCount
  rw [Fintype.card_eq_zero_iff]
  constructor
  rintro ⟨p, hpref, htot⟩
  have hlast := hpref (Fin.last n)
  have heq : (∑ i : Fin n, if i.1 < (Fin.last n).1 then binomialTMotzkinHeight t (p i) else 0)
      = ∑ i : Fin n, binomialTMotzkinHeight t (p i) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.1 < (Fin.last n).1 := by
      rw [Fin.val_last]; exact i.isLt
    rw [ite_eq_left hi]
  rw [heq, htot] at hlast
  omega

private theorem snoc_total (t n : ℕ) (q : Fin n → binomialTMotzkinStep t)
    (s : binomialTMotzkinStep t) :
    ∑ i : Fin (n + 1), binomialTMotzkinHeight t
        (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i)
      = (∑ i : Fin n, binomialTMotzkinHeight t (q i)) + binomialTMotzkinHeight t s := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem snoc_prefix_castSucc (t n : ℕ) (q : Fin n → binomialTMotzkinStep t)
    (s : binomialTMotzkinStep t) (m' : Fin (n + 1)) :
    (∑ i : Fin (n + 1), if i.1 < (Fin.castSucc m').1
      then binomialTMotzkinHeight t (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) else 0)
      = ∑ i : Fin n, if i.1 < m'.1 then binomialTMotzkinHeight t (q i) else 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last]
  have hle : m'.val ≤ n := Nat.le_of_lt_succ m'.isLt
  rw [ite_eq_right (by omega)]
  simp

private theorem snoc_prefix_last (t n : ℕ) (q : Fin n → binomialTMotzkinStep t)
    (s : binomialTMotzkinStep t) :
    (∑ i : Fin (n + 1), if i.1 < (Fin.last (n + 1)).1
      then binomialTMotzkinHeight t (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) else 0)
      = ∑ i : Fin (n + 1), binomialTMotzkinHeight t
          (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) := by
  rw [Fin.val_last]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.1 < n + 1 := i.isLt
  rw [ite_eq_left hi]

private theorem snoc_pred_iff (t n : ℕ) (h : ℤ) (hh : 0 ≤ h)
    (q : Fin n → binomialTMotzkinStep t) (s : binomialTMotzkinStep t) :
    ((∀ m : Fin (n + 1 + 1),
        0 ≤ ∑ i : Fin (n + 1), if i.1 < m.1
          then binomialTMotzkinHeight t (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) else
              0)
      ∧ ∑ i : Fin (n + 1), binomialTMotzkinHeight t
          (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) = h)
    ↔ ((∀ m' : Fin (n + 1),
        0 ≤ ∑ i : Fin n, if i.1 < m'.1 then binomialTMotzkinHeight t (q i) else 0)
      ∧ ∑ i : Fin n, binomialTMotzkinHeight t (q i) = h - binomialTMotzkinHeight t s) := by
  rw [Fin.forall_fin_succ']
  constructor
  · rintro ⟨⟨hpref, hlast⟩, htot⟩
    rw [snoc_total] at htot
    refine ⟨?_, by omega⟩
    intro m'
    have h2 := hpref m'
    rwa [snoc_prefix_castSucc] at h2
  · rintro ⟨hpref, htot⟩
    have htot' : ∑ i : Fin (n + 1),
        binomialTMotzkinHeight t (Fin.snoc (α := fun _ => binomialTMotzkinStep t) q s i) = h := by
      rw [snoc_total]
      omega
    refine ⟨⟨?_, ?_⟩, htot'⟩
    · intro m'
      have h2 := hpref m'
      rwa [snoc_prefix_castSucc]
    · rw [snoc_prefix_last, htot']
      exact hh

private theorem binomialTMotzkinCount_succ (t n : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    binomialTMotzkinCount t (n + 1) h
      = ∑ s : binomialTMotzkinStep t, binomialTMotzkinCount t n
          (h - binomialTMotzkinHeight t s) := by
  unfold binomialTMotzkinCount
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr <| ((Fin.snocEquiv fun _ => binomialTMotzkinStep t).subtypeEquiv
    fun y => (snoc_pred_iff t n h hh y.2 y.1).symm).symm.trans
      (Equiv.subtypeProdEquivSigmaSubtype _)

private theorem binomialTMotzkinStep_sum (t : ℕ) (f : ℤ → ℕ) :
    ∑ s : binomialTMotzkinStep t, f (binomialTMotzkinHeight t s)
      = ∑ k ∈ Finset.range (t + 1), Nat.choose t k * f (1 - (k : ℤ)) := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range fun k => Nat.choose t k * f (1 - (k : ℤ))]
  simp [binomialTMotzkinHeight]

private theorem powerSeries_coeff_mul_congr_of_coeff_eq {R : Type*} [CommSemiring R]
    (U V W : PowerSeries R) (N : ℕ) (h : ∀ m ≤ N, U.coeff m = V.coeff m) :
    (W * U).coeff N = (W * V).coeff N := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hj : p.2 ≤ N := by omega
  rw [h p.2 hj]

private theorem binomialTMotzkin_pow_coeff_shift_a (Q : PowerSeries ℚ) (t n : ℕ) :
    ((1 + PowerSeries.X * Q) ^ t).coeff (n + 1)
      = ∑ k ∈ Finset.range t, (Nat.choose t (k + 1) : ℚ) * (PowerSeries.X ^ k * Q ^ (k + 1)).coeff
          n := by
  have hcomm : (1 + PowerSeries.X * Q : PowerSeries ℚ) = PowerSeries.X * Q + 1 := by ring
  rw [hcomm, add_pow, map_sum, Finset.sum_range_succ']
  have hzero : ((PowerSeries.X * Q) ^ 0 * 1 ^ (t - 0) * Nat.cast (Nat.choose t 0)).coeff (n + 1) =
      0 := by
    simp
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have heq : (PowerSeries.X * Q : PowerSeries ℚ) ^ (k + 1) * 1 ^ (t - (k + 1)) * Nat.cast
      (Nat.choose t (k + 1))
      = Nat.cast (Nat.choose t (k + 1)) * (PowerSeries.X * (PowerSeries.X ^ k * Q ^ (k + 1))) := by
    ring
  rw [heq, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_succ_X_mul]

private theorem binomialTMotzkin_pow_coeff_shift_b (Q : PowerSeries ℚ) (t n h : ℕ) (hh : 1 ≤ h) :
    (PowerSeries.X ^ h * Q ^ h * (1 + PowerSeries.X * Q) ^ t).coeff (n + 1)
      = ∑ k ∈ Finset.range (t + 1), (Nat.choose t k : ℚ) *
          (PowerSeries.X ^ (h - 1 + k) * Q ^ (h + k)).coeff n := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcomm : (1 + PowerSeries.X * Q : PowerSeries ℚ) = PowerSeries.X * Q + 1 := by ring
  rw [hcomm, add_pow, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have heq : (PowerSeries.X : PowerSeries ℚ) ^ (h' + 1) * Q ^ (h' + 1) *
      ((PowerSeries.X * Q) ^ k * 1 ^ (t - k) * Nat.cast (Nat.choose t k))
      = Nat.cast (Nat.choose t k) * (PowerSeries.X *
          (PowerSeries.X ^ (h' + k) * Q ^ (h' + 1 + k))) := by
    ring
  rw [heq, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_succ_X_mul]

private theorem binomialTMotzkinCount_succ_height (t n h : ℕ) :
    binomialTMotzkinCount t (n + 1) h
      = ∑ k ∈ Finset.range (t + 1),
        Nat.choose t k * binomialTMotzkinCount t n ((h : ℤ) + (k : ℤ) - 1) := by
  rw [binomialTMotzkinCount_succ t n _ (Nat.cast_nonneg _),
    binomialTMotzkinStep_sum t fun x => binomialTMotzkinCount t n ((h : ℤ) - x)]
  simp only [sub_sub_eq_add_sub]

private theorem binomialTMotzkinCount_succ_zero (t n : ℕ) :
    binomialTMotzkinCount t (n + 1) 0
      = ∑ k ∈ Finset.range t,
        Nat.choose t (k + 1) * binomialTMotzkinCount t n k := by
  have hmain := binomialTMotzkinCount_succ_height t n 0
  rw [Finset.sum_range_succ', binomialTMotzkinCount_of_neg t n _ (by simp), mul_zero,
    add_zero] at hmain
  simpa [← add_assoc] using hmain

private noncomputable abbrev binomialTMotzkinPS (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ((((binomialTMotzkinCount t n 0 : ℕ))) : ℚ))

private theorem binomialTMotzkinPS_coeff (t n : ℕ) :
    (binomialTMotzkinPS t).coeff n = ((((binomialTMotzkinCount t n 0 : ℕ))) : ℚ) := by
  unfold binomialTMotzkinPS
  rw [PowerSeries.coeff_mk]

private theorem binomialTMotzkin_fixedPoint (t : ℕ) :
    binomialTMotzkinPS t = (1 + PowerSeries.X * binomialTMotzkinPS t) ^ t := by
  have key : ∀ n : ℕ,
      (∀ m, m ≤ n → (binomialTMotzkinPS t).coeff m
        = ((1 + PowerSeries.X * binomialTMotzkinPS t) ^ t).coeff m)
      ∧ (∀ h : ℕ, ((((binomialTMotzkinCount t n ((((h : ℕ))) : ℤ) : ℕ))) : ℚ)
        = (PowerSeries.X ^ h * binomialTMotzkinPS t ^ (h + 1)).coeff n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun m hm => ?_, fun h => ?_⟩
      · obtain rfl := Nat.le_zero.mp hm
        simp [binomialTMotzkinCount_zero]
      · cases h with
        | zero => simp
        | succ m =>
          simp [binomialTMotzkinCount_zero, PowerSeries.coeff_X_pow_mul', Nat.cast_add_one_ne_zero]
    | succ n ih =>
      have ihC : ∀ m, m ≤ n + 1 → (binomialTMotzkinPS t).coeff m
          = ((1 + PowerSeries.X * binomialTMotzkinPS t) ^ t).coeff m := by
        intro m hm
        obtain hm | rfl := Nat.le_succ_iff.mp hm
        · exact ih.1 m hm
        · rw [binomialTMotzkinPS_coeff, binomialTMotzkinCount_succ_zero,
            binomialTMotzkin_pow_coeff_shift_a, Nat.cast_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [Nat.cast_mul, ih.2 k]
      refine ⟨ihC, fun h => ?_⟩
      cases h with
      | zero => simp
      | succ m =>
        rw [pow_succ _ (m + 1), ← mul_assoc,
          powerSeries_coeff_mul_congr_of_coeff_eq _ _ _ (n + 1) ihC,
          binomialTMotzkin_pow_coeff_shift_b _ t n (m + 1) (by omega),
          binomialTMotzkinCount_succ_height, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.cast_mul, show ((m + 1 : ℕ) : ℤ) + k - 1 = (m + k : ℕ) by omega, ih.2,
          Nat.add_sub_cancel, Nat.add_right_comm]
  exact PowerSeries.ext fun n => (key n).1 n le_rfl

/-- Over a commutative ring, for a natural number `t`, two power series `A` and `B` satisfying
`A = X * (1 + A) ^ t` and `B = X * (1 + B) ^ t` are equal. -/
private theorem eq_of_eq_X_mul_one_add_pow {R : Type*} [CommRing R] (t : ℕ) {A B : PowerSeries R}
    (hA : A = PowerSeries.X * (1 + A) ^ t) (hB : B = PowerSeries.X * (1 + B) ^ t) : A = B := by
  have hdvd : ∀ n : ℕ, PowerSeries.X ^ n ∣ A - B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_sub_add_left_eq_sub A B 1] at ih
      rw [hA, hB, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ (ih.trans (sub_dvd_pow_sub_pow _ _ t))
  exact PowerSeries.ext fun n => sub_eq_zero.mp <| by
    simpa using PowerSeries.X_pow_dvd_iff.mp (hdvd (n + 1)) n n.lt_succ_self

private theorem binomialTMotzkin_catalanGF_eq (t : ℕ) (ht : 1 ≤ t) :
    PowerSeries.mk (fun n => ((((Nat.choose (t * n) n : ℕ))) : ℚ) / (((((t - 1) * n + 1 : ℕ))) : ℚ))
      = 1 + PowerSeries.X * binomialTMotzkinPS t := by
  have hf : PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries ℚ) ^ t) ≠ 0 := by simp
  obtain ⟨h0, hY⟩ := PowerSeries.lagrangeSolution_spec _ hf
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  rw [PowerSeries.subst_pow hs, PowerSeries.subst_add hs, PowerSeries.subst_X hs,
    ← PowerSeries.coe_substAlgHom hs, map_one] at hY
  rw [eq_of_eq_X_mul_one_add_pow t
    (congrArg (PowerSeries.X * ·) (binomialTMotzkin_fixedPoint t)) hY]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  ext n
  cases n with
  | zero => simp [h0]
  | succ n =>
    have hcoeff := PowerSeries.factorial_coeff_lagrangeSolution _ hf n
    have hchoose := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq ((s + 1) * (n + 1)) n)
    have hpow : PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℚ) ^ ((s + 1) * (n + 1)))
        = (Nat.choose ((s + 1) * (n + 1)) n : ℚ) := by
      simp [← Polynomial.coeff_one_add_X_pow, ← Polynomial.coeff_coe]
    rw [← pow_mul, hpow, Nat.factorial_succ] at hcoeff
    rw [show (s + 1) * (n + 1) - n = s * (n + 1) + 1 by rw [Nat.succ_mul]; omega] at hchoose
    simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, Nat.add_sub_cancel,
      n.succ_ne_zero, ite_false, zero_add]
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero) ?_
    rw [Nat.factorial_succ]
    push_cast at hcoeff hchoose ⊢
    linear_combination (n.factorial : ℚ) * hchoose - ((s : ℚ) * (n + 1) + 1) * hcoeff

/--
**Generating function of binomial Motzkin paths.** Let $t \ge 1$. A binomial $[t]$-Motzkin step
is one of $\binom{t}{k}$ differently colored steps that change the height by $1 - k$, for some
$k \in \{0, 1, \dots, t\}$. For $n \ge 0$ let $M_n$ be the number of sequences of $n$ such steps
for which, starting from height $0$, the height after the first $m$ steps is nonnegative for
every $0 \le m \le n$ and the height after all $n$ steps is $0$. Then, as formal power series
over $\mathbb{Q}$,

$$\sum_{n \ge 0} M_n z^n = C_t(z)^t, \qquad
C_t(z) = \sum_{n \ge 0} \frac{1}{(t-1)n + 1} \binom{tn}{n} z^n.$$

Proves `Wanted` entry `binomial_tMotzkin_generatingFunction`.

Source: Naiomi T. Cameron and Jillian E. McLeod, "Returns and Hills on
Generalized Dyck Paths," Journal of Integer Sequences 19 (2016), Article
16.6.1, Theorem (binomial `[t]`-Motzkin generating function), lines 987–989,
https://cs.uwaterloo.ca/journals/JIS/VOL19/McLeod/mcleod3.tex
-/
theorem binomial_tMotzkin_generatingFunction
    (t : ℕ) (ht : 1 ≤ t) :
    let Step := Σ k : Fin (t + 1), Fin (Nat.choose t k)
    let heightChange : Step → ℤ := fun s => 1 - (s.1 : ℤ)
    let pathCount : ℕ → ℕ := fun n =>
      Fintype.card {p : Fin n → Step //
        (∀ m : Fin (n + 1),
          0 ≤ ∑ i : Fin n, if i.1 < m.1 then heightChange (p i) else 0) ∧
        ∑ i : Fin n, heightChange (p i) = 0}
    let catalanGF : PowerSeries ℚ := PowerSeries.mk fun n =>
      (Nat.choose (t * n) n : ℚ) / (((t - 1) * n + 1 : ℕ) : ℚ)
    PowerSeries.mk (fun n => (pathCount n : ℚ)) = catalanGF ^ t := by
  intro Step heightChange pathCount catalanGF
  have hPS : PowerSeries.mk (fun n => (((pathCount n : ℕ)) : ℚ))
      = binomialTMotzkinPS t := rfl
  have hCG : catalanGF
      = PowerSeries.mk (fun n => ((((Nat.choose (t * n) n : ℕ))) : ℚ)
        / (((((t - 1) * n + 1 : ℕ))) : ℚ)) := rfl
  rw [hPS, hCG, binomialTMotzkin_catalanGF_eq t ht]
  exact binomialTMotzkin_fixedPoint t

end MetaMathlibExt
end
