/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

private lemma ballot_poly {p q : ℕ} (hq : 1 ≤ q) (hlt : q < p) :
    (p - 1 - q) * p + (p - (q - 1)) * q = (p - q) * (p + q - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, p = q + (d + 1) := ⟨p - q - 1, by omega⟩
  have e1 : q + (d + 1) - 1 - q = d := by omega
  have e2 : q + (d + 1) - (q - 1) = d + 2 := by omega
  have e3 : q + (d + 1) - q = d + 1 := by omega
  have e4 : q + (d + 1) + q - 1 = 2 * q + d := by omega
  rw [e1, e2, e3, e4]
  ring

private lemma ballot_arith {p q F1 F2 : ℕ} (hq : 1 ≤ q) (hlt : q < p) :
    let S := p + q - 1
    let C1 := S.choose q
    let _C2 := S.choose (q - 1)
    let C := (p + q).choose q
    F1 * S = (p - 1 - q) * C1 →
    F2 * S = (p - (q - 1)) * (S.choose (q - 1)) →
    (F1 + F2) * (p + q) = (p - q) * C := by
  intro S C1 _C2 C h1 h2
  have hpq : p + q = S + 1 := by omega
  have hqsucc : (q - 1).succ = q := by omega
  have hSsucc : S.succ = S + 1 := rfl
  have hP : C = S.choose (q - 1) + C1 := by
    simp only [C, C1]
    conv_lhs => rw [hpq]
    have h := Nat.choose_succ_succ S (q - 1)
    rw [hSsucc, hqsucc] at h
    have h2 : S.choose (q - 1).succ = S.choose q := by rw [hqsucc]
    omega
  have hR1 : C1 * (p + q) = C * p := by
    simp only [C, C1]
    have h := Nat.choose_mul_succ_eq S q
    rw [← hpq] at h
    have hPq : p + q - q = p := by omega
    rw [hPq] at h
    exact h
  have hR2 : S.choose (q - 1) * (p + q) = C * q := by
    simp only [C]
    have h := Nat.add_one_mul_choose_eq S (q - 1)
    have hq' : q - 1 + 1 = q := by omega
    rw [hq'] at h
    have hpq2 : S + 1 = p + q := by omega
    rw [hpq2] at h
    linear_combination h
  have hpoly := ballot_poly hq hlt
  have hC2 : _C2 = S.choose (q - 1) := rfl
  have hcomb : ((F1 + F2) * (p + q)) * S = ((p - q) * C) * S := by
    have e1 : (F1 + F2) * (p + q) * S = (F1 * S) * (p + q) + (F2 * S) * (p + q) := by ring
    rw [e1, h1, h2]
    have e2 : (p - 1 - q) * C1 * (p + q) + (p - (q - 1)) * S.choose (q - 1) * (p + q)
        = (p - 1 - q) * (C * p) + (p - (q - 1)) * (C * q) := by
      rw [← hR1, ← hR2]; ring
    rw [e2]
    have e3 : (p - 1 - q) * (C * p) + (p - (q - 1)) * (C * q)
        = C * ((p - 1 - q) * p + (p - (q - 1)) * q) := by ring
    rw [e3, hpoly]
    ring
  exact Nat.mul_right_cancel (by omega : 0 < S) hcomb

private lemma ballot_false_card {n p : ℕ} {σ : Fin n → Bool}
    (hcount : (Finset.univ.filter (fun i : Fin n => σ i = true)).card = p) :
    (Finset.univ.filter (fun i : Fin n => σ i = false)).card = n - p := by
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => σ i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hadd
  rw [hcount] at hadd
  have heq : (Finset.univ.filter (fun i : Fin n => ¬ σ i = true))
      = Finset.univ.filter (fun i : Fin n => σ i = false) := by
    apply Finset.filter_congr
    intro i _
    simp
  rw [heq] at hadd
  omega

/-- If every index of `Fin n` is `≤ k` and `σ` takes the value `true` exactly `p` times,
then the prefix up to `k` contains `p` entries equal to `true` and `n - p` equal to
`false`. -/
private lemma prefix_counts_of_forall_le {n p : ℕ} (σ : Fin n → Bool) (k : Fin n)
    (hk : ∀ i : Fin n, i ≤ k)
    (hcount : (Finset.univ.filter (fun i : Fin n => σ i = true)).card = p) :
    (Finset.univ.filter (fun i : Fin n => i ≤ k ∧ σ i = true)).card = p ∧
    (Finset.univ.filter (fun i : Fin n => i ≤ k ∧ σ i = false)).card = n - p := by
  have hfilter : ∀ c : Bool, Finset.univ.filter (fun i : Fin n => i ≤ k ∧ σ i = c)
      = Finset.univ.filter (fun i : Fin n => σ i = c) := by
    intro c
    apply Finset.filter_congr
    intro i _
    simp [hk i]
  rw [hfilter, hfilter]
  exact ⟨hcount, ballot_false_card hcount⟩

-- Sequences of n votes with exactly p votes for A and a strict lead at every nonempty prefix.
private def favourableBallots (n p : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun σ =>
    (Finset.univ.filter fun i => σ i = true).card = p ∧
    ∀ k, (Finset.univ.filter fun i => i ≤ k ∧ σ i = true).card >
      (Finset.univ.filter fun i => i ≤ k ∧ σ i = false).card

private lemma ballot_eq_zero_of_le {p q : ℕ} (hle : p ≤ q) (hpos : 0 < p + q) :
    (favourableBallots (p + q) p).card = 0 := by
  unfold favourableBallots
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨hcount, hballot⟩ := hσ
  have hne : (Finset.univ : Finset (Fin (p + q))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩
  set kmax := Finset.univ.max' hne with hkmax
  have hle_max : ∀ i : Fin (p + q), i ≤ kmax :=
    fun i => Finset.le_max' _ _ (Finset.mem_univ i)
  obtain ⟨hT, hF⟩ := prefix_counts_of_forall_le σ kmax hle_max hcount
  have hlt := hballot kmax
  rw [hT, hF] at hlt
  omega

private lemma ballot_one_of_zero (p : ℕ) : (favourableBallots p p).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun _ => true, ?_⟩
  ext σ
  simp only [favourableBallots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hcount, _⟩
    have hall : (Finset.univ.filter fun i => σ i = true).card =
        (Finset.univ : Finset (Fin p)).card := by simpa using hcount
    exact funext fun i => Finset.card_filter_eq_iff.mp hall i (Finset.mem_univ i)
  · rintro rfl
    simp [Finset.filter_ge_eq_Iic, Fin.card_Iic]

/-- `Fin.castSucc` maps the indices `i ≤ j` of `Fin m` with `τ i = c` onto the indices
`i ≤ j.castSucc` of `Fin (m + 1)` with `Fin.snoc τ b i = c`, for any appended value `b`. -/
private lemma snoc_iic {m : ℕ} (τ : Fin m → Bool) (b c : Bool) (j : Fin m) :
    Finset.image Fin.castSucc (Finset.univ.filter (fun i : Fin m => i ≤ j ∧ τ i = c))
    = Finset.univ.filter (fun i : Fin (m + 1) =>
      i ≤ j.castSucc ∧ Fin.snoc (α := fun _ => Bool) τ b i = c) := by
  rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.filter_ge_eq_Iic,
    Finset.filter_ge_eq_Iic, ← Fin.finsetImage_castSucc_Iic j, Finset.filter_image]
  simp [Fin.snoc_castSucc]

private lemma snoc_total_true {m : ℕ} (τ : Fin m → Bool) (b : Bool) :
    (Finset.univ.filter fun i => Fin.snoc (α := fun _ => Bool) τ b i = true).card =
      (Finset.univ.filter fun i => τ i = true).card + b.toNat := by
  rw [Fin.univ_castSuccEmb, Finset.filter_cons, Fin.snoc_last]
  cases b <;> simp [Finset.filter_map, Function.comp_def]

-- Appending a vote preserves every earlier prefix. The strict majority in the new
-- total is exactly what is needed for the one remaining prefix.
private lemma mem_favourable_snoc {m p : ℕ} (τ : Fin m → Bool) (b : Bool)
    (hlt : m + 1 - (p + b.toNat) < p + b.toNat) :
    Fin.snoc (α := fun _ => Bool) τ b ∈ favourableBallots (m + 1) (p + b.toNat) ↔
      τ ∈ favourableBallots m p := by
  simp only [favourableBallots, Finset.mem_filter, Finset.mem_univ, true_and, snoc_total_true,
    Nat.add_right_cancel_iff, Fin.forall_fin_succ', ← snoc_iic,
    Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
  refine and_congr_right fun hc => ?_
  have hcount := (snoc_total_true τ b).trans (congrArg (· + b.toNat) hc)
  obtain ⟨hT, hF⟩ := prefix_counts_of_forall_le _ (Fin.last m) Fin.le_last hcount
  rw [hT, hF, and_iff_left hlt]

private lemma card_favourable_last {m p : ℕ} (b : Bool)
    (hlt : m + 1 - (p + b.toNat) < p + b.toNat) :
    ((favourableBallots (m + 1) (p + b.toNat)).filter fun σ => σ (Fin.last m) = b).card =
      (favourableBallots m p).card := by
  symm
  apply Finset.card_bij (fun τ _ => Fin.snoc (α := fun _ => Bool) τ b)
  · intro τ hτ
    exact Finset.mem_filter.mpr ⟨(mem_favourable_snoc τ b hlt).mpr hτ, Fin.snoc_last _ _⟩
  · exact fun _ _ _ _ h => Fin.snoc_left_injective (α := fun _ => Bool) b h
  · intro σ hσ
    obtain ⟨hmem, hlast⟩ := Finset.mem_filter.mp hσ
    have hs : Fin.snoc (α := fun _ => Bool) (Fin.init σ) b = σ := by
      rw [← hlast, Fin.snoc_init_self]
    refine ⟨Fin.init σ, (mem_favourable_snoc _ b hlt).mp ?_, hs⟩
    rwa [hs]

private lemma ballot_recurrence {p q : ℕ} (hlt : q + 1 < p + 1) :
    (favourableBallots ((p + 1) + (q + 1)) (p + 1)).card =
      (favourableBallots (p + (q + 1)) p).card +
      (favourableBallots (p + 1 + q) (p + 1)).card := by
  rw [show p + (q + 1) = p + 1 + q by omega]
  refine (Finset.card_filter_add_card_filter_not (s := favourableBallots (p + 1 + q + 1) (p + 1))
    (fun σ => σ (Fin.last _) = true)).symm.trans ?_
  simp only [Bool.not_eq_true]
  congr 1
  · exact card_favourable_last (p := p) true (by rw [Bool.toNat_true]; omega)
  · exact card_favourable_last (p := p + 1) false (by rw [Bool.toNat_false]; omega)

private lemma ballot_all : ∀ n p q : ℕ, p + q = n →
    (favourableBallots (p + q) p).card * (p + q) = (p - q) * (p + q).choose q := by
  intro n
  induction n with
  | zero =>
    intro p q h
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp
    subst hq
    simp
  | succ n ih =>
    intro p q h
    by_cases hle : p ≤ q
    · rw [ballot_eq_zero_of_le hle (by omega), Nat.sub_eq_zero_of_le hle, Nat.zero_mul,
        Nat.zero_mul]
    · have hlt : q < p := lt_of_not_ge hle
      by_cases hq0 : q = 0
      · subst hq0
        rw [Nat.add_zero, ballot_one_of_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.one_mul,
          Nat.mul_one]
      · have hq1 : 1 ≤ q := by omega
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [ballot_recurrence hlt]
        apply ballot_arith hq1 hlt
        · rw [show p' + 1 + (q' + 1) - 1 = p' + (q' + 1) by omega, Nat.add_sub_cancel]
          exact ih p' (q' + 1) (by omega)
        · rw [show p' + 1 + (q' + 1) - 1 = p' + 1 + q' by omega, Nat.add_sub_cancel]
          exact ih (p' + 1) q' (by omega)

/-- **Bertrand's ballot theorem.** Let $p$ and $q$ be natural numbers with $1 \le q < p$. Call a
sequence of $p + q$ votes, each for A or for B, favourable if it contains exactly $p$ votes for A
and, for every $k$ with $1 \le k \le p + q$, strictly more of its first $k$ votes are for A than
for B. Then the number of favourable sequences, multiplied by $p + q$, equals
$(p - q)\binom{p+q}{q}$.

Equivalently, when the $p + q$ votes are counted in uniformly random order, the probability that
A is strictly ahead of B throughout the count is $\frac{p-q}{p+q}$, since there are
$\binom{p+q}{q}$ sequences with exactly $p$ votes for A.

Proves `Wanted` entry `bertrand_ballot`.

Source: *Bertrand's ballot theorem*, Wikipedia,
https://en.wikipedia.org/wiki/Bertrand%27s_ballot_theorem.
-/
theorem bertrand_ballot : ∀ (p q : ℕ), 1 ≤ q → q < p →
  (Finset.univ.filter (fun σ : Fin (p + q) → Bool =>
    (Finset.univ.filter (fun i : Fin (p + q) => σ i = true)).card = p ∧
    ∀ k : Fin (p + q),
      (Finset.univ.filter (fun i : Fin (p + q) => i ≤ k ∧ σ i = true)).card >
      (Finset.univ.filter (fun i : Fin (p + q) => i ≤ k ∧ σ i = false)).card)).card
  * (p + q) = (p - q) * (p + q).choose q := by
  intro p q hq hlt
  exact ballot_all (p + q) p q rfl

end MetaMathlibExt
