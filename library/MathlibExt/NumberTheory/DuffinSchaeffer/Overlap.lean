/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.ApproxSet
public import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Pairs
import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Pollington–Vaughan overlap estimate

`overlapEstimate` proves `OverlapEstimate`, a corrected form of Lemma 5.3 of D. Koukoulopoulos
and J. Maynard (*On the Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), 251–307), with the
indicator $2M(q, r) \ge \gcd(q, r)$, due to
A. D. Pollington and R. C. Vaughan (*The $k$-dimensional Duffin and Schaeffer conjecture*,
Mathematika 37 (1990), 190–200, pp. 195–196). The measure of $\mathcal{A}_q \cap \mathcal{A}_r$
is at most twice the smaller radius times the number of close pairs of centres
(`volume_approxSet_inter_le`); that number vanishes when $2M(q, r) < \gcd(q, r)$
(`card_close_pairs_eq_empty`) and is otherwise bounded by `card_close_pairs_le`. Since
$\min(\psi(q)/q, \psi(r)/r) \cdot M(q, r) = \psi(q)\psi(r)$ and
$\lambda(\mathcal{A}_q) = 2\psi(q) \prod_{p \mid q} (1 - 1/p)$, this gives the estimate.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Finset MeasureTheory

private theorem toReal_volume_approxSet {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) {q : ℕ}
    (hq : 0 < q) :
    (volume (approxSet ψ q)).toReal = 2 * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) * ψ q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : 0 ≤ 2 * (Nat.totient q : ℝ) * ψ q / q := by
    have := (hψ q).1
    positivity
  rw [volume_approxSet hψ hq, ENNReal.toReal_ofReal h0, cast_totient_eq_mul_prod]
  field_simp

private theorem coreQuot_eq (q r : ℕ) (hq : 0 < q) :
    coreQuot q r = q / Nat.gcd q r * (r / Nat.gcd q r) := by
  rw [coreQuot]
  set g := Nat.gcd q r
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hq
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left q r
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right q r
  have e1 : q / g = a := by rw [ha, Nat.mul_div_cancel_left _ hg]
  have e2 : r / g = b := by rw [hb, Nat.mul_div_cancel_left _ hg]
  rw [e1, e2]
  have hq' : q = g * a := ha
  have hr' : r = g * b := hb
  refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
  calc q * r = (g * a) * (g * b) := by rw [← hq', ← hr']
    _ = a * b * g ^ 2 := by ring

/-- **The Pollington–Vaughan overlap estimate** (a corrected form of D. Koukoulopoulos and
J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), Lemma 5.3, with the
indicator $2M(q, r) \ge \gcd(q, r)$; A. D. Pollington and
R. C. Vaughan, Mathematika 37 (1990), pp. 195–196). There is an absolute constant $K$ such that
for every $\psi : \mathbb{N} \to [0, 1/2]$ and all distinct positive integers $q, r$,
$$\lambda(\mathcal{A}_q \cap \mathcal{A}_r) \le K \lambda(\mathcal{A}_q) \lambda(\mathcal{A}_r)
\left(1 + \mathbf{1}_{2M(q,r) \ge \gcd(q,r)} P(q, r)\right),$$
where $M(q, r) = \max(r\psi(q), q\psi(r))$ and $P(q, r) = \prod (1 + 1/p)$ over the primes
$p \mid qr/\gcd(q,r)^2$ with $p > M(q, r)/\gcd(q, r)$. -/
theorem overlapEstimate : OverlapEstimate := by
  obtain ⟨C, hC, hcount⟩ := card_close_pairs_le
  refine ⟨C / 2, fun ψ hψ q r hq hr hqr ↦ ?_⟩
  have hψ0 : ∀ q, 0 ≤ ψ q := fun q ↦ (hψ q).1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set M := overlapM ψ q r with hMdef
  set δq := ψ q / q with hδq
  set δr := ψ r / r with hδr
  have hδq0 : 0 ≤ δq := div_nonneg (hψ0 q) hqR.le
  have hδr0 : 0 ≤ δr := div_nonneg (hψ0 r) hrR.le
  set Pq := ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))
  set Pr := ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))
  have hmem : ∀ n : ℕ, ∀ p ∈ n.primeFactors, 0 ≤ (1 - 1 / (p : ℝ)) := fun n p hp ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hPq : 0 ≤ Pq := prod_nonneg (hmem q)
  have hPr : 0 ≤ Pr := prod_nonneg (hmem r)
  have hP0 : 0 ≤ pvProduct ψ q r := prod_nonneg fun p _ ↦ by positivity
  rw [toReal_volume_approxSet hψ hq, toReal_volume_approxSet hψ hr]
  have hmeas := volume_approxSet_inter_le ψ hψ0 q r
  set close' := (approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
    |(ab.1 : ℝ) / q - ab.2 / r| ≤ ψ q / q + ψ r / r)
  set closeM := (approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
    |(ab.1 : ℝ) * r - ab.2 * q| ≤ 2 * M)
  have hsub : close' ⊆ closeM := by
    intro ab hab
    obtain ⟨hm, h⟩ := mem_filter.mp hab
    refine mem_filter.mpr ⟨hm, ?_⟩
    have e : (ab.1 : ℝ) * r - ab.2 * q = (q * r) * ((ab.1 : ℝ) / q - ab.2 / r) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc (q : ℝ) * r * |(ab.1 : ℝ) / q - ab.2 / r| ≤ q * r * (ψ q / q + ψ r / r) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = r * ψ q + q * ψ r := by field_simp
      _ ≤ 2 * M := by
          have h1 : (r : ℝ) * ψ q ≤ M := le_max_left _ _
          have h2 : (q : ℝ) * ψ r ≤ M := le_max_right _ _
          linarith
  have hcard : (volume (approxSet ψ q ∩ approxSet ψ r)).toReal ≤
      2 * min δq δr * closeM.card := by
    refine hmeas.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast card_le_card hsub
  have hM : M = q * r * max δq δr := by
    rw [hMdef, overlapM, mul_max_of_nonneg _ _ (by positivity), hδq, hδr]
    congr 1 <;> field_simp
  by_cases hgM : (Nat.gcd q r : ℝ) ≤ 2 * M
  · rw [ite_eq_left hgM]
    have hc := hcount q r hq hr hqr M hgM
    rw [← coreQuot_eq q r hq] at hc
    calc (volume (approxSet ψ q ∩ approxSet ψ r)).toReal ≤ 2 * min δq δr * closeM.card := hcard
      _ ≤ 2 * min δq δr * (C * M * Pq * Pr * pvProduct ψ q r) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = C / 2 * (2 * Pq * ψ q) * (2 * Pr * ψ r) * pvProduct ψ q r := by
          rw [hM]
          have hmm : min δq δr * max δq δr = δq * δr := min_mul_max δq δr
          have e : 2 * min δq δr * (C * (q * r * max δq δr) * Pq * Pr * pvProduct ψ q r) =
              2 * C * (q * r) * (min δq δr * max δq δr) * Pq * Pr * pvProduct ψ q r := by ring
          rw [e, hmm, hδq, hδr]
          field_simp
      _ ≤ C / 2 * (2 * Pq * ψ q) * (2 * Pr * ψ r) * (1 + pvProduct ψ q r) := by
          have : 0 ≤ C / 2 * (2 * Pq * ψ q) * (2 * Pr * ψ r) := by
            have := hψ0 q; have := hψ0 r; positivity
          nlinarith
  · rw [ite_eq_right hgM, add_zero, mul_one]
    have hempty := card_close_pairs_eq_empty hq hqr (M := M) (not_le.mp hgM)
    have hzero : closeM.card = 0 := by rw [card_eq_zero]; exact hempty
    rw [hzero, Nat.cast_zero, mul_zero] at hcard
    refine hcard.trans ?_
    have := hψ0 q; have := hψ0 r
    positivity

end MathlibExt.NumberTheory.DuffinSchaeffer
