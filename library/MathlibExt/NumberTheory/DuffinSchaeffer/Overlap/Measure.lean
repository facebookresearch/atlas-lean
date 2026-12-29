/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The overlap $\mathcal{A}_q \cap \mathcal{A}_r$ as a count of close pairs

`volume_approxSet_inter_le` bounds $\lambda(\mathcal{A}_q \cap \mathcal{A}_r)$ by twice the
smaller radius $\min(\psi(q)/q, \psi(r)/r)$ times the number of pairs of centres $a/q$, $b/r$ at
distance at most $\psi(q)/q + \psi(r)/r$. This is the first step of the overlap estimate of
A. D. Pollington and R. C. Vaughan (Mathematika 37 (1990), 190–200).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open MeasureTheory Set

/-- **Numerators of the intervals of $\mathcal{A}_q$.** The natural numbers $0 \le a \le q$ with
$\gcd(a, q) = 1$. The set `approxSet ψ q` is $[0, 1]$ intersected with the union of the closed
intervals of radius $\psi(q)/q$ about $a/q$ for these $a$. -/
def approxNumerators (q : ℕ) : Finset ℕ :=
  (Finset.range (q + 1)).filter (fun a ↦ Nat.Coprime a q)

private theorem volume_closedBall_inter_closedBall_le (x y a b : ℝ) :
    volume (Metric.closedBall x a ∩ Metric.closedBall y b) ≤
      if |x - y| ≤ a + b then ENNReal.ofReal (2 * min a b) else 0 := by
  split_ifs with h
  · rcases le_total a b with hab | hab
    · rw [min_eq_left hab, ← Real.volume_closedBall]
      exact measure_mono inter_subset_left
    · rw [min_eq_right hab, ← Real.volume_closedBall]
      exact measure_mono inter_subset_right
  · have : Metric.closedBall x a ∩ Metric.closedBall y b = ∅ := by
      ext z
      simp only [mem_inter_iff, Metric.mem_closedBall, Real.dist_eq, mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2
      apply h
      calc |x - y| = |(z - y) - (z - x)| := by ring_nf
        _ ≤ |z - y| + |z - x| := abs_sub _ _
        _ ≤ a + b := by linarith
    rw [this, measure_empty]

/-- **Overlap of $\mathcal{A}_q$ and $\mathcal{A}_r$ by pair counting.** If $\psi \ge 0$, then
$\lambda(\mathcal{A}_q \cap \mathcal{A}_r) \le 2 \min(\psi(q)/q, \psi(r)/r) \cdot N$, where $N$ is
the number of pairs $(a, b)$ of numerators of $\mathcal{A}_q$ and $\mathcal{A}_r$
(`approxNumerators`) with $|a/q - b/r| \le \psi(q)/q + \psi(r)/r$: two intervals of radii
$\psi(q)/q$ and $\psi(r)/r$ meet in a set of measure at most twice the smaller radius, and only
if their centres are that close (A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin
and Schaeffer conjecture*, Mathematika 37 (1990), 190–200, p. 195). -/
theorem volume_approxSet_inter_le (ψ : ℕ → ℝ) (hψ : ∀ q, 0 ≤ ψ q) (q r : ℕ) :
    (volume (approxSet ψ q ∩ approxSet ψ r)).toReal ≤
      2 * min (ψ q / q) (ψ r / r) *
        ((approxNumerators q ×ˢ approxNumerators r).filter (fun ab : ℕ × ℕ ↦
          |(ab.1 : ℝ) / q - ab.2 / r| ≤ ψ q / q + ψ r / r)).card := by
  set δq := ψ q / q
  set δr := ψ r / r
  have hδq : 0 ≤ δq := div_nonneg (hψ q) (Nat.cast_nonneg q)
  have hδr : 0 ≤ δr := div_nonneg (hψ r) (Nat.cast_nonneg r)
  set s := approxNumerators q ×ˢ approxNumerators r
  have hsub : approxSet ψ q ∩ approxSet ψ r ⊆
      ⋃ ab ∈ s, Metric.closedBall ((ab.1 : ℝ) / q) δq ∩ Metric.closedBall ((ab.2 : ℝ) / r) δr := by
    rintro x ⟨⟨-, hx1⟩, ⟨-, hx2⟩⟩
    simp only [mem_iUnion, exists_prop] at hx1 hx2 ⊢
    obtain ⟨a, ha, hxa⟩ := hx1
    obtain ⟨b, hb, hxb⟩ := hx2
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hxa, hxb⟩
  have hle : volume (approxSet ψ q ∩ approxSet ψ r) ≤
      ENNReal.ofReal (2 * min δq δr *
        (s.filter (fun ab : ℕ × ℕ ↦ |(ab.1 : ℝ) / q - ab.2 / r| ≤ δq + δr)).card) := by
    calc volume (approxSet ψ q ∩ approxSet ψ r)
        ≤ volume (⋃ ab ∈ s, Metric.closedBall ((ab.1 : ℝ) / q) δq ∩
            Metric.closedBall ((ab.2 : ℝ) / r) δr) := measure_mono hsub
      _ ≤ ∑ ab ∈ s, volume (Metric.closedBall ((ab.1 : ℝ) / q) δq ∩
            Metric.closedBall ((ab.2 : ℝ) / r) δr) := measure_biUnion_finset_le _ _
      _ ≤ ∑ ab ∈ s, if |(ab.1 : ℝ) / q - ab.2 / r| ≤ δq + δr then
            ENNReal.ofReal (2 * min δq δr) else 0 :=
          Finset.sum_le_sum fun ab _ ↦ volume_closedBall_inter_closedBall_le _ _ _ _
      _ = ENNReal.ofReal (2 * min δq δr *
            (s.filter (fun ab : ℕ × ℕ ↦ |(ab.1 : ℝ) / q - ab.2 / r| ≤ δq + δr)).card) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

end MathlibExt.NumberTheory.DuffinSchaeffer
