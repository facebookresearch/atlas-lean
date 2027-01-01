/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A weighted median for the circulation offset

Take the least data value at which the cumulative toll is at least half the total.
The integer weighted absolute-deviation objective decreases up to that value and increases
after it. Taking an actual data value, even when all tolls vanish, will give an unused edge.
-/

public section

namespace Cslib.Algorithms.Lean.CycleInventoryTransport

open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Toll-weighted absolute value of a signed edge flow.** Each unit of net traffic
pays the nonnegative integer toll on its edge. Opposite trips may cost more than their net.

Source: Delon, Rabin and Gousseau, [§2.2.2, (10)](https://arxiv.org/pdf/0906.5499v3#page=5),
for weighted absolute deviations of cumulative differences; this is the integer edge charge. -/
@[expose] def charge (w : ι → ℕ) (f : ι → ℤ) : ℤ := ∑ i, (w i : ℤ) * |f i|

private def left (p : ι → ℤ) (w : ι → ℕ) (z : ℤ) := ∑ i, if p i ≤ z then (w i : ℤ) else 0
private def total (w : ι → ℕ) := ∑ i, (w i : ℤ)
private def eligible (p : ι → ℤ) (w : ι → ℕ) :=
  (univ.image p).filter fun z => total w ≤ 2 * left p w z

private theorem exists_med (p : ι → ℤ) (w : ι → ℕ) : (eligible p w).Nonempty := by
  let vals := univ.image p; have ne : vals.Nonempty := univ_nonempty.image p
  let z := vals.max' ne; have hi (i) : p i ≤ z := le_max' _ _ (mem_image_of_mem _ (mem_univ i))
  have eq : left p w z = total w := by simp [left,total,hi]
  have nn : 0 ≤ total w := sum_nonneg fun _ _ => Int.natCast_nonneg _
  exact ⟨z,mem_filter.mpr ⟨max'_mem _ ne,by rw [eq]; omega⟩⟩

/-- **Lower weighted median chosen among the data.** Select the least observed integer
whose cumulative weight reaches half the total. With zero total weight this selects the
least observation, so an observed median still exists.

Source: Delon et al., [§2.2.2, after (10)](https://arxiv.org/pdf/0906.5499v3#page=5), use a
weighted median. The tie rule, including zero total weight, is specified here. -/
def median (p : ι → ℤ) (w : ι → ℕ) : ℤ := (eligible p w).min' (exists_med p w)

private theorem cut {p : ι → ℤ} {w : ι → ℕ} :
    median p w ∈ univ.image p ∧ total w ≤ 2 * left p w (median p w) :=
  mem_filter.mp (min'_mem (eligible p w) (exists_med p w))

private theorem before (p : ι → ℤ) (w : ι → ℕ) (z : ℤ) (lt : z < median p w) :
    2 * left p w z ≤ total w := by
  let vals := (univ.image p).filter (· ≤ z)
  by_cases h : vals.Nonempty
  · let a := vals.max' h; have ma := mem_filter.mp (max'_mem vals h)
    have eq : left p w a = left p w z := by
      apply sum_congr rfl; intro i _
      have iff : p i ≤ a ↔ p i ≤ z := ⟨fun m => m.trans ma.2,fun m => le_max' _ _
        (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),m⟩)⟩
      simp [iff]
    by_contra! gt; have inSet : a ∈ eligible p w := mem_filter.mpr ⟨ma.1,eq ▸ gt.le⟩
    exact (lt_of_le_of_lt ma.2 lt).not_ge (min'_le _ _ inSet)
  · have no (i) : ¬ p i ≤ z := fun m => h ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),m⟩⟩
    simpa [left,no,total] using (sum_nonneg (s := univ) fun i _ => Int.natCast_nonneg (w i))

omit [Nonempty ι] in
private theorem difference (p : ι → ℤ) (w : ι → ℕ) (z : ℤ) :
    charge w (fun i => p i - (z+1)) - charge w (fun i => p i - z) = 2 * left p w z - total w := by
  unfold charge left total; rw [← sum_sub_distrib,mul_sum,← sum_sub_distrib]; apply sum_congr rfl
  intro i _; dsimp only; split_ifs with h
  · rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; ring
  · rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; ring

/-- **An observed median minimizes all integer offsets.** Some edge value equals the
chosen median. Subtracting it minimizes the toll-weighted absolute deviations against
every integer offset, not only against the observed values.

Source: Delon et al., [§§2.2.2–2.2.3, (10)–(12)](https://arxiv.org/pdf/0906.5499v3#page=5),
for the median formula. The discrete difference proof includes zero tolls. -/
theorem median_spec (p : ι → ℤ) (w : ι → ℕ) : (∃ j, p j = median p w) ∧
    ∀ z : ℤ, charge w (fun i => p i - median p w) ≤ charge w (fun i => p i - z) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp (cut (p := p) (w := w)).1; refine ⟨⟨i,hi⟩,?_⟩
  let m := median p w; let L (z : ℤ) := charge w (fun i => p i - z)
  have up (k : ℕ) : L m ≤ L (m+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have mass : left p w m ≤ left p w (m+k) := by
        apply sum_le_sum; intro i _; split_ifs <;> omega
      have h := cut (p := p) (w := w) |>.2; change total w ≤ 2 * left p w m at h
      have diff := difference p w (m+k); change L ((m+k)+1) - L (m+k) = _ at diff
      rw [Nat.cast_succ,← add_assoc]; omega
  have down (k : ℕ) : L m ≤ L (m-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let t := m - (k+1 : ℕ); have lt : t < m := by dsimp [t]; omega
      have sign := before p w t lt; have diff := difference p w t
      have e : t+1 = m-k := by dsimp [t]; omega
      change L (t+1) - L t = _ at diff; rw [e] at diff; change L m ≤ L t; omega
  intro z; change L m ≤ L z; rcases le_total m z with le | le
  · have e : m + ((z-m).toNat : ℤ) = z := by omega
    exact e ▸ up (z-m).toNat
  · have e : m - ((m-z).toNat : ℤ) = z := by omega
    exact e ▸ down (m-z).toNat

end Cslib.Algorithms.Lean.CycleInventoryTransport
