/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Intervals
public import MathlibExt.GameTheory.PayoffSegmentCertificate
import Mathlib.Tactic

/-! # Flat retainage and stage-by-stage willingness to finish -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MilestoneRetainageBand
open Finset

/- **Remaining discounted receipts under flat retainage.** A fraction $r$ of every invoice
is withheld for release at final completion. At a continuation date, $V$ is the value of
all remaining unretained invoices if paid on time, and $E$ is the discounted final value
of the whole nominal invoice stream, including earlier invoices. Both are in the same
initial-date numeraire. On quitting now the contractor forfeits the withheld balance.
Only receipts not already paid enter its decision.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, describes feasible
agreements. Remaining receipts are the affine blend `PayoffSegmentCertificate.gain`. -/
open MathlibExt.GameTheory.PayoffSegmentCertificate (gain)

/-- **One flat rate must satisfy early upper bounds and late lower bounds.** For a finite
stream of nonnegative invoices and nonnegative discount factors, let $V_i$ be the
remaining discounted invoice sum and $E$ the final discount times all nominal invoices.
At stage $i$ a receipt of at least $c_i$ covers the remaining cost and the outside option.
A retainage rate in $[0,1]$ works at every stage precisely when it lies above all lower
bounds $(c_i-V_i)/(E-V_i)$ for $V_i<E$ and below all upper bounds $(V_i-c_i)/(V_i-E)$
for $E<V_i$, and every stage with $V_i=E$ is already viable. The largest lower bound,
including zero, and the smallest upper bound, including one, are both attainable if the
band is nonempty. Infeasibility is witnessed by a flat stage or two incompatible bounds.
The slope $E-V_i$ is nondecreasing with stage: strict upper bounds cannot reappear after
a positive slope. These are participation conditions, not assumptions about private types.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, concerns feasibility.
The retainage band and the ordering of stage sensitivities are derived here. -/
theorem band (n : ℕ) (a d c : ℕ → ℝ) (f : ℝ) (inv : ∀ i < n, 0 ≤ a i) (disc : ∀ i < n, 0 ≤ d i) :
    let V := fun i => ∑ j ∈ Ico i n, d j * a j; let E := f * (∑ j ∈ range n, a j)
    let down := (range n).filter fun i => E<V i; let up := (range n).filter fun i => V i<E
    let lo := insert (0 : ℝ) (up.image fun i => (c i - V i) / (E - V i))
    let hi := insert (1 : ℝ) (down.image fun i => (V i - c i) / (V i - E))
    let works := fun r => r ∈ Set.Icc 0 1 ∧ ∀ i < n, c i ≤ gain (V i) E r
    let flat := ∀ i < n, V i=E → c i ≤ E
    ∀ (ln : lo.Nonempty) (hn : hi.Nonempty), let L := lo.max' ln; let U := hi.min' hn
      (∀ r, works r ↔ flat ∧ r ∈ Set.Icc L U) ∧
        ((¬∃ r, works r) ↔ ¬flat ∨ ∃ x ∈ lo,∃ y ∈ hi, y<x) ∧
        (∀ i j, i ≤ j → E - V i ≤ E - V j) ∧ (flat → L ≤ U → works L ∧ works U) := by
  classical
  intro V E down up lo hi works flat ln hn L U
  have low i (lt : V i < E) r : c i ≤ gain (V i) E r ↔ (c i - V i) / (E - V i) ≤ r := by
    dsimp [gain]; rw [div_le_iff₀ (sub_pos.mpr lt)]
    constructor <;> intro h <;> linarith only [h]
  have high i (lt : E < V i) r : c i ≤ gain (V i) E r ↔ r ≤ (V i - c i) / (V i - E) := by
    dsimp [gain]; rw [le_div_iff₀ (sub_pos.mpr lt)]
    constructor <;> intro h <;> linarith only [h]
  have const i (eq : V i=E) r : gain (V i) E r=E := by rw [eq]; dsimp [gain]; ring
  have char r : works r ↔ flat ∧ r ∈ Set.Icc L U := by
    constructor
    · rintro ⟨box, all⟩; refine ⟨fun i lim eq => (const i eq r) ▸ all i lim, ?_, ?_⟩
      · have mem : L ∈ lo := max'_mem lo ln
        rcases mem_insert.mp mem with zero|mem
        · exact zero ▸ box.1
        · obtain ⟨i, h, edge⟩ := mem_image.mp mem; obtain ⟨lim, lt⟩ := mem_filter.mp h
          rw [← edge]
          exact (low i lt r).1 (all i (mem_range.mp lim))
      · have mem : U ∈ hi := min'_mem hi hn
        rcases mem_insert.mp mem with one|mem
        · exact one ▸ box.2
        · obtain ⟨i, h, edge⟩ := mem_image.mp mem; obtain ⟨lim, lt⟩ := mem_filter.mp h
          rw [← edge]
          exact (high i lt r).1 (all i (mem_range.mp lim))
    · rintro ⟨ok, l, h⟩
      have bot : 0 ≤ L := le_max' lo 0 (mem_insert_self ..)
      have top : U ≤ 1 := min'_le hi 1 (mem_insert_self ..)
      refine ⟨⟨bot.trans l, h.trans top⟩, ?_⟩; intro i lim
      rcases lt_trichotomy (V i) E with lt|eq|gt
      · apply (low i lt r).2; apply le_trans _ l
        exact le_max' lo _ (mem_insert_of_mem
          (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr lim, lt⟩)))
      · rw [const i eq r]; exact ok i lim eq
      · apply (high i gt r).2; apply le_trans h
        exact min'_le hi _ (mem_insert_of_mem
          (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr lim, gt⟩)))
  refine ⟨char, ?_, ?_, fun ok le => ⟨(char L).2 ⟨ok, le_rfl, le⟩, (char U).2 ⟨ok, le, le_rfl⟩⟩⟩
  · constructor
    · intro no; by_cases ok : flat
      · right; refine ⟨L, max'_mem lo ln, U, min'_mem hi hn, ?_⟩
        exact lt_of_not_ge (fun le => no ⟨L, (char L).2 ⟨ok, le_rfl, le⟩⟩)
      · exact Or.inl ok
    · rintro (bad|⟨x, xl, y, yh, lt⟩) ⟨r, yes⟩
      · exact bad ((char _).1 yes).1
      · obtain ⟨_, l, h⟩ := (char _).1 yes
        exact lt.not_ge ((le_max' lo x xl).trans (l.trans (h.trans (min'_le hi y yh))))
  · intro i j ij; apply sub_le_sub_left; apply sum_le_sum_of_subset_of_nonneg
    · intro t ht; obtain ⟨a, b⟩ := mem_Ico.mp ht; exact mem_Ico.mpr ⟨ij.trans a, b⟩
    · intro t h _; have bound := (mem_Ico.mp h).2; exact mul_nonneg (disc t bound) (inv t bound)

end MathlibExt.GameTheory.MilestoneRetainageBand
