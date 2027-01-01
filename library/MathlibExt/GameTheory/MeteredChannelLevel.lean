/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Equilibrium usage in a shared channel with individual fees and caps -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MeteredChannelLevel

open Finset

/-- **Net utility of metered usage.** With other users sending total $y$, choosing quantity
$z$ yields $z\max(0,1-y-z)-fz$. Throughput is zero above capacity one, but the positive
per-unit fee $f$ is charged even on unsuccessful transmissions. Each user separately has a
nonnegative upper bound on its quantity. No coordination of unilateral deviations is imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.5.1, p. 90, gives a shared-channel
payoff with zero throughput above capacity. The metered payoff is defined here. -/
def utility (f y z : ℝ) := z * max 0 (1 - y - z) - f * z

private def clamp (C r : ℝ) := min C (max 0 r)

private theorem quad (r C : ℝ) (nc : 0 ≤ C) : let b := clamp C (r / 2)
    b ∈ Set.Icc 0 C ∧ ∀ z ∈ Set.Icc 0 C, (z - b) ^ 2 ≤ b * (r - b) - z * (r - z) := by
  intro b; refine ⟨⟨le_min nc (le_max_left ..), min_le_left ..⟩, ?_⟩; rintro z ⟨lo, hi⟩
  have h : 0 ≤ (b - z) * (r - 2 * b) := by
    dsimp [b, clamp]; simp only [max_def, min_def]; split_ifs <;>
      first | apply mul_nonneg <;> linarith
            | apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
            | ring_nf; simp
  linarith

/-- **Equilibrium is equivalent to one clipped residual equation per user.** Write $S$
for the total usage of a finite set of users. With caps $C_i≥0$ and fees $f_i>0$, a feasible profile
is a Nash equilibrium exactly when $S<1$ and $x_i=\min(C_i,\max(0,1-S-f_i))$ for every user. Thus an
overloaded profile cannot survive the option of sending nothing. With zero fees this last assertion
can fail, so fee positivity is essential.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.5.1, p. 90, analyzes unpriced users.
The capped and metered equilibrium test is proved here. -/
theorem nash {I : Type*} [Fintype I] (x C f : I → ℝ) (cap : ∀ i, x i ∈ Set.Icc 0 (C i))
    (fees : ∀ i, 0 < f i) : let S := ∑ i, x i
    (∀ i z, z ∈ Set.Icc 0 (C i) → utility (f i) (S - x i) z ≤ utility (f i) (S - x i) (x i)) ↔
      S < 1 ∧ ∀ i, x i = min (C i) (max 0 (1 - S - f i)) := by
  intro S
  have eq (i) : x i = clamp (C i) ((1 - S + x i - f i) / 2) ↔
      x i = min (C i) (max 0 (1 - S - f i)) := by
    dsimp [clamp]; have ⟨lo, hi⟩ := cap i
    simp only [max_def, min_def]; split_ifs <;> constructor <;> intro h <;> linarith
  have old (i) (le : S < 1) : utility (f i) (S - x i) (x i) = x i * (1 - S + x i - f i - x i) := by
    dsimp [utility]; rw [show 1 - (S - x i) - x i = 1 - S by ring, max_eq_right (by linarith)]; ring
  have signed (i) (z : ℝ) (nz : 0 ≤ z) : z * (1 - S + x i - f i - z) ≤
      utility (f i) (S - x i) z := by
    dsimp [utility]; nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 (1 - (S - x i) - z)) nz]
  constructor
  · intro best
    have le : S < 1 := by
      by_contra! congested; have none (i) : x i=0 := by
        have h := best i 0 ⟨le_rfl, (cap i).1.trans (cap i).2⟩
        dsimp [utility] at h
        rw [show 1 - (S - x i) - x i=1 - S by ring, max_eq_left (sub_nonpos.mpr congested)] at h
        by_contra no; nlinarith [mul_pos (fees i) (lt_of_le_of_ne (cap i).1 (Ne.symm no))]
      dsimp [S] at congested; simp_rw [none] at congested; norm_num at congested
    refine ⟨le, ?_⟩; intro i; apply (eq i).1
    let r := 1 - S + x i - f i; let b := clamp (C i) (r / 2)
    have q := quad r (C i) ((cap i).1.trans (cap i).2)
    have h := (signed i b q.1.1).trans (best i b q.1); rw [old i le] at h
    have v := q.2 (x i) (cap i); change b * (r - b) ≤ x i * (r - x i) at h
    change (x i - b) ^ 2 ≤ _ at v
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  · rintro ⟨le, h⟩ i z box; let r := 1 - S + x i - f i
    have q := quad r (C i) ((cap i).1.trans (cap i).2)
    have fixed := (eq i).2 (h i); change x i=clamp (C i) (r / 2) at fixed; rw [← fixed] at q
    rw [old i le]; change utility _ _ z ≤ x i * (r - x i)
    have gain := q.2 z box; have nil := q.2 0 ⟨le_rfl, (cap i).1.trans (cap i).2⟩
    dsimp [utility]; rcases le_total 0 (1 - (S - x i) - z) with inside|outside
    · rw [max_eq_right inside]; dsimp [r] at *; nlinarith [sq_nonneg (z - x i)]
    · rw [max_eq_left outside]; nlinarith [sq_nonneg (0 - x i), mul_nonneg (fees i).le box.1]

/-- **Unique equilibrium clearing level.** For finitely many users, $C_i\ge0$ and $f_i>0$, there is
exactly one $t∈(0,1]$ with
$t+\sum_i\min(C_i,\max(0,t-f_i))=1$. At this level the clipped quantities form the unique
feasible equilibrium from the preceding test, since their sum is $1-t$. Inactive users and
users at cap need not be removed before computing the level. An empty population has $t=1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.5.1, p. 90, gives an interior
unpriced profile. The heterogeneous clearing level is proved here. -/
theorem clearing {I : Type*} [Fintype I] (C f : I → ℝ) (nc : ∀ i, 0 ≤ C i) (fees : ∀ i, 0 < f i) :
    ∃! t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 ∧ t + (∑ i, min (C i) (max 0 (t - f i)))=1 := by
  let F := fun t : ℝ => t+∑ i, min (C i) (max 0 (t - f i))
  have zero : F 0=0 := by dsimp [F]; simp [nc, fees, le_of_lt]
  have one : 1 ≤ F 1 := by
    dsimp [F]; linarith [sum_nonneg (s := univ) fun i _ => le_min (nc i) (le_max_left 0 (1 - f i))]
  have cont : Continuous F := by dsimp [F]; fun_prop
  have inc : StrictMono F := by
    intro a b lt; apply add_lt_add_of_lt_of_le lt; apply sum_le_sum; intro i _
    exact min_le_min le_rfl (max_le_max le_rfl (by linarith))
  obtain ⟨t, h, hit⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one cont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨by rw [zero]; norm_num, one⟩)
  exact ⟨t,⟨⟨inc.lt_iff_lt.mp (by rw [hit, zero]; norm_num), h.2⟩, hit⟩,
    fun u hu => inc.injective (hu.2.trans hit.symm)⟩

/-- **Unique metered strategy profile.** For a finite set of users with nonnegative individual
quantity caps and strictly positive usage fees, exactly one feasible usage vector is a Nash
equilibrium under the throughput cutoff. This is uniqueness of the actual quantities, including when
some caps vanish, not just uniqueness of the common residual-capacity parameter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.5.1, p. 90, considers the unpriced
channel. The unique feasible metered profile is proved here. -/
theorem unique_profile {I : Type*} [Fintype I] (C f : I → ℝ) (nc : ∀ i, 0 ≤ C i)
    (fees : ∀ i, 0 < f i) : ∃! x : I → ℝ, (∀ i, x i ∈ Set.Icc 0 (C i)) ∧
      ∀ i z, z ∈ Set.Icc 0 (C i) → utility (f i) ((∑ j, x j) - x i) z ≤
        utility (f i) ((∑ j, x j) - x i) (x i) := by
  obtain ⟨t,⟨ht, level⟩, unique⟩ := clearing C f nc fees
  let x := fun i => min (C i) (max 0 (t - f i))
  have box (i) : x i ∈ Set.Icc 0 (C i) := ⟨le_min (nc i) (le_max_left ..), min_le_left ..⟩
  change t + (∑ i, x i)=1 at level; have res : 1 - (∑ i, x i)=t := by linarith
  refine ⟨x,⟨box, (nash x C f box fees).2 ⟨by linarith [ht.1], fun i => by rw [res]⟩⟩, ?_⟩
  rintro y ⟨yc, yn⟩; obtain ⟨free, eq⟩ := (nash y C f yc fees).1 yn
  let u := 1-∑ i, y i; change ∀ i, y i=min (C i) (max 0 (u - f i)) at eq
  have bal : u + (∑ i, min (C i) (max 0 (u - f i)))=1 := by simp_rw [← eq]; dsimp [u]; ring
  have same : u=t := unique u ⟨⟨by dsimp [u]; linarith,
    by dsimp [u]; linarith [sum_nonneg (s := univ) fun i _ => (yc i).1]⟩, bal⟩
  funext i; rw [eq, same]

end MathlibExt.GameTheory.MeteredChannelLevel
