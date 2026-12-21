/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts
import Mathlib.Tactic

/-!
# Playing a full-information expert policy in fixed-length blocks

Distributions are updated on completed blocks only. Thus a loss already seen within the current
block cannot influence the remaining decisions in that block. The comparator is a single fixed
expert, not a different best expert in each block.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Finset MathlibExt.GameTheory.Regret

private abbrev Loss := Set.Icc (0 : ℝ) 1

/-- **Mean of a nonempty block of bounded losses.** Averaging $m>0$ losses in $[0,1]$ gives a
loss in the same interval, so a policy that accepts unit-interval feedback can process a block
as a single round.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter,
uses the componentwise block average. Its representation in the unit interval is defined here. -/
noncomputable def blockAverage (m : ℕ) [NeZero m] (v : Fin m → Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨(∑ i, (v i : ℝ)) / m, by
    constructor
    · exact div_nonneg (sum_nonneg fun i _ => (v i).property.1) (by positivity)
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))).mpr
      simpa using sum_le_sum (s := univ) fun i _ => (v i).property.2⟩

/-- **Mean loss on each complete block.** For a positive block length $m$, a stream of
unit-interval loss vectors is compressed by averaging each expert's losses over the $m$ original
rounds of each block. This operation uses the losses only after that block has ended.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter,
defines each loss component of a full-information block by its average. The stream indexed from
zero for any positive block length is defined here. -/
noncomputable def blockMeans {X : Type*} (m : ℕ) [NeZero m] (l : ℕ → X → Set.Icc (0 : ℝ) 1)
    (k : ℕ) (x : X) : Set.Icc (0 : ℝ) 1 := blockAverage m fun i => l (k * m + i.val) x

private theorem before {m t : ℕ} (k : Fin (t / m)) (i : Fin m) : k.val * m + i.val < t := by
  calc
    _ < (k.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ t / m * m := Nat.mul_le_mul_right _ k.isLt
    _ ≤ t := Nat.div_mul_le_self _ _

variable {X : Type*} [Fintype X] [Nonempty X]

/-- **Causal block policy for expert advice.** For $m>0$, repeat the full-information policy's
mixed decision throughout each block of $m$ rounds. Its input consists of averaged loss vectors
from strictly earlier blocks. Even partway through a block, no observations from that block are
passed to the underlying policy.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter,
holds the full-information procedure's action distribution fixed over a block. The map on
strict prefixes, defined at every round whether or not the last block finishes, is given here. -/
noncomputable def blockPolicy (m : ℕ) [NeZero m] (H : Policy X) : Policy X :=
  fun t hist => H (t / m) fun k x =>
    blockAverage m fun i => hist ⟨k.val * m + i.val, by exact before k i⟩ x

private noncomputable def played (H : Policy X) (l : ℕ → X → Loss) (t : ℕ) : ℝ :=
  ∑ x, (decision H l t).weights x * (l t x : ℝ)

private theorem atBlock (m : ℕ) [NeZero m] (H : Policy X) (l : ℕ → X → Loss) (k : ℕ)
    (i : Fin m) : decision (blockPolicy m H) l (k * m + i.val) =
      decision H (blockMeans m l) k := by
  have eq : (k * m + i.val) / m = k := by
    rw [Nat.mul_comm k m, Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne m)),
      Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  change decision H (blockMeans m l) ((k * m + i.val) / m) = _
  rw [eq]

private theorem sum_blocks (f : ℕ → ℝ) (m K : ℕ) :
    ∑ t ∈ range (K * m), f t = ∑ k ∈ range K, ∑ i : Fin m, f (k * m + i.val) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun i => f (K * m + i))]

omit [Fintype X] [Nonempty X] in
private theorem sum_mean (m : ℕ) [NeZero m] (l : ℕ → X → Loss) (k : ℕ) (x : X) :
    ∑ i : Fin m, (l (k * m + i.val) x : ℝ) = m * (blockMeans m l k x : ℝ) := by
  change _ = (m : ℝ) * ((∑ i : Fin m, _) / m)
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne m)]

private theorem sum_played (m : ℕ) [NeZero m] (H : Policy X) (l : ℕ → X → Loss) (k : ℕ) :
    ∑ i : Fin m, played (blockPolicy m H) l (k * m + i.val) = m * played H (blockMeans m l) k := by
  simp only [played, atBlock]; rw [sum_comm, mul_sum]; apply sum_congr rfl; intro x _
  rw [← mul_sum, sum_mean]; ring

private theorem best_eq (m : ℕ) [NeZero m] (l : ℕ → X → Loss) (K : ℕ) :
    bestLoss l (K * m) = m * bestLoss (blockMeans m l) K := by
  have indiv (x : X) : cumulativeLoss (fun (t : Fin (K * m)) a => (l t.val a : ℝ)) x =
      m * cumulativeLoss (fun (t : Fin K) a => (blockMeans m l t.val a : ℝ)) x := by
    simp only [cumulativeLoss]; rw [Fin.sum_univ_eq_sum_range (fun t => (l t x : ℝ)), sum_blocks]
    simp_rw [sum_mean]
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => (blockMeans m l k x : ℝ))]
  unfold bestLoss
  apply le_antisymm
  · obtain ⟨x, hx, h⟩ := exists_mem_eq_inf' univ_nonempty
      (cumulativeLoss (fun (t : Fin K) a => (blockMeans m l t.val a : ℝ)))
    rw [h, ← indiv]; exact inf'_le _ hx
  · apply le_inf'; intro x hx; rw [indiv]
    exact mul_le_mul_of_nonneg_left (inf'_le _ hx) (by positivity)

/-- **External regret scales exactly with the block length.** Fix a nonempty finite expert set,
a full-information policy, $K$ complete blocks of length $m>0$ and losses in $[0,1]$. The
physical-round expected loss and best fixed expert loss each equal $m$ times their respective
values for the policy run on the $K$ block averages. Hence external regret scales by exactly $m$.
The identities also hold when there are no rounds.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter,
derives the full-information loss identity and the block-length regret bound assuming equally
sized complete blocks. The exact identity between the two regret quantities, including zero
blocks, is verified here; this is not a bandit-feedback guarantee. -/
theorem block_regret_identity (m : ℕ) [NeZero m] (H : Policy X)
    (l : ℕ → X → Set.Icc (0 : ℝ) 1) (K : ℕ) :
    let cost := fun (P : Policy X) (v : ℕ → X → Set.Icc (0 : ℝ) 1) (t : ℕ) =>
      expectedLoss (fun (u : Fin t) x => (decision P v u.val).weights x)
        (fun u x => (v u.val x : ℝ))
    cost (blockPolicy m H) l (K * m) = m * cost H (blockMeans m l) K ∧
      bestLoss l (K * m) = m * bestLoss (blockMeans m l) K ∧
      cost (blockPolicy m H) l (K * m) - bestLoss l (K * m) =
        m * (cost H (blockMeans m l) K - bestLoss (blockMeans m l) K) := by
  have c : (∑ t : Fin (K * m), played (blockPolicy m H) l t.val) =
      m * ∑ k : Fin K, played H (blockMeans m l) k.val := by
    rw [Fin.sum_univ_eq_sum_range (played (blockPolicy m H) l), sum_blocks]
    simp_rw [sum_played]; rw [← mul_sum, Fin.sum_univ_eq_sum_range (played H (blockMeans m l))]
  refine ⟨c, best_eq m l K, ?_⟩
  dsimp only; rw [mul_sub, ← best_eq m l K]; exact congrArg (· - bestLoss l (K * m)) c

private theorem played_le_one (H : Policy X) (l : ℕ → X → Loss) (t : ℕ) : played H l t ≤ 1 := by
  let p := decision H l t
  have ht : ∑ x, p.weights x = 1 := p.total_of_fintype
  rw [played, ← ht]; apply sum_le_sum; intro i _
  exact mul_le_of_le_one_right (p.weights_nonneg i) (l t i).property.2

private theorem best_grows (l : ℕ → X → Loss) (t d : ℕ) : bestLoss l t ≤ bestLoss l (t + d) := by
  apply le_inf'; intro x hx
  apply (inf'_le (cumulativeLoss (fun (u : Fin t) a => (l u.val a : ℝ))) hx).trans
  simp only [cumulativeLoss]; rw [Fin.sum_univ_eq_sum_range (fun u => (l u x : ℝ)),
    Fin.sum_univ_eq_sum_range (fun u => (l u x : ℝ)), sum_range_add]
  exact le_add_of_nonneg_right (sum_nonneg fun u _ => (l (t + u) x).property.1)

/-- **Block regret bound with an unfinished final block.** For a nonempty finite expert set,
take $K$ complete blocks of size $m>0$, followed by $d<m$ rounds. If the underlying
full-information policy has external regret at most $R$ on the $K$ block means, then the
repeated decisions incur expected loss at most the best fixed expert's loss on all $Km+d$
rounds plus $mR+d$. In particular no tail penalty is needed when $d=0$. No condition is
placed on what losses occur in the unfinished block.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter,
assumes the block count divides the horizon for its full-information comparison. The guarantee
with a separate additive charge for an unfinished block is proved here. -/
theorem block_loss_bound (m : ℕ) [NeZero m] (H : Policy X) (l : ℕ → X → Set.Icc (0 : ℝ) 1)
    (T : ℕ) (R : ℝ) (bound : externalRegret
      (fun (t : Fin (T / m)) x => (decision H (blockMeans m l) t.val).weights x)
      (fun t x => (blockMeans m l t.val x : ℝ)) ≤ R) :
    expectedLoss (fun (t : Fin T) x => (decision (blockPolicy m H) l t.val).weights x)
      (fun t x => (l t.val x : ℝ)) ≤ bestLoss l T + m * R + ((T % m : ℕ) : ℝ) := by
  let k := T / m
  let d := T % m
  have decomp : k * m + d = T := by simpa [k, d, Nat.mul_comm] using Nat.div_add_mod T m
  have reg := (block_regret_identity m H l k).2.2
  have scaled := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg m (α := ℝ))
  have full : (∑ t ∈ range (k * m), played (blockPolicy m H) l t) ≤ bestLoss l (k * m) + m * R := by
    change (∑ t : Fin (k * m), played (blockPolicy m H) l t.val) - bestLoss l (k * m) =
      m * externalRegret _ _ at reg
    rw [Fin.sum_univ_eq_sum_range (played (blockPolicy m H) l)] at reg
    exact sub_le_iff_le_add'.mp (reg.le.trans scaled)
  have tail : (∑ i ∈ range d, played (blockPolicy m H) l (k * m + i)) ≤ (d : ℝ) := by
    simpa using sum_le_sum (s := range d) fun i _ => played_le_one (blockPolicy m H) l (k * m + i)
  have grows := best_grows l (k * m) d; rw [decomp] at grows
  change (∑ t : Fin T, played (blockPolicy m H) l t.val) ≤ bestLoss l T + m * R + (d : ℝ)
  rw [Fin.sum_univ_eq_sum_range (played (blockPolicy m H) l), ← decomp, sum_range_add]
  rw [decomp]; linarith

end Cslib.MachineLearning.OnlineExperts
