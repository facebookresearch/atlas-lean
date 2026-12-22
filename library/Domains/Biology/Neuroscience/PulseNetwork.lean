/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.IntegrateAndFire.FirstHit
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card

/-!
# Firing events in a finite leaky integrate-and-fire network

The first threshold hit initiates an avalanche. Its firing set is the least set closed under
recruitment by excitatory pulses. The return map uses signed pulses on nonfiring neurons and
preserves the post-firing section. Simultaneous firing returns the network to zero.

Model conventions: the ATLAS page on limit cycles and synchronization of integrate-and-fire
networks, hypotheses (H1) and (H2). The time constant is the reciprocal of the leak rate.
-/

@[expose] public section

noncomputable section

open Finset
open MathlibExt.Biology.Biophysics.IntegrateAndFire.FirstHit

namespace Domains.Biology.Neuroscience

/-- A network of $n$ identical leaky neurons with voltage floor $α < 0$, threshold $θ > 0$,
equilibrium $β > θ$ and time constant $τ > 0$. The signed weight $H_{ji}$ is the pulse from
neuron $j$ to neuron $i$. Diagonal entries do not affect a firing event. -/
structure PulseNetwork (n : ℕ) where
  α : ℝ
  θ : ℝ
  β : ℝ
  τ : ℝ
  H : Fin n → Fin n → ℝ
  floor_neg : α < 0
  threshold_pos : 0 < θ
  threshold_lt : θ < β
  tau_pos : 0 < τ

namespace PulseNetwork

variable {n : ℕ} (N : PulseNetwork n) (W : Fin n → ℝ)

/-- One round of recruitment at the pre-pulse voltages $W$. Keep the neurons in $J$ and add
all neurons at or above threshold after the positive parts of the pulses from $J$ alone.
The first round, from the empty set, collects the spontaneous firings. -/
def recruit (J : Finset (Fin n)) : Finset (Fin n) :=
  J ∪ univ.filter fun i => N.θ ≤ W i + ∑ j ∈ J, max (N.H j i) 0

/-- The neurons firing in a single avalanche at pre-pulse voltages $W$: the result of $n$
recruitment rounds starting from the empty set. Each neuron contributes at most one pulse. -/
def avalanche : Finset (Fin n) := (N.recruit W)^[n] ∅

private theorem recruit_mono : Monotone (N.recruit W) := by
  intro J K h i hi
  rcases mem_union.mp hi with hj | hj
  · exact mem_union_left _ (h hj)
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans ?_⟩)
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => le_max_right _ _) _

/-- Recruitment adds no further neurons after $n$ rounds in a network of size $n$. -/
theorem recruit_avalanche : N.recruit W (N.avalanche W) = N.avalanche W := by
  let f := N.recruit W
  -- Until a fixed point, every round increases the cardinality by at least one.
  have growth (k : ℕ) (hk : f (f^[k] ∅) ≠ f^[k] ∅) : k < (f (f^[k] ∅)).card := by
    induction k with
    | zero =>
      exact card_pos.mpr (nonempty_iff_ne_empty.mpr hk)
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk ⊢
      have hprev : f (f^[k] ∅) ≠ f^[k] ∅ := fun h => hk (congrArg f h)
      exact lt_of_le_of_lt (ih hprev) (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_left, Ne.symm hk⟩))
  by_contra h
  exact (growth n h).not_ge (by simpa using (f (f^[n] ∅)).card_le_univ)

/-- Every set closed under recruitment at $W$ contains the avalanche at $W$. -/
theorem avalanche_subset {J : Finset (Fin n)} (h : N.recruit W J ⊆ J) :
    N.avalanche W ⊆ J := by
  suffices ∀ k : ℕ, (N.recruit W)^[k] ∅ ⊆ J from this n
  intro k
  induction k with
  | zero => exact empty_subset _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans (N.recruit_mono W ih) h

/-- A neuron reaching threshold with excitation alone from the avalanche belongs to it,
even when it also receives inhibitory pulses. -/
theorem mem_avalanche {i : Fin n}
    (h : N.θ ≤ W i + ∑ j ∈ N.avalanche W, max (N.H j i) 0) : i ∈ N.avalanche W := by
  rw [← N.recruit_avalanche W]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Every neuron already at threshold before the pulses fires. -/
theorem mem_avalanche_of_threshold {i : Fin n} (h : W i = N.θ) : i ∈ N.avalanche W := by
  apply N.mem_avalanche W
  rw [h]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)

variable [NeZero n] (V : Fin n → ℝ)

/-- The free voltage of neuron $i$ after time $t$ from initial vector $V$, without pulses or
resets: $β - (β - V_i) \exp(-t/τ)$. -/
def flow (t : ℝ) (i : Fin n) : ℝ := N.β - (N.β - V i) * Real.exp (-t / N.τ)

/-- The free threshold time of neuron $i$ from a subthreshold voltage vector $V$:
$τ \log((β - V_i)/(β - θ))$. -/
def hitTime (i : Fin n) : ℝ := N.τ * Real.log ((N.β - V i) / (N.β - N.θ))

/-- The next event time for a nonempty network, the least free threshold time. -/
def nextTime : ℝ := univ.inf' univ_nonempty (N.hitTime V)

/-- From strictly subthreshold voltages, the next event occurs at positive time, with at least
one neuron at threshold and all neurons strictly below threshold at every earlier nonnegative
time. -/
theorem firstHit (hV : ∀ i, V i < N.θ) :
    0 < N.nextTime V ∧ (∃ i, N.flow V (N.nextTime V) i = N.θ) ∧
      ∀ t, 0 ≤ t → t < N.nextTime V → ∀ i, N.flow V t i < N.θ := by
  have hit (i : Fin n) := lif_first_hit (hV i) N.tau_pos N.threshold_lt
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (N.hitTime V)
  change N.nextTime V = N.hitTime V i at hi
  refine ⟨hi.symm ▸ (hit i).1, ⟨i, ?_⟩, ?_⟩
  · rw [hi]
    exact (hit i).2.1
  · intro t ht ht' j
    exact (hit j).2.2 t ht (ht'.trans_le (inf'_le _ (mem_univ j)))

/-- The firing set at the next event from $V$, including all avalanche rounds. -/
def firingSet : Finset (Fin n) := N.avalanche (N.flow V (N.nextTime V))

/-- The return map from subthreshold voltages. Firing neurons reset to zero. The others
receive the signed sum of pulses from the firing set, with a lower cutoff at $α$. -/
def returnMap (i : Fin n) : ℝ :=
  if i ∈ N.firingSet V then 0
  else max N.α (N.flow V (N.nextTime V) i + ∑ j ∈ N.firingSet V, N.H j i)

/-- Every firing neuron resets to zero. -/
theorem returnMap_of_mem {i : Fin n} (hi : i ∈ N.firingSet V) : N.returnMap V i = 0 :=
  ite_eq_left hi

/-- Every coordinate after a firing event is at least the voltage floor. -/
theorem floor_le_returnMap (i : Fin n) : N.α ≤ N.returnMap V i := by
  unfold returnMap
  split
  · exact N.floor_neg.le
  · exact le_max_left _ _

/-- Every coordinate after the event is strictly below threshold. -/
theorem returnMap_lt_threshold (i : Fin n) : N.returnMap V i < N.θ := by
  unfold returnMap
  split
  · exact N.threshold_pos
  · rename_i hi
    refine max_lt (N.floor_neg.trans N.threshold_pos) (lt_of_not_ge fun h => hi ?_)
    apply N.mem_avalanche
    exact h.trans (add_le_add_right (sum_le_sum fun _ _ => le_max_left _ _) _)

/-- The post-firing section consists of vectors in $[α, θ)^n$ with a zero coordinate. -/
def postSection : Set (Fin n → ℝ) := {v | (∀ i, v i ∈ Set.Ico N.α N.θ) ∧ ∃ i, v i = 0}

/-- The return map takes the post-firing section into itself. -/
theorem mapsTo_postSection : Set.MapsTo N.returnMap N.postSection N.postSection := by
  intro v hv
  obtain ⟨i, hi⟩ := (N.firstHit v fun j => (hv.1 j).2).2.1
  exact ⟨fun j => ⟨N.floor_le_returnMap v j, N.returnMap_lt_threshold v j⟩,
    i, N.returnMap_of_mem v (N.mem_avalanche_of_threshold _ hi)⟩

/-- On each part of the post-firing section with a fixed next firing set $J$, the return map
is continuous in the relative topology. -/
theorem continuousOn_returnMap (J : Finset (Fin n)) :
    ContinuousOn N.returnMap {v ∈ N.postSection | N.firingSet v = J} := by
  let S := {v ∈ N.postSection | N.firingSet v = J}
  have ht : ContinuousOn N.nextTime S := by
    apply ContinuousOn.finset_inf'_apply (f := fun i v => N.hitTime v i)
    intro i _
    refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
    · exact (continuousOn_const.sub (continuous_apply i).continuousOn).div_const _
    · intro v hv
      exact (div_pos (sub_pos.mpr ((hv.1.1 i).2.trans N.threshold_lt))
        (sub_pos.mpr N.threshold_lt)).ne'
  apply continuousOn_pi.mpr
  intro i
  refine ContinuousOn.congr (f := fun v => if i ∈ J then 0 else
    max N.α (N.flow v (N.nextTime v) i + ∑ j ∈ J, N.H j i)) ?_ ?_
  · split
    · exact continuousOn_const
    · have hf : ContinuousOn (fun v => N.flow v (N.nextTime v) i) S := by
        exact continuousOn_const.sub ((continuousOn_const.sub (continuous_apply i).continuousOn).mul
          (Real.continuous_exp.comp_continuousOn (ht.neg.div_const N.τ)))
      exact continuousOn_const.sup (hf.add continuousOn_const)
  · intro v hv
    simp only [returnMap, hv.2]

/-- If all neurons fire together, the return vector is zero. -/
theorem returnMap_of_all_fire (h : N.firingSet V = univ) : N.returnMap V = 0 := by
  funext i
  exact N.returnMap_of_mem V (h.symm ▸ mem_univ i)

/-- Equal subthreshold voltages give a simultaneous firing of the whole network. -/
theorem firingSet_const {v : ℝ} (hv : v < N.θ) : N.firingSet (fun _ => v) = univ := by
  obtain ⟨i, hi⟩ := (N.firstHit (fun _ => v) fun _ => hv).2.1
  exact eq_univ_of_forall fun j => N.mem_avalanche_of_threshold _ (i := j) hi

/-- The all-zero state is fixed by the return map. -/
theorem returnMap_zero : N.returnMap 0 = 0 :=
  N.returnMap_of_all_fire 0 (N.firingSet_const N.threshold_pos)

end PulseNetwork

end Domains.Biology.Neuroscience
