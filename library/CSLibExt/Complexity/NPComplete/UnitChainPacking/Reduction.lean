/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Labels
public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Assembly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Four-item packing and two-place schedules

The input is a list of `4*(P+1)` values summing to `(P+1)*b`. The output
contains the guard first and then a chain per list element.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

/-- Minimum total span of the items filling `P+1` bins of scaled size `B`. -/
def spanTotal (P B : ℕ) := (P + 1) * B - 4 * (P + 1)

/-- Baseline weight for two-place slots with `P` cuts and bin size `B`. -/
def base (P B : ℕ) := baseline P (fullCost 2 (horizon P B)) (spanTotal P B)

/-- Slot cost limit for `P` cuts and bin size `B`. -/
def limit (P B : ℕ) := threshold P (fullCost 2 (horizon P B)) (spanTotal P B)

/-- Weight list for the two-place reduction from `P+1` bins of unscaled sum `b`. -/
def packedWeights (P b : ℕ) (as : List ℕ) :=
  weights P (target P b) (base P (target P b)) (as.map (size P))

/-- Immediate arcs for the guard and scaled items of the two-place reduction. -/
def packedArcs (P b : ℕ) (as : List ℕ) :=
  arcsFrom 0 (bits P (target P b) (as.map (size P)))

/-- The output arcs form well-formed chains for any input values. -/
theorem packed_chains (P b : ℕ) (as : List ℕ) :
    F3UnitChainsLateJobs.ChainsWellFormed (packedWeights P b as).length (packedArcs P b as) :=
  (valid_bits _ _ _ _).chains

variable {n P b B : ℕ} {a : Fin n → ℕ}

/-- For `4*(P+1)` positive lengths totaling `(P+1)*B`, the sum of their minimal spans
is `spanTotal P B` by `Finset.sum_tsub_distrib` applied to subtraction of one. -/
theorem spanTotal_eq (hn : n = 4 * (P + 1)) (ha : ∀ j, 0 < a j)
    (hs : ∑ j, a j = (P + 1) * B) : spanTotal P B = ∑ j, (a j - 1) := by
  rw [sum_tsub_distrib univ (f := a) (g := fun _ => 1) (fun j _ => ha j), hs,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hn]
  rfl

/-- If the item lengths sum to `(P+1)*B` and `B ≥ 3`, the total number of guard
and item jobs is twice the horizon. -/
theorem population (hb : 3 ≤ B) (hs : ∑ j, a j = (P + 1) * B) (W : ℕ) :
    (weights P B W (List.ofFn a)).length = 2 * horizon P B := by
  rw [length_weights, List.sum_ofFn, hs]
  unfold horizon guardSize
  have h := congrArg ((P + 1) * ·) (Nat.sub_add_cancel (show 2 ≤ B by omega))
  rw [mul_add] at h
  omega

/-- For `4*(P+1)` values summing to `(P+1)*b`, fitting the guard and item chains
in two-place slots at the stated limit is equivalent to assigning four values of
sum `b` to each of the `P+1` bins. -/
theorem schedulable_iff {as : List ℕ} (hn : as.length = 4 * (P + 1))
    (hs : as.sum = (P + 1) * b) :
    Schedulable 2 (packedWeights P b as) (packedArcs P b as) (limit P (target P b)) ↔
      ExactFourBin (P + 1) b as := by
  let a := fun i : Fin as.length => size P (as.get i)
  let B := target P b
  let W := base P B
  let w := weights P B W (List.ofFn a)
  let bs := bits P B (List.ofFn a)
  have hf : as.map (size P) = List.ofFn a := by
    change _ = List.ofFn (size P ∘ as.get)
    rw [← List.map_ofFn, List.ofFn_get]
  have hw : Valid w bs := valid_bits _ _ _ _
  have hb : 3 ≤ B := target_ge _ _
  have hl (j) : P < a j := size_gt _ _
  have ha (j) : 0 < a j := Nat.lt_of_le_of_lt (Nat.zero_le _) (hl j)
  have ht : ∑ j, a j = (P + 1) * B := total_size hn hs
  have hL := spanTotal_eq hn ha ht
  unfold packedWeights packedArcs
  rw [hf]
  change Schedulable 2 w (arcsFrom 0 bs) (limit P B) ↔ _
  constructor
  · rintro ⟨u, hu, ho, hc⟩
    let F := fun f : ℕ → ℕ → ℕ => ∑ j, f (w.get j) (u j)
    have hr : Realizes w bs F := hw.realizes_iff.mpr ⟨u, ho, fun _ => rfl⟩
    obtain ⟨g, x, hg, hx, he⟩ := (realizes_chains a).mp hr
    have hcard : Fintype.card (Fin w.length) = 2 * horizon P B := by
      rw [Fintype.card_fin]
      exact population hb ht _
    have hm : 2 * P < scale P := by unfold scale; omega
    have hd : scale P ∣ B := dvd_mul_right _ _
    have hd' (j) : scale P ∣ a j := dvd_mul_right _ _
    have hp := completed_prefixes (w := w.get) hb hm hd hl hd' hg hx rfl hL hcard hu he hc
    exact exact_of_cuts hn hs hg hp.2
  · rintro ⟨bin, hn', hs'⟩
    have hbin (i) : ∑ j ∈ univ.filter (fun j => bin j = i), a j = B :=
      (sum_size_iff hn _).mpr ⟨hn' i, hs' i⟩
    obtain ⟨r, hr⟩ := assemble hb bin hbin
    let x (j : Fin as.length) (k : ℕ) := r j + k
    have hx (j) : Steps (a j) (x j) := fun k _ => Nat.lt_succ_self _
    have hg := guardSlot_steps P B
    have he : Realizes w bs (tally P B W a (guardSlot P B) x) :=
      (realizes_chains a).mpr ⟨_, x, hg, hx, fun _ => rfl⟩
    obtain ⟨u, hu, ht'⟩ := hw.realizes_iff.mp he
    refine ⟨u, fits_of_full (T := horizon P B) (fun f =>
      (ht' (fun _ => f)).trans (hr W f)), hu, ?_⟩
    rw [ht' (fun w t => w * (t + 1))]
    exact assembled_cost hb ha rfl hL (hr W)

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
