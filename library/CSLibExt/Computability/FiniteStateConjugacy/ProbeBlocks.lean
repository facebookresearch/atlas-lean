/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.List.Basic

/-!
# Resetting probes on two tracks

A delimiter flushes the current block. The last block is also evaluated, even if the input
ends without a delimiter. A pulse tests equality of the entire first track with a transformed
second track; a delimiter never clears an earlier mismatch. Several distinguishing inputs can
therefore be combined into one probe of a finite set of indices.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

variable {D I : Type}

/-- Process a delimited input with `u` already buffered in the current block. -/
def flush (f : List D → List D) (u : List D) : List (Option D) → List (Option D)
  | [] => (f u).map some
  | none :: xs => (f u).map some ++ none :: flush f [] xs
  | some a :: xs => flush f (u ++ [a]) xs

/-- Apply `f` separately to each run of letters, retaining delimiters and the final run. -/
def reset (f : List D → List D) := flush f []

private theorem flush_map (f : List D → List D) (u v : List D) (xs : List (Option D)) :
    flush f u (v.map some ++ xs) = flush f (u ++ v) xs := by
  induction v generalizing u with
  | nil => simp
  | cons a v ih => simpa [flush] using ih (u ++ [a])

/-- A delimiter after `v` resets the transformation before the rest of the input. -/
theorem reset_block (f : List D → List D) (v : List D) (xs : List (Option D)) :
    reset f (v.map some ++ none :: xs) = (f v).map some ++ none :: reset f xs := by
  simp only [reset, flush_map, List.nil_append, flush]

/-- Without a closing delimiter the entire remaining block is still transformed. -/
theorem reset_last (f : List D → List D) (v : List D) :
    reset f (v.map some) = (f v).map some := by
  simpa [reset, flush] using flush_map f [] v []

/-- Induct on complete runs followed by a possibly empty final run. -/
theorem blocks_induction {P : List (Option D) → Prop}
    (last : ∀ v : List D, P (v.map some))
    (step : ∀ (v : List D) (xs : List (Option D)), P xs → P (v.map some ++ none :: xs))
    (xs : List (Option D)) : P xs := by
  suffices aux : ∀ v : List D, P (v.map some ++ xs) by simpa using aux []
  induction xs with
  | nil => simpa using last
  | cons a xs ih =>
    intro v
    cases a with
    | none => exact step v xs (by simpa using ih [])
    | some b => simpa using ih (v ++ [b])

/-- Reset preserves lengths if the block transformation does. -/
theorem length_reset {f : List D → List D} (hlen : ∀ u, (f u).length = u.length)
    (xs : List (Option D)) : (reset f xs).length = xs.length := by
  induction xs using blocks_induction with
  | last v => simp [reset_last, hlen]
  | step v xs ih => simp [reset_block, hlen, ih]

/-- A prefix-preserving transformation stays prefix-preserving on delimited input. -/
theorem prefix_reset {f : List D → List D} (hp : ∀ u v, f u <+: f (u ++ v))
    (xs ys : List (Option D)) : reset f xs <+: reset f (xs ++ ys) := by
  induction xs using blocks_induction with
  | last u =>
    rw [reset_last]
    induction ys using blocks_induction with
    | last v =>
      rw [← List.map_append, reset_last]
      exact (hp u v).map some
    | step v ys _ =>
      rw [← List.append_assoc, ← List.map_append, reset_block]
      exact ((hp u v).map some).trans (List.prefix_append ..)
  | step v xs ih =>
    rw [reset_block, List.append_assoc, List.cons_append, reset_block]
    obtain ⟨w, hw⟩ := ih
    exact ⟨w, by simp [hw]⟩

/-- Block transformations compose even on a final unfinished block. -/
theorem reset_comp (f g : List D → List D) (xs : List (Option D)) :
    reset g (reset f xs) = reset (g ∘ f) xs := by
  induction xs using blocks_induction with
  | last v => simp only [reset_last, Function.comp_apply]
  | step v xs ih => simp only [reset_block, Function.comp_apply, ih]

/-- Resetting the identity leaves every letter and delimiter unchanged. -/
@[simp] theorem reset_id (xs : List (Option D)) : reset id xs = xs := by
  induction xs using blocks_induction with
  | last v => exact reset_last id v
  | step v xs ih => simp only [reset_block, id_eq, ih]

/-- An injective transformation stays injective after reset. -/
theorem injective_reset {g : List D → List D} (hg : Function.Injective g) :
    Function.Injective (reset g) := by
  obtain ⟨k, hk⟩ := hg.hasLeftInverse
  have hl : Function.LeftInverse (reset k) (reset g) := by
    intro xs
    rw [reset_comp, show k ∘ g = id from funext hk, reset_id]
  exact hl.injective

variable (F : I → List D → List D)

private theorem isolate (hf : Function.Injective F) (hlen : ∀ i u, (F i u).length = u.length)
    (S : Finset I) (i : I) : ∃ y : List (Option D),
      ∀ j ∈ S, reset (F j) y = reset (F i) y → j = i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert j S _ ih =>
    obtain ⟨y, hy⟩ := ih
    by_cases hji : j = i
    · subst j
      exact ⟨y, fun k hk he => (Finset.mem_insert.mp hk).elim id fun h => hy k h he⟩
    obtain ⟨v, hv⟩ := Function.ne_iff.mp (mt (@hf j i) hji)
    refine ⟨v.map some ++ none :: y, ?_⟩
    intro k hk he
    rw [reset_block, reset_block] at he
    obtain ⟨ha, hb⟩ := List.append_inj he (by simp [hlen])
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (hv (List.map_injective_iff.mpr (Option.some_injective D) ha)).elim
    exact hy k hk (List.cons.inj hb).2

open Classical in
/-- Evaluate a ternary linear combination of graph indicators on a pair of track prefixes. -/
noncomputable def pulse (x y : List (Option D)) : (I →₀ ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  Finsupp.linearCombination (ZMod 3) fun i => if x = reset (F i) y then 1 else 0

open Classical in
/-- Apply `Finsupp.linearCombination_single`: return the coefficient when the transformed
input matches the output, and zero otherwise. -/
theorem pulse_single (x y : List (Option D)) (i : I) (a : ZMod 3) :
    pulse F x y (Finsupp.single i a) = if x = reset (F i) y then a else 0 := by
  rw [pulse, Finsupp.linearCombination_single]
  split <;> simp

/-- Suppose the injective map `g` sends each `F i` to `F (σ i)` by postcomposition.
Applying `reset g` to the first track and reindexing the coefficients by `σ` leaves the pulse
unchanged for all prefixes, with no restriction on delimiter positions. -/
theorem pulse_covariant (σ : Equiv.Perm I) (g : List D → List D) (hg : Function.Injective g)
    (h : ∀ i, g ∘ F i = F (σ i)) (x y : List (Option D)) (r : I →₀ ZMod 3) :
    pulse F (reset g x) y ((Finsupp.domLCongr σ : _ ≃ₗ[ZMod 3] _) r) = pulse F x y r := by
  induction r using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add r s hr hs => rw [map_add, map_add, hr, hs, map_add]
  | single i a =>
    rw [Finsupp.domLCongr_single, pulse_single, pulse_single, ← h i, ← reset_comp]
    by_cases hx : x = reset (F i) y
    · rw [ite_eq_left (congrArg (reset g) hx), ite_eq_left hx]
    · rw [ite_eq_right ((injective_reset hg).ne hx), ite_eq_right hx]

/-- For distinct length-preserving transformations, vanishing on all pairs of equal-length
prefixes forces every coefficient to be zero. -/
theorem pulse_faithful (hf : Function.Injective F) (hlen : ∀ i u, (F i u).length = u.length)
    (r : I →₀ ZMod 3) (h : ∀ x y : List (Option D), x.length = y.length → pulse F x y r = 0) :
    r = 0 := by
  classical
  ext i
  by_cases hi : i ∈ r.support
  · obtain ⟨y, hy⟩ := isolate F hf hlen r.support i
    have he := h _ y (length_reset (hlen i) y)
    unfold pulse at he
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single_of_mem i hi] at he
    · simpa using he
    · intro j hj hji
      have hn : reset (F i) y ≠ reset (F j) y := fun e => hji (hy j hj e.symm)
      simp [hn]
  · exact Finsupp.notMem_support_iff.mp hi

end Cslib.FiniteStateConjugacy
