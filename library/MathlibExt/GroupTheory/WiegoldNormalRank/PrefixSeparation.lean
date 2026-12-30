/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.Itinerary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Separating prefixes with a fixed point

Two trajectories for the whole word run in opposite directions. A third trajectory for the
prefix runs between them. For an odd prefix each slot can be prescribed independently. For an
even prefix the middle and right trajectories enter one common final slot, where distinct final
letters can reverse the order of their images. In both cases the whole word traps a fixed point
in an interval that the prefix moves off itself.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod Set

private inductive Event (n p : ℕ) where
  | left (i : Fin n)
  | middle (i : Fin p)
  | right (i : Fin n)

private def slot {n p : ℕ} : Event n p → ℤ
  | .left i => i.val
  | .middle i => n + (i.val : ℤ)
  | .right i => 2 * (n : ℤ) + p - 1 - i.val

private theorem slot_injective {n p : ℕ} : Function.Injective (@slot n p) := by
  intro e f h
  cases e <;> cases f <;> simp only [slot] at h <;>
    first | (congr 1; apply Fin.ext; omega) | (exfalso; omega)

private def index {n p : ℕ} : Event n p → ℕ
  | .left i => i.val
  | .middle i => i.val
  | .right i => i.val

private noncomputable def loc {n p : ℕ} : Event n p → ℕ → ℝ
  | .left i, d => i.val + (d : ℝ) + 7 / 8
  | .middle i, d => n + (i.val : ℝ) + d + 3 / 4
  | .right i, d => 2 * (n : ℝ) + p - i.val - d + 1 / 8

private theorem loc_mem {n p : ℕ} (e : Event n p) {d : ℕ} (h : d ≤ 1) :
    loc e d ∈ cell ((slot e : ℝ) + 1) := by
  have hd : (d : ℝ) ≤ 1 := by exact_mod_cast h
  have hp : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  cases e <;> simp only [loc, slot, cell, mem_Ioo, Int.cast_natCast, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, Int.cast_one] <;> constructor <;> linarith

variable {A : Type*} [Group A]

private abbrev follows (σ : A ∗ A →* ℝ ≃o ℝ) (g : ℕ → A) {n p : ℕ} (e : Event n p) :=
  σ (atSlot (slot e) (g (index e)))⁻¹ (loc e 0) = loc e 1

private theorem left_trace (σ : A ∗ A →* ℝ ≃o ℝ) (g : ℕ → A) {n p : ℕ}
    (hs : ∀ i : Fin n, follows σ g (Event.left (p := p) i)) :
    σ (alternatingPrefix g n)⁻¹ (7 / 8) = n + 7 / 8 := by
  simpa only [Nat.cast_zero, zero_add] using trace_prefix σ g (fun j ↦ (j : ℝ) + 7 / 8) n
    (fun i hi ↦ by simpa [follows, slot, index, loc] using hs ⟨i, hi⟩)

private theorem middle_trace (σ : A ∗ A →* ℝ ≃o ℝ) (g : ℕ → A) {n p : ℕ} (hn : n % 2 = 0)
    (hs : ∀ i : Fin p, follows σ g (Event.middle (n := n) i)) :
    σ (alternatingPrefix g p)⁻¹ (n + 3 / 4) = n + (p : ℝ) + 3 / 4 := by
  simpa only [Nat.cast_zero, add_zero] using trace_prefix σ g
    (fun j ↦ n + (j : ℝ) + 3 / 4) p (fun i hi ↦ by
      have hpar : ((n : ℤ) + i) % 2 = (i : ℤ) % 2 := by omega
      simpa [follows, slot, index, loc, atSlot, hpar, add_assoc] using hs ⟨i, hi⟩)

private theorem right_trace (σ : A ∗ A →* ℝ ≃o ℝ) (g : ℕ → A) {n p r : ℕ} (hp : p % 2 = 1)
    (hr : r ≤ n) (hs : ∀ (i : Fin n), i.val < r → follows σ g (Event.right (p := p) i)) :
    σ (alternatingPrefix g r)⁻¹ (2 * n + (p : ℝ) + 1 / 8) = 2 * n + (p : ℝ) - r + 1 / 8 := by
  simpa only [Nat.cast_zero, sub_zero] using
    trace_prefix σ g (fun j ↦ 2 * n + (p : ℝ) - j + 1 / 8) r (fun i hi ↦ by
      have hpar : (2 * (n : ℤ) + p - 1 - i) % 2 = (i : ℤ) % 2 := by omega
      simpa [follows, slot, index, loc, atSlot, hpar, sub_add_eq_sub_sub] using
        hs ⟨i, hi.trans_le hr⟩ hi)

private theorem three_traces (ρ : A →* ℝ ≃o ℝ) (g : ℕ → A) {n p : ℕ}
    (hn : n % 2 = 0) (hp : p % 2 = 1) (hpn : p ≤ n) (hg : ∀ j < n, ρ (g j) ≠ 1) :
    ∃ σ : A ∗ A →* ℝ ≃o ℝ,
      σ (alternatingPrefix g n)⁻¹ (7 / 8) = n + 7 / 8 ∧
      σ (alternatingPrefix g p)⁻¹ (n + 3 / 4) = n + (p : ℝ) + 3 / 4 ∧
      σ (alternatingPrefix g n)⁻¹ (2 * n + (p : ℝ) + 1 / 8) = n + (p : ℝ) + 1 / 8 := by
  have hletter (e : Event n p) : ρ (g (index e)) ≠ 1 := by
    cases e with
    | left i | right i => exact hg i.val i.isLt
    | middle i => exact hg i.val (i.isLt.trans_le hpn)
  obtain ⟨σ, hs⟩ := realize_slots ρ (@slot n p) slot_injective _ hletter (fun e ↦ loc e 0)
    (fun e ↦ loc e 1) (fun e ↦ loc_mem e (by decide)) (fun e ↦ loc_mem e le_rfl)
  refine ⟨σ, left_trace σ g (fun i ↦ hs (.left i)),
    middle_trace σ g hn (fun i ↦ hs (.middle i)), ?_⟩
  simpa only [show 2 * (n : ℝ) + p - n = n + p by linarith] using
    right_trace σ g hp le_rfl (fun i _ ↦ hs (.right i))

/-- A full word mapping a trapping interval inward fixes a point there. If a prefix sends even
the left endpoint strictly above the interval, it cannot fix that point. -/
public theorem trapped_fixed_not_prefix (w r : ℝ ≃o ℝ) {l u : ℝ} (hlu : l ≤ u)
    (hl : l ≤ w l) (hu : w u ≤ u) (hr : u < r l) : ∃ x : ℝ, w x = x ∧ r x ≠ x := by
  obtain ⟨x, hx, hfix⟩ := exists_mem_Icc_isFixedPt w.continuous.continuousOn hlu hl hu
  exact ⟨x, hfix, (hx.2.trans_lt (hr.trans_le (r.monotone hx.1))).ne'⟩

/-- An odd-length prefix of an even-length alternating word moves a point fixed by the whole
word in a single order-preserving action. No assumption about proper powers is needed here. -/
public theorem separate_odd_prefix (ρ : A →* ℝ ≃o ℝ) (g : ℕ → A) {n p : ℕ}
    (hn : n % 2 = 0) (hp : p % 2 = 1) (hpn : p ≤ n) (hg : ∀ j < n, ρ (g j) ≠ 1) :
    ∃ (σ : A ∗ A →* ℝ ≃o ℝ) (x : ℝ),
      σ (alternatingPrefix g n)⁻¹ x = x ∧ σ (alternatingPrefix g p)⁻¹ x ≠ x := by
  obtain ⟨σ, hL, hM, hR⟩ := three_traces ρ g hn hp hpn hg
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let w := σ (alternatingPrefix g n)⁻¹
  have hlow := w.monotone (show 7 / 8 ≤ (n : ℝ) + 3 / 4 by linarith)
  have hupp := w.monotone (show (n : ℝ) + p + 1 / 4 ≤ 2 * n + p + 1 / 8 by linarith)
  change w (7 / 8) = _ at hL
  change w (2 * n + p + 1 / 8) = _ at hR
  rw [hL] at hlow
  rw [hR] at hupp
  exact ⟨σ, trapped_fixed_not_prefix w _ (l := n + 3 / 4) (u := n + (p : ℝ) + 1 / 4)
    (by linarith) (by linarith) (by linarith) (by rw [hM]; linarith)⟩

private theorem advance_prefix (σ : A ∗ A →* ℝ ≃o ℝ) (g : ℕ → A) (k : ℕ) (x : ℝ) :
    σ (alternatingPrefix g (k + 1))⁻¹ x =
      σ (atSlot k (g k))⁻¹ (σ (alternatingPrefix g k)⁻¹ x) := by
  have eq : alternatingPrefix g (k + 1) = alternatingPrefix g k * atSlot k (g k) :=
    List.prod_range_succ _ _
  rw [eq, mul_inv_rev, map_mul, RelIso.mul_apply]

/-- An even prefix ending in a letter distinguishable from the last letter of the full word
moves a point fixed by the word. The two final motions use the same right-factor action. -/
public theorem separate_even_prefix_of_ne (ρ : A →* ℝ ≃o ℝ) (g : ℕ → A) {k p : ℕ}
    (hk : k % 2 = 1) (hp : p % 2 = 1) (hpk : p < k) (hg : ∀ j ≤ k, ρ (g j) ≠ 1)
    (hd : ρ (g p) ≠ ρ (g k)) : ∃ (σ : A ∗ A →* ℝ ≃o ℝ) (x : ℝ),
      σ (alternatingPrefix g (k + 1))⁻¹ x = x ∧ σ (alternatingPrefix g (p + 1))⁻¹ x ≠ x := by
  let n := k + 1
  have hn : n % 2 = 0 := by dsimp [n]; omega
  have hnR : (n : ℝ) = k + 1 := by simp [n]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  let last : Event n p := .right ⟨k, Nat.lt_succ_self k⟩
  have ht : slot last = (n : ℤ) + p := by simp [last, slot, n]; omega
  have htR : (slot last : ℝ) = (n : ℝ) + p := by exact_mod_cast ht
  let D := cell ((slot last : ℝ) + 1)
  let u₁ : D := ⟨(n : ℝ) + p + 3 / 4, by
    change _ < _ ∧ _ < _; rw [htR]; constructor <;> linarith⟩
  let u₂ : D := ⟨2 * (n : ℝ) + p - k + 1 / 8, by
    change _ < _ ∧ _ < _; rw [htR]; constructor <;> linarith⟩
  have hu : u₁ < u₂ := by change (_ : ℝ) < _; dsimp [u₁, u₂]; linarith
  obtain ⟨v, hv⟩ := separate_on_cell ρ (f := (g p)⁻¹) (g := (g k)⁻¹) (by simpa using hd) _ hu
  have hletter (e : Event n p) : ρ (g (index e)) ≠ 1 := by
    cases e with
    | left i | right i => exact hg i.val (Nat.le_of_lt_succ i.isLt)
    | middle i => exact hg i.val (i.isLt.trans hpk).le
  obtain ⟨σ, hs, hx⟩ := realize_slots_except ρ (@slot n p) slot_injective _ hletter
    (fun e ↦ loc e 0) (fun e ↦ loc e 1) (fun e ↦ loc_mem e (by decide))
    (fun e ↦ loc_mem e le_rfl) last v
  have hL := left_trace σ g (n := n) (p := p) (fun i ↦ hs (.left i) (by simp [last]))
  have hM := middle_trace σ g hn (p := p) (fun i ↦ hs (.middle i) (by simp [last]))
  have hR := right_trace σ g hp (show k ≤ n from Nat.le_succ _) (fun i hi ↦ hs (.right i) (by
    intro h; have he : i.val = k := congrArg Fin.val (Event.right.inj h); omega))
  have hodd : slot last % 2 = 1 := by rw [ht]; omega
  have step (j : ℕ) (hj : j % 2 = 1) (u : D) : σ (atSlot j (g j))⁻¹ u.val = (v (g j)⁻¹ u : ℝ) := by
    have hpar : (j : ℤ) % 2 ≠ 0 := by omega
    simpa [atSlot, hpar, show slot last % 2 ≠ 0 by omega] using hx (g j)⁻¹ u
  let w := σ (alternatingPrefix g n)⁻¹
  let r := σ (alternatingPrefix g (p + 1))⁻¹
  let x₂ := 2 * (n : ℝ) + p + 1 / 8
  let y₁ := (n : ℝ) + 3 / 4
  let v₂ : D := v (g k)⁻¹ u₂
  have hr : r y₁ = (v (g p)⁻¹ u₁ : ℝ) := (advance_prefix σ g p _).trans (hM ▸ step p hp u₁)
  have hw : w x₂ = v₂.val := (advance_prefix σ g k _).trans (hR ▸ step k hk u₂)
  have hlo : (n : ℝ) + p < v₂.val := by have h := v₂.property.1; change _ - 1 < _ at h; linarith
  have hup : v₂.val < (n : ℝ) + p + 2 := by have h := v₂.property.2; change _ < _ + 1 at h; linarith
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hleft := w.monotone (show 7 / 8 ≤ y₁ by dsimp [y₁]; linarith)
  change w (7 / 8) = _ at hL
  rw [hL] at hleft
  have hright := w.monotone (show v₂.val ≤ x₂ by dsimp [x₂]; linarith)
  rw [hw] at hright
  refine ⟨σ, trapped_fixed_not_prefix w r (l := y₁) (u := v₂.val) ?_ ?_ hright ?_⟩
  · dsimp [y₁]; linarith
  · exact (show y₁ ≤ (n : ℝ) + 7 / 8 by dsimp [y₁]; linarith).trans hleft
  · rw [hr]; exact hv

end MathlibExt.GroupTheory.WiegoldNormalRank
