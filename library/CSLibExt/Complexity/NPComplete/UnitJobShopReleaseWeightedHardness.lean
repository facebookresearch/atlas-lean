/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to J2|p_ij=1;r_j|Σw_jC_j

This module proves `satDec_polyManyOneRed_unitJobShopReleaseWeighted`.

The reduction is derived here; `UnitJobShopReleaseWeightedDefs` cites the source of the NP-hardness
result. It composes the repository's SAT-to-3-COLOR reduction, the edge-gadget transducer to
well-formed graphs, and the reduction from 3-COLOR to exact 4-bin packing in
`MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal`, whose item sizes are polynomially
bounded, with the following job shop.

Let `S` be the total size of the items and `B` the bin size. Adding `L = S + B + 1` to every item
makes the items that fill a bin of size `D = B + 4 L` exactly four items that fill a bin of size
`B`. The job shop has three kinds of jobs.

* The *wall* has `2 (D + 1) p` operations, where `p` is the number of bins, and release date `0`.
  While it runs without interruption, one machine is free at each time.
* The first `2 (D + 1) p` time units split into `p` *windows* of `2 (D + 1)` time units. The *gate*
  of window `k` has two operations and release date `2 ((D + 1) k + D)`: when it runs at once, it
  leaves only the first `2 D` time units of the window free.
* An item of size `c`, with `L` added, becomes a job of `2 c` operations with weight `2 c` and
  release date `0`.

Let `V` be the total weighted completion time of the items when they fill the free time units
without interruption. The wall and the gates have weight `V + 1`, and the bound is `V` more than
their total weighted completion time when each finishes as early as it can. A schedule meeting the
bound therefore finishes the wall and every gate as early as possible, and it runs the items without
interruption in the free time units, which they fill. No item crosses a gate, so the items of each
window have total size `D`: the windows give an exact packing. Conversely, running the items of each
bin one after the other in its window meets the bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted

open Finset

-- A job `(s, c, r, w)`: `2 c` unit operations alternating the machines, the first on machine
-- `1 + s % 2`, with release date `r` and weight `w`.
private abbrev Spec := ℕ × ℕ × ℕ × ℕ

-- Starting operation `k` of job `j` at `t j k` schedules the jobs `f` with total weighted
-- completion time at most `K`.
private def Runs {J : Type*} [Fintype J] (f : J → Spec) (K : ℕ) (t : J → ℕ → ℕ) : Prop :=
  (∀ j k, k + 1 < 2 * (f j).2.1 → t j k < t j (k + 1)) ∧
  (∀ j, (f j).2.2.1 ≤ t j 0) ∧
  (∀ j j' k k', k < 2 * (f j).2.1 → k' < 2 * (f j').2.1 →
    ((f j).1 + k) % 2 = ((f j').1 + k') % 2 → t j k = t j' k' → j = j' ∧ k = k') ∧
  ∑ j, (f j).2.2.2 * (t j (2 * (f j).2.1 - 1) + 1) ≤ K

/-! ### Operations of one job -/

private theorem gauss (a c : ℕ) :
    ∑ k ∈ range (2 * c), (a + k + 1) = c * (2 * a + 2 * c + 1) := by
  have h := sum_range_id_mul_two (2 * c + 1)
  rw [sum_range_succ', Nat.add_sub_cancel] at h
  simp only [Nat.add_assoc, sum_add_distrib, sum_const, card_range, smul_eq_mul] at h ⊢
  linarith

-- Starts that increase lie at least as far apart as their operations.
private theorem add_le_run {u : ℕ → ℕ} {n : ℕ} (hu : ∀ k, k + 1 < n → u k < u (k + 1))
    (k d : ℕ) (h : k + d < n) : u k + d ≤ u (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := ih (by omega)
    have h₂ : u (k + d) < u (k + (d + 1)) := hu (k + d) (by omega)
    omega

-- A job that finishes as early as its release date allows runs without interruption.
private theorem run_tight {u : ℕ → ℕ} {n r : ℕ} (hu : ∀ k, k + 1 < n → u k < u (k + 1))
    (hr : r ≤ u 0) (he : u (n - 1) + 1 ≤ r + n) (k : ℕ) (hk : k < n) : u k = r + k := by
  have h₁ := add_le_run hu 0 k (by omega)
  have h₂ := add_le_run hu k (n - 1 - k) (by omega)
  rw [show k + (n - 1 - k) = n - 1 by omega] at h₂
  rw [Nat.zero_add] at h₁
  omega

-- For the sum of its start times, the weighted completion time of an item is least when it runs
-- without interruption.
private theorem run_cost {u : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (hu : ∀ k, k + 1 < 2 * c → u k < u (k + 1)) :
    ∑ k ∈ range (2 * c), (u k + 1) + c * (2 * c - 1) ≤ 2 * c * (u (2 * c - 1) + 1) ∧
    (2 * c * (u (2 * c - 1) + 1) ≤ ∑ k ∈ range (2 * c), (u k + 1) + c * (2 * c - 1) →
      ∀ k < 2 * c, u k = u 0 + k) := by
  obtain ⟨a, ha⟩ : ∃ a, u (2 * c - 1) + 1 = a + 2 * c := by
    have := add_le_run hu 0 (2 * c - 1) (by omega)
    rw [Nat.zero_add] at this
    exact ⟨u (2 * c - 1) + 1 - 2 * c, by omega⟩
  have hle : ∀ k ∈ range (2 * c), u k + 1 ≤ a + k + 1 := by
    intro k hk
    have hk' := mem_range.1 hk
    have := add_le_run hu k (2 * c - 1 - k) (by omega)
    rw [show k + (2 * c - 1 - k) = 2 * c - 1 by omega] at this
    omega
  have hcost : 2 * c * (u (2 * c - 1) + 1) =
      ∑ k ∈ range (2 * c), (a + k + 1) + c * (2 * c - 1) := by
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [gauss, ha, show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
    ring
  rw [hcost]
  refine ⟨Nat.add_le_add_right (sum_le_sum hle) _, fun h k hk => ?_⟩
  have he := (sum_eq_sum_iff_of_le hle).1
    (le_antisymm (sum_le_sum hle) (Nat.le_of_add_le_add_right h))
  have h₀ := he 0 (mem_range.2 (by omega))
  have h₁ := he k (mem_range.2 hk)
  omega

/-! ### Filling free time slots -/

-- If operations `ω` that start before `T` start in distinct free slots, there are as many free
-- slots as operations, and the total start time is at most that of all free slots, then every
-- operation starts before `T`.
private theorem fill {β : Type*} {Ω : Finset β} {F : Finset ℕ} {T : ℕ} {τ : β → ℕ}
    (hF : ∀ x ∈ F, x < T) (hmem : ∀ ω ∈ Ω, τ ω < T → τ ω ∈ F)
    (hinj : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, τ ω < T → τ ω = τ ω' → ω = ω') (hcard : F.card = Ω.card)
    (hsum : ∑ ω ∈ Ω, (τ ω + 1) ≤ ∑ x ∈ F, (x + 1)) : ∀ ω ∈ Ω, τ ω < T := by
  classical
  let G := Ω.filter fun ω => τ ω < T
  let A := Ω.filter fun ω => ¬ τ ω < T
  have hG : Set.InjOn τ G := fun ω hω ω' hω' h =>
    hinj ω (mem_filter.1 hω).1 ω' (mem_filter.1 hω').1 (mem_filter.1 hω).2 h
  have hsub : G.image τ ⊆ F := image_subset_iff.2 fun ω hω =>
    hmem ω (mem_filter.1 hω).1 (mem_filter.1 hω).2
  have h₁ : ∑ ω ∈ G, (τ ω + 1) + ∑ ω ∈ A, (τ ω + 1) = ∑ ω ∈ Ω, (τ ω + 1) :=
    sum_filter_add_sum_filter_not Ω _ _
  have h₂ : ∑ x ∈ F \ G.image τ, (x + 1) + ∑ ω ∈ G, (τ ω + 1) = ∑ x ∈ F, (x + 1) := by
    rw [← sum_sdiff hsub, sum_image hG]
  have h₃ : (F \ G.image τ).card = A.card := by
    have h := card_sdiff_add_card_eq_card hsub
    rw [card_image_of_injOn hG] at h
    have h' : G.card + A.card = Ω.card := card_filter_add_card_filter_not _
    omega
  have h₄ : ∑ x ∈ F \ G.image τ, (x + 1) ≤ A.card * T := by
    rw [← h₃, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => hF x (mem_sdiff.1 hx).1
  have h₅ : A.card * (T + 1) ≤ ∑ ω ∈ A, (τ ω + 1) := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun ω hω => by have := (mem_filter.1 hω).2; omega
  have hA : A.card = 0 := by
    rw [Nat.mul_succ] at h₅
    omega
  intro ω hω
  by_contra h
  exact (card_eq_zero.1 hA ▸ mem_filter.2 ⟨hω, h⟩ : ω ∈ (∅ : Finset β)) |> notMem_empty ω

/-! ### Windows -/

-- The time slot `x.2` of window `x.1`.
private def slot {p : ℕ} (H : ℕ) (x : (_ : Fin p) × ℕ) : ℕ := 2 * (H * x.1) + x.2

-- Windows are disjoint.
private theorem window_unique {H a b x : ℕ} (h₁ : 2 * (H * a) ≤ x) (h₂ : x < 2 * (H * (a + 1)))
    (h₃ : 2 * (H * b) ≤ x) (h₄ : x < 2 * (H * (b + 1))) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.mul_le_mul_left H (show a + 1 ≤ b by omega)
    omega
  · exact h
  · have := Nat.mul_le_mul_left H (show b + 1 ≤ a by omega)
    omega

-- A heavy weight `V + 1` leaves no room for an excess of `V` or less.
private theorem heavy {V a b B I : ℕ} (h : (V + 1) * a + ((V + 1) * b + I) ≤ (V + 1) * B + V)
    (hB : B ≤ a + b) : a + b = B ∧ I ≤ V := by
  rw [← Nat.add_assoc, ← Nat.mul_add] at h
  have he : a + b = B := by
    refine le_antisymm (Nat.lt_succ_iff.1 (not_le.1 fun hlt => ?_)) hB
    have := Nat.mul_le_mul_left (V + 1) hlt
    rw [Nat.mul_succ] at this
    omega
  rw [he] at h
  exact ⟨he, by omega⟩

-- Every time before the end of the last window lies in a window.
private theorem exists_window {H p x : ℕ} (h : x < 2 * (H * p)) :
    ∃ k : Fin p, 2 * (H * k) ≤ x ∧ x < 2 * (H * (k + 1)) := by
  have hH : 0 < H := Nat.pos_of_ne_zero fun h₀ => by simp [h₀] at h
  have e₁ := Nat.div_add_mod x (2 * H)
  have e₂ := Nat.mod_lt x (show 0 < 2 * H by omega)
  rw [Nat.mul_assoc] at e₁
  refine ⟨⟨x / (2 * H), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_assoc])⟩, by simp only; omega, ?_⟩
  simp only [Nat.mul_succ]
  omega

section Windows

variable {p H : ℕ} {ι : Type*} [Fintype ι] (D : Fin p → ℕ) (c : ι → ℕ)

-- The slots left free in the windows.
private def slots (D : Fin p → ℕ) : Finset ((_ : Fin p) × ℕ) := univ.sigma fun k => range (2 * D k)

private def free (H : ℕ) (D : Fin p → ℕ) : Finset ℕ := (slots D).image (slot H)

omit [Fintype ι] in
private theorem slot_injOn (hD : ∀ k, D k < H) : Set.InjOn (slot (p := p) H) (slots D) := by
  rintro ⟨k, s⟩ hs ⟨k', s'⟩ hs' h
  simp only [slots, coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, true_and, coe_range,
    Set.mem_Iio] at hs hs'
  simp only [slot] at h
  have h₁ := hD k
  have h₂ := hD k'
  obtain rfl := Fin.ext (window_unique (H := H) (a := k) (b := k') (x := 2 * (H * k) + s)
    (by omega) (by rw [Nat.mul_succ]; omega) (by omega) (by rw [Nat.mul_succ]; omega))
  obtain rfl : s = s' := by omega
  rfl

private theorem card_free (hD : ∀ k, D k < H) : (free H D).card = ∑ k, 2 * D k := by
  rw [free, card_image_of_injOn (slot_injOn D hD), slots, card_sigma]
  simp

private theorem sum_free (hD : ∀ k, D k < H) :
    ∑ x ∈ free H D, (x + 1) = ∑ k, D k * (4 * (H * k) + 2 * D k + 1) := by
  rw [free, sum_image (slot_injOn D hD), slots, sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  simp only [slot]
  rw [gauss]
  ring

private theorem mem_free {x : ℕ} :
    x ∈ free H D ↔ ∃ k : Fin p, 2 * (H * k) ≤ x ∧ x < 2 * (H * k + D k) := by
  simp only [free, slots, slot, mem_image, mem_sigma, mem_univ, true_and, mem_range, Sigma.exists]
  constructor
  · rintro ⟨k, s, hs, rfl⟩
    exact ⟨k, by omega, by omega⟩
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨k, x - 2 * (H * k), by omega, by omega⟩

private theorem free_lt (hD : ∀ k, D k < H) {x : ℕ} (hx : x ∈ free H D) : x < 2 * (H * p) := by
  obtain ⟨k, -, h⟩ := (mem_free D).1 hx
  have h₁ := Nat.mul_le_mul_left H (show (k : ℕ) + 1 ≤ p by omega)
  have h₂ := hD k
  rw [Nat.mul_succ] at h₁
  omega

-- Operations that start in distinct free slots, as many as there are slots, fill the slots.
private theorem sum_ops (hD : ∀ k, D k < H) (hs : ∑ i, c i = ∑ k, D k) {u : ι → ℕ → ℕ}
    (hmem : ∀ i, ∀ y < 2 * c i, u i y ∈ free H D)
    (hinj : ∀ i, ∀ y < 2 * c i, ∀ i', ∀ y' < 2 * c i', u i y = u i' y' → i = i' ∧ y = y') :
    ∑ i, ∑ y ∈ range (2 * c i), (u i y + 1) = ∑ x ∈ free H D, (x + 1) := by
  let Ω := (univ : Finset ι).sigma fun i => range (2 * c i)
  have hΩ : ∀ ω ∈ Ω, ω.2 < 2 * c ω.1 := fun ω hω => mem_range.1 (mem_sigma.1 hω).2
  have hi : Set.InjOn (fun ω : (_ : ι) × ℕ => u ω.1 ω.2) Ω := fun ω hω ω' hω' h => by
    obtain ⟨e₁, e₂⟩ := hinj ω.1 ω.2 (hΩ ω hω) ω'.1 ω'.2 (hΩ ω' hω') h
    exact Sigma.ext e₁ (heq_of_eq e₂)
  have h : Ω.image (fun ω => u ω.1 ω.2) = free H D :=
    eq_of_subset_of_card_le (image_subset_iff.2 fun ω hω => hmem _ _ (hΩ ω hω)) (by
      rw [card_image_of_injOn hi, card_free D hD, card_sigma]
      simp only [card_range, ← mul_sum, hs, le_refl])
  rw [← h, sum_image hi]
  exact (sum_sigma _ _ fun ω : (_ : ι) × ℕ => u ω.1 ω.2 + 1).symm

-- The jobs of the construction: the wall, one gate for each window and one job for each item.
private def job (H : ℕ) (D : Fin p → ℕ) (c : ι → ℕ) (W : ℕ) : Unit ⊕ Fin p ⊕ ι → Spec
  | .inl _ => (1, H * p, 0, W)
  | .inr (.inl k) => (0, H - D k, 2 * (H * k + D k), W)
  | .inr (.inr i) => (0, c i, 0, 2 * c i)

-- The total weighted completion time of the items when they fill the free slots without
-- interruption.
private def slack (H : ℕ) (D : Fin p → ℕ) (c : ι → ℕ) : ℕ :=
  ∑ k, D k * (4 * (H * k) + 2 * D k + 1) + ∑ i, c i * (2 * c i - 1)

-- The bound: `slack` more than the weighted completion time of the wall and the gates when each
-- finishes as early as it can.
private def bound (H : ℕ) (D : Fin p → ℕ) (c : ι → ℕ) : ℕ :=
  (slack H D c + 1) * (2 * (H * p) + ∑ k : Fin p, 2 * (H * (k + 1))) + slack H D c

variable {D c}

-- A schedule meeting the bound packs the items into the windows.
private theorem packing_of_runs (hp : 0 < p) (hD : ∀ k, D k < H) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i = ∑ k, D k) {t : Unit ⊕ Fin p ⊕ ι → ℕ → ℕ}
    (ht : Runs (job H D c (slack H D c + 1)) (bound H D c) t) :
    ∃ b : ι → Fin p, ∀ k, ∑ i with b i = k, c i = D k := by
  classical
  obtain ⟨hm, hr, hx, hK⟩ := ht
  set V := slack H D c with hV
  let wall := t (.inl ())
  let gate := fun k => t (.inr (.inl k))
  let item := fun i => t (.inr (.inr i))
  have hwm : ∀ k, k + 1 < 2 * (H * p) → wall k < wall (k + 1) := hm (.inl ())
  have hgm : ∀ j k, k + 1 < 2 * (H - D j) → gate j k < gate j (k + 1) := fun j => hm (.inr (.inl j))
  have him : ∀ i k, k + 1 < 2 * c i → item i k < item i (k + 1) := fun i => hm (.inr (.inr i))
  have hgr : ∀ k, 2 * (H * k + D k) ≤ gate k 0 := fun k => hr (.inr (.inl k))
  have hHp : 0 < H * p := Nat.mul_pos (by have := hD ⟨0, hp⟩; omega) hp
  -- The heavy jobs finish as early as they can.
  have hw : 2 * (H * p) ≤ wall (2 * (H * p) - 1) + 1 := by
    have := add_le_run hwm 0 (2 * (H * p) - 1) (by omega)
    rw [Nat.zero_add] at this
    omega
  have hg : ∀ k, 2 * (H * (k + 1)) ≤ gate k (2 * (H - D k) - 1) + 1 := fun k => by
    have h₁ := hD k
    have h₂ := add_le_run (hgm k) 0 (2 * (H - D k) - 1) (by omega)
    have h₃ := hgr k
    rw [Nat.zero_add] at h₂
    rw [Nat.mul_succ]
    omega
  have hcost : (V + 1) * (wall (2 * (H * p) - 1) + 1) +
      ((V + 1) * ∑ k, (gate k (2 * (H - D k) - 1) + 1) +
        ∑ i, 2 * c i * (item i (2 * c i - 1) + 1)) ≤
      (V + 1) * (2 * (H * p) + ∑ k : Fin p, 2 * (H * (k + 1))) + V := by
    rw [mul_sum]
    simpa [Fintype.sum_sum_type, job, bound] using hK
  have hgs : ∑ k : Fin p, 2 * (H * (k + 1)) ≤ ∑ k, (gate k (2 * (H - D k) - 1) + 1) :=
    sum_le_sum fun k _ => hg k
  obtain ⟨htight, hI⟩ := heavy hcost (Nat.add_le_add hw hgs)
  have hwe : ∀ k < 2 * (H * p), wall k = k := fun k hk => by
    have := run_tight hwm (Nat.zero_le _) (by omega) k hk
    omega
  have hge : ∀ k, ∀ s < 2 * (H - D k), gate k s = 2 * (H * k + D k) + s := by
    have h := (sum_eq_sum_iff_of_le fun k _ => hg k).1 (show ∑ k : Fin p, 2 * (H * (k + 1)) =
      ∑ k, (gate k (2 * (H - D k) - 1) + 1) by omega)
    intro k s hs
    refine run_tight (hgm k) (hgr k) ?_ s hs
    have h₁ := h k (mem_univ k)
    have h₂ := hD k
    rw [Nat.mul_succ] at h₁
    omega
  -- Before the end of the last window, the other jobs use distinct free slots.
  have hpar : ∀ i, ∀ y < 2 * c i, item i y < 2 * (H * p) → item i y % 2 = y % 2 := by
    intro i y hy hlt
    by_contra hne
    have h := hx (.inl ()) (.inr (.inr i)) (item i y) y hlt hy (by simp only [job]; omega)
      (hwe _ hlt)
    exact absurd h.1 (by simp)
  have hmem : ∀ i, ∀ y < 2 * c i, item i y < 2 * (H * p) → item i y ∈ free H D := by
    intro i y hy hlt
    obtain ⟨k, h₁, h₂⟩ := exists_window hlt
    refine (mem_free D).2 ⟨k, h₁, not_le.1 fun h₃ => ?_⟩
    have h₄ := hD k
    have h₅ := hpar i y hy hlt
    rw [Nat.mul_succ] at h₂
    have h := hx (.inr (.inl k)) (.inr (.inr i)) (item i y - 2 * (H * k + D k)) y
      (by simp only [job]; omega) hy (by simp only [job]; omega)
      ((hge k _ (by omega)).trans (show _ = item i y by omega))
    exact absurd h.1 (by simp)
  have hinj : ∀ i, ∀ y < 2 * c i, ∀ i', ∀ y' < 2 * c i', item i y < 2 * (H * p) →
      item i y = item i' y' → i = i' ∧ y = y' := by
    intro i y hy i' y' hy' hlt he
    have h₁ := hpar i y hy hlt
    have h₂ := hpar i' y' hy' (he ▸ hlt)
    have h := hx (.inr (.inr i)) (.inr (.inr i')) y y' hy hy' (by simp only [job]; omega) he
    exact ⟨by simpa using h.1, h.2⟩
  let Ω := (univ : Finset ι).sigma fun i => range (2 * c i)
  let τ := fun ω : (_ : ι) × ℕ => item ω.1 ω.2
  have hΩ : ∀ ω ∈ Ω, ω.2 < 2 * c ω.1 := fun ω hω => mem_range.1 (mem_sigma.1 hω).2
  have hcard : (free H D).card = Ω.card := by
    rw [card_free D hD, card_sigma]
    simp only [card_range, ← mul_sum, hs]
  have hV' : V = ∑ x ∈ free H D, (x + 1) + ∑ i, c i * (2 * c i - 1) := by
    rw [sum_free D hD]
    rfl
  have hΩs : ∑ ω ∈ Ω, (τ ω + 1) = ∑ i, ∑ y ∈ range (2 * c i), (item i y + 1) :=
    sum_sigma _ _ _
  have hrun := fun i => run_cost (hc i) (him i)
  have hsum : ∑ i, (∑ y ∈ range (2 * c i), (item i y + 1) + c i * (2 * c i - 1)) ≤
      ∑ i, 2 * c i * (item i (2 * c i - 1) + 1) := sum_le_sum fun i _ => (hrun i).1
  have hlt : ∀ i, ∀ y < 2 * c i, item i y < 2 * (H * p) := by
    have h := fill (Ω := Ω) (τ := τ) (fun x hx => free_lt D hD hx)
      (fun ω hω => hmem ω.1 ω.2 (hΩ ω hω))
      (fun ω hω ω' hω' h₁ h₂ => by
        obtain ⟨e₁, e₂⟩ := hinj ω.1 ω.2 (hΩ ω hω) ω'.1 ω'.2 (hΩ ω' hω') h₁ h₂
        exact Sigma.ext e₁ (heq_of_eq e₂)) hcard (by
          rw [sum_add_distrib, ← hΩs] at hsum
          omega)
    exact fun i y hy => h ⟨i, y⟩ (mem_sigma.2 ⟨mem_univ i, mem_range.2 hy⟩)
  have hinjΩ : Set.InjOn τ Ω := fun ω hω ω' hω' h => by
    obtain ⟨e₁, e₂⟩ := hinj ω.1 ω.2 (hΩ ω hω) ω'.1 ω'.2 (hΩ ω' hω') (hlt _ _ (hΩ ω hω)) h
    exact Sigma.ext e₁ (heq_of_eq e₂)
  -- They fill all free slots, so the cost bound is tight and none of them is interrupted.
  have hrow : ∀ i, ∀ y < 2 * c i, item i y = item i 0 + y := by
    have h : ∑ i, (∑ y ∈ range (2 * c i), (item i y + 1) + c i * (2 * c i - 1)) =
        ∑ i, 2 * c i * (item i (2 * c i - 1) + 1) := by
      refine le_antisymm hsum (hI.trans ?_)
      rw [hV', ← sum_ops D c hD hs (fun i y hy => hmem i y hy (hlt i y hy))
        (fun i y hy i' y' hy' => hinj i y hy i' y' hy' (hlt i y hy)), sum_add_distrib]
    intro i
    exact (hrun i).2 ((sum_eq_sum_iff_of_le fun i _ => (hrun i).1).1 h i (mem_univ i)).ge
  choose b hb₁ hb₂ using fun i => exists_window (hlt i 0 (by have := hc i; omega))
  have hin : ∀ i, ∀ y < 2 * c i, 2 * (H * b i) ≤ item i y ∧
      item i y < 2 * (H * b i + D (b i)) := by
    intro i y hy
    have h₀ := hD (b i)
    have h₁ := hb₁ i
    have h₂ := hb₂ i
    rw [Nat.mul_succ] at h₂
    induction y with
    | zero =>
      obtain ⟨k, h₃, h₄⟩ := (mem_free D).1 (hmem i 0 hy (hlt i 0 hy))
      have h₅ := hD k
      obtain rfl := Fin.ext (window_unique (H := H) h₁ (by rw [Nat.mul_succ]; omega) h₃
        (by rw [Nat.mul_succ]; omega))
      exact ⟨h₃, h₄⟩
    | succ y ih =>
      obtain ⟨h₃, h₄⟩ := ih (by omega)
      obtain ⟨k, h₅, h₆⟩ := (mem_free D).1 (hmem i (y + 1) hy (hlt i (y + 1) hy))
      have h₇ := hD k
      have e₁ := hrow i y (by omega)
      have e₂ := hrow i (y + 1) hy
      obtain rfl := Fin.ext (window_unique (H := H) (a := b i) (x := item i (y + 1)) (by omega)
        (by rw [Nat.mul_succ]; omega) h₅ (by rw [Nat.mul_succ]; omega))
      exact ⟨h₅, h₆⟩
  -- No window holds more than its free slots, and all of them are filled.
  have hle : ∀ k, ∑ i with b i = k, c i ≤ D k := by
    intro k
    have h : ((univ.filter fun i => b i = k).sigma fun i => range (2 * c i)).card ≤
        (Ico (2 * (H * k)) (2 * (H * k + D k))).card := by
      refine card_le_card_of_injOn τ (fun ω hω => ?_) (hinjΩ.mono fun ω hω => ?_)
      · obtain ⟨h₁, h₂⟩ := mem_sigma.1 hω
        have h₃ := hin ω.1 ω.2 (mem_range.1 h₂)
        rw [(mem_filter.1 h₁).2] at h₃
        exact mem_Ico.2 h₃
      · exact mem_sigma.2 ⟨mem_univ _, (mem_sigma.1 hω).2⟩
    rw [card_sigma, Nat.card_Ico] at h
    simp only [card_range, ← mul_sum] at h
    omega
  refine ⟨b, fun k => ?_⟩
  refine (sum_eq_sum_iff_of_le fun k _ => hle k).1 ?_ k (mem_univ k)
  rw [sum_fiberwise, hs]

-- A packing of the items into the windows gives a schedule meeting the bound.
private theorem runs_of_packing (hp : 0 < p) (hD : ∀ k, D k < H) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i = ∑ k, D k) {b : ι → Fin p} (hb : ∀ k, ∑ i with b i = k, c i = D k) :
    ∃ t, Runs (job H D c (slack H D c + 1)) (bound H D c) t := by
  classical
  -- The items of a window run one after the other, in the order of an enumeration of all items.
  let e := Fintype.equivFin ι
  let pre := fun i => ∑ j with b j = b i ∧ e j < e i, c j
  have hpre : ∀ i, pre i + c i ≤ D (b i) := by
    intro i
    rw [← hb (b i), Nat.add_comm, ← sum_insert (s := univ.filter fun j => b j = b i ∧ e j < e i)
      (by simp)]
    exact sum_le_sum_of_subset fun j hj => by
      rcases mem_insert.1 hj with rfl | hj
      · simp
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.1⟩
  have hord : ∀ i i', b i = b i' → e i < e i' → pre i + c i ≤ pre i' := by
    intro i i' h h'
    rw [Nat.add_comm, ← sum_insert (s := univ.filter fun j => b j = b i ∧ e j < e i) (by simp)]
    refine sum_le_sum_of_subset fun j hj => ?_
    rcases mem_insert.1 hj with rfl | hj
    · exact mem_filter.2 ⟨mem_univ _, h, h'⟩
    · obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hj
      exact mem_filter.2 ⟨mem_univ _, h₁.trans h, h₂.trans h'⟩
  let u := fun (i : ι) (y : ℕ) => 2 * (H * b i + pre i) + y
  have hmem : ∀ i, ∀ y < 2 * c i, u i y ∈ free H D := fun i y hy =>
    (mem_free D).2 ⟨b i, by simp only [u]; omega, by have := hpre i; simp only [u]; omega⟩
  have hinj : ∀ i, ∀ y < 2 * c i, ∀ i', ∀ y' < 2 * c i', u i y = u i' y' → i = i' ∧ y = y' := by
    intro i y hy i' y' hy' h
    simp only [u] at h
    have h₁ := hpre i
    have h₂ := hpre i'
    have h₃ := hD (b i)
    have h₄ := hD (b i')
    have hbb : b i = b i' := Fin.ext (window_unique (H := H) (a := b i) (b := b i')
      (x := 2 * (H * b i + pre i) + y) (by omega) (by rw [Nat.mul_succ]; omega) (by omega)
      (by rw [Nat.mul_succ]; omega))
    rcases lt_trichotomy (e i) (e i') with hlt | heq | hlt
    · have := hord i i' hbb hlt
      rw [hbb] at h
      omega
    · obtain rfl := e.injective heq
      exact ⟨rfl, by omega⟩
    · have := hord i' i hbb.symm hlt
      rw [hbb] at h
      omega
  refine ⟨fun
    | .inl _ => fun y => y
    | .inr (.inl k) => fun y => 2 * (H * k + D k) + y
    | .inr (.inr i) => u i, ?_, ?_, ?_, ?_⟩
  · rintro (_ | k | i) y - <;> simp only [u] <;> omega
  · rintro (_ | k | i) <;> simp only [job] <;> omega
  · rintro (_ | k | i) (_ | k' | i') y y' hy hy' hpar h <;> simp only [job] at hy hy' hpar h
    · exact ⟨rfl, h⟩
    · omega
    · simp only [u] at h; omega
    · omega
    · have h₁ := hD k
      have h₂ := hD k'
      obtain rfl := Fin.ext (window_unique (H := H) (a := k) (b := k')
        (x := 2 * (H * k + D k) + y) (by omega) (by rw [Nat.mul_succ]; omega) (by omega)
        (by rw [Nat.mul_succ]; omega))
      exact ⟨rfl, by omega⟩
    · exfalso
      simp only [u] at h
      have h₁ := hD k
      have h₂ := hD (b i')
      have h₃ := hpre i'
      obtain rfl := Fin.ext (window_unique (H := H) (a := k) (b := b i')
        (x := 2 * (H * k + D k) + y) (by omega) (by rw [Nat.mul_succ]; omega) (by omega)
        (by rw [Nat.mul_succ]; omega))
      omega
    · simp only [u] at h; omega
    · exfalso
      simp only [u] at h
      have h₁ := hD k'
      have h₂ := hD (b i)
      have h₃ := hpre i
      obtain rfl := Fin.ext (window_unique (H := H) (a := k') (b := b i)
        (x := 2 * (H * k' + D k') + y') (by omega) (by rw [Nat.mul_succ]; omega) (by omega)
        (by rw [Nat.mul_succ]; omega))
      omega
    · obtain ⟨rfl, rfl⟩ := hinj i y hy i' y' hy' h
      exact ⟨rfl, rfl⟩
  · have h : ∑ i, 2 * c i * (u i (2 * c i - 1) + 1) = slack H D c := by
      rw [slack, ← sum_free D hD, ← sum_ops D c hD hs hmem hinj, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [u]
      obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by have := hc i; omega⟩
      rw [gauss, hn, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      ring
    have h' : ∀ k, 2 * (H * k + D k) + (2 * (H - D k) - 1) + 1 = 2 * (H * (k + 1)) := fun k => by
      have := hD k
      rw [Nat.mul_succ]
      omega
    have hw : (slack H D c + 1) * (2 * (H * p) - 1 + 1) = (slack H D c + 1) * (2 * (H * p)) := by
      have : 0 < H * p := Nat.mul_pos (by have := hD ⟨0, hp⟩; omega) hp
      congr 1
      omega
    have hg : ∑ k : Fin p, (slack H D c + 1) * (2 * (H * k + D k) + (2 * (H - D k) - 1) + 1) =
        (slack H D c + 1) * ∑ k : Fin p, 2 * (H * (k + 1)) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [h' k]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [univ_unique, sum_singleton, job]
    rw [hw, hg, h, bound, mul_add, Nat.add_assoc]

end Windows

/-! ### Instances from job specifications -/

section Bridge

open JobShopScheduling

-- The `2 c` unit operations of the job `(s, c, r, w)`, alternating machines from `1 + s % 2`.
private def ops (f : Spec) : List (ℕ × ℕ) :=
  (List.range (2 * f.2.1)).map fun k => (1, 1 + (f.1 + k) % 2)

-- The instance of the jobs `fs` with the bound `K`.
private def inst (fs : List Spec) (K : ℕ) : UnitJobShopReleaseWeightedInstance :=
  ((2, fs.map ops, K), fs.map fun f => (f.2.2.1, f.2.2.2))

private theorem length_ops (f : Spec) : (ops f).length = 2 * f.2.1 := by simp [ops]

private theorem wellFormed_inst (fs : List Spec) (K : ℕ) (h : ∀ f ∈ fs, 0 < f.2.1) :
    WellFormed (inst fs K) := by
  refine ⟨rfl, ?_, ?_, ?_, by simp [inst]⟩
  · intro job hj
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hj
    have := h f hf
    rw [← List.length_pos_iff, length_ops]
    omega
  · intro job hj t ht
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hj
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
    exact ⟨rfl, by omega, by omega⟩
  · intro job hj
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hj
    rw [ops, List.isChain_map, List.isChain_range]
    intro k _
    simp only [Nat.succ_eq_add_one]
    omega

private theorem feasible_inst (fs : List Spec) (K : ℕ) (h : ∀ f ∈ fs, 0 < f.2.1) :
    UnitJobShopReleaseWeightedFeasible (inst fs K) ↔
      ∃ t, Runs (fun j : Fin (fs.map ops).length => fs[j.1]'(by simpa using j.2)) K t := by
  set F := fun j : Fin (fs.map ops).length => fs[j.1]'(by simpa using j.2) with hF
  have hc : ∀ j, 0 < (F j).2.1 := fun j => h _ (List.getElem_mem _)
  have hlen : ∀ j : Fin (fs.map ops).length, ((inst fs K).1.2.1.get j).length = 2 * (F j).2.1 :=
    fun j => by simp [F, inst, length_ops]
  have hproc : ∀ x : Task (inst fs K).1,
      taskProcessor (inst fs K).1 x = 1 + ((F x.1).1 + x.2.1) % 2 :=
    fun x => by simp [taskProcessor, inst, ops, F]
  have hlenT : ∀ x : Task (inst fs K).1, taskLength (inst fs K).1 x = 1 :=
    fun x => by simp [taskLength, inst, ops]
  have hrw : ∀ j : Fin (fs.map ops).length,
      (inst fs K).2.getD j (0, 0) = ((F j).2.2.1, (F j).2.2.2) :=
    fun j => by
      simp only [inst]
      rw [List.getD_eq_getElem _ _ (by simpa using j.2), List.getElem_map]
  constructor
  · rintro ⟨σ, hσi, -, hσc, hσr, C, hC, hK⟩
    let t : Fin (fs.map ops).length → ℕ → ℕ := fun j k =>
      if hk : k < 2 * (F j).2.1 then σ ⟨j, ⟨k, by rw [hlen]; exact hk⟩⟩ else 0
    have ht : ∀ j k (hk : k < 2 * (F j).2.1), t j k = σ ⟨j, ⟨k, by rw [hlen]; exact hk⟩⟩ :=
      fun j k hk => dite_eq_left hk
    refine ⟨t, fun j k hk => ?_, fun j => ?_, fun j j' k k' hk hk' hpar he => ?_, ?_⟩
    · rw [ht j k (by omega), ht j (k + 1) hk]
      have := hσc j ⟨k, by rw [hlen]; omega⟩ ⟨k + 1, by rw [hlen]; omega⟩ rfl
      rw [hlenT] at this
      exact this
    · rw [ht j 0 (by have := hc j; omega)]
      have := hσr j ⟨0, by rw [hlen]; have := hc j; omega⟩ rfl
      rw [hrw] at this
      exact this
    · rw [ht j k hk, ht j' k' hk'] at he
      have e := hσi _ _ (by rw [hproc, hproc]; simp only; omega) he
      exact ⟨congrArg Sigma.fst e, congrArg (fun x : Task (inst fs K).1 => x.2.1) e⟩
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hK
      rw [hrw, hC j ⟨2 * (F j).2.1 - 1, by rw [hlen]; have := hc j; omega⟩
        (by simp only; rw [hlen]; have := hc j; omega), hlenT, ht j _ (by have := hc j; omega)]
  · rintro ⟨t, htm, htr, hti, htK⟩
    refine ⟨fun x => t x.1 x.2.1, fun x x' hp he => ?_, fun x x' _ hlt => ?_,
      fun j k k' hk => ?_, fun j k hk => ?_, fun j => t j (2 * (F j).2.1 - 1) + 1,
      fun j k hk => ?_, ?_⟩
    · obtain ⟨j, k⟩ := x
      obtain ⟨j', k'⟩ := x'
      have hk : k.1 < 2 * (F j).2.1 := lt_of_lt_of_eq k.2 (hlen j)
      have hk' : k'.1 < 2 * (F j').2.1 := lt_of_lt_of_eq k'.2 (hlen j')
      rw [hproc, hproc] at hp
      obtain ⟨rfl, e⟩ := hti j j' k k' hk hk' (by simp only at hp; omega) he
      rw [Fin.ext e]
    · rw [hlenT]
      exact hlt
    · have h1 : k'.1 < 2 * (F j).2.1 := lt_of_lt_of_eq k'.2 (hlen j)
      have := htm j k (by omega)
      rw [hlenT]
      simp only [hk]
      omega
    · rw [hrw j]
      simp only [hk]
      exact htr j
    · have h2 : k.1 + 1 = 2 * (F j).2.1 := hk.trans (hlen j)
      rw [hlenT]
      simp only
      congr 2
      omega
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) htK
      rw [hrw j]

-- Specifications can be indexed by any equivalent type.
private theorem runs_equiv {J J' : Type*} [Fintype J] [Fintype J'] (e : J' ≃ J) {f : J → Spec}
    {f' : J' → Spec} (hf : ∀ x, f (e x) = f' x) {K : ℕ} :
    (∃ t, Runs f K t) ↔ ∃ t, Runs f' K t := by
  constructor
  · rintro ⟨t, h₁, h₂, h₃, h₄⟩
    refine ⟨fun x => t (e x), fun x k hk => ?_, fun x => ?_, fun x x' k k' hk hk' hp he => ?_, ?_⟩
    · rw [← hf] at hk
      exact h₁ _ k hk
    · rw [← hf]
      exact h₂ _
    · rw [← hf] at hk hp
      rw [← hf] at hk' hp
      obtain ⟨e₁, e₂⟩ := h₃ _ _ k k' hk hk' hp he
      exact ⟨e.injective e₁, e₂⟩
    · rw [← e.sum_comp] at h₄
      simpa only [hf] using h₄
  · rintro ⟨t, h₁, h₂, h₃, h₄⟩
    have hf' : ∀ j, f j = f' (e.symm j) := fun j => by rw [← hf, e.apply_symm_apply]
    refine ⟨fun j => t (e.symm j), fun j k hk => ?_, fun j => ?_, fun j j' k k' hk hk' hp he => ?_,
      ?_⟩
    · rw [hf'] at hk
      exact h₁ _ k hk
    · rw [hf']
      exact h₂ _
    · rw [hf'] at hk hp
      rw [hf'] at hk' hp
      obtain ⟨e₁, e₂⟩ := h₃ _ _ k k' hk hk' hp he
      exact ⟨e.symm.injective e₁, e₂⟩
    · rw [← e.sum_comp]
      simpa only [hf, e.symm_apply_apply] using h₄

-- The jobs: the heavy wall, `p` heavy gates, then one job for each item.
private def jobs (p H D W : ℕ) {n : ℕ} (c : Fin n → ℕ) : List Spec :=
  (1, H * p, 0, W) :: ((List.range p).map (fun k => (0, H - D, 2 * (H * k + D), W)) ++
    List.ofFn fun i => (0, c i, 0, 2 * c i))

private theorem length_jobs (p H D W : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    ((jobs p H D W c).map ops).length = 1 + (p + n) := by
  rw [List.length_map]
  unfold jobs
  simp only [List.length_cons, List.length_append, List.length_map, List.length_range,
    List.length_ofFn]
  omega

-- The position of a job in `jobs`.
private def index (p H D W : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    Unit ⊕ Fin p ⊕ Fin n → Fin ((jobs p H D W c).map ops).length
  | .inl _ => ⟨0, by rw [length_jobs]; omega⟩
  | .inr (.inl k) => ⟨k + 1, by rw [length_jobs]; omega⟩
  | .inr (.inr i) => ⟨p + i + 1, by rw [length_jobs]; omega⟩

private theorem bijective_index (p H D W : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    Function.Bijective (index p H D W c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, length_jobs]⟩
  rintro (_ | k | i) (_ | k' | i') h <;> simp only [index, Fin.mk.injEq] at h
  · rfl
  · omega
  · omega
  · omega
  · rw [Fin.ext (by omega : (k : ℕ) = k')]
  · omega
  · omega
  · omega
  · rw [Fin.ext (by omega : (i : ℕ) = i')]

private theorem jobs_index (p H D W : ℕ) {n : ℕ} (c : Fin n → ℕ) (x : Unit ⊕ Fin p ⊕ Fin n) :
    (jobs p H D W c)[(index p H D W c x).1]'(by simpa using (index p H D W c x).2) =
      job H (fun _ : Fin p => D) c W x := by
  rcases x with _ | k | i
  · rfl
  · simp only [index, jobs, job, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp)]
    simp
  · simp only [index, jobs, job, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    simp

-- An exact packing of items `c` into `p` bins of size `D` is a schedule meeting the bound.
private theorem packing_iff {p n : ℕ} (hp : 0 < p) (D : ℕ) (c : Fin n → ℕ) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i = p * D) :
    (∃ b : Fin n → Fin p, ∀ k, ∑ i with b i = k, c i = D) ↔
      WellFormed (inst (jobs p (D + 1) D (slack (D + 1) (fun _ : Fin p => D) c + 1) c)
          (bound (D + 1) (fun _ : Fin p => D) c)) ∧
        UnitJobShopReleaseWeightedFeasible (inst (jobs p (D + 1) D
          (slack (D + 1) (fun _ : Fin p => D) c + 1) c)
          (bound (D + 1) (fun _ : Fin p => D) c)) := by
  set fs := jobs p (D + 1) D (slack (D + 1) (fun _ : Fin p => D) c + 1) c
  have hpos : ∀ f ∈ fs, 0 < f.2.1 := by
    intro f hf
    simp only [fs, jobs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.mem_ofFn] at hf
    rcases hf with rfl | ⟨k, -, rfl⟩ | ⟨i, rfl⟩
    · exact Nat.mul_pos (by omega) hp
    · simp
    · exact hc i
  have hs' : ∑ i, c i = ∑ _k : Fin p, D := by simp [hs]
  have he := runs_equiv (Equiv.ofBijective _ (bijective_index p (D + 1) D
    (slack (D + 1) (fun _ : Fin p => D) c + 1) c))
    (f := fun j : Fin (fs.map ops).length => fs[j.1]'(by simpa using j.2))
    (f' := job (D + 1) (fun _ : Fin p => D) c
      (slack (D + 1) (fun _ : Fin p => D) c + 1)) (fun x => jobs_index _ _ _ _ c x)
    (K := bound (D + 1) (fun _ : Fin p => D) c)
  rw [and_iff_right (wellFormed_inst fs _ hpos), feasible_inst fs _ hpos, he]
  exact ⟨fun ⟨b, hb⟩ => runs_of_packing hp (fun _ => by omega) hc hs' hb,
    fun ⟨t, ht⟩ => packing_of_runs hp (fun _ => by omega) hc hs' ht⟩

end Bridge

/-! ### Exact 4-bin packing -/

section FourBin

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal (ExactFourBin)

private theorem sum_get (as : List ℕ) : ∑ i : Fin as.length, as.get i = as.sum := by
  rw [← List.sum_ofFn, List.ofFn_get]

-- Adding `L`, larger than the total and the bin size, to every item makes a bin of size `B + 4 L`
-- hold exactly four items.
private theorem exactFourBin_iff (p B : ℕ) (as : List ℕ) :
    ExactFourBin p B as ↔ ∃ b : Fin as.length → Fin p,
      ∀ k, ∑ i with b i = k, (as.get i + (as.sum + B + 1)) = B + 4 * (as.sum + B + 1) := by
  set L := as.sum + B + 1
  constructor
  · rintro ⟨b, h₁, h₂⟩
    refine ⟨b, fun k => ?_⟩
    rw [sum_add_distrib, h₂ k, sum_const, h₁ k, smul_eq_mul]
  · rintro ⟨b, hb⟩
    have h : ∀ k, (univ.filter fun i => b i = k).card = 4 ∧
        ∑ i with b i = k, as.get i = B := by
      intro k
      have e := hb k
      rw [sum_add_distrib, sum_const, smul_eq_mul] at e
      have hS : ∑ i with b i = k, as.get i ≤ as.sum := by
        rw [← sum_get]
        exact sum_le_sum_of_subset (filter_subset _ _)
      set n := (univ.filter fun i => b i = k).card
      have hn : n = 4 := by
        rcases lt_trichotomy n 4 with h | h | h
        · have := Nat.mul_le_mul_right L (show n ≤ 3 by omega)
          omega
        · exact h
        · have := Nat.mul_le_mul_right L (show 5 ≤ n by omega)
          omega
      exact ⟨hn, by rw [hn] at e; omega⟩
    exact ⟨b, fun k => (h k).1, fun k => (h k).2⟩

-- The padding, the bin size, the window length and the items of the job shop of `(p, B, as)`.
private def pad (B : ℕ) (as : List ℕ) : ℕ := as.sum + B + 1

private def bin (B : ℕ) (as : List ℕ) : ℕ := B + 4 * pad B as

private def item (B : ℕ) (as : List ℕ) (i : Fin as.length) : ℕ := as.get i + pad B as

-- The job shop instance of exact 4-bin packing into `p` bins of size `B`.
private def shop (p B : ℕ) (as : List ℕ) : UnitJobShopReleaseWeightedInstance :=
  inst (jobs p (bin B as + 1) (bin B as) (slack (bin B as + 1) (fun _ : Fin p => bin B as)
    (item B as) + 1) (item B as)) (bound (bin B as + 1) (fun _ : Fin p => bin B as) (item B as))

private theorem exactFourBin_iff_shop {p B : ℕ} {as : List ℕ} (hp : 0 < p)
    (hlen : as.length = 4 * p) (hsum : as.sum = p * B) :
    ExactFourBin p B as ↔
      WellFormed (shop p B as) ∧ UnitJobShopReleaseWeightedFeasible (shop p B as) := by
  rw [exactFourBin_iff]
  refine packing_iff hp (bin B as) (item B as) (fun i => by simp [item, pad]) ?_
  simp only [item, sum_add_distrib, sum_get, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    hlen, hsum, bin]
  ring

end FourBin

/-! ### The 3-COLOR reduction to exact 4-bin packing -/

section Triples

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

-- The next lemmas give the length, the range and the coordinate counts of `colorTriples`.
private theorem colorTriples_length (n : ℕ) (es : List (ℕ × ℕ)) :
    (colorTriples n es).length = (9 * n + 3) * es.length := by
  simp only [colorTriples, freeTriples, passTriples, absorbTriples, portTriples, List.length_append,
    List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

-- The triple of the vertex `v` at the edge `x.1` with position `x.2` in `portTriples`.
private def port (n m c v : ℕ) (x : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  if v = x.1.1 then
    (3 * n * m + x.2 * (n + 1), 3 * n * m + x.2 * (n + 1) + c, 3 * (x.2 * n + v) + c)
  else if v = x.1.2 then
    (3 * n * m + x.2 * (n + 1) + 1, 3 * n * m + x.2 * (n + 1) + c, 3 * (x.2 * n + v) + c)
  else
    (3 * n * m + x.2 * (n + 1) + 3 + dummyRank x.1.1 x.1.2 v,
      3 * n * m + x.2 * (n + 1) + 3 + dummyRank x.1.1 x.1.2 v, 3 * (x.2 * n + v) + c)

private theorem portTriples_eq (n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ) :
    portTriples n es c =
      (List.range n).flatMap fun v => es.zipIdx.map (port n es.length c v) := by
  unfold portTriples
  refine List.flatMap_congr fun v _ => List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₁
  simp [port, List.getElem_zipIdx, List.getElem?_eq_getElem h₁]

-- The coordinates are grid elements `3 (e n + v) + c`, below `3 n m`, and block elements
-- `3 n m + e (n + 1) + r`.
private theorem grid_lt {n m e v c : ℕ} (he : e < m) (hv : v < n) (hc : c < 3) :
    3 * (e * n + v) + c < 3 * n * m :=
  calc 3 * (e * n + v) + c < 3 * ((e + 1) * n) := by rw [Nat.succ_mul e]; omega
    _ ≤ 3 * (m * n) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right n he)
    _ = 3 * n * m := by ring

private theorem block_lt {n m e r : ℕ} (he : e < m) (hr : r ≤ n) :
    3 * n * m + e * (n + 1) + r < (4 * n + 1) * m :=
  calc 3 * n * m + e * (n + 1) + r < 3 * n * m + (e + 1) * (n + 1) := by rw [Nat.succ_mul e]; omega
    _ ≤ 3 * n * m + m * (n + 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
    _ = (4 * n + 1) * m := by ring

private theorem cut_le (n m : ℕ) : 3 * n * m ≤ (4 * n + 1) * m := Nat.mul_le_mul_right _ (by omega)

private theorem exists_grid {n m i : ℕ} (hn : 0 < n) (hi : i < 3 * n * m) :
    ∃ e v c, e < m ∧ v < n ∧ c < 3 ∧ i = 3 * (e * n + v) + c := by
  have h₁ : i / 3 < n * m := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith
  refine ⟨i / 3 / n, i / 3 % n, i % 3, (Nat.div_lt_iff_lt_mul hn).2 (by nlinarith),
    Nat.mod_lt _ hn, Nat.mod_lt _ (by omega), ?_⟩
  have := Nat.div_add_mod (i / 3) n
  have := Nat.div_add_mod i 3
  nlinarith

private theorem exists_block {n m i : ℕ} (hi : 3 * n * m ≤ i) (hq : i < (4 * n + 1) * m) :
    ∃ e r, e < m ∧ r ≤ n ∧ i = 3 * n * m + e * (n + 1) + r := by
  obtain ⟨j, rfl⟩ : ∃ j, i = 3 * n * m + j := ⟨i - 3 * n * m, by omega⟩
  have hq' : (4 * n + 1) * m = 3 * n * m + m * (n + 1) := by ring
  refine ⟨j / (n + 1), j % (n + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega),
    Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)), ?_⟩
  have := Nat.div_add_mod j (n + 1)
  rw [Nat.mul_comm] at this
  linarith

private theorem colorTriples_lt (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ t ∈ colorTriples n es, t.1 < (4 * n + 1) * es.length ∧
      t.2.1 < (4 * n + 1) * es.length ∧ t.2.2 < (4 * n + 1) * es.length := by
  have hcq := cut_le n es.length
  intro t ht
  simp only [colorTriples, portTriples_eq, List.mem_append, freeTriples, passTriples,
    absorbTriples, List.mem_map, List.mem_flatMap, List.mem_range] at ht
  rcases ht with ((((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) |
      ((⟨v, hv, e, he, rfl⟩ | ⟨v, hv, e, he, rfl⟩) | ⟨v, hv, e, he, rfl⟩)) |
      ((⟨v, hv, e, he, rfl⟩ | ⟨v, hv, e, he, rfl⟩) | ⟨v, hv, e, he, rfl⟩)) |
      ((⟨v, hv, x, hx, rfl⟩ | ⟨v, hv, x, hx, rfl⟩) | ⟨v, hv, x, hx, rfl⟩)
  all_goals first
    | exact ⟨block_lt he (by omega), block_lt he (by omega), block_lt he (by omega)⟩
    | (have g := grid_lt (c := 2) he hv (by omega)
       have g' := grid_lt (c := 2) (Nat.mod_lt (e + 1) (show 0 < es.length by omega)) hv
         (by omega)
       have b := block_lt (r := v) he (by omega : v ≤ n)
       refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega)
    | (obtain ⟨⟨u, w⟩, e⟩ := x
       obtain ⟨he, hx'⟩ := List.mem_zipIdx' hx
       have huw := hes (u, w) (hx' ▸ List.getElem_mem he)
       have b := block_lt (n := n) (r := 2) he (by omega)
       have g := grid_lt (c := 2) he hv (by omega)
       dsimp only [port] at huw ⊢
       split_ifs with h₁ h₂
       · refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega
       · refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega
       · have hd : dummyRank u w v + 3 ≤ n := by
           unfold dummyRank
           split_ifs <;> omega
         have b' := block_lt (n := n) (r := dummyRank u w v + 3) he hd
         refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega)

-- The number of triples `t` of `l` with `f t = i`.
private abbrev count (f : ℕ × ℕ × ℕ → ℕ) (i : ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ :=
  (l.filter fun t => decide (f t = i)).length

section Count

variable {f : ℕ × ℕ × ℕ → ℕ} {i q : ℕ} {l : List (ℕ × ℕ × ℕ)} {t t' : ℕ × ℕ × ℕ}

private theorem one_le_count (ht : t ∈ l) (h : f t = i) : 1 ≤ count f i l :=
  List.length_pos_of_mem (List.mem_filter.2 ⟨ht, decide_eq_true h⟩)

private theorem two_le_count (ht : t ∈ l) (ht' : t' ∈ l) (hne : t ≠ t') (h : f t = i)
    (h' : f t' = i) : 2 ≤ count f i l := by
  rw [← card_pair hne]
  refine (card_le_card fun x hx => ?_).trans (List.toFinset_card_le _)
  rw [List.mem_toFinset, List.mem_filter]
  rcases mem_insert.1 hx with rfl | hx
  · exact ⟨ht, decide_eq_true h⟩
  · rw [mem_singleton.1 hx]
    exact ⟨ht', decide_eq_true h'⟩

private theorem sum_count (h : ∀ t ∈ l, f t < q) : ∑ i ∈ range q, count f i l = l.length := by
  have h' := Multiset.sum_count_eq_card (s := range q) (m := (l.map f : Multiset ℕ))
    fun a ha => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 ha)
      exact mem_range.2 (h t ht)
  rw [Multiset.coe_card, List.length_map] at h'
  rw [← h']
  refine sum_congr rfl fun i _ => ?_
  rw [Multiset.coe_count, List.count, List.countP_map, List.countP_eq_length_filter]
  rfl

private theorem sum_target {c : ℕ} (hc : c ≤ q) :
    ∑ i ∈ range q, (if i < c then 2 else 3) = 3 * q - c := by
  have h : ∀ k, ∑ i ∈ range k, (if i < c then 2 else 3) = 2 * min k c + 3 * (k - min k c) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      split_ifs <;> omega
  rw [h, Nat.min_eq_right hc]
  omega

end Count

-- The count over the four families of `colorTriples` with the last argument `c`.
private def layer (f : ℕ × ℕ × ℕ → ℕ) (i n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ) : ℕ :=
  count f i (freeTriples n es.length c) + count f i (passTriples n es.length c) +
    count f i (absorbTriples n es.length c) + count f i (portTriples n es c)

private theorem count_colorTriples (f : ℕ × ℕ × ℕ → ℕ) (i n : ℕ) (es : List (ℕ × ℕ)) :
    count f i (colorTriples n es) = ∑ c ∈ range 3, layer f i n es c := by
  simp only [count, layer, colorTriples, List.filter_append, List.length_append, sum_range_succ,
    sum_range_zero]
  omega

private theorem le_count_of_layer {f : ℕ × ℕ × ℕ → ℕ} {i n k c : ℕ} {es : List (ℕ × ℕ)}
    (hc : c < 3) (h : k ≤ layer f i n es c) : k ≤ count f i (colorTriples n es) :=
  (h.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hc))).trans_eq
    (count_colorTriples f i n es).symm

private theorem three_le_count {f : ℕ × ℕ × ℕ → ℕ} {i n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ c, 1 ≤ layer f i n es c) : 3 ≤ count f i (colorTriples n es) :=
  (card_nsmul_le_sum (range 3) _ 1 fun c _ => h c).trans_eq (count_colorTriples f i n es).symm

section Members

variable {n m c e v : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_freeTriples (he : e < m) :
    (3 * n * m + e * (n + 1) + 2, 3 * n * m + e * (n + 1) + c, 3 * n * m + e * (n + 1) + n) ∈
      freeTriples n m c := by
  simp only [freeTriples, List.mem_map, List.mem_range]
  exact ⟨e, he, rfl⟩

private theorem mem_passTriples (he : e < m) (hv : v < n) :
    (3 * (e * n + v) + c, 3 * (e * n + v) + c, 3 * n * m + e * (n + 1) + v) ∈ passTriples n m c :=
  List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩

private theorem mem_absorbTriples (he : e < m) (hv : v < n) :
    (3 * (e * n + v) + c, 3 * (((e + 1) % m) * n + v) + c, 3 * (e * n + v) + c) ∈
      absorbTriples n m c :=
  List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩

private theorem mem_portTriples (he : e < es.length) (hv : v < n) :
    port n es.length c v (es[e], e) ∈ portTriples n es c := by
  rw [portTriples_eq]
  exact List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, List.mem_map_of_mem
    (List.mem_iff_getElem.2 ⟨e, by simpa using he, by simp [List.getElem_zipIdx]⟩)⟩

end Members

-- At each edge, every block element other than `r = 2` is the first coordinate of a port triple,
-- and for `3 ≤ r` also the second.
private theorem exists_port {n m r e u w : ℕ} (hr : r ≤ n) (hr2 : r ≠ 2) (hu : u < n) (hw : w < n)
    (huw : u ≠ w) : ∃ v < n, ∀ c, (port n m c v ((u, w), e)).1 = 3 * n * m + e * (n + 1) + r ∧
      (3 ≤ r → (port n m c v ((u, w), e)).2.1 = 3 * n * m + e * (n + 1) + r) := by
  rcases (show r = 0 ∨ r = 1 ∨ 3 ≤ r by omega) with rfl | rfl | h
  · exact ⟨u, hu, fun c => by simp [port]⟩
  · exact ⟨w, hw, fun c => by simp [port, Ne.symm huw]⟩
  · obtain ⟨v, hv, hvu, hvw, hd⟩ : ∃ v, v < n ∧ v ≠ u ∧ v ≠ w ∧ dummyRank u w v = r - 3 := by
      refine ⟨if r - 3 < min u w then r - 3 else if r - 2 < max u w then r - 2 else r - 1, ?_⟩
      unfold dummyRank
      split_ifs <;> omega
    exact ⟨v, hv, fun c => by simp only [port, hvu, hvw, ite_false, hd]; omega⟩

-- Each coordinate takes every grid element at least twice and every block element at least three
-- times.
private theorem le_count_fst (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (i : ℕ) (hi : i < (4 * n + 1) * es.length) :
    (if i < 3 * n * es.length then 2 else 3) ≤ count (fun t => t.1) i (colorTriples n es) := by
  split_ifs with hc
  · obtain ⟨e, v, c, he, hv, hc3, rfl⟩ := exists_grid (by omega) hc
    refine le_count_of_layer hc3 ?_
    have h₁ := one_le_count (f := fun t => t.1) (i := 3 * (e * n + v) + c)
      (mem_passTriples (c := c) he hv) rfl
    have h₂ := one_le_count (f := fun t => t.1) (i := 3 * (e * n + v) + c)
      (mem_absorbTriples (c := c) he hv) rfl
    unfold layer
    omega
  · obtain ⟨e, r, he, hr, rfl⟩ := exists_block (by omega) hi
    refine three_le_count fun c => ?_
    unfold layer
    by_cases hr2 : r = 2
    · subst hr2
      have := one_le_count (f := fun t => t.1) (i := 3 * n * es.length + e * (n + 1) + 2)
        (mem_freeTriples (c := c) he) rfl
      omega
    · obtain ⟨hu, hw, huw⟩ := hes _ (List.getElem_mem he)
      obtain ⟨v, hv, hP⟩ := exists_port (m := es.length) (e := e) hr hr2 hu hw huw
      have := one_le_count (f := fun t => t.1) (mem_portTriples (c := c) he hv) (hP c).1
      omega

private theorem le_count_snd (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (i : ℕ) (hi : i < (4 * n + 1) * es.length) :
    (if i < 3 * n * es.length then 2 else 3) ≤ count (fun t => t.2.1) i (colorTriples n es) := by
  split_ifs with hc
  · obtain ⟨e, v, c, he, hv, hc3, rfl⟩ := exists_grid (by omega) hc
    obtain ⟨e', he', hee⟩ : ∃ e' < es.length, (e' + 1) % es.length = e := by
      rcases e with _ | e
      · exact ⟨es.length - 1, by omega, by rw [Nat.sub_add_cancel he, Nat.mod_self]⟩
      · exact ⟨e, by omega, Nat.mod_eq_of_lt he⟩
    refine le_count_of_layer hc3 ?_
    have h₁ := one_le_count (f := fun t => t.2.1) (i := 3 * (e * n + v) + c)
      (mem_passTriples (c := c) he hv) rfl
    have h₂ := one_le_count (f := fun t => t.2.1) (i := 3 * (e * n + v) + c)
      (mem_absorbTriples (c := c) he' hv) (by simp only [hee])
    unfold layer
    omega
  · obtain ⟨e, r, he, hr, rfl⟩ := exists_block (by omega) hi
    obtain ⟨hu, hw, huw⟩ := hes _ (List.getElem_mem he)
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · refine le_count_of_layer h3 ?_
      have h₁ := one_le_count (f := fun t => t.2.1) (i := 3 * n * es.length + e * (n + 1) + r)
        (mem_freeTriples (c := r) he) rfl
      have h₂ := two_le_count (f := fun t => t.2.1)
        (i := 3 * n * es.length + e * (n + 1) + r) (mem_portTriples (c := r) he hu)
        (mem_portTriples (c := r) he hw) (by simp [port, Ne.symm huw]) (by simp [port])
        (by simp [port, Ne.symm huw])
      unfold layer
      omega
    · obtain ⟨v, hv, hP⟩ := exists_port (m := es.length) (e := e) hr (by omega) hu hw huw
      refine three_le_count fun c => ?_
      have := one_le_count (f := fun t => t.2.1) (mem_portTriples (c := c) he hv) ((hP c).2 h3)
      unfold layer
      omega

private theorem le_count_thd (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (i : ℕ)
    (hi : i < (4 * n + 1) * es.length) :
    (if i < 3 * n * es.length then 2 else 3) ≤ count (fun t => t.2.2) i (colorTriples n es) := by
  split_ifs with hc
  · obtain ⟨e, v, c, he, hv, hc3, rfl⟩ := exists_grid (by omega) hc
    refine le_count_of_layer hc3 ?_
    have h₁ := one_le_count (f := fun t => t.2.2) (i := 3 * (e * n + v) + c)
      (mem_absorbTriples (c := c) he hv) rfl
    have h₂ := one_le_count (f := fun t => t.2.2) (i := 3 * (e * n + v) + c)
      (mem_portTriples (c := c) he hv) (by unfold port; split_ifs <;> rfl)
    unfold layer
    omega
  · obtain ⟨e, r, he, hr, rfl⟩ := exists_block (by omega) hi
    refine three_le_count fun c => ?_
    unfold layer
    rcases hr.lt_or_eq with hr | rfl
    · have := one_le_count (f := fun t => t.2.2) (i := 3 * n * es.length + e * (n + 1) + r)
        (mem_passTriples (c := c) he hr) rfl
      omega
    · have := one_le_count (f := fun t => t.2.2) (i := 3 * r * es.length + e * (r + 1) + r)
        (mem_freeTriples (c := c) he) rfl
      omega

-- The lower bounds add up to the number of triples, so they are attained.
private theorem count_eq (n : ℕ) (es : List (ℕ × ℕ)) {f : ℕ × ℕ × ℕ → ℕ}
    (hf : ∀ t ∈ colorTriples n es, f t < (4 * n + 1) * es.length)
    (hle : ∀ i < (4 * n + 1) * es.length,
      (if i < 3 * n * es.length then 2 else 3) ≤ count f i (colorTriples n es)) :
    ∀ i < (4 * n + 1) * es.length,
      count f i (colorTriples n es) = if i < 3 * n * es.length then 2 else 3 := by
  intro i hi
  refine ((sum_eq_sum_iff_of_le fun i hi => hle i (mem_range.1 hi)).1 ?_ i (mem_range.2 hi)).symm
  rw [sum_count hf, sum_target (cut_le n es.length), colorTriples_length]
  refine Nat.sub_eq_of_eq_add ?_
  ring

private theorem colorTriples_count (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∀ i < (4 * n + 1) * es.length, count (fun t => t.1) i (colorTriples n es) =
      if i < 3 * n * es.length then 2 else 3) ∧
    (∀ i < (4 * n + 1) * es.length, count (fun t => t.2.1) i (colorTriples n es) =
      if i < 3 * n * es.length then 2 else 3) ∧
    (∀ i < (4 * n + 1) * es.length, count (fun t => t.2.2) i (colorTriples n es) =
      if i < 3 * n * es.length then 2 else 3) := by
  have hb := colorTriples_lt n es hn hes
  exact ⟨count_eq n es (fun t ht => (hb t ht).1) (le_count_fst n es hn hes),
    count_eq n es (fun t ht => (hb t ht).2.1) (le_count_snd n es hn hes),
    count_eq n es (fun t ht => (hb t ht).2.2) (le_count_thd n es hn)⟩

private theorem binVal_le {q d4 d3 d2 d1 d0 : ℕ} (hq : 1 ≤ q) (h4 : d4 ≤ 85) (h3 : d3 < q)
    (h2 : d2 < q) (h1 : d1 < q) (h0 : d0 ≤ 8) : binVal q d4 d3 d2 d1 d0 ≤ 1000 * (4 * q) ^ 3 := by
  unfold binVal
  set R := 4 * q
  have hR : 4 ≤ R := by omega
  have e4 := Nat.mul_le_mul_right (9 * R ^ 3) h4
  have e3 := Nat.mul_le_mul_right (9 * R ^ 2) (show d3 ≤ R by omega)
  have e2 := Nat.mul_le_mul_right (9 * R) (show d2 ≤ R by omega)
  have e1 := Nat.mul_le_mul_right 9 (show d1 ≤ R by omega)
  have r1 : R ≤ R ^ 2 := by nlinarith
  have r2 : R ^ 2 ≤ R ^ 3 := by nlinarith
  nlinarith

private theorem fourBinItems_le {q cut : ℕ} {ts : List (ℕ × ℕ × ℕ)} (hq : 1 ≤ q)
    (hts : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) :
    ∀ a ∈ fourBinItems q cut ts, a ≤ 1000 * (4 * q) ^ 3 := by
  intro a ha
  simp only [fourBinItems, List.mem_append, xItems, yItems, zItems, tItems, List.mem_flatMap,
    List.mem_range, List.mem_map] at ha
  rcases ha with ((⟨i, hi, ha⟩ | ⟨i, hi, ha⟩) | ⟨i, hi, ha⟩) | ⟨t, ht, rfl⟩
  on_goal 4 =>
    obtain ⟨h1, h2, h3⟩ := hts t ht
    exact binVal_le hq (by norm_num) h3 h2 h1 (by norm_num)
  all_goals
    split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl | rfl <;>
      exact binVal_le hq (by norm_num) (by omega) (by omega) (by omega) (by norm_num)

-- The graph is 3-colorable exactly when the items have an exact 4-bin packing.
private theorem colorable_iff (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (Cslib.Complexity.Karp.edgeGraph n es).Colorable 3 ↔
      ExactFourBin (colorTriples n es).length (binTarget ((4 * n + 1) * es.length))
        (fourBinItems ((4 * n + 1) * es.length) (3 * n * es.length) (colorTriples n es)) := by
  have hq : 1 ≤ (4 * n + 1) * es.length := Nat.mul_pos (by omega) hm
  obtain ⟨hx, hy, hz⟩ := colorTriples_count n es hn hes
  exact (colorable_iff_threeDM n es hn hm hes).trans
    (threeDM_iff_exactFourBin _ _ _ hq (colorTriples_lt n es hn hes) hx hy hz)

end Triples

/-! ### The encoder -/

section Encoder

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.PolynomialEncoding BitstringEncoding

-- The input of the encoder: a list of bits, as many as the vertex count needs, and a graph.
private abbrev In := List Bool × ℕ × List (ℕ × ℕ) × ℕ

-- The vertex count, capped at four times the number of bits.
private def nV (a : In) : ℕ := a.2.1 - (a.2.1 - 4 * a.1.length)

-- The edges, the parameters `q` and `cut`, the triples and the items of the packing instance.
private def eV (a : In) : List (ℕ × ℕ) := a.2.2.1

private def qV (a : In) : ℕ := (4 * nV a + 1) * (eV a).length

private def cutV (a : In) : ℕ := 3 * nV a * (eV a).length

private def tsV (a : In) : List (ℕ × ℕ × ℕ) := colorTriples (nV a) (eV a)

private def asV (a : In) : List ℕ := fourBinItems (qV a) (cutV a) (tsV a)

-- As many bits as the bound of `fourBinItems_le` on the item sizes.
private def bigV (a : In) : List Bool := (List.range (1000 * (4 * qV a) ^ 3)).map fun _ => true

-- The number `v` in unary, cut at the length of `U`.
private def unary (U : List Bool) (v : ℕ) : List Bool :=
  (List.range U.length).flatMap fun k => if k < v then [true] else []

-- The items, the bin size, the padding and the window length in unary.
private def asU (a : In) : List (List Bool) := (asV a).map (unary (bigV a))

private def BU (a : In) : List Bool := unary (bigV a) (binTarget (qV a))

private def LU (a : In) : List Bool := (asU a).flatten ++ BU a ++ [true]

private def HU (a : In) : List Bool := BU a ++ LU a ++ LU a ++ LU a ++ LU a ++ [true]

-- The number of windows, their length `D` and the slack.
private def pV (a : In) : ℕ := (tsV a).length

private def DV (a : In) : ℕ := (BU a).length + 4 * (LU a).length

private def slackV (a : In) : ℕ :=
  DV a * (2 * (DV a + 1) * (pV a * (pV a - 1)) + pV a * (2 * DV a + 1)) +
    ((asV a).map fun v => (v + (LU a).length) * (2 * (v + (LU a).length) - 1)).sum

-- The job shop instance, written with the lists above.
private def encode (a : In) : UnitJobShopReleaseWeightedInstance :=
  ((2, ((List.range ((tsV a).flatMap fun _ => HU a ++ HU a).length).map
        fun k => (1, 1 + (1 + k) % 2)) ::
      (((tsV a).map fun _ => [(1, 1), (1, 2)]) ++
        (asU a).map fun u =>
          (List.range ((u ++ LU a) ++ (u ++ LU a)).length).map fun k => (1, 1 + k % 2)),
    (slackV a + 1) * (2 * (DV a + 1) * pV a + (DV a + 1) * (pV a * (pV a + 1))) + slackV a),
   (0, slackV a + 1) ::
      (((List.range (pV a)).map fun k => (2 * ((DV a + 1) * k + DV a), slackV a + 1)) ++
        (asV a).map fun v => (0, 2 * (v + (LU a).length))))

private theorem unary_eq (U : List Bool) (v : ℕ) :
    unary U v = List.replicate (min v U.length) true := by
  rw [unary]
  induction U.length with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    by_cases h : N < v
    · rw [Nat.min_eq_right (by omega : N ≤ v), Nat.min_eq_right (by omega : N + 1 ≤ v)]
      simp [h, List.replicate_succ']
    · rw [Nat.min_eq_left (by omega : v ≤ N), Nat.min_eq_left (by omega : v ≤ N + 1)]
      simp [h]

-- The sums over the gates, in closed form.
private theorem sum_gates (p D : ℕ) :
    ∑ k : Fin p, D * (4 * ((D + 1) * k) + 2 * D + 1) =
      D * (2 * (D + 1) * (p * (p - 1)) + p * (2 * D + 1)) := by
  have h := Finset.sum_range_id_mul_two p
  have e : ∀ k : ℕ, D * (4 * ((D + 1) * k) + 2 * D + 1) = 4 * D * (D + 1) * k + D * (2 * D + 1) :=
    fun k => by ring
  rw [Fin.sum_univ_eq_sum_range (fun k => D * (4 * ((D + 1) * k) + 2 * D + 1))]
  simp only [e]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul,
    show 4 * D * (D + 1) * ∑ i ∈ range p, i = 2 * D * (D + 1) * ((∑ i ∈ range p, i) * 2) by ring, h]
  ring

private theorem sum_gates' (p H : ℕ) :
    ∑ k : Fin p, 2 * (H * (k + 1)) = H * (p * (p + 1)) := by
  have h := Finset.sum_range_id_mul_two (p + 1)
  rw [Finset.sum_range_succ', Nat.add_sub_cancel] at h
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 * (H * (k + 1))), ← mul_sum, ← mul_sum]
  simp only [Nat.add_zero] at h
  rw [show p * (p + 1) = (p + 1) * p by ring, ← h]
  ring

private theorem encode_eq (a : In) (hb : ∀ v ∈ asV a, v ≤ 1000 * (4 * qV a) ^ 3)
    (hB : binTarget (qV a) ≤ 1000 * (4 * qV a) ^ 3) :
    encode a = shop (pV a) (binTarget (qV a)) (asV a) := by
  generalize hBdef : binTarget (qV a) = B at hB ⊢
  generalize hasdef : asV a = as at hb ⊢
  generalize hpdef : pV a = p
  have hbig : (bigV a).length = 1000 * (4 * qV a) ^ 3 := by simp [bigV]
  have hasU : asU a = as.map fun v => List.replicate v true := by
    rw [asU, hasdef]
    exact List.map_congr_left fun v hv => by rw [unary_eq, hbig, Nat.min_eq_left (hb v hv)]
  have hBU : BU a = List.replicate B true := by rw [BU, unary_eq, hbig, hBdef, Nat.min_eq_left hB]
  have hL : (LU a).length = pad B as := by
    simp only [LU, hasU, hBU, pad, List.length_append, List.length_flatten, List.map_map,
      Function.comp_def, List.length_replicate, List.map_id', List.length_singleton]
  have hD : DV a = bin B as := by
    simp only [DV, hBU, hL, List.length_replicate, bin]
  have hH : (HU a).length = bin B as + 1 := by
    simp only [HU, List.length_append, hBU, List.length_replicate, hL, List.length_singleton, bin]
    ring
  have hp : (tsV a).length = p := hpdef
  have hslack : slackV a = slack (bin B as + 1) (fun _ : Fin p => bin B as) (item B as) := by
    rw [slackV, slack, hD, hL, hpdef, hasdef, sum_gates, ← List.sum_ofFn]
    congr 2
    simp only [item, List.get_eq_getElem]
    exact (List.ofFn_getElem_eq_map as fun v => (v + pad B as) * (2 * (v + pad B as) - 1)).symm
  have hops (v : ℕ) :
      (List.range ((List.replicate v true ++ LU a) ++ (List.replicate v true ++ LU a)).length).map
        (fun k => (1, 1 + k % 2)) = ops (0, v + pad B as, 0, 2 * (v + pad B as)) := by
    rw [ops]
    simp only [List.length_append, List.length_replicate, hL, Nat.zero_add, ← two_mul]
  have hitems : (List.ofFn fun i => (0, item B as i, 0, 2 * item B as i)) =
      as.map fun v => (0, v + pad B as, 0, 2 * (v + pad B as)) :=
    List.ofFn_getElem_eq_map as fun v => (0, v + pad B as, 0, 2 * (v + pad B as))
  unfold encode shop inst jobs
  rw [hitems]
  simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def]
  refine congrArg₂ Prod.mk (congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk ?_ ?_)) ?_
  · refine congrArg₂ List.cons ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · rw [ops]
      simp only [List.length_flatMap, List.length_append, hH, List.map_const', hp,
        List.sum_replicate, smul_eq_mul]
      rw [show p * (bin B as + 1 + (bin B as + 1)) = 2 * ((bin B as + 1) * p) by ring]
    · simp only [ops, Nat.add_sub_cancel_left]
      rw [List.map_const', List.map_const', List.length_range, hp]
      rfl
    · rw [hasU, List.map_map]
      simp only [Function.comp_def, hops]
  · rw [hD, hpdef, hslack, bound, sum_gates']
    ring
  · rw [hslack, hD, hpdef, hasdef, hL]

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem polyRaw_binVal {q d4 d3 d2 d1 d0 : α → ℕ} (hq : PolyRaw q) (h4 : PolyRaw d4)
    (h3 : PolyRaw d3) (h2 : PolyRaw d2) (h1 : PolyRaw d1) (h0 : PolyRaw d0) :
    PolyRaw (fun a => binVal (q a) (d4 a) (d3 a) (d2 a) (d1 a) (d0 a)) := by
  have hR := PolyRaw.natMul (PolyRaw.const 4) hq
  have hR2 := PolyRaw.natMul hR hR
  have hR3 := PolyRaw.natMul hR hR2
  refine (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd
    (PolyRaw.natMul h4 (PolyRaw.natMul (PolyRaw.const 9) hR3))
    (PolyRaw.natMul h3 (PolyRaw.natMul (PolyRaw.const 9) hR2)))
    (PolyRaw.natMul h2 (PolyRaw.natMul (PolyRaw.const 9) hR)))
    (PolyRaw.natMul h1 (PolyRaw.const 9))) h0).congr fun a => ?_
  simp only [binVal]
  ring

-- The partial sums of a list fit in the length of its encoding.
private theorem add_sum_lt : ∀ (l : List ℕ) (c : ℕ),
    c + l.sum < 2 ^ (c.size + (bitEncode l).length)
  | [], c => c.lt_size_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  | a :: l, c => by
    have h₁ : 1 ≤ 2 ^ c.size := Nat.one_le_two_pow
    have h₂ : 1 ≤ 2 ^ (a.size + (bitEncode l).length) := Nat.one_le_two_pow
    rw [List.sum_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    calc c + (a + l.sum) < 2 ^ c.size + 2 ^ (a.size + (bitEncode l).length) :=
          Nat.add_lt_add c.lt_size_self (add_sum_lt l a)
      _ ≤ 2 ^ (c.size + (a.size + (bitEncode l).length) + 1) := by
          rw [pow_succ, pow_add 2 c.size]
          nlinarith
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

private theorem polyRaw_sum : PolyRaw (fun l : List ℕ => l.sum) := by
  have hf : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := PolyRaw.natAdd PolyRaw.fst PolyRaw.snd
  have hfold : ∀ (l : List ℕ) (c : ℕ), l.foldl (fun c a => (c, a).1 + (c, a).2) c = c + l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => intro c; simp only [List.foldl_cons, ih, List.sum_cons]; ring
  have h := PolyRaw.foldl hf Polynomial.X fun c l => by
    rw [hfold, BinaryNatEncoding.length_bitEncode, Polynomial.eval_X, PolyRaw.encode_pair,
      List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le.2 (add_sum_lt l c)
    omega
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) PolyRaw.id) h).congr fun l => by
    simp only [hfold, Nat.zero_add]

private theorem polyRaw_colorTriples {nf : α → ℕ} {ef : α → List (ℕ × ℕ)} (hn : PolyRaw nf)
    (he : PolyRaw ef) (r : Polynomial ℕ) (hr : ∀ a, nf a ≤ r.eval (bitEncode a).length) :
    PolyRaw (fun a => colorTriples (nf a) (ef a)) := by
  have hm : PolyRaw (fun a => (ef a).length) := he.comp PolyRaw.length
  have hrm : PolyRaw (fun a => List.range (ef a).length) := he.comp PolyRaw.rangeLength
  have hrn : PolyRaw (fun a => List.range (nf a)) := PolyRaw.range hn r hr
  have N1 : PolyRaw (fun p : α × ℕ => nf p.1) := PolyRaw.fst.comp hn
  have M1 : PolyRaw (fun p : α × ℕ => (ef p.1).length) := PolyRaw.fst.comp hm
  have E1 : PolyRaw (fun p : α × ℕ => p.2) := PolyRaw.snd
  have B1 : PolyRaw (fun p : α × ℕ => 3 * nf p.1 * (ef p.1).length + p.2 * (nf p.1 + 1)) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) N1) M1)
      (PolyRaw.natMul E1 (PolyRaw.natAdd N1 (PolyRaw.const 1)))
  have hfree (c : ℕ) : PolyRaw (fun a => freeTriples (nf a) (ef a).length c) :=
    PolyRaw.listMap (h := fun a => List.range (ef a).length)
      (f := fun a e => (3 * nf a * (ef a).length + e * (nf a + 1) + 2,
        3 * nf a * (ef a).length + e * (nf a + 1) + c,
        3 * nf a * (ef a).length + e * (nf a + 1) + nf a))
      hrm (PolyRaw.pair (PolyRaw.natAdd B1 (PolyRaw.const 2))
        (PolyRaw.pair (PolyRaw.natAdd B1 (PolyRaw.const c)) (PolyRaw.natAdd B1 N1)))
  have N2 : PolyRaw (fun q : (α × ℕ) × ℕ => nf q.1.1) := PolyRaw.fst.comp N1
  have M2 : PolyRaw (fun q : (α × ℕ) × ℕ => (ef q.1.1).length) := PolyRaw.fst.comp M1
  have V2 : PolyRaw (fun q : (α × ℕ) × ℕ => q.1.2) := PolyRaw.fst.comp E1
  have E2 : PolyRaw (fun q : (α × ℕ) × ℕ => q.2) := PolyRaw.snd
  have G2 (c : ℕ) : PolyRaw (fun q : (α × ℕ) × ℕ => 3 * (q.2 * nf q.1.1 + q.1.2) + c) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.natAdd (PolyRaw.natMul E2 N2) V2))
      (PolyRaw.const c)
  have B2 : PolyRaw (fun q : (α × ℕ) × ℕ =>
      3 * nf q.1.1 * (ef q.1.1).length + q.2 * (nf q.1.1 + 1)) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) N2) M2)
      (PolyRaw.natMul E2 (PolyRaw.natAdd N2 (PolyRaw.const 1)))
  have hpass (c : ℕ) : PolyRaw (fun a => passTriples (nf a) (ef a).length c) :=
    PolyRaw.listFlatMap (h := fun a => List.range (nf a))
      (f := fun a v => (List.range (ef a).length).map fun e =>
        (3 * (e * nf a + v) + c, 3 * (e * nf a + v) + c,
          3 * nf a * (ef a).length + e * (nf a + 1) + v))
      hrn (PolyRaw.listMap (h := fun p : α × ℕ => List.range (ef p.1).length)
        (f := fun p e => (3 * (e * nf p.1 + p.2) + c, 3 * (e * nf p.1 + p.2) + c,
          3 * nf p.1 * (ef p.1).length + e * (nf p.1 + 1) + p.2))
        (PolyRaw.fst.comp hrm) (PolyRaw.pair (G2 c) (PolyRaw.pair (G2 c) (PolyRaw.natAdd B2 V2))))
  have habs (c : ℕ) : PolyRaw (fun a => absorbTriples (nf a) (ef a).length c) :=
    PolyRaw.listFlatMap (h := fun a => List.range (nf a))
      (f := fun a v => (List.range (ef a).length).map fun e =>
        (3 * (e * nf a + v) + c, 3 * (((e + 1) % (ef a).length) * nf a + v) + c,
          3 * (e * nf a + v) + c))
      hrn (PolyRaw.listMap (h := fun p : α × ℕ => List.range (ef p.1).length)
        (f := fun p e => (3 * (e * nf p.1 + p.2) + c,
          3 * (((e + 1) % (ef p.1).length) * nf p.1 + p.2) + c, 3 * (e * nf p.1 + p.2) + c))
        (PolyRaw.fst.comp hrm) (PolyRaw.pair (G2 c) (PolyRaw.pair
          (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.natAdd (PolyRaw.natMul
            (((PolyRaw.natAdd E2 (PolyRaw.const 1)).pair M2).comp BinaryNatArith.natMod_raw) N2)
              V2)) (PolyRaw.const c))
          (G2 c))))
  -- Edges with positions: `q = ((a, v), ((u, w), e))`.
  have N3 : PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) => nf q.1.1) := PolyRaw.fst.comp N1
  have M3 : PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) => (ef q.1.1).length) := PolyRaw.fst.comp M1
  have V3 : PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.2) := PolyRaw.fst.comp E1
  have U3 : PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.1) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst
  have W3 : PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.2) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd
  have E3 : PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have B3 : PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) =>
      3 * nf q.1.1 * (ef q.1.1).length + q.2.2 * (nf q.1.1 + 1)) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) N3) M3)
      (PolyRaw.natMul E3 (PolyRaw.natAdd N3 (PolyRaw.const 1)))
  have G3 (c : ℕ) :
      PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) => 3 * (q.2.2 * nf q.1.1 + q.1.2) + c) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.natAdd (PolyRaw.natMul E3 N3) V3))
      (PolyRaw.const c)
  have D3 : PolyRaw (fun q : (α × ℕ) × ((ℕ × ℕ) × ℕ) => dummyRank q.2.1.1 q.2.1.2 q.1.2) :=
    (PolyRaw.natSub (PolyRaw.natSub V3
      (PolyRaw.ite ((U3.pair V3).comp PolyRaw.natLt) (PolyRaw.const 1) (PolyRaw.const 0)))
      (PolyRaw.ite ((W3.pair V3).comp PolyRaw.natLt) (PolyRaw.const 1) (PolyRaw.const 0))).congr
        fun q => by simp only [dummyRank, decide_eq_true_eq]
  have hport (c : ℕ) : PolyRaw (fun a => portTriples (nf a) (ef a) c) :=
    (PolyRaw.listFlatMap (h := fun a => List.range (nf a))
      (f := fun a v => (ef a).zipIdx.map (port (nf a) (ef a).length c v)) hrn
      (PolyRaw.listMapIdx (h := fun p : α × ℕ => ef p.1)
        (f := fun p => port (nf p.1) (ef p.1).length c p.2) (PolyRaw.fst.comp he)
        ((PolyRaw.ite ((V3.pair U3).comp PolyRaw.natEq)
          (PolyRaw.pair B3 (PolyRaw.pair (PolyRaw.natAdd B3 (PolyRaw.const c)) (G3 c)))
          (PolyRaw.ite ((V3.pair W3).comp PolyRaw.natEq)
            (PolyRaw.pair (PolyRaw.natAdd B3 (PolyRaw.const 1))
              (PolyRaw.pair (PolyRaw.natAdd B3 (PolyRaw.const c)) (G3 c)))
            (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natAdd B3 (PolyRaw.const 3)) D3)
              (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natAdd B3 (PolyRaw.const 3)) D3)
                (G3 c))))).congr
          fun q => by simp only [port, decide_eq_true_eq]))).congr
      fun a => (portTriples_eq (nf a) (ef a) c).symm
  refine (PolyRaw.append (PolyRaw.append (PolyRaw.append
    (PolyRaw.append (PolyRaw.append (hfree 0) (hfree 1)) (hfree 2))
    (PolyRaw.append (PolyRaw.append (hpass 0) (hpass 1)) (hpass 2)))
    (PolyRaw.append (PolyRaw.append (habs 0) (habs 1)) (habs 2)))
    (PolyRaw.append (PolyRaw.append (hport 0) (hport 1)) (hport 2))).congr fun a => ?_
  rfl

-- The shape of `xItems`, `yItems` and `zItems`.
private theorem polyRaw_items {qf cf : α → ℕ} {f g : α → ℕ → ℕ}
    (hq : PolyRaw (fun a => List.range (qf a))) (hc : PolyRaw cf)
    (hf : PolyRaw (fun p : α × ℕ => f p.1 p.2)) (hg : PolyRaw (fun p : α × ℕ => g p.1 p.2)) :
    PolyRaw (fun a => (List.range (qf a)).flatMap fun i =>
      if i < cf a then [f a i, g a i] else [f a i, g a i, g a i]) :=
  PolyRaw.listFlatMap (h := fun a => List.range (qf a))
    (f := fun a i => if i < cf a then [f a i, g a i] else [f a i, g a i, g a i]) hq
    ((PolyRaw.ite ((PolyRaw.snd.pair (PolyRaw.fst.comp hc)).comp PolyRaw.natLt)
      (PolyRaw.cons hf (PolyRaw.singleton hg))
      (PolyRaw.cons hf (PolyRaw.cons hg (PolyRaw.singleton hg)))).congr
        fun p => by simp only [decide_eq_true_eq])

private theorem polyRaw_fourBinItems {qf cf : α → ℕ} {tf : α → List (ℕ × ℕ × ℕ)}
    (hq : PolyRaw qf) (hc : PolyRaw cf) (ht : PolyRaw tf) (r : Polynomial ℕ)
    (hr : ∀ a, qf a ≤ r.eval (bitEncode a).length) :
    PolyRaw (fun a => fourBinItems (qf a) (cf a) (tf a)) := by
  have hrq : PolyRaw (fun a => List.range (qf a)) := PolyRaw.range hq r hr
  have Q : PolyRaw (fun p : α × ℕ => qf p.1) := PolyRaw.fst.comp hq
  have R : PolyRaw (fun p : α × ℕ => qf p.1 - 1 - p.2) :=
    PolyRaw.natSub (PolyRaw.natSub Q (PolyRaw.const 1)) PolyRaw.snd
  have k (d : ℕ) : PolyRaw (fun _ : α × ℕ => d) := PolyRaw.const d
  have hx : PolyRaw (fun a => xItems (qf a) (cf a)) :=
    polyRaw_items (f := fun a i => binVal (qf a) 1 0 0 (qf a - 1 - i) 2)
      (g := fun a i => binVal (qf a) 1 0 0 (qf a - 1 - i) 1) hrq hc
      (polyRaw_binVal Q (k 1) (k 0) (k 0) R (k 2)) (polyRaw_binVal Q (k 1) (k 0) (k 0) R (k 1))
  have hy : PolyRaw (fun a => yItems (qf a) (cf a)) :=
    polyRaw_items (f := fun a i => binVal (qf a) 4 0 (qf a - 1 - i) 0 2)
      (g := fun a i => binVal (qf a) 4 0 (qf a - 1 - i) 0 1) hrq hc
      (polyRaw_binVal Q (k 4) (k 0) R (k 0) (k 2)) (polyRaw_binVal Q (k 4) (k 0) R (k 0) (k 1))
  have hz : PolyRaw (fun a => zItems (qf a) (cf a)) :=
    polyRaw_items (f := fun a i => binVal (qf a) 16 (qf a - 1 - i) 0 0 0)
      (g := fun a i => binVal (qf a) 16 (qf a - 1 - i) 0 0 2) hrq hc
      (polyRaw_binVal Q (k 16) R (k 0) (k 0) (k 0)) (polyRaw_binVal Q (k 16) R (k 0) (k 0) (k 2))
  have T : PolyRaw (fun p : α × (ℕ × ℕ × ℕ) => p.2) := PolyRaw.snd
  have htt : PolyRaw (fun a => tItems (qf a) (tf a)) :=
    PolyRaw.listMap (h := tf) (f := fun a t => binVal (qf a) 64 t.2.2 t.2.1 t.1 1) ht
      (polyRaw_binVal (PolyRaw.fst.comp hq) (PolyRaw.const 64) (T.comp PolyRaw.snd_snd)
        (T.comp PolyRaw.snd_fst) (T.comp PolyRaw.fst) (PolyRaw.const 1))
  exact PolyRaw.append (PolyRaw.append (PolyRaw.append hx hy) hz) htt

private theorem polyRaw_unary {U : α → List Bool} {v : α → ℕ} (hU : PolyRaw U) (hv : PolyRaw v) :
    PolyRaw (fun a => unary (U a) (v a)) :=
  PolyRaw.listFlatMap (h := fun a => List.range (U a).length)
    (f := fun a k => if k < v a then [true] else []) (hU.comp PolyRaw.rangeLength)
    ((PolyRaw.ite ((PolyRaw.snd.pair (PolyRaw.fst.comp hv)).comp PolyRaw.natLt)
      (PolyRaw.const [true]) PolyRaw.nil).congr fun p => by simp only [decide_eq_true_eq])

end Poly

-- The bits and the edges of the input are no more than the length of its encoding.
private theorem length_le_encode (a : In) :
    a.1.length ≤ (bitEncode a).length ∧ (eV a).length ≤ (bitEncode a).length := by
  have h₁ := PolyRaw.length_le_encode_list a.2.2.1
  have h₂ : (bitEncode a.1).length = 3 * a.1.length := FrameLoop.length_bitEncode_bits a.1
  rw [PolyRaw.encode_prod, PolyRaw.encode_prod a.2, PolyRaw.encode_prod a.2.2]
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, ?_⟩
  change a.2.2.1.length ≤ _
  omega

private theorem qV_le (a : In) :
    qV a ≤ ((Polynomial.C 16 * Polynomial.X + 1) * Polynomial.X : Polynomial ℕ).eval
      (bitEncode a).length := by
  obtain ⟨h₁, h₂⟩ := length_le_encode a
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, qV]
  exact Nat.mul_le_mul (by simp only [nV]; omega) h₂

private theorem polyRaw_nV : PolyRaw nV :=
  PolyRaw.natSub (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.natSub (PolyRaw.snd.comp PolyRaw.fst)
    (PolyRaw.natMul (PolyRaw.const 4) (PolyRaw.fst.comp PolyRaw.length)))

private theorem polyRaw_eV : PolyRaw eV := PolyRaw.snd.comp PolyRaw.snd_fst

private theorem polyRaw_qV : PolyRaw qV :=
  PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) polyRaw_nV) (PolyRaw.const 1))
    (polyRaw_eV.comp PolyRaw.length)

private theorem polyRaw_tsV : PolyRaw tsV :=
  polyRaw_colorTriples (nf := nV) (ef := eV) polyRaw_nV polyRaw_eV
    (Polynomial.C 4 * Polynomial.X) fun a => by
      have := (length_le_encode a).1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, nV]
      omega

private theorem polyRaw_asV : PolyRaw asV :=
  polyRaw_fourBinItems polyRaw_qV
    (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 3) polyRaw_nV) (polyRaw_eV.comp PolyRaw.length))
    polyRaw_tsV _ qV_le

private theorem polyRaw_bigV : PolyRaw bigV := by
  have hR : PolyRaw (fun a => 4 * qV a) := PolyRaw.natMul (PolyRaw.const 4) polyRaw_qV
  have hcube : PolyRaw (fun a => 1000 * (4 * qV a) ^ 3) :=
    (PolyRaw.natMul (PolyRaw.const 1000) (PolyRaw.natMul hR (PolyRaw.natMul hR hR))).congr
      fun a => by ring
  exact PolyRaw.listMap (h := fun a => List.range (1000 * (4 * qV a) ^ 3)) (f := fun _ _ => true)
    (PolyRaw.range hcube (Polynomial.C 1000 * (Polynomial.C 4 *
        ((Polynomial.C 16 * Polynomial.X + 1) * Polynomial.X)) ^ 3) fun a => by
      have := qV_le a
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at this ⊢
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ this) _))
    (PolyRaw.const true)

private theorem polyRaw_BU : PolyRaw BU :=
  polyRaw_unary polyRaw_bigV (polyRaw_binVal polyRaw_qV (PolyRaw.const 85)
    (PolyRaw.natSub polyRaw_qV (PolyRaw.const 1)) (PolyRaw.natSub polyRaw_qV (PolyRaw.const 1))
    (PolyRaw.natSub polyRaw_qV (PolyRaw.const 1)) (PolyRaw.const 5))

private theorem polyRaw_asU : PolyRaw asU :=
  PolyRaw.listMap (h := asV) (f := fun a v => unary (bigV a) v) polyRaw_asV
    (polyRaw_unary (PolyRaw.fst.comp polyRaw_bigV) PolyRaw.snd)

private theorem polyRaw_LU : PolyRaw LU :=
  PolyRaw.append (PolyRaw.append (polyRaw_asU.comp PolyRaw.flatten) polyRaw_BU)
    (PolyRaw.const [true])

private theorem polyRaw_HU : PolyRaw HU :=
  PolyRaw.append (PolyRaw.append (PolyRaw.append (PolyRaw.append
    (PolyRaw.append polyRaw_BU polyRaw_LU) polyRaw_LU) polyRaw_LU) polyRaw_LU)
    (PolyRaw.const [true])

private theorem polyRaw_pV : PolyRaw pV := polyRaw_tsV.comp PolyRaw.length

private theorem polyRaw_DV : PolyRaw DV :=
  PolyRaw.natAdd (polyRaw_BU.comp PolyRaw.length)
    (PolyRaw.natMul (PolyRaw.const 4) (polyRaw_LU.comp PolyRaw.length))

private theorem polyRaw_slackV : PolyRaw slackV := by
  have hD := polyRaw_DV
  have hp := polyRaw_pV
  have hL : PolyRaw (fun a => (LU a).length) := polyRaw_LU.comp PolyRaw.length
  exact PolyRaw.natAdd (PolyRaw.natMul hD (PolyRaw.natAdd
    (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natAdd hD (PolyRaw.const 1)))
      (PolyRaw.natMul hp (PolyRaw.natSub hp (PolyRaw.const 1))))
    (PolyRaw.natMul hp (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hD) (PolyRaw.const 1)))))
    ((PolyRaw.listMap (h := asV)
      (f := fun a v => (v + (LU a).length) * (2 * (v + (LU a).length) - 1))
      polyRaw_asV (PolyRaw.natMul (PolyRaw.natAdd PolyRaw.snd (PolyRaw.fst.comp hL))
        (PolyRaw.natSub (PolyRaw.natMul (PolyRaw.const 2)
          (PolyRaw.natAdd PolyRaw.snd (PolyRaw.fst.comp hL))) (PolyRaw.const 1)))).comp polyRaw_sum)

private theorem polyRaw_HU2 : PolyRaw (fun p : In × (ℕ × ℕ × ℕ) => HU p.1 ++ HU p.1) :=
  PolyRaw.comp (f := fun p : In × (ℕ × ℕ × ℕ) => p.1) (g := fun a => HU a ++ HU a) PolyRaw.fst
    (PolyRaw.append polyRaw_HU polyRaw_HU)

private theorem polyRaw_wall : PolyRaw (fun a =>
    (List.range ((tsV a).flatMap fun _ => HU a ++ HU a).length).map
      fun k => ((1 : ℕ), 1 + (1 + k) % 2)) :=
  PolyRaw.listMap (h := fun a => List.range ((tsV a).flatMap fun _ => HU a ++ HU a).length)
    (f := fun _ k => ((1 : ℕ), 1 + (1 + k) % 2))
    ((PolyRaw.listFlatMap (h := tsV) (f := fun a _ => HU a ++ HU a) polyRaw_tsV
      polyRaw_HU2).comp PolyRaw.rangeLength)
    (PolyRaw.pair (PolyRaw.const 1) (PolyRaw.natAdd (PolyRaw.const 1)
      (((PolyRaw.natAdd (PolyRaw.const 1) PolyRaw.snd).pair (PolyRaw.const 2)).comp
        BinaryNatArith.natMod_raw)))

private theorem polyRaw_itemOps : PolyRaw (fun a => (asU a).map fun u =>
    (List.range ((u ++ LU a) ++ (u ++ LU a)).length).map fun k => ((1 : ℕ), 1 + k % 2)) :=
  PolyRaw.listMap (h := asU)
    (f := fun a u => (List.range ((u ++ LU a) ++ (u ++ LU a)).length).map
      fun k => ((1 : ℕ), 1 + k % 2)) polyRaw_asU
    (PolyRaw.listMap
      (h := fun p : In × List Bool => List.range ((p.2 ++ LU p.1) ++ (p.2 ++ LU p.1)).length)
      (f := fun _ k => ((1 : ℕ), 1 + k % 2))
      ((PolyRaw.append (PolyRaw.append PolyRaw.snd (PolyRaw.fst.comp polyRaw_LU))
        (PolyRaw.append PolyRaw.snd (PolyRaw.fst.comp polyRaw_LU))).comp PolyRaw.rangeLength)
      (PolyRaw.pair (PolyRaw.const 1) (PolyRaw.natAdd (PolyRaw.const 1)
        ((PolyRaw.snd.pair (PolyRaw.const 2)).comp BinaryNatArith.natMod_raw))))

private theorem polyRaw_K : PolyRaw (fun a => (slackV a + 1) * (2 * (DV a + 1) * pV a +
    (DV a + 1) * (pV a * (pV a + 1))) + slackV a) :=
  PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natAdd polyRaw_slackV (PolyRaw.const 1)) (PolyRaw.natAdd
    (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natAdd polyRaw_DV (PolyRaw.const 1)))
      polyRaw_pV)
    (PolyRaw.natMul (PolyRaw.natAdd polyRaw_DV (PolyRaw.const 1))
      (PolyRaw.natMul polyRaw_pV (PolyRaw.natAdd polyRaw_pV (PolyRaw.const 1)))))) polyRaw_slackV

private theorem polyRaw_gateRW : PolyRaw (fun a => (List.range (pV a)).map fun k =>
    (2 * ((DV a + 1) * k + DV a), slackV a + 1)) :=
  PolyRaw.listMap (h := fun a => List.range (pV a))
    (f := fun a k => (2 * ((DV a + 1) * k + DV a), slackV a + 1))
    (polyRaw_tsV.comp PolyRaw.rangeLength)
    (PolyRaw.pair (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natAdd (PolyRaw.natMul
      (PolyRaw.fst.comp (PolyRaw.natAdd polyRaw_DV (PolyRaw.const 1))) PolyRaw.snd)
        (PolyRaw.fst.comp polyRaw_DV))) (PolyRaw.fst.comp (PolyRaw.natAdd polyRaw_slackV
          (PolyRaw.const 1))))

private theorem polyRaw_itemRW : PolyRaw (fun a => (asV a).map fun v =>
    ((0 : ℕ), 2 * (v + (LU a).length))) :=
  PolyRaw.listMap (h := asV) (f := fun a v => ((0 : ℕ), 2 * (v + (LU a).length))) polyRaw_asV
    (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.natMul (PolyRaw.const 2)
      (PolyRaw.natAdd PolyRaw.snd (PolyRaw.fst.comp (polyRaw_LU.comp PolyRaw.length)))))

private theorem polyRaw_encode : PolyRaw encode :=
  (PolyRaw.pair (PolyRaw.pair (PolyRaw.const 2) (PolyRaw.pair
    (PolyRaw.cons polyRaw_wall (PolyRaw.append (PolyRaw.listMap (h := tsV)
      (f := fun _ _ => [((1 : ℕ), (1 : ℕ)), (1, 2)]) polyRaw_tsV (PolyRaw.const _))
      polyRaw_itemOps))
    polyRaw_K))
    (PolyRaw.cons (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.natAdd polyRaw_slackV (PolyRaw.const 1)))
      (PolyRaw.append polyRaw_gateRW polyRaw_itemRW))).congr fun _ => rfl

end Encoder

/-! ### The reduction -/

open Cslib.Complexity.Karp GraphColoring.Hardness GraphColoring.Transducer
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.PolynomialEncoding.FrameLoop BitstringEncoding

-- The SAT-to-3-COLOR reduction always outputs at least one edge.
private theorem one_le_length_of_reduceCol {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (h : reduceCol x = encodeE n es) : 1 ≤ es.length := by
  have hd := congrArg decodeE h
  rw [decodeE_encodeE] at hd
  unfold reduceCol at hd
  split at hd
  · rename_i φ _
    rw [toCol, decodeE_encodeE, Option.some.injEq, Prod.mk.injEq] at hd
    rw [← hd.2]
    exact List.length_pos_of_mem (List.mem_reverse.2 (colGood_colSt φ).palette.1)
  · rw [noCol, decodeE_encodeE, Option.some.injEq, Prod.mk.injEq] at hd
    rw [← hd.2]
    decide

-- The graph of the reduction from a graph `(n, es)` with `1 ≤ |es|` and edges in range.
private theorem target_facts {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let a : In := (List.replicate (encodeE n es).length true, target n es)
    nV a = n + 3 * es.length ∧ eV a = gad n es ∧ 3 ≤ n + 3 * es.length ∧ 1 ≤ (gad n es).length ∧
      ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
  intro a
  have hE : n + 3 * es.length ≤ 4 * (encodeE n es).length := by
    have h : 2 * es.length ≤ (edgeBits es).length := by
      clear hm hes
      induction es with
      | nil => simp [edgeBits]
      | cons e es ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_replicate] at ih ⊢
        omega
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hg : 1 ≤ (gad n es).length := by
    cases es with
    | nil => simp at hm
    | cons e es => simp only [gad, gadget, List.length_append, List.length_cons]; omega
  refine ⟨?_, rfl, by omega, hg, fun e he' => ?_⟩
  · simp only [nV, a, target, List.length_replicate]
    omega
  · obtain ⟨-, h1, h2, h3, -⟩ :=
      (gad_good n es n le_rfl (fun e he => ⟨(hes e he).1, (hes e he).2.1⟩)).2 e he'
    exact ⟨h1, h2, h3⟩

/-- **SAT reduces to J2|p_ij=1;r_j|Σw_jC_j.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998). -/
public theorem satDec_polyManyOneRed_unitJobShopReleaseWeighted :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitJobShopReleaseWeightedDec := by
  obtain ⟨F, hF, he⟩ := polyRaw_encode
  have hU : MetaMathlibExt.ComplexityTheory.IsPolyTime fun y : List Bool =>
      bitEncode (List.replicate y.length true) := by
    simpa only [Polynomial.eval_X, Function.comp_def] using
      (Cslib.Complexity.PolynomialEncoding.polyReplicate Polynomial.X).comp
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode (α := List Bool))
  refine ⟨F ∘ (fun y => delimit (bitEncode
      (List.replicate y.length true)) ++ convF y) ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyPack hU isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hes⟩ := reduceCol_range x
  have hm := one_le_length_of_reduceCol hx
  obtain ⟨hnV, heV, hn', hm', hes'⟩ := target_facts hm hes
  set a : In := (List.replicate (encodeE n es).length true, target n es) with ha
  have hin : delimit (bitEncode
      (List.replicate (reduceCol x).length true)) ++ convF (reduceCol x) =
      bitEncode a := by
    rw [hx, convF_encodeE]
    rfl
  simp only [Function.comp_apply, hin, he]
  rw [satDec_eq_col3Dec_reduceCol, hx]
  set n' := n + 3 * es.length
  have hts : tsV a = colorTriples n' (gad n es) := by simp only [tsV, hnV, heV]
  have hq : qV a = (4 * n' + 1) * (gad n es).length := by simp only [qV, hnV, heV]
  have hcut : cutV a = 3 * n' * (gad n es).length := by simp only [cutV, hnV, heV]
  have hbounds := colorTriples_lt n' (gad n es) hn' hes'
  have hq1 : 1 ≤ qV a := by rw [hq]; exact Nat.mul_pos (by omega) hm'
  have hb : ∀ v ∈ asV a, v ≤ 1000 * (4 * qV a) ^ 3 :=
    fourBinItems_le hq1 (by rw [hts, hq]; exact hbounds)
  have hB : binTarget (qV a) ≤ 1000 * (4 * qV a) ^ 3 :=
    binVal_le hq1 (by norm_num) (by omega) (by omega) (by omega) (by norm_num)
  rw [encode_eq a hb hB]
  have hlenT : (tsV a).length = 3 * qV a - cutV a := by
    rw [hts, hq, hcut, colorTriples_length]
    refine (Nat.sub_eq_of_eq_add ?_).symm
    ring
  have hcq : cutV a ≤ qV a := by
    rw [hq, hcut]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hmx, hmy, hmz⟩ := colorTriples_count n' (gad n es) hn' hes'
  have hlen : (asV a).length = 4 * pV a := (fourBinItems_length_and_pos _ _ _ hq1 hcq hlenT).1
  have hsum : (asV a).sum = pV a * binTarget (qV a) := by
    refine fourBinItems_sum _ _ _ hq1 hcq hlenT (by rw [hts, hq]; exact hbounds) ?_ ?_ ?_
    · rw [hts, hq, hcut]; exact hmx
    · rw [hts, hq, hcut]; exact hmy
    · rw [hts, hq, hcut]; exact hmz
  have hp : 0 < pV a := by
    rw [pV, hts, colorTriples_length]
    exact Nat.mul_pos (by omega) hm'
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [unitJobShopReleaseWeightedDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [← exactFourBin_iff_shop hp hlen hsum, pV, asV, hts, hq, hcut,
    ← colorable_iff n' (gad n es) hn' hm' hes']
  have hc := colorable_target_iff hes
  change (edgeGraph n' (gad n es)).Colorable 3 ↔ _ at hc
  exact ⟨fun h => hc.2 h.2, fun h => ⟨fun e he => ⟨(hes e he).1, (hes e he).2.1⟩, hc.1 h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted
