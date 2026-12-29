/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Inventory

/-!
# A zero component is an inner product

A packet chooses a category at each position subject to its prescribed multiplicity,
then one symbol of that category. On a zero component the other two sides carry
a packet and its complement. The unused side carries all zeros.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset
open DualMatrixMultiplicationBoundsWanted.LeGallUrrutia (Accept)
open LaserMethod (cwReverse)

noncomputable section

private theorem blank_tag {k : ℕ} (hk : k ≤ 2) (x : Block) (h : weight k x = 0) : tag k x = 0 := by
  have hp := tag_bound hk x
  rw [h] at hp
  have h1 : classes k 0 = 1 := by match k with | 0 | 1 | 2 => rfl | _ + 3 => omega
  omega

private theorem blank_weight (k : ℕ) : weight k 0 = 0 := by
  match k with | 0 | 1 | _ + 2 => rfl

private theorem blank_link (k : ℕ) (x y : Block) (hx : clear k x = x) (hy : clear k y = y) :
    link k 0 x (dual k y) ↔ x = y := by
  constructor
  · intro h
    have hxy := link_forced h (blank_weight k)
    rwa [hx, dual_dual, hy] at hxy
  · rintro rfl
    have a : ∀ d : Digit, Accept 0 d (cwReverse d) := by decide +kernel
    match k with
    | 0 => exact a _
    | 1 => exact ⟨a _, a _⟩
    | _ + 2 => exact ⟨⟨a _, a _⟩, a _, a _⟩

private theorem blank_link' (k : ℕ) (x y : Block) (hx : clear k x = x) (hy : clear k y = y) :
    link k 0 (dual k x) y ↔ x = y := by
  have e := blank_link k (dual k x) (dual k y) (clear_clear k _) (clear_clear k _)
  rw [dual_dual, hy] at e
  refine e.trans ⟨fun h => ?_, congrArg _⟩
  have a := congrArg (dual k) h
  rwa [dual_dual, dual_dual, hx, hy] at a

/-- Choose the zero block, the supplied block or its dual according to the face and the zero
weights. -/
def emit (k : ℕ) (p : Weights) (s : Axis) (w : Block) : Block :=
  match s with
  | .x => if p.x = 0 then 0 else w
  | .y => if p.x = 0 then (if p.y = 0 then dual k w else w)
          else if p.y = 0 then 0 else dual k w
  | .z => if p.x = 0 then (if p.y = 0 then w else dual k w)
          else if p.y = 0 then dual k w else 0

private theorem emit_weight {k : ℕ} {p : Weights} (hk : k ≤ 2) (hp : p.terminal = true)
    (hs : p.total = 2 ^ (k + 1)) (s : Axis) (w : Block) (hw : weight k w = p.firstWeight) :
    weight k (emit k p s w) = p.get s := by
  have he := dual_weight hk w
  simp only [Weights.terminal, Bool.or_eq_true, beq_iff_eq] at hp
  unfold Weights.total at hs
  unfold Weights.firstWeight at hw
  cases s <;> simp only [emit, Weights.get] <;> split_ifs at * <;>
    first | exact hw | (rw [blank_weight]; omega) | omega

private theorem emit_tag {k : ℕ} {p : Weights} (hk : k ≤ 2) (s : Axis) (w : Block)
    (h : p.get s ≠ 0) (hp : p.terminal = true) : tag k (emit k p s w) = tag k w := by
  simp only [Weights.terminal, Bool.or_eq_true, beq_iff_eq] at hp
  cases s <;> simp only [emit, Weights.get] at * <;> split_ifs <;>
    first | rfl | exact dual_tag hk w | omega

namespace Row

variable {r : Row} {n : ℕ}

/-- Packets are equal if their underlying blocks agree at every position. -/
theorem packet_ext {p q : r.Packet n}
    (h : ∀ i, (p.2 i).val = (q.2 i).val) : p = q := by
  rcases p with ⟨p, a⟩
  rcases q with ⟨q, b⟩
  have e : p = q := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact (a i).property.2.2.symm.trans ((congrArg (tag r.source.level) (h i)).trans
      (b i).property.2.2)
  subst q
  exact congrArg (Sigma.mk p) (funext fun i => Subtype.ext (h i))

variable (hr : r.Terminal)

/-- Identify the positions of a terminal tape with the repeated positions of its leaf classes. -/
def leafOrder (hr : r.Terminal) (n : ℕ) : Fin (r.source.count * n) ≃ Positions r.freq n :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin, ← sum_mul, hr.mass])).symm

/-- Emit a terminal packet's blocks on a given face in tape order. -/
def letter (hr : r.Terminal) (s : Axis) (w : r.Packet n) : TapeOf r.source n :=
  fun j => emit r.source.level r.source.weight s (w.2 (leafOrder hr n j)).val

include hr

private theorem Terminal.leaf_hist (h : Bool) :
    r.source.hist h = if r.source.weight.label h = 0 then [r.source.count] else r.leafCounts := by
  have e : r.checkHist h = true := by
    have a := (shape_spec hr.shape).2.2.2
    cases h
    · exact a.1
    · exact a.2
  have h' := hr.leaf
  simp only [Profile.terminal, Bool.and_eq_true, Bool.not_eq_true'] at h'
  have hn : r.source.root = false := h'.1
  simp only [checkHist, hn, Bool.false_eq_true, hr.leaf, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq] at e
  exact e.2

/-- The tape emitted by a terminal row from any packet on any face is certified. -/
theorem Terminal.certified (s : Axis) (w : r.Packet n) :
    Certified r.source n s (letter hr s w) := by
  obtain ⟨hk, ht, hl⟩ := hr.level
  have wt (i : Fin (r.source.count * n)) : weight r.source.level (letter hr s w i) =
      r.source.weight.get s := emit_weight hk hl ht s _ (w.2 _).property.2.1
  refine ⟨wt, ?_⟩
  intro h hh f _
  rw [hr.leaf_hist h]
  by_cases he : r.source.weight.label h = 0
  · have hs : r.source.weight.get s = 0 := by
      rcases hh with rfl | ⟨h', _⟩
      · rwa [Weights.get_visible]
      · exact ((Weights.forced_spec h').2.1 he).elim
    have ht' (i) := blank_tag hk _ ((wt i).trans hs)
    simp only [ht', he, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [totalOf, ids, mul_comm, mul_assoc]
  · have hs : r.source.weight.get s ≠ 0 := by
      rcases hh with rfl | ⟨h', rfl⟩
      · rwa [Weights.get_visible]
      · exact (Weights.forced_spec h').2.2
    rw [ite_eq_right he]
    have ht' (j) : tag r.source.level (letter hr s w j) = (w.1.val (leafOrder hr n j)).val :=
      (emit_tag hk s _ hs hl).trans (w.2 _).property.2.2
    simp_rw [ht']
    rw [Equiv.sum_comp (leafOrder hr n) (fun i => f (w.1.val i).val),
      w.1.sum (fun i => f i.val), totalOf_sum, mul_sum]
    exact sum_congr rfl fun i _ => by simp [freq, mul_comm, mul_left_comm]

/-- Turn a packet of a terminal row into an inventory on the selected face. -/
def Terminal.send (s : Axis) (w : r.Packet n) : Inventory r.source n s :=
  ⟨letter hr s w, hr.certified s w⟩

/-- The three inventories sent by a terminal row meet exactly when the packets on the two faces
other than the first zero-weight face in x, y, z order agree. -/
theorem Terminal.encodes (x y z : r.Packet n) :
    Meet (hr.send .x x) (hr.send .y y) (hr.send .z z) ↔
      if r.source.weight.x = 0 then y = z else if r.source.weight.y = 0 then z = x else x = y := by
  unfold Meet
  have ext' {x y : r.Packet n} (h : ∀ j, (x.2 (leafOrder hr n j)).val =
      (y.2 (leafOrder hr n j)).val) : x = y := by
    refine packet_ext fun j => ?_
    obtain ⟨j, rfl⟩ := (leafOrder hr n).surjective j
    exact h j
  simp only [Terminal.send, letter]
  by_cases hx : r.source.weight.x = 0
  · by_cases hy : r.source.weight.y = 0
    · simp only [emit, hx, hy, ↓reduceIte]
      simp_rw [fun i => blank_link' _ _ _ (y.2 i).property.1 (z.2 i).property.1]
      exact ⟨fun h => ext' h, by rintro rfl; intro; rfl⟩
    · simp only [emit, hx, hy, ↓reduceIte]
      simp_rw [fun i => blank_link _ _ _ (y.2 i).property.1 (z.2 i).property.1]
      exact ⟨fun h => ext' h, by rintro rfl; intro; rfl⟩
  · by_cases hy : r.source.weight.y = 0
    · simp only [emit, hx, hy, ↓reduceIte]
      simp_rw [fun i => (link_cycle _ _ _ _).trans
        (blank_link' _ _ _ (z.2 i).property.1 (x.2 i).property.1)]
      exact ⟨fun h => ext' h, by rintro rfl; intro; rfl⟩
    · simp only [emit, hx, hy, ↓reduceIte]
      simp_rw [fun i => (link_cycle _ _ _ _).symm.trans
        (blank_link _ _ _ (x.2 i).property.1 (y.2 i).property.1)]
      exact ⟨fun h => ext' h, by rintro rfl; intro; rfl⟩

end Row
end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
