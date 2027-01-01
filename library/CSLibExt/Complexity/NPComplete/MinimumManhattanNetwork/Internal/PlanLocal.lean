/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.PlanGrid
import Mathlib.Tactic.Linarith

/-!
# The local problem of a gadget in a grid network

Let a network join the terminals of a plan on their own grid (`Plan.GridJoin`) and contain the lines
of all gadgets for given switches, with their ends on the grid. For a gadget `α`, let `F` be a
closed set that contains the free part of `α` for these switches (`Plan.Switch.Free`). Then `F`
together with the unit edges `Plan.Switch.rest` that the network has in the box of `α` besides the
lines contains a shortest route between any two points of `α` (`Plan.GridJoin.local_route`).
-/

/-!
## The local problem of a gadget in a grid network

The free part of a gadget (`Switch.Free`) contains the segments from its white points to the sides
of its box and, for every side of the box, either this side or the line along the other border of
the strip there and the piece of the neighbouring side that joins this line to a black point. The
second case is that of a side with a strip for which `hL < y₁` (left side), `kB < x₁` (lower side),
`y₀ < hR` (right side) or `x₀ < kT` (upper side). A shortest route of the network inside the box may
use such a side, but `Switch.Free` need not supply the whole side. The proof then redirects the
route along the free part from the first point where it meets the strip (`corner_lower`,
`corner_upper`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

/-! ### Moving routes edge by edge -/

-- Let a unit walk run in `U` from a grid point `p` to `q`, and let `V` contain every unit edge in
-- the rectangle of `p` and `q` whose midpoint lies in `U`. Then `V` contains a shortest route from
-- `p` to `q`.
theorem UpWalk.route {Sx Sy : Finset ℝ} {U V : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    {Eh Ev : List ((ℝ × ℝ) × ℝ)} (w : UpWalk Sx Sy U p q Eh Ev) (hp : p.1 ∈ Sx ∧ p.2 ∈ Sy)
    (hH : ∀ a b y, Consecutive Sx a b → y ∈ Sy → ((a + b) / 2, y) ∈ U → p.1 ≤ a → b ≤ q.1 →
      p.2 ≤ y → y ≤ q.2 → HLine V y a b)
    (hV : ∀ c d x, Consecutive Sy c d → x ∈ Sx → (x, (c + d) / 2) ∈ U → p.1 ≤ x → x ≤ q.1 →
      p.2 ≤ c → d ≤ q.2 → VLine V x c d) : ShortestRoute V p q := by
  induction w with
  | refl p => exact ShortestRoute.refl V p
  | @right p q _ _ b hb hm w' ih =>
    have hle := UpWalk.le w'
    have hlt := hb.2.2.1
    have r₁ : ShortestRoute V p (b, p.2) :=
      (hH p.1 b p.2 hb hp.2 hm le_rfl hle.1 le_rfl hle.2).route ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
    refine r₁.trans (ih ⟨hb.2.1, hp.2⟩ (fun a b' y h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_)
      fun c d x h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_) ⟨mem_uIcc.mpr (Or.inl ⟨hlt.le, hle.1⟩), left_mem_uIcc⟩
    · exact hH a b' y h₁ h₂ h₃ (hlt.le.trans h₄) h₅ h₆ h₇
    · exact hV c d x h₁ h₂ h₃ (hlt.le.trans h₄) h₅ h₆ h₇
  | @up p q _ _ b hb hm w' ih =>
    have hle := UpWalk.le w'
    have hlt := hb.2.2.1
    have r₁ : ShortestRoute V p (p.1, b) :=
      (hV p.2 b p.1 hb hp.1 hm le_rfl hle.1 le_rfl hle.2).route ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
    refine r₁.trans (ih ⟨hp.1, hb.2.1⟩ (fun a b' y h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_)
      fun c d x h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_) ⟨left_mem_uIcc, mem_uIcc.mpr (Or.inl ⟨hlt.le, hle.2⟩)⟩
    · exact hH a b' y h₁ h₂ h₃ h₄ h₅ (hlt.le.trans h₆) h₇
    · exact hV c d x h₁ h₂ h₃ h₄ h₅ (hlt.le.trans h₆) h₇

-- Moving a route. Let `V` contain every unit edge in the rectangle `[x₀, x₁] × [y₀, y₁]` whose
-- midpoint lies in a grid network of axis-parallel segments. If the network contains a shortest
-- route between two grid points of this rectangle, so does `V`.
theorem ShortestRoute.transfer {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) (hG : GridNet Sx Sy N) {V : Set (ℝ × ℝ)}
    {x₀ x₁ y₀ y₁ : ℝ}
    (hH : ∀ a b y, Consecutive Sx a b → y ∈ Sy → ((a + b) / 2, y) ∈ netUnion N → x₀ ≤ a → b ≤ x₁ →
      y₀ ≤ y → y ≤ y₁ → HLine V y a b)
    (hV : ∀ c d x, Consecutive Sy c d → x ∈ Sx → (x, (c + d) / 2) ∈ netUnion N → x₀ ≤ x →
      x ≤ x₁ → y₀ ≤ c → d ≤ y₁ → VLine V x c d) {p q : ℝ × ℝ} (hp : p.1 ∈ Sx ∧ p.2 ∈ Sy)
    (hq : q.1 ∈ Sx ∧ q.2 ∈ Sy) (hp₁ : x₀ ≤ p.1 ∧ p.1 ≤ x₁) (hp₂ : y₀ ≤ p.2 ∧ p.2 ≤ y₁)
    (hq₁ : x₀ ≤ q.1 ∧ q.1 ≤ x₁) (hq₂ : y₀ ≤ q.2 ∧ q.2 ≤ y₁)
    (h : ShortestRoute (netUnion N) p q) : ShortestRoute V p q := by
  -- A route going up and to the right.
  have ne : ∀ p q : ℝ × ℝ, p.1 ∈ Sx ∧ p.2 ∈ Sy → q.1 ∈ Sx ∧ q.2 ∈ Sy → x₀ ≤ p.1 → q.1 ≤ x₁ →
      y₀ ≤ p.2 → q.2 ≤ y₁ → p.1 ≤ q.1 → p.2 ≤ q.2 → ShortestRoute (netUnion N) p q →
      ShortestRoute V p q := by
    intro p q hp hq h₁ h₂ h₃ h₄ h₅ h₆ h
    obtain ⟨Eh, Ev, w⟩ := h.upWalk hN hG _ _ _ le_rfl hp hq ⟨h₅, h₆⟩
    exact w.route hp
      (fun a b y k₁ k₂ k₃ k₄ k₅ k₆ k₇ => hH a b y k₁ k₂ k₃ (h₁.trans k₄) (k₅.trans h₂)
        (h₃.trans k₆) (k₇.trans h₄))
      fun c d x k₁ k₂ k₃ k₄ k₅ k₆ k₇ => hV c d x k₁ k₂ k₃ (h₁.trans k₄) (k₅.trans h₂)
        (h₃.trans k₆) (k₇.trans h₄)
  -- A route going down and to the right, reflected.
  have se : ∀ p q : ℝ × ℝ, p.1 ∈ Sx ∧ p.2 ∈ Sy → q.1 ∈ Sx ∧ q.2 ∈ Sy → x₀ ≤ p.1 → q.1 ≤ x₁ →
      p.2 ≤ y₁ → y₀ ≤ q.2 → p.1 ≤ q.1 → q.2 ≤ p.2 → ShortestRoute (netUnion N) p q →
      ShortestRoute V p q := by
    intro p q hp hq h₁ h₂ h₃ h₄ h₅ h₆ h
    have hneg : ∀ {y}, y ∈ Sy.image Neg.neg → -y ∈ Sy := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rwa [neg_neg]
    obtain ⟨Eh, Ev, w⟩ := h.flipY.upWalk (flipNet_axis hN) (GridNet.flipNet hG) _
      (Internal.flipY p) (Internal.flipY q) le_rfl
      ⟨hp.1, Finset.mem_image_of_mem _ hp.2⟩ ⟨hq.1, Finset.mem_image_of_mem _ hq.2⟩
      ⟨h₅, neg_le_neg h₆⟩
    have r : ShortestRoute (Internal.flipY ⁻¹' V)
        (Internal.flipY p) (Internal.flipY q) := by
      refine w.route ⟨hp.1, Finset.mem_image_of_mem _ hp.2⟩ ?_ ?_
      · intro a b y k₁ k₂ k₃ k₄ k₅ k₆ k₇ x e₁ e₂
        have k₆' : -p.2 ≤ y := k₆
        have k₇' : y ≤ -q.2 := k₇
        have m : ((a + b) / 2, -y) ∈ netUnion N := by
          rw [← mem_netUnion_flipNet]; simpa [Internal.flipY] using k₃
        exact hH a b (-y) k₁ (hneg k₂) m (h₁.trans k₄) (k₅.trans h₂) (by linarith) (by linarith)
          x e₁ e₂
      · intro c d x k₁ k₂ k₃ k₄ k₅ k₆ k₇ y e₁ e₂
        have k₆' : -p.2 ≤ c := k₆
        have k₇' : d ≤ -q.2 := k₇
        have m : (x, (-d + -c) / 2) ∈ netUnion N := by
          rw [← mem_netUnion_flipNet]
          have e : Internal.flipY (x, (-d + -c) / 2) = (x, (c + d) / 2) := by
            simp only [Internal.flipY, Prod.map_apply, id_eq]; congr 1; ring
          rw [e]; exact k₃
        have hc : Consecutive Sy (-d) (-c) := by
          have := k₁.neg
          rwa [Finset.image_image, show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id from funext neg_neg,
            Finset.image_id] at this
        exact hV (-d) (-c) x hc k₂ m (h₁.trans k₄) (k₅.trans h₂) (by linarith) (by linarith) (-y)
          (by linarith) (by linarith)
    have r' := r.image_flipY
    rw [flipY_flipY, flipY_flipY] at r'
    refine r'.mono ?_
    rintro z ⟨w, hw, rfl⟩
    exact hw
  rcases le_total p.1 q.1 with e₁ | e₁ <;> rcases le_total p.2 q.2 with e₂ | e₂
  · exact ne p q hp hq hp₁.1 hq₁.2 hp₂.1 hq₂.2 e₁ e₂ h
  · exact se p q hp hq hp₁.1 hq₁.2 hp₂.2 hq₂.1 e₁ e₂ h
  · exact (se q p hq hp hq₁.1 hp₁.2 hq₂.2 hp₂.1 e₁ e₂ h.symm).symm
  · exact (ne q p hq hp hq₁.1 hp₁.2 hq₂.1 hp₂.2 e₁ e₂ h.symm).symm

/-! ### Redirecting routes at a corner -/

-- Redirecting a route to a lower left corner `(X, Y)`. Let the point `p` lie to the right of the
-- line `x = cL` and above the line `y = cB`. Let `W` be closed and contain the path to the corner
-- that follows `x = cL` down from the height of `p` and then `y = Y`, and the one that follows
-- `y = cB` to the left from the abscissa of `p` and then `x = X` (`h₁` to `h₄`). If `W` together
-- with the half-planes `x ≤ cL` and `y ≤ cB` contains a shortest route from `p` to the corner, so
-- does `W`.
theorem corner_lower {W : Set (ℝ × ℝ)} (hW : IsClosed W) {X Y cL cB : ℝ} {p : ℝ × ℝ}
    (hX : X ≤ cL) (hY : Y ≤ cB) (hp₁ : cL < p.1) (hp₂ : cB < p.2) (h₁ : VLine W cL Y p.2)
    (h₂ : HLine W Y X cL) (h₃ : HLine W cB X p.1) (h₄ : VLine W X Y cB)
    (h : ShortestRoute (W ∪ ({z | z.1 ≤ cL} ∪ {z | z.2 ≤ cB})) p (X, Y)) :
    ShortestRoute W p (X, Y) := by
  have hC : IsClosed ({z : ℝ × ℝ | z.1 ≤ cL} ∪ {z | z.2 ≤ cB}) :=
    (isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_snd continuous_const)
  have hW' : IsClosed (W ∩ ({z : ℝ × ℝ | cL ≤ z.1} ∩ {z | cB ≤ z.2})) :=
    hW.inter ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
  have hcov : W ∪ ({z : ℝ × ℝ | z.1 ≤ cL} ∪ {z | z.2 ≤ cB}) ⊆
      (W ∩ ({z | cL ≤ z.1} ∩ {z | cB ≤ z.2})) ∪ ({z | z.1 ≤ cL} ∪ {z | z.2 ≤ cB}) := by
    rintro z (hz | hz)
    · by_cases k₁ : z.1 ≤ cL
      · exact Or.inr (Or.inl k₁)
      by_cases k₂ : z.2 ≤ cB
      · exact Or.inr (Or.inr k₂)
      exact Or.inl ⟨hz, (not_le.mp k₁).le, (not_le.mp k₂).le⟩
    · exact Or.inr hz
  obtain ⟨z, hz, hzR, r⟩ := (h.mono hcov).first_contact hW' hC (Or.inl hX)
  have hne : p ≠ z := by
    rintro rfl
    rcases hz with k | k
    · exact absurd k (not_le.mpr hp₁)
    · exact absurd k (not_le.mpr hp₂)
  obtain ⟨-, k₁, k₂⟩ := r.mem_of_ne hne
  have r' : ShortestRoute W p z := r.mono inter_subset_left
  have b₁ := hzR.1
  have b₂ := hzR.2
  rw [uIcc_of_ge (by dsimp only; linarith), mem_Icc] at b₁ b₂
  obtain ⟨z₁, z₂⟩ := z
  dsimp only at b₁ b₂
  rcases hz with k | k
  · obtain rfl : z₁ = cL := le_antisymm k k₁
    exact r'.trans (h₁.route_h h₂ ⟨b₂.1, b₂.2⟩ ⟨le_rfl, b₂.1.trans b₂.2⟩ ⟨hX, le_rfl⟩ ⟨le_rfl, hX⟩)
      hzR
  · obtain rfl : z₂ = cB := le_antisymm k k₂
    exact r'.trans (h₃.route_v h₄ ⟨b₁.1, b₁.2⟩ ⟨le_rfl, b₁.1.trans b₁.2⟩ ⟨hY, le_rfl⟩ ⟨le_rfl, hY⟩)
      hzR

-- The same for an upper right corner `(X, Y)`, the lines `x = cR` and `y = cT`, and a point `p` to
-- the left of the first and below the second one.
theorem corner_upper {W : Set (ℝ × ℝ)} (hW : IsClosed W) {X Y cR cT : ℝ} {p : ℝ × ℝ}
    (hX : cR ≤ X) (hY : cT ≤ Y) (hp₁ : p.1 < cR) (hp₂ : p.2 < cT) (h₁ : VLine W cR p.2 Y)
    (h₂ : HLine W Y cR X) (h₃ : HLine W cT p.1 X) (h₄ : VLine W X cT Y)
    (h : ShortestRoute (W ∪ ({z | cR ≤ z.1} ∪ {z | cT ≤ z.2})) p (X, Y)) :
    ShortestRoute W p (X, Y) := by
  have hC : IsClosed ({z : ℝ × ℝ | cR ≤ z.1} ∪ {z | cT ≤ z.2}) :=
    (isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd)
  have hW' : IsClosed (W ∩ ({z : ℝ × ℝ | z.1 ≤ cR} ∩ {z | z.2 ≤ cT})) :=
    hW.inter ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const))
  have hcov : W ∪ ({z : ℝ × ℝ | cR ≤ z.1} ∪ {z | cT ≤ z.2}) ⊆
      (W ∩ ({z | z.1 ≤ cR} ∩ {z | z.2 ≤ cT})) ∪ ({z | cR ≤ z.1} ∪ {z | cT ≤ z.2}) := by
    rintro z (hz | hz)
    · by_cases k₁ : cR ≤ z.1
      · exact Or.inr (Or.inl k₁)
      by_cases k₂ : cT ≤ z.2
      · exact Or.inr (Or.inr k₂)
      exact Or.inl ⟨hz, (not_le.mp k₁).le, (not_le.mp k₂).le⟩
    · exact Or.inr hz
  obtain ⟨z, hz, hzR, r⟩ := (h.mono hcov).first_contact hW' hC (Or.inl hX)
  have hne : p ≠ z := by
    rintro rfl
    rcases hz with k | k
    · exact absurd k (not_le.mpr hp₁)
    · exact absurd k (not_le.mpr hp₂)
  obtain ⟨-, k₁, k₂⟩ := r.mem_of_ne hne
  have r' : ShortestRoute W p z := r.mono inter_subset_left
  have b₁ := hzR.1
  have b₂ := hzR.2
  rw [uIcc_of_le (by dsimp only; linarith), mem_Icc] at b₁ b₂
  obtain ⟨z₁, z₂⟩ := z
  dsimp only at b₁ b₂
  rcases hz with k | k
  · obtain rfl : z₁ = cR := le_antisymm k₁ k
    exact r'.trans (h₁.route_h h₂ ⟨b₂.1, b₂.2⟩ ⟨b₂.1.trans b₂.2, le_rfl⟩ ⟨le_rfl, hX⟩ ⟨hX, le_rfl⟩)
      hzR
  · obtain rfl : z₂ = cT := le_antisymm k₂ k
    exact r'.trans (h₃.route_v h₄ ⟨b₁.1, b₁.2⟩ ⟨b₁.1.trans b₁.2, le_rfl⟩ ⟨le_rfl, hY⟩ ⟨hY, le_rfl⟩)
      hzR

theorem HLine.sub {U : Set (ℝ × ℝ)} {y a b c d : ℝ} (h : HLine U y a b) (h₁ : a ≤ c)
    (h₂ : d ≤ b) : HLine U y c d := fun x k₁ k₂ => h x (h₁.trans k₁) (k₂.trans h₂)

theorem VLine.sub {U : Set (ℝ × ℝ)} {x a b c d : ℝ} (h : VLine U x a b) (h₁ : a ≤ c)
    (h₂ : d ≤ b) : VLine U x c d := fun y k₁ k₂ => h y (h₁.trans k₁) (k₂.trans h₂)

namespace Plan

variable {ι : Type} {P : Plan ι}

/-- The set `F` contains the free part of the gadget `α` for given switches: the segments from the
first white point to the left and upper side of the box of `α` and from the second one to the right
and lower side, and, for every side of this box, either the whole side or, if there is a strip along
it with `hL α < y₁ α` (left side), `kB α < x₁ α` (lower side), `y₀ α < hR α` (right side) or
`x₀ α < kT α` (upper side), the parallel to the side at the other border of the strip, with the
piece of the neighbouring side from this parallel to a black point. -/
public structure Switch.Free (S : P.Switch) (α : ι) (F : Set (ℝ × ℝ)) : Prop where
  w₁l : HLine F (P.v₁ α) (P.x₀ α) (P.u₁ α)
  w₁u : VLine F (P.u₁ α) (P.v₁ α) (P.y₁ α)
  w₂r : HLine F (P.v₂ α) (P.u₂ α) (P.x₁ α)
  w₂d : VLine F (P.u₂ α) (P.y₀ α) (P.v₂ α)
  left_out : (∀ β, P.V α β → P.y₁ α ≤ S.hL α) → VLine F (P.x₀ α) (P.y₀ α) (P.y₁ α)
  left_in : ∀ {β}, P.V α β → S.hL α < P.y₁ α →
    HLine F (P.y₀ α) (P.x₀ α) (P.x₁ β) ∧ VLine F (P.x₁ β) (P.y₀ α) (P.y₁ α)
  bot_out : (∀ β, P.Hs α β → P.x₁ α ≤ S.kB α) → HLine F (P.y₀ α) (P.x₀ α) (P.x₁ α)
  bot_in : ∀ {β}, P.Hs α β → S.kB α < P.x₁ α →
    VLine F (P.x₀ α) (P.y₀ α) (P.y₁ β) ∧ HLine F (P.y₁ β) (P.x₀ α) (P.x₁ α)
  right_out : (∀ β, P.V β α → S.hR α ≤ P.y₀ α) → VLine F (P.x₁ α) (P.y₀ α) (P.y₁ α)
  right_in : ∀ {β}, P.V β α → P.y₀ α < S.hR α →
    HLine F (P.y₁ α) (P.x₀ β) (P.x₁ α) ∧ VLine F (P.x₀ β) (P.y₀ α) (P.y₁ α)
  top_out : (∀ β, P.Hs β α → S.kT α ≤ P.x₀ α) → HLine F (P.y₁ α) (P.x₀ α) (P.x₁ α)
  top_in : ∀ {β}, P.Hs β α → P.x₀ α < S.kT α →
    VLine F (P.x₁ α) (P.y₀ β) (P.y₁ α) ∧ HLine F (P.y₀ β) (P.x₀ α) (P.x₁ α)

-- Let `a < b` be consecutive elements of `S`. If their midpoint lies between two elements `c` and
-- `d` of `S`, so do `a` and `b`.
theorem gap_sub {S : Finset ℝ} {a b c d : ℝ} (h : Consecutive S a b) (hc : c ∈ S) (hd : d ∈ S)
    (h₁ : c ≤ (a + b) / 2) (h₂ : (a + b) / 2 ≤ d) : c ≤ a ∧ b ≤ d := by
  obtain ⟨-, -, hab, hgap⟩ := h
  constructor
  · rcases hgap c hc with e | e
    · exact e
    · linarith
  · rcases hgap d hd with e | e
    · linarith
    · exact e

section Local

variable {Sx Sy : Finset ℝ} {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (S : P.Switch)
  (hH : ∀ α, ∀ l ∈ S.hLines α, HLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sx ∧ l.2.2 ∈ Sx)
  (hV : ∀ α, ∀ l ∈ S.vLines α, VLine (netUnion N) l.1 l.2.1 l.2.2 ∧ l.2.1 ∈ Sy ∧ l.2.2 ∈ Sy)

include hH in
-- A horizontal unit edge in the box of a gadget whose midpoint lies on a horizontal line of the
-- plan is contained in the free part `F`, or it lies on the lower or the upper side of the box and
-- the strip there has its switch inside the range of the box.
theorem edge_onH {α : ι} {F : Set (ℝ × ℝ)} (f : S.Free α F) {a b y : ℝ}
    (hc : Consecutive Sx a b) (h₁ : P.x₀ α ≤ a) (h₂ : b ≤ P.x₁ α) (h₃ : P.y₀ α ≤ y)
    (h₄ : y ≤ P.y₁ α) (hon : S.OnH ((a + b) / 2) y) :
    HLine F y a b ∨ (y = P.y₀ α ∧ ∃ β, P.Hs α β ∧ S.kB α < P.x₁ α) ∨
      (y = P.y₁ α ∧ ∃ β, P.Hs β α ∧ P.x₀ α < S.kT α) := by
  obtain ⟨γ, l, hl, rfl, hl₁, hl₂⟩ := hon
  obtain ⟨m₁, m₂⟩ := gap_sub hc (hH γ l hl).2.1 (hH γ l hl).2.2 hl₁ hl₂
  have hab := hc.2.2.1
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_y α
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := P.bounds_y γ
  simp only [Switch.hLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  by_cases hγ : γ = α
  · subst hγ
    rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at *
    · by_cases r : ∃ β, P.Hs γ β ∧ S.kB γ < P.x₁ γ
      · exact Or.inr (Or.inl ⟨rfl, r⟩)
      · exact Or.inl ((f.bot_out fun β hβ => not_lt.mp fun h => r ⟨β, hβ, h⟩).sub h₁ h₂)
    · by_cases r : ∃ β, P.Hs β γ ∧ P.x₀ γ < S.kT γ
      · exact Or.inr (Or.inr ⟨rfl, r⟩)
      · exact Or.inl ((f.top_out fun β hβ => not_lt.mp fun h => r ⟨β, hβ, h⟩).sub h₁ h₂)
    · exact Or.inl (f.w₁l.sub h₁ m₂)
    · exact Or.inl (f.w₂r.sub m₁ h₂)
  · left
    by_cases r₁ : P.Hs α γ
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec r₁
      rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at *
      · linarith
      · rw [← S.kB_eq r₁] at m₁
        exact (f.bot_in r₁ (by linarith)).2.sub h₁ h₂
      · linarith
      · linarith
    by_cases r₂ : P.Hs γ α
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec r₂
      rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at *
      · rw [S.kB_eq r₂] at m₂
        exact (f.top_in r₂ (by linarith)).2.sub h₁ h₂
      · linarith
      · linarith
      · linarith
    exfalso
    rcases P.sep_y hγ r₂ r₁ with s | s <;>
      rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at * <;> linarith

include hV in
-- The vertical version of `edge_onH`.
theorem edge_onV {α : ι} {F : Set (ℝ × ℝ)} (f : S.Free α F) {c d x : ℝ}
    (hc : Consecutive Sy c d) (h₁ : P.x₀ α ≤ x) (h₂ : x ≤ P.x₁ α) (h₃ : P.y₀ α ≤ c)
    (h₄ : d ≤ P.y₁ α) (hon : S.OnV x ((c + d) / 2)) :
    VLine F x c d ∨ (x = P.x₀ α ∧ ∃ β, P.V α β ∧ S.hL α < P.y₁ α) ∨
      (x = P.x₁ α ∧ ∃ β, P.V β α ∧ P.y₀ α < S.hR α) := by
  obtain ⟨γ, l, hl, rfl, hl₁, hl₂⟩ := hon
  obtain ⟨m₁, m₂⟩ := gap_sub hc (hV γ l hl).2.1 (hV γ l hl).2.2 hl₁ hl₂
  have hab := hc.2.2.1
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.bounds_x α
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := P.bounds_x γ
  simp only [Switch.vLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  by_cases hγ : γ = α
  · subst hγ
    rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at *
    · by_cases r : ∃ β, P.V γ β ∧ S.hL γ < P.y₁ γ
      · exact Or.inr (Or.inl ⟨rfl, r⟩)
      · exact Or.inl ((f.left_out fun β hβ => not_lt.mp fun h => r ⟨β, hβ, h⟩).sub h₃ h₄)
    · by_cases r : ∃ β, P.V β γ ∧ P.y₀ γ < S.hR γ
      · exact Or.inr (Or.inr ⟨rfl, r⟩)
      · exact Or.inl ((f.right_out fun β hβ => not_lt.mp fun h => r ⟨β, hβ, h⟩).sub h₃ h₄)
    · exact Or.inl (f.w₁u.sub m₁ h₄)
    · exact Or.inl (f.w₂d.sub h₃ m₂)
  · left
    by_cases r₁ : P.V α γ
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec r₁
      rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at *
      · linarith
      · rw [← S.hL_eq r₁] at m₁
        exact (f.left_in r₁ (by linarith)).2.sub h₃ h₄
      · linarith
      · linarith
    by_cases r₂ : P.V γ α
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec r₂
      rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at *
      · rw [S.hL_eq r₂] at m₂
        exact (f.right_in r₂ (by linarith)).2.sub h₃ h₄
      · linarith
      · linarith
      · linarith
    exfalso
    rcases P.sep_x hγ r₂ r₁ with s | s <;>
      rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at * <;> linarith

include hH in
-- A horizontal unit edge in the box of a gadget whose midpoint lies in the network is contained in
-- `Switch.rest` together with the free part `F`, or it lies on the lower or the upper side of the
-- box and the strip there has its switch inside the range of the box.
theorem edge_H {α : ι} {F : Set (ℝ × ℝ)} (f : S.Free α F) {a b y : ℝ}
    (hc : Consecutive Sx a b) (hy : y ∈ Sy) (hm : ((a + b) / 2, y) ∈ netUnion N)
    (h₁ : P.x₀ α ≤ a) (h₂ : b ≤ P.x₁ α) (h₃ : P.y₀ α ≤ y) (h₄ : y ≤ P.y₁ α) :
    HLine (netUnion (S.rest Sx Sy N α) ∪ F) y a b ∨
      (y = P.y₀ α ∧ ∃ β, P.Hs α β ∧ S.kB α < P.x₁ α) ∨
      (y = P.y₁ α ∧ ∃ β, P.Hs β α ∧ P.x₀ α < S.kT α) := by
  by_cases hon : S.OnH ((a + b) / 2) y
  · rcases edge_onH S hH f hc h₁ h₂ h₃ h₄ hon with h | h
    · exact Or.inl fun x k₁ k₂ => Or.inr (h x k₁ k₂)
    · exact Or.inr h
  · left
    intro x k₁ k₂
    left
    have hmem : ((a, b), y) ∈ S.restH Sx Sy N α :=
      S.mem_restH.mpr ⟨hy, hc, ⟨h₁, h₂, h₃, h₄⟩, hm, hon⟩
    refine segment_subset_netUnion (s := ((a, y), (b, y))) (List.mem_append_left _
      (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hmem, rfl⟩)) ?_
    exact (mem_segment_of_snd_eq (show ((a, y) : ℝ × ℝ).2 = ((b, y) : ℝ × ℝ).2 from rfl)).mpr
      ⟨rfl, mem_uIcc.mpr (Or.inl ⟨k₁, k₂⟩)⟩

include hV in
-- The vertical version of `edge_H`.
theorem edge_V {α : ι} {F : Set (ℝ × ℝ)} (f : S.Free α F) {c d x : ℝ}
    (hc : Consecutive Sy c d) (hx : x ∈ Sx) (hm : (x, (c + d) / 2) ∈ netUnion N)
    (h₁ : P.x₀ α ≤ x) (h₂ : x ≤ P.x₁ α) (h₃ : P.y₀ α ≤ c) (h₄ : d ≤ P.y₁ α) :
    VLine (netUnion (S.rest Sx Sy N α) ∪ F) x c d ∨
      (x = P.x₀ α ∧ ∃ β, P.V α β ∧ S.hL α < P.y₁ α) ∨
      (x = P.x₁ α ∧ ∃ β, P.V β α ∧ P.y₀ α < S.hR α) := by
  by_cases hon : S.OnV x ((c + d) / 2)
  · rcases edge_onV S hV f hc h₁ h₂ h₃ h₄ hon with h | h
    · exact Or.inl fun y k₁ k₂ => Or.inr (h y k₁ k₂)
    · exact Or.inr h
  · left
    intro y k₁ k₂
    left
    have hmem : ((c, d), x) ∈ S.restV Sx Sy N α :=
      S.mem_restV.mpr ⟨hx, hc, ⟨h₁, h₂, h₃, h₄⟩, hm, hon⟩
    refine segment_subset_netUnion (s := ((x, c), (x, d))) (List.mem_append_right _
      (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hmem, rfl⟩)) ?_
    exact (mem_segment_of_fst_eq (show ((x, c) : ℝ × ℝ).1 = ((x, d) : ℝ × ℝ).1 from rfl)).mpr
      ⟨rfl, mem_uIcc.mpr (Or.inl ⟨k₁, k₂⟩)⟩

include hH hV in
/-- If the network `N` joins the terminals of a plan on their own grid (`GridJoin`) and contains the
lines of all gadgets for given switches, with their ends on the grid, and `F` is a closed set that
contains the free part of the gadget `α` (`Switch.Free`), then the union of `Switch.rest` and `F`
contains a shortest route between any two points of `α`. -/
public theorem GridJoin.local_route (J : GridJoin P Sx Sy N) {α : ι} {F : Set (ℝ × ℝ)}
    (hF : IsClosed F) (f : S.Free α F) {a b c d : ℝ} (hp : P.Gad α a b) (hq : P.Gad α c d) :
    ShortestRoute (netUnion (S.rest Sx Sy N α) ∪ F) (a, b) (c, d) := by
  obtain ⟨x₀, x₁, x₂, x₃, x₄⟩ := P.bounds_x α
  obtain ⟨y₀, y₁, y₂, y₃, y₄⟩ := P.bounds_y α
  have hW : IsClosed (netUnion (S.rest Sx Sy N α) ∪ F) := (isClosed_netUnion _).union hF
  have fV : ∀ {x c d : ℝ}, VLine F x c d → VLine (netUnion (S.rest Sx Sy N α) ∪ F) x c d :=
    fun h y k₁ k₂ => Or.inr (h y k₁ k₂)
  have fH : ∀ {y a b : ℝ}, HLine F y a b → HLine (netUnion (S.rest Sx Sy N α) ∪ F) y a b :=
    fun h y k₁ k₂ => Or.inr (h y k₁ k₂)
  -- The points other than the black ones lie between the white points.
  have mid : ∀ {a b : ℝ}, P.Gad α a b → (a = P.x₀ α ∧ b = P.y₀ α) ∨ (a = P.x₁ α ∧ b = P.y₁ α) ∨
      (P.u₁ α ≤ a ∧ a ≤ P.u₂ α ∧ P.v₂ α ≤ b ∧ b ≤ P.v₁ α) := by
    intro a b h
    cases h with
    | b₁ => exact Or.inl ⟨rfl, rfl⟩
    | b₂ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | w₁ => exact Or.inr (Or.inr ⟨le_rfl, x₂.le, y₂.le, le_rfl⟩)
    | w₂ => exact Or.inr (Or.inr ⟨x₂.le, le_rfl, le_rfl, y₂.le⟩)
    | grey g hg =>
      obtain ⟨g₁, g₂, g₃, g₄⟩ := P.bounds_grey α g hg
      exact Or.inr (Or.inr ⟨g₁.le, g₂.le, g₃.le, g₄.le⟩)
  -- Between two points between the white points.
  have mm : ∀ {a b c d : ℝ}, P.Gad α a b → P.Gad α c d →
      (P.u₁ α ≤ a ∧ a ≤ P.u₂ α ∧ P.v₂ α ≤ b ∧ b ≤ P.v₁ α) →
      (P.u₁ α ≤ c ∧ c ≤ P.u₂ α ∧ P.v₂ α ≤ d ∧ d ≤ P.v₁ α) →
      ShortestRoute (netUnion (S.rest Sx Sy N α) ∪ F) (a, b) (c, d) := by
    intro a b c d hp hq m m'
    refine (J.join hp.terminal hq.terminal).transfer J.axis J.grid (x₀ := P.u₁ α)
      (x₁ := P.u₂ α) (y₀ := P.v₂ α) (y₁ := P.v₁ α) ?_ ?_ (J.mem hp.terminal) (J.mem hq.terminal)
      ⟨m.1, m.2.1⟩ ⟨m.2.2.1, m.2.2.2⟩ ⟨m'.1, m'.2.1⟩ ⟨m'.2.2.1, m'.2.2.2⟩
    · intro a b y k₁ k₂ k₃ k₄ k₅ k₆ k₇
      rcases edge_H S hH f k₁ k₂ k₃ (by linarith) (by linarith) (by linarith) (by linarith) with
        h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · linarith
      · linarith
    · intro c d x k₁ k₂ k₃ k₄ k₅ k₆ k₇
      rcases edge_V S hV f k₁ k₂ k₃ (by linarith) (by linarith) (by linarith) (by linarith) with
        h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · linarith
      · linarith
  -- From a point between the white points to the lower left black point.
  have lower : ∀ {a b : ℝ}, P.Gad α a b →
      (P.u₁ α ≤ a ∧ a ≤ P.u₂ α ∧ P.v₂ α ≤ b ∧ b ≤ P.v₁ α) →
      ShortestRoute (netUnion (S.rest Sx Sy N α) ∪ F) (a, b) (P.x₀ α, P.y₀ α) := by
    intro a b hp m
    obtain ⟨cL, hL₁, hL₂, hL₃, hL₄⟩ : ∃ cL, P.x₀ α ≤ cL ∧ cL < P.u₁ α ∧
        VLine F cL (P.y₀ α) (P.y₁ α) ∧ (P.x₀ α < cL → HLine F (P.y₀ α) (P.x₀ α) cL) := by
      by_cases r : ∃ β, P.V α β ∧ S.hL α < P.y₁ α
      · obtain ⟨β, r₁, r₂⟩ := r
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec r₁
        exact ⟨P.x₁ β, k₁.le, k₂, (f.left_in r₁ r₂).2, fun _ => (f.left_in r₁ r₂).1⟩
      · exact ⟨P.x₀ α, le_rfl, x₁, f.left_out fun β hβ => not_lt.mp fun h => r ⟨β, hβ, h⟩,
          fun h => absurd h (lt_irrefl _)⟩
    obtain ⟨cB, hB₁, hB₂, hB₃, hB₄⟩ : ∃ cB, P.y₀ α ≤ cB ∧ cB < P.v₂ α ∧
        HLine F cB (P.x₀ α) (P.x₁ α) ∧ (P.y₀ α < cB → VLine F (P.x₀ α) (P.y₀ α) cB) := by
      by_cases r : ∃ β, P.Hs α β ∧ S.kB α < P.x₁ α
      · obtain ⟨β, r₁, r₂⟩ := r
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec r₁
        exact ⟨P.y₁ β, k₁.le, k₂, (f.bot_in r₁ r₂).2, fun _ => (f.bot_in r₁ r₂).1⟩
      · exact ⟨P.y₀ α, le_rfl, y₁, f.bot_out fun β hβ => not_lt.mp fun h => r ⟨β, hβ, h⟩,
          fun h => absurd h (lt_irrefl _)⟩
    have e₁ : HLine F (P.y₀ α) (P.x₀ α) cL := by
      rcases eq_or_lt_of_le hL₁ with h | h
      · subst h
        intro x k₁ k₂
        rw [le_antisymm k₂ k₁]
        exact hL₃ _ le_rfl (by linarith)
      · exact hL₄ h
    have e₂ : VLine F (P.x₀ α) (P.y₀ α) cB := by
      rcases eq_or_lt_of_le hB₁ with h | h
      · subst h
        intro y k₁ k₂
        rw [le_antisymm k₂ k₁]
        exact hB₃ _ le_rfl (by linarith)
      · exact hB₄ h
    refine corner_lower hW (p := (a, b)) hL₁ hB₁ (by dsimp only; linarith) (by dsimp only; linarith)
      ((fV hL₃).sub le_rfl (by dsimp only; linarith)) (fH e₁)
      ((fH hB₃).sub le_rfl (by dsimp only; linarith)) (fV e₂) ?_
    refine (J.join hp.terminal Gad.b₁.terminal).transfer J.axis J.grid (x₀ := P.x₀ α)
      (x₁ := P.u₂ α) (y₀ := P.y₀ α) (y₁ := P.v₁ α) ?_ ?_ (J.mem hp.terminal)
      (J.mem Gad.b₁.terminal) ⟨by dsimp only; linarith, m.2.1⟩ ⟨by dsimp only; linarith, m.2.2.2⟩
      ⟨le_rfl, by dsimp only; linarith⟩ ⟨le_rfl, by dsimp only; linarith⟩
    · intro a b y k₁ k₂ k₃ k₄ k₅ k₆ k₇
      rcases edge_H S hH f k₁ k₂ k₃ k₄ (by linarith) k₆ (by linarith) with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact fun x e₁ e₂ => Or.inl (h x e₁ e₂)
      · exact fun x _ _ => Or.inr (Or.inr (by change y ≤ cB; linarith))
      · linarith
    · intro c d x k₁ k₂ k₃ k₄ k₅ k₆ k₇
      rcases edge_V S hV f k₁ k₂ k₃ k₄ (by linarith) k₆ (by linarith) with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact fun y e₁ e₂ => Or.inl (h y e₁ e₂)
      · exact fun y _ _ => Or.inr (Or.inl (by change x ≤ cL; linarith))
      · linarith
  -- From a point between the white points to the upper right black point.
  have upper : ∀ {a b : ℝ}, P.Gad α a b →
      (P.u₁ α ≤ a ∧ a ≤ P.u₂ α ∧ P.v₂ α ≤ b ∧ b ≤ P.v₁ α) →
      ShortestRoute (netUnion (S.rest Sx Sy N α) ∪ F) (a, b) (P.x₁ α, P.y₁ α) := by
    intro a b hp m
    obtain ⟨cR, hR₁, hR₂, hR₃, hR₄⟩ : ∃ cR, cR ≤ P.x₁ α ∧ P.u₂ α < cR ∧
        VLine F cR (P.y₀ α) (P.y₁ α) ∧ (cR < P.x₁ α → HLine F (P.y₁ α) cR (P.x₁ α)) := by
      by_cases r : ∃ β, P.V β α ∧ P.y₀ α < S.hR α
      · obtain ⟨β, r₁, r₂⟩ := r
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.V_spec r₁
        exact ⟨P.x₀ β, k₁.le, k₃, (f.right_in r₁ r₂).2, fun _ => (f.right_in r₁ r₂).1⟩
      · exact ⟨P.x₁ α, le_rfl, x₃, f.right_out fun β hβ => not_lt.mp fun h => r ⟨β, hβ, h⟩,
          fun h => absurd h (lt_irrefl _)⟩
    obtain ⟨cT, hT₁, hT₂, hT₃, hT₄⟩ : ∃ cT, cT ≤ P.y₁ α ∧ P.v₁ α < cT ∧
        HLine F cT (P.x₀ α) (P.x₁ α) ∧ (cT < P.y₁ α → VLine F (P.x₁ α) cT (P.y₁ α)) := by
      by_cases r : ∃ β, P.Hs β α ∧ P.x₀ α < S.kT α
      · obtain ⟨β, r₁, r₂⟩ := r
        obtain ⟨k₁, k₂, k₃, k₄⟩ := P.Hs_spec r₁
        exact ⟨P.y₀ β, k₁.le, k₃, (f.top_in r₁ r₂).2, fun _ => (f.top_in r₁ r₂).1⟩
      · exact ⟨P.y₁ α, le_rfl, y₃, f.top_out fun β hβ => not_lt.mp fun h => r ⟨β, hβ, h⟩,
          fun h => absurd h (lt_irrefl _)⟩
    have e₁ : HLine F (P.y₁ α) cR (P.x₁ α) := by
      rcases eq_or_lt_of_le hR₁ with h | h
      · subst h
        intro x k₁ k₂
        rw [le_antisymm k₂ k₁]
        exact hR₃ _ (by linarith) le_rfl
      · exact hR₄ h
    have e₂ : VLine F (P.x₁ α) cT (P.y₁ α) := by
      rcases eq_or_lt_of_le hT₁ with h | h
      · subst h
        intro y k₁ k₂
        rw [le_antisymm k₂ k₁]
        exact hT₃ _ (by linarith) le_rfl
      · exact hT₄ h
    refine corner_upper hW (p := (a, b)) hR₁ hT₁ (by dsimp only; linarith) (by dsimp only; linarith)
      ((fV hR₃).sub (by dsimp only; linarith) le_rfl) (fH e₁)
      ((fH hT₃).sub (by dsimp only; linarith) le_rfl) (fV e₂) ?_
    refine (J.join hp.terminal Gad.b₂.terminal).transfer J.axis J.grid (x₀ := P.u₁ α)
      (x₁ := P.x₁ α) (y₀ := P.v₂ α) (y₁ := P.y₁ α) ?_ ?_ (J.mem hp.terminal)
      (J.mem Gad.b₂.terminal) ⟨m.1, by dsimp only; linarith⟩ ⟨m.2.2.1, by dsimp only; linarith⟩
      ⟨by dsimp only; linarith, le_rfl⟩ ⟨by dsimp only; linarith, le_rfl⟩
    · intro a b y k₁ k₂ k₃ k₄ k₅ k₆ k₇
      rcases edge_H S hH f k₁ k₂ k₃ (by linarith) k₅ (by linarith) k₇ with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact fun x e₁ e₂ => Or.inl (h x e₁ e₂)
      · linarith
      · exact fun x _ _ => Or.inr (Or.inr (by change cT ≤ y; linarith))
    · intro c d x k₁ k₂ k₃ k₄ k₅ k₆ k₇
      rcases edge_V S hV f k₁ k₂ k₃ (by linarith) k₅ (by linarith) k₇ with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact fun y e₁ e₂ => Or.inl (h y e₁ e₂)
      · linarith
      · exact fun y _ _ => Or.inr (Or.inl (by change cR ≤ x; linarith))
  have w : P.u₁ α ≤ P.u₁ α ∧ P.u₁ α ≤ P.u₂ α ∧ P.v₂ α ≤ P.v₁ α ∧ P.v₁ α ≤ P.v₁ α :=
    ⟨le_rfl, x₂.le, y₂.le, le_rfl⟩
  have diag : ShortestRoute (netUnion (S.rest Sx Sy N α) ∪ F) (P.x₀ α, P.y₀ α)
      (P.x₁ α, P.y₁ α) :=
    (lower Gad.w₁ w).symm.trans (upper Gad.w₁ w)
      ⟨mem_uIcc.mpr (Or.inl ⟨x₁.le, by dsimp only; linarith⟩),
        mem_uIcc.mpr (Or.inl ⟨by dsimp only; linarith, y₃.le⟩)⟩
  rcases mid hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m <;> rcases mid hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m'
  · exact ShortestRoute.refl _ _
  · exact diag
  · exact (lower hq m').symm
  · exact diag.symm
  · exact ShortestRoute.refl _ _
  · exact (upper hq m').symm
  · exact lower hp m
  · exact upper hp m
  · exact mm hp hq m m'

end Local

end Plan

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal
