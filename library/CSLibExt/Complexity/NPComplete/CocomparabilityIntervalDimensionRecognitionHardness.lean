/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognitionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# SAT reduces to RECOGNITION OF CO-COMPARABILITY GRAPHS OF POSETS OF INTERVAL DIMENSION d

This module proves `satDec_polyManyOneRed_cocomparabilityIntervalDimensionRecognition`: for every
fixed `d ≥ 3`, SAT has a polynomial-time many-one reduction to the recognition of co-comparability
graphs of posets of interval dimension at most `d`.

The reduction is derived here, from 3-COLOR (`Cslib.Complexity.Karp.reduceCol`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Two cliques joined by a relation -/

-- The graph `sideEdges T R` consists of two cliques `0, …, T - 1` and `T, …, 2 * T - 1`, with an
-- edge between `a < T` and `T + b` when `R a b`. A cover of `R` by `d ≥ 1` relations of the form
-- `F a ≤ G b` makes it feasible for `d` (`feasible_of_cover`). Conversely, if no `a < T` is joined
-- to the last vertex, then feasibility gives a cover by at most `d` such relations
-- (`cover_of_feasible`).


-- Adjacency of `u < v`: the two lie on one side, or `R` joins them.
private def SideAdj (T : ℕ) (R : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  v < T ∨ T ≤ u ∨ R u (v - T)

open Classical in
private noncomputable def sideEdges (T : ℕ) (R : ℕ → ℕ → Prop) : List (ℕ × ℕ) :=
  (List.range (2 * T) ×ˢ List.range (2 * T)).filter fun e =>
    decide (e.1 < e.2 ∧ SideAdj T R e.1 e.2)

private theorem mem_sideEdges {T : ℕ} {R : ℕ → ℕ → Prop} {u v : ℕ} :
    (u, v) ∈ sideEdges T R ↔ u < v ∧ v < 2 * T ∧ SideAdj T R u v := by
  simp only [sideEdges, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.trans h.2.1, h.2.1⟩, h.1, h.2.2⟩⟩

private theorem wellFormed_sideEdges (T : ℕ) (R : ℕ → ℕ → Prop) :
    WellFormed (2 * T, sideEdges T R) := by
  have h {e : ℕ × ℕ} (he : e ∈ sideEdges T R) : e.1 < e.2 ∧ e.2 < 2 * T :=
    ⟨(mem_sideEdges.mp he).1, (mem_sideEdges.mp he).2.1⟩
  exact ⟨.filter _ (List.nodup_range.product List.nodup_range), fun e he =>
    ⟨(h he).1.trans (h he).2, (h he).2, (h he).1.ne, fun he' => lt_asymm (h he).1 (h he').1⟩⟩

private theorem compl_adj_iff {T : ℕ} {R : ℕ → ℕ → Prop} (u v : Fin (2 * T)) :
    (Graph (2 * T, sideEdges T R))ᶜ.Adj u v ↔
      (u.val < T ∧ T ≤ v.val ∧ ¬R u.val (v.val - T)) ∨
        (v.val < T ∧ T ≤ u.val ∧ ¬R v.val (u.val - T)) := by
  have hu : u.val < 2 * T := u.isLt
  have hv : v.val < 2 * T := v.isLt
  have hne : u ≠ v ↔ u.val ≠ v.val := Fin.val_injective.ne_iff.symm
  rw [SimpleGraph.compl_adj, Graph, edgeGraph, SimpleGraph.fromRel_adj, mem_sideEdges,
    mem_sideEdges, hne, SideAdj, SideAdj]
  by_cases h₁ : R u.val (v.val - T) <;> by_cases h₂ : R v.val (u.val - T) <;> simp [h₁, h₂] <;>
    omega

-- In the `j`-th order `a` gets the interval `[F j a, B]` and `T + b` gets `[0, G j b]`.
private theorem feasible_of_cover {d T B : ℕ} {R : ℕ → ℕ → Prop} (hd : 0 < d)
    (F G : Fin d → ℕ → ℕ) (hB : ∀ c, ∀ a < T, F c a ≤ B)
    (h : ∀ a < T, ∀ b < T, R a b ↔ ∃ c, F c a ≤ G c b) :
    CocomparabilityIntervalDimensionRecognitionFeasible d (2 * T, sideEdges T R) := by
  let lo (j : Fin d) (v : Fin (2 * T)) : ℝ := if v.val < T then (F j v.val : ℝ) else 0
  let hi (j : Fin d) (v : Fin (2 * T)) : ℝ := if v.val < T then (B : ℝ) else (G j (v.val - T) : ℝ)
  have hle (j : Fin d) (v : Fin (2 * T)) : lo j v ≤ hi j v := by
    dsimp only [lo, hi]
    split_ifs with hv
    · exact_mod_cast hB j v.val hv
    · positivity
  have key (u v : Fin (2 * T)) : (∀ j, hi j u < lo j v) ↔
      v.val < T ∧ T ≤ u.val ∧ ¬R v.val (u.val - T) := by
    have hu : u.val < 2 * T := u.isLt
    dsimp only [lo, hi]
    by_cases hv : v.val < T
    · by_cases hu' : u.val < T
      · simp only [hv, hu', ite_true, Nat.not_le.mpr hu', false_and, and_false, iff_false,
          not_forall]
        exact ⟨⟨0, hd⟩, by exact_mod_cast (hB _ v.val hv).not_gt⟩
      · simp only [hv, hu', ite_true, ite_false, Nat.not_lt.mp hu', true_and,
          h v.val hv (u.val - T) (by omega), not_exists, not_le, Nat.cast_lt]
    · simp only [hv, ite_false, false_and, iff_false, not_forall]
      refine ⟨⟨0, hd⟩, ?_⟩
      split_ifs <;> simp
  refine ⟨fun u v => ∀ j, hi j u < lo j v, ?_, fun u v => ?_, d, le_rfl, lo, hi, hle,
    fun _ _ => Iff.rfl⟩
  · exact { irrefl := fun u hu => (hu ⟨0, hd⟩).not_ge (hle _ u)
            trans := fun u v w huv hvw j => ((huv j).trans_le (hle j v)).trans (hvw j) }
  · exact (compl_adj_iff u v).trans (or_comm.trans (or_congr (key u v).symm (key v u).symm))

-- The last vertex is comparable to the whole first side, which orients every comparable pair the
-- same way: from the first side to the second or back.
private theorem cover_of_feasible {d T : ℕ} {R : ℕ → ℕ → Prop} (hT : 0 < T)
    (hlast : ∀ a < T, ¬R a (T - 1))
    (h : CocomparabilityIntervalDimensionRecognitionFeasible d (2 * T, sideEdges T R)) :
    ∃ k ≤ d, ∃ F G : Fin k → ℕ → ℝ, ∀ a < T, ∀ b < T, R a b ↔ ∃ c, F c a ≤ G c b := by
  obtain ⟨r, hord, hcomp, k, hk, lo, hi, -, hrep⟩ := h
  replace hcomp (u v : Fin (2 * T)) := (compl_adj_iff u v).symm.trans (hcomp u v)
  let A (a : ℕ) : Fin (2 * T) := ⟨a % T, by have := Nat.mod_lt a hT; omega⟩
  let B (b : ℕ) : Fin (2 * T) := ⟨T + b % T, by have := Nat.mod_lt b hT; omega⟩
  have hA {a : ℕ} (ha : a < T) : (A a).val = a := Nat.mod_eq_of_lt ha
  have hB {b : ℕ} (hb : b < T) : (B b).val = T + b := congrArg (T + ·) (Nat.mod_eq_of_lt hb)
  have hAA {a b : ℕ} (ha : a < T) (hb : b < T) : ¬r (A a) (A b) := fun hab => by
    have := (hcomp _ _).mpr (.inl hab)
    rw [hA ha, hA hb] at this
    omega
  have hBB {a b : ℕ} (ha : a < T) (hb : b < T) : ¬r (B a) (B b) := fun hab => by
    have := (hcomp _ _).mpr (.inl hab)
    rw [hB ha, hB hb] at this
    omega
  have hAB {a b : ℕ} (ha : a < T) (hb : b < T) : ¬R a b ↔ r (A a) (B b) ∨ r (B b) (A a) := by
    rw [← hcomp, hA ha, hB hb]
    simp [ha]
  have h1 : T - 1 < T := by omega
  rcases (hAB h1 h1).mp (hlast _ h1) with htop | htop
  · have horient {a b : ℕ} (ha : a < T) (hb : b < T) : ¬R a b ↔ r (A a) (B b) := by
      rw [hAB ha hb]
      refine or_iff_left fun hba => ?_
      rcases (hAB ha h1).mp (hlast a ha) with h2 | h2
      · exact hBB hb h1 (hord.trans _ _ _ hba h2)
      · exact hAA h1 ha (hord.trans _ _ _ htop h2)
    refine ⟨k, hk, fun c a => -hi c (A a), fun c b => -lo c (B b), fun a ha b hb => ?_⟩
    rw [← not_iff_not, horient ha hb, hrep]
    simp
  · have horient {a b : ℕ} (ha : a < T) (hb : b < T) : ¬R a b ↔ r (B b) (A a) := by
      rw [hAB ha hb]
      refine or_iff_right fun hab => ?_
      rcases (hAB ha h1).mp (hlast a ha) with h2 | h2
      · exact hAA ha h1 (hord.trans _ _ _ h2 htop)
      · exact hBB h1 hb (hord.trans _ _ _ h2 hab)
    refine ⟨k, hk, fun c a => lo c (A a), fun c b => hi c (B b), fun a ha b hb => ?_⟩
    rw [← not_iff_not, horient ha hb, hrep]
    simp

/-! ### The edges between the two sides -/

-- Every vertex `v` of the graph has the `d` slots `d * v, …, d * v + d - 1`: the slot `g` belongs
-- to the vertex `g / d` and has the type `g % d`. Let `W` be the number of slots and `L` their
-- adjacency. A cell `p < W * W` has the own slot `p / W` and the partner slot `p % W`; the cells
-- whose own slot belongs to a fixed vertex form a block of `W * d` consecutive numbers. On either
-- side, `p < W * W` is the first copy of the cell `p`, `W * W + p` is its second copy, and
-- `2 * (W * W)` is the extra vertex.


-- The cell whose own slot and partner slot are those of `p`, exchanged.
private def swapCell (W p : ℕ) : ℕ := p % W * W + p / W

-- The own slots of `p` and `q` are two different slots of one vertex.
private def Clash (d W p q : ℕ) : Prop := p / (W * d) = q / (W * d) ∧ p / W ≠ q / W

-- Edges from `a` on the first side to `b` on the second. Two first copies, or two second copies,
-- are joined when `a ≤ b` and the cells do not clash. The first copy of a cell is joined to every
-- second copy, except that of the swapped cell if the two slots of the cell are adjacent. There are
-- no other edges.
private def Cross (d W : ℕ) (L : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  (b < W * W ∧ a ≤ b ∧ ¬Clash d W a b) ∨
    (a < W * W ∧ W * W ≤ b ∧ b < 2 * (W * W) ∧
      ¬(b = W * W + swapCell W a ∧ L (a / W) (a % W))) ∨
    (W * W ≤ a ∧ b < 2 * (W * W) ∧ a ≤ b ∧ ¬Clash d W (a - W * W) (b - W * W))

private def sideSize (W : ℕ) : ℕ := 2 * (W * W) + 1

private theorem swapCell_lt {W p : ℕ} (hp : p < W * W) : swapCell W p < W * W := by
  have hW : 0 < W := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have h₁ : p / W < W := Nat.div_lt_of_lt_mul hp
  have h₂ : (p % W + 1) * W ≤ W * W := Nat.mul_le_mul_right _ (Nat.mod_lt _ hW)
  rw [Nat.add_mul, one_mul] at h₂
  unfold swapCell
  omega

private theorem swapCell_div {W p : ℕ} (hp : p < W * W) : swapCell W p / W = p % W := by
  have hW : 0 < W := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  rw [swapCell, mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul hp), add_zero]

private theorem swapCell_mod {W p : ℕ} (hp : p < W * W) : swapCell W p % W = p / W := by
  rw [swapCell, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp)]

private theorem swapCell_swapCell {W p : ℕ} (hp : p < W * W) : swapCell W (swapCell W p) = p := by
  rw [swapCell, swapCell_div hp, swapCell_mod hp, mul_comm, Nat.div_add_mod]

private theorem block_bounds {D : ℕ} (hD : 0 < D) (p : ℕ) :
    p / D * D ≤ p ∧ p < (p / D + 1) * D :=
  ⟨Nat.div_mul_le_self p D, by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hD⟩

private theorem block_separated {D p q : ℕ} (h : p ≤ q) (hne : p / D ≠ q / D) :
    (p / D + 1) * D ≤ q / D * D :=
  Nat.mul_le_mul_right _ (Nat.lt_of_le_of_ne (Nat.div_le_div_right h) hne)

/-! ### A cover from a coloring of the slots -/

-- Let `κ` color the slots with `d` colors. The `c`-th relation of the cover is
-- `lowerEnd W L κ c a ≤ upperEnd W L κ c b`. If the own slot of a cell `p` has the color `c`, then
-- both ends of its first copy are `p + 1` and both ends of its second copy are
-- `3 * (W * W) + p + 2`. Otherwise the lower end is larger and the upper end is smaller.


open Classical in
private noncomputable def lowerEnd {d : ℕ} (W : ℕ) (L : ℕ → ℕ → Prop) (κ : ℕ → Fin d) (c : Fin d)
    (a : ℕ) : ℕ :=
  if a < W * W then
    if κ (a / W) = c then a + 1
    else if L (a / W) (a % W) ∧ κ (a % W) = c then 3 * (W * W) + swapCell W a + 3
    else 2 * (W * W) + 1 - a
  else if a < 2 * (W * W) then
    if κ ((a - W * W) / W) = c then 2 * (W * W) + a + 2
    else 3 * (W * W) + 2 + ((a - W * W) / (W * d) + 1) * (W * d)
  else 5 * (W * W) + W * d + 2

open Classical in
private noncomputable def upperEnd {d : ℕ} (W : ℕ) (L : ℕ → ℕ → Prop) (κ : ℕ → Fin d) (c : Fin d)
    (b : ℕ) : ℕ :=
  if b < W * W then
    if κ (b / W) = c then b + 1 else b / (W * d) * (W * d)
  else if b < 2 * (W * W) then
    if κ ((b - W * W) / W) = c then 2 * (W * W) + b + 2
    else if L ((b - W * W) / W) ((b - W * W) % W) ∧ κ ((b - W * W) % W) = c then
      swapCell W (b - W * W)
    else 2 * (W * W) - swapCell W (b - W * W)
  else 0

section Ends

variable {d W : ℕ} {L : ℕ → ℕ → Prop} {κ : ℕ → Fin d}

private theorem lowerEnd_le (c : Fin d) (a : ℕ) :
    lowerEnd W L κ c a ≤ 5 * (W * W) + W * d + 2 := by
  unfold lowerEnd
  split_ifs with h₁
  · omega
  · have := swapCell_lt h₁
    omega
  · omega
  · omega
  · have := Nat.div_mul_le_self (a - W * W) (W * d)
    rw [Nat.add_mul, one_mul]
    omega
  · omega

private theorem lowerEnd_second {p : ℕ} (hp : p < W * W) (c : Fin d) :
    lowerEnd W L κ c (W * W + p) = if κ (p / W) = c then 2 * (W * W) + (W * W + p) + 2
      else 3 * (W * W) + 2 + (p / (W * d) + 1) * (W * d) := by
  rw [lowerEnd, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem lowerEnd_extra {a : ℕ} (ha : 2 * (W * W) ≤ a) (c : Fin d) :
    lowerEnd W L κ c a = 5 * (W * W) + W * d + 2 := by
  rw [lowerEnd, ite_eq_right (by omega), ite_eq_right (by omega)]

open Classical in
private theorem upperEnd_second {q : ℕ} (hq : q < W * W) (c : Fin d) :
    upperEnd W L κ c (W * W + q) = if κ (q / W) = c then 2 * (W * W) + (W * W + q) + 2
      else if L (q / W) (q % W) ∧ κ (q % W) = c then swapCell W q
      else 2 * (W * W) - swapCell W q := by
  rw [upperEnd, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

-- Two first copies.
private theorem cross_iff_first (hd : 0 < d) (hblock : ∀ g h, g / d = h / d → κ g = κ h → g = h)
    {a b : ℕ} (ha : a < W * W) (hb : b < W * W) :
    (a ≤ b ∧ ¬Clash d W a b) ↔ ∃ c, lowerEnd W L κ c a ≤ upperEnd W L κ c b := by
  have hW : 0 < W := Nat.pos_of_ne_zero fun h => by simp [h] at ha
  have hD : 0 < W * d := Nat.mul_pos hW hd
  constructor
  · rintro ⟨hab, hr⟩
    refine ⟨κ (a / W), ?_⟩
    rw [lowerEnd, upperEnd, ite_eq_left ha, ite_eq_left rfl, ite_eq_left hb]
    split_ifs with h
    · omega
    · have hne : a / (W * d) ≠ b / (W * d) := fun he => hr ⟨he, fun hg => h (by rw [hg])⟩
      have := block_separated hab hne
      have := (block_bounds hD a).2
      omega
  · rintro ⟨c, hc⟩
    have := swapCell_lt ha
    have := block_bounds hD b
    rw [lowerEnd, upperEnd, ite_eq_left ha, ite_eq_left hb] at hc
    have hac : κ (a / W) = c := by
      by_contra h
      rw [ite_eq_right h] at hc
      split_ifs at hc <;> omega
    rw [ite_eq_left hac] at hc
    refine ⟨by split_ifs at hc <;> omega, fun ⟨hv, hg⟩ => ?_⟩
    split_ifs at hc with h
    · refine hg (hblock _ _ ?_ (hac.trans h.symm))
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    · have := (block_bounds hD a).1
      rw [hv] at this
      omega

-- Two second copies.
private theorem cross_iff_second (hd : 0 < d) (hblock : ∀ g h, g / d = h / d → κ g = κ h → g = h)
    {p q : ℕ} (hp : p < W * W) (hq : q < W * W) :
    (p ≤ q ∧ ¬Clash d W p q) ↔
      ∃ c, lowerEnd W L κ c (W * W + p) ≤ upperEnd W L κ c (W * W + q) := by
  have hW : 0 < W := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hD : 0 < W * d := Nat.mul_pos hW hd
  simp only [lowerEnd_second hp, upperEnd_second hq]
  constructor
  · rintro ⟨hpq, hr⟩
    refine ⟨κ (q / W), ?_⟩
    rw [ite_eq_left (rfl : κ (q / W) = κ (q / W))]
    split_ifs with h
    · omega
    · have hne : p / (W * d) ≠ q / (W * d) := fun he => hr ⟨he, fun hg => h (by rw [hg])⟩
      have := block_separated hpq hne
      have := (block_bounds hD q).1
      omega
  · rintro ⟨c, hc⟩
    have := swapCell_lt hq
    have := block_bounds hD p
    have hqc : κ (q / W) = c := by
      by_contra h
      rw [ite_eq_right h] at hc
      split_ifs at hc <;> omega
    rw [ite_eq_left hqc] at hc
    refine ⟨by split_ifs at hc <;> omega, fun ⟨hv, hg⟩ => ?_⟩
    split_ifs at hc with h
    · refine hg (hblock _ _ ?_ (h.trans hqc.symm))
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    · have := (block_bounds hD q).2
      rw [← hv] at this
      omega

-- A first copy and a second copy. The edge is covered by the relation of the color of `a`, by that
-- of the color of `q`, or by the relation of any third color.
private theorem cross_iff_mixed (hd : 3 ≤ d) (hL : ∀ g h, L g h → κ g ≠ κ h)
    (hs : ∀ g h, L g h → L h g) {a q : ℕ} (ha : a < W * W) (hq : q < W * W) :
    ¬(q = swapCell W a ∧ L (a / W) (a % W)) ↔
      ∃ c, lowerEnd W L κ c a ≤ upperEnd W L κ c (W * W + q) := by
  classical
  have hfa := swapCell_lt ha
  have hfq := swapCell_lt hq
  simp only [upperEnd_second hq, lowerEnd, ite_eq_left ha]
  constructor
  · intro h
    by_contra hno
    simp only [not_exists, not_le] at hno
    have h₁ := hno (κ (a / W))
    have h₂ := hno (κ (q / W))
    rw [ite_eq_left rfl] at h₁ h₂
    have hac : L (q / W) (q % W) ∧ κ (q % W) = κ (a / W) := by
      by_contra hc
      rw [ite_eq_right hc] at h₁
      split_ifs at h₁ <;> omega
    have hqc : L (a / W) (a % W) ∧ κ (a % W) = κ (q / W) := by
      by_contra hc
      rw [ite_eq_right hc] at h₂
      split_ifs at h₂ <;> omega
    obtain ⟨c, hc₁, hc₂⟩ : ∃ c : Fin d, κ (a / W) ≠ c ∧ κ (q / W) ≠ c := by
      by_contra! hall
      have h0 := hall ⟨0, by omega⟩
      have h1 := hall ⟨1, by omega⟩
      have h2 := hall ⟨2, by omega⟩
      simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
      omega
    have h₃ := hno c
    rw [ite_eq_right hc₁, ite_eq_right hc₂, ite_eq_right (fun e => hc₁ (hac.2.symm.trans e.2)),
      ite_eq_right (fun e => hc₂ (hqc.2.symm.trans e.2))] at h₃
    rw [ite_eq_right (hac.2 ▸ hL _ _ hac.1), ite_eq_left hac] at h₁
    have he : swapCell W q = a := by omega
    exact h ⟨by rw [← he, swapCell_swapCell hq], hqc.1⟩
  · rintro ⟨c, hc⟩ ⟨rfl, hl⟩
    rw [swapCell_div ha, swapCell_mod ha, swapCell_swapCell ha] at hc
    simp only [hl, hs _ _ hl, true_and] at hc
    split_ifs at hc with h₁ h₂
    · exact hL _ _ hl (h₁.trans h₂.symm)
    · omega
    · omega
    · omega

private theorem cross_iff_exists (hd : 3 ≤ d) (hblock : ∀ g h, g / d = h / d → κ g = κ h → g = h)
    (hL : ∀ g h, L g h → κ g ≠ κ h) (hs : ∀ g h, L g h → L h g) (a b : ℕ) :
    Cross d W L a b ↔ ∃ c, lowerEnd W L κ c a ≤ upperEnd W L κ c b := by
  have hd0 : 0 < d := by omega
  -- outside the three cases above there is no edge, and none of the relations holds
  have none (hab : ¬Cross d W L a b) (hlt : ∀ c, upperEnd W L κ c b < lowerEnd W L κ c a) :
      Cross d W L a b ↔ ∃ c, lowerEnd W L κ c a ≤ upperEnd W L κ c b :=
    iff_of_false hab fun ⟨c, hc⟩ => (hlt c).not_ge hc
  rcases Nat.lt_or_ge b (W * W) with hb₁ | hb₁
  · rcases Nat.lt_or_ge a (W * W) with ha₁ | ha₁
    · rw [← cross_iff_first hd0 hblock ha₁ hb₁]
      simp [Cross, hb₁, Nat.not_le.mpr ha₁, Nat.not_le.mpr hb₁]
    · refine none (by unfold Cross; omega) fun c => ?_
      have := Nat.div_mul_le_self b (W * d)
      rw [upperEnd, ite_eq_left hb₁, lowerEnd, ite_eq_right (Nat.not_lt.mpr ha₁)]
      split_ifs <;> omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hb₁
  by_cases hq : q < W * W
  · have hq' : W * W + q < 2 * (W * W) := by omega
    rcases Nat.lt_or_ge a (W * W) with ha₁ | ha₁
    · rw [← cross_iff_mixed hd hL hs ha₁ hq]
      simp [Cross, ha₁, hq', Nat.not_le.mpr ha₁]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le ha₁
    by_cases hp : p < W * W
    · rw [← cross_iff_second hd0 hblock hp hq]
      simp [Cross, hq']
    · refine none (by unfold Cross; omega) fun c => ?_
      have := swapCell_lt hq
      rw [upperEnd_second hq, lowerEnd_extra (by omega)]
      split_ifs <;> omega
  · refine none (by unfold Cross; omega) fun c => ?_
    rw [upperEnd, ite_eq_right (by omega), ite_eq_right (by omega), lowerEnd]
    split_ifs <;> omega

end Ends

/-! ### A coloring of the slots from a cover -/

-- If `f` is injective away from `x`, then these `d - 1` values miss at most one of `k ≤ d` colors.
private theorem eq_of_avoid {d k : ℕ} (hk : k ≤ d) (x : Fin d) (f : Fin d → Fin k)
    (hf : ∀ i j, i ≠ x → j ≠ x → f i = f j → i = j) {u v : Fin k} (hu : ∀ i, i ≠ x → f i ≠ u)
    (hv : ∀ i, i ≠ x → f i ≠ v) : u = v := by
  have hcard : ((Finset.univ.erase x).image f).card = d - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      Fintype.card_fin]
    exact fun i hi j hj => hf i j (by simpa using hi) (by simpa using hj)
  refine (Finset.card_le_one (s := ((Finset.univ.erase x).image f)ᶜ)).mp ?_ u ?_ v ?_
  · rw [Finset.card_compl, hcard, Fintype.card_fin]
    omega
  · simpa using hu
  · simpa using hv

private theorem not_cross_first {d W p q : ℕ} {L : ℕ → ℕ → Prop} (hp : p < W * W)
    (hq : q < W * W) (h : Clash d W p q) : ¬Cross d W L p q := by
  rintro (h' | h' | h')
  · exact h'.2.2 h
  · omega
  · omega

private theorem not_cross_second {d W p q : ℕ} {L : ℕ → ℕ → Prop} (h : Clash d W p q) :
    ¬Cross d W L (W * W + p) (W * W + q) := by
  rintro (h' | h' | h')
  · omega
  · omega
  · rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h'
    exact h'.2.2.2 h

-- Vertices of the two sides with the same number are joined, except the extra ones. Color such a
-- number by a relation that covers this edge. Cells with adjacent own slots then get different
-- colors, and the color of a cell depends only on its own slot.
private theorem coloring_of_cover {d n k : ℕ} {L : ℕ → ℕ → Prop} (hk : k ≤ d)
    (hblock : ∀ g h, g / d = h / d → g ≠ h → L g h) (F G : Fin k → ℕ → ℝ)
    (h : ∀ a < sideSize (d * n), ∀ b < sideSize (d * n),
      Cross d (d * n) L a b ↔ ∃ c, F c a ≤ G c b) :
    ∃ κ : Fin (d * n) → Fin k, ∀ g h, L g.val h.val → κ g ≠ κ h := by
  rcases Nat.eq_zero_or_pos (d * n) with h0 | hW
  · exact ⟨fun g => absurd g.isLt (by omega), fun g => absurd g.isLt (by omega)⟩
  have hd : 0 < d := Nat.pos_of_mul_pos_right hW
  generalize hWn : d * n = W at h hW ⊢
  -- the cell with own slot `g` and partner slot `p`
  have hcell {g p : ℕ} (hg : g < W) (hp : p < W) : g * W + p < W * W := by
    have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hg)
    rw [Nat.succ_mul] at this
    omega
  have hown {g p : ℕ} (hp : p < W) : (g * W + p) / W = g := by
    rw [mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hp, add_zero]
  have hpartner {g p : ℕ} (hp : p < W) : (g * W + p) % W = p := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  have hself (a : ℕ) (ha : a < 2 * (W * W)) : ∃ c, F c a ≤ G c a := by
    refine (h a (by unfold sideSize; omega) a (by unfold sideSize; omega)).mp ?_
    by_cases h' : a < W * W
    · exact .inl ⟨h', le_rfl, fun hc => hc.2 rfl⟩
    · exact .inr (.inr ⟨by omega, ha, le_rfl, fun hc => hc.2 rfl⟩)
  have : Nonempty (Fin k) := ⟨(hself 0 (by have := hcell hW hW; omega)).choose⟩
  choose! col hcol using hself
  have hne {a b : ℕ} (ha : a < 2 * (W * W)) (hb : b < 2 * (W * W)) (hab : ¬Cross d W L a b)
      (hba : ¬Cross d W L b a) : col a ≠ col b := by
    intro e
    rw [h a (by unfold sideSize; omega) b (by unfold sideSize; omega), not_exists] at hab
    rw [h b (by unfold sideSize; omega) a (by unfold sideSize; omega), not_exists] at hba
    have h₁ := hcol a ha
    have h₂ := hcol b hb
    rw [← e] at h₂
    linarith [hab (col a), hba (col a)]
  -- `C 0 g p` and `C 1 g p` are the colors of the two copies of a cell
  let C (z g p : ℕ) : Fin k := col (z * (W * W) + (g * W + p))
  have hclash {z g g' p p' : ℕ} (hz : z < 2) (hg : g < W) (hg' : g' < W) (hp : p < W)
      (hp' : p' < W) (hv : g / d = g' / d) (hgg' : g ≠ g') : C z g p ≠ C z g' p' := by
    have h₁ := hcell hg hp
    have h₂ := hcell hg' hp'
    have hc : Clash d W (g * W + p) (g' * W + p') := by
      rw [Clash, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hown hp, hown hp']
      exact ⟨hv, hgg'⟩
    have hc' : Clash d W (g' * W + p') (g * W + p) := ⟨hc.1.symm, hc.2.symm⟩
    obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · simp only [C, zero_mul, zero_add]
      exact hne (by omega) (by omega) (not_cross_first h₁ h₂ hc) (not_cross_first h₂ h₁ hc')
    · simp only [C, one_mul]
      exact hne (by omega) (by omega) (not_cross_second hc) (not_cross_second hc')
  have hadj {g p : ℕ} (hg : g < W) (hp : p < W) (hl : L g p) : C 0 g p ≠ C 1 p g := by
    have h₁ := hcell hg hp
    have h₂ := hcell hp hg
    simp only [C, zero_mul, zero_add, one_mul]
    refine hne (by omega) (by omega) ?_ ?_
    · rintro (h' | h' | h')
      · omega
      · exact h'.2.2.2 ⟨by rw [swapCell, hown hp, hpartner hp], by rwa [hown hp, hpartner hp]⟩
      · omega
    · rintro (h' | h' | h') <;> omega
  -- `s g i` is the slot of type `i` of the vertex of `g`
  let s (g : ℕ) (i : Fin d) : ℕ := g / d * d + i.val
  have hs {g : ℕ} (hg : g < W) (i : Fin d) : s g i < W := by
    have h₁ := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (hWn ▸ hg)))
    rw [Nat.succ_mul, mul_comm n d, hWn] at h₁
    have := i.isLt
    dsimp only [s]
    omega
  have hsv (g : ℕ) (i : Fin d) : s g i / d = g / d := by
    dsimp only [s]
    rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt, add_zero]
  have hsne {g : ℕ} {i : Fin d} (hi : i ≠ ⟨g % d, Nat.mod_lt _ hd⟩) : s g i ≠ g := fun e => by
    have := Nat.div_add_mod' g d
    exact hi (Fin.ext (by dsimp only [s] at e ⊢; omega))
  have hsinj {z g : ℕ} (hz : z < 2) (hg : g < W) (i j : Fin d)
      (e : C z (s g i) g = C z (s g j) g) : i = j := by
    by_contra hij
    exact hclash hz (hs hg i) (hs hg j) hg hg (by rw [hsv, hsv])
      (fun h' => hij (Fin.ext (by dsimp only [s] at h'; omega))) e
  -- the color of a copy of a cell depends neither on the partner slot nor on the copy
  have hsame {z g p p' : ℕ} (hz : z < 2) (hg : g < W) (hp : p < W) (hp' : p' < W) :
      C z g p = C z g p' :=
    eq_of_avoid hk _ (fun i => C z (s g i) g) (fun i j _ _ => hsinj hz hg i j)
      (fun i hi => hclash hz (hs hg i) hg hg hp (hsv g i) (hsne hi))
      (fun i hi => hclash hz (hs hg i) hg hg hp' (hsv g i) (hsne hi))
  have hcopy {g p : ℕ} (hg : g < W) (hp : p < W) : C 1 g p = C 0 g g := by
    refine eq_of_avoid hk _ (fun i => C 0 (s g i) g) (fun i j _ _ => hsinj two_pos hg i j)
      (fun i hi => ?_) (fun i hi => hclash two_pos (hs hg i) hg hg hg (hsv g i) (hsne hi))
    rw [hsame one_lt_two hg hp (hs hg i)]
    exact hadj (hs hg i) hg (hblock _ _ (hsv g i) (hsne hi))
  refine ⟨fun g => C 0 g.val g.val, fun g p hl => ?_⟩
  change C 0 g.val g.val ≠ C 0 p.val p.val
  rw [hsame two_pos g.isLt g.isLt p.isLt, ← hcopy p.isLt g.isLt]
  exact hadj g.isLt p.isLt hl

/-! ### The slots of a graph -/

-- Adjacency of the slots `g` and `h` of the graph with edge list `es`.
private def SlotAdj (d : ℕ) (es : List (ℕ × ℕ)) (g h : ℕ) : Prop :=
  (g % d ≠ h % d ∧ (g / d = h / d ∨ 3 ≤ g % d ∨ 3 ≤ h % d)) ∨
    (g % d = 0 ∧ h % d = 0 ∧ ((g / d, h / d) ∈ es ∨ (h / d, g / d) ∈ es))

private theorem SlotAdj.symm {d : ℕ} {es : List (ℕ × ℕ)} {g h : ℕ} (hl : SlotAdj d es g h) :
    SlotAdj d es h g := by
  rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  · exact .inl ⟨h₁.symm, by omega⟩
  · exact .inr ⟨h₂, h₁, h₃.symm⟩

-- The slots of type at least `3` are colored by their type, the first three slots of `v` by the
-- cyclic shift of `0, 1, 2` that starts at the color of `v`.
private theorem exists_slotColoring {d : ℕ} (hd : 3 ≤ d) {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    (hc : ColProper c es) :
    ∃ κ : ℕ → Fin d, (∀ g h, g / d = h / d → κ g = κ h → g = h) ∧
      ∀ g h, SlotAdj d es g h → κ g ≠ κ h := by
  let κ (g : ℕ) : Fin d :=
    ⟨if g % d < 3 then ((c (g / d)).val + g % d) % 3 else g % d, by
      have := Nat.mod_lt g (show 0 < d by omega)
      split_ifs <;> omega⟩
  have hκ (g : ℕ) : (κ g).val =
      if g % d < 3 then ((c (g / d)).val + g % d) % 3 else g % d := rfl
  refine ⟨κ, fun g h hv he => Nat.ext_div_mod hv ?_, fun g h hl he => ?_⟩
  · have he := congrArg Fin.val he
    rw [hκ, hκ, hv] at he
    split_ifs at he <;> omega
  · have he := congrArg Fin.val he
    rw [hκ, hκ] at he
    rcases hl with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂, h₃⟩
    · rw [h₂] at he
      split_ifs at he <;> omega
    · split_ifs at he <;> omega
    · rw [h₁, h₂] at he
      have h₄ : c (g / d) ≠ c (h / d) := h₃.elim (hc _) fun h => (hc _ h).symm
      simp only [Nat.zero_lt_succ, ite_true, add_zero] at he
      rw [Nat.mod_eq_of_lt (c (g / d)).isLt, Nat.mod_eq_of_lt (c (h / d)).isLt] at he
      exact h₄ (Fin.ext he)

-- The slots of type at least `3` of the vertex `0` have `d - 3` distinct colors, and no slot of
-- type `0` has one of these.
private theorem colorable_of_slotColoring {d n k : ℕ} (hd : 3 ≤ d) (hk : k ≤ d)
    {es : List (ℕ × ℕ)} (κ : Fin (d * n) → Fin k)
    (hκ : ∀ g h, SlotAdj d es g.val h.val → κ g ≠ κ h) : (edgeGraph n es).Colorable 3 := by
  classical
  have hd0 : 0 < d := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .of_isEmpty 3
  have hdn : d ≤ d * n := Nat.le_mul_of_pos_right d hn
  let x (v : Fin n) : Fin (d * n) := ⟨d * v.val, Nat.mul_lt_mul_of_pos_left v.isLt hd0⟩
  have hx₁ (v : Fin n) : (x v).val / d = v.val := Nat.mul_div_cancel_left _ hd0
  have hx₂ (v : Fin n) : (x v).val % d = 0 := Nat.mul_mod_right _ _
  let y (i : Fin (d - 3)) : Fin (d * n) := ⟨i.val + 3, by omega⟩
  have hy (i : Fin (d - 3)) : (y i).val % d = i.val + 3 := by
    change (i.val + 3) % d = i.val + 3
    exact Nat.mod_eq_of_lt (by omega)
  have hinj : Function.Injective (κ ∘ y) := by
    intro i j e
    by_contra hij
    refine hκ (y i) (y j) (.inl ?_) e
    rw [hy, hy]
    exact ⟨fun h => hij (Fin.ext (by omega)), .inr (.inl (by omega))⟩
  have hfree (v : Fin n) : κ (x v) ∈ (Set.range (κ ∘ y))ᶜ := by
    rintro ⟨i, hi⟩
    refine hκ (x v) (y i) (.inl ?_) hi.symm
    rw [hx₂, hy]
    exact ⟨by omega, .inr (.inr (by omega))⟩
  have hcard : Fintype.card ↥(Set.range (κ ∘ y))ᶜ ≤ 3 := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective hinj]
    simp only [Fintype.card_fin]
    omega
  let C : (edgeGraph n es).Coloring ↥(Set.range (κ ∘ y))ᶜ :=
    SimpleGraph.Coloring.mk (fun v => ⟨κ (x v), hfree v⟩) fun {u v} huv e => by
      refine hκ (x u) (x v) (.inr ⟨hx₂ u, hx₂ v, ?_⟩) (congrArg Subtype.val e)
      rw [hx₁, hx₁]
      exact ((SimpleGraph.fromRel_adj _ _ _).mp huv).2
  exact C.colorable.mono hcard

/-! ### The instance -/

private noncomputable def target (d n : ℕ) (es : List (ℕ × ℕ)) :
    CocomparabilityIntervalDimensionRecognitionInstance :=
  (2 * sideSize (d * n), sideEdges (sideSize (d * n)) (Cross d (d * n) (SlotAdj d es)))

private theorem feasible_target_iff {d n : ℕ} (hd : 3 ≤ d) {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    CocomparabilityIntervalDimensionRecognitionFeasible d (target d n es) ↔
      (edgeGraph n es).Colorable 3 := by
  constructor
  · intro h
    obtain ⟨k, hk, F, G, hFG⟩ := cover_of_feasible (by unfold sideSize; omega)
      (fun a _ => by unfold Cross sideSize; omega) h
    obtain ⟨κ, hκ⟩ := coloring_of_cover hk
      (fun g h hv hne => .inl ⟨fun ht => hne (Nat.ext_div_mod hv ht), .inl hv⟩) F G hFG
    exact colorable_of_slotColoring hd hk κ hκ
  · intro h
    obtain ⟨c, hc⟩ := (colorable_iff_exists_colProper hb).mp h
    obtain ⟨κ, hblock, hκ⟩ := exists_slotColoring hd hc
    exact feasible_of_cover (by omega) _ _ (fun c a _ => lowerEnd_le c a)
      fun a _ b _ => cross_iff_exists hd hblock hκ (fun _ _ => SlotAdj.symm) a b

-- On the encoding of a loop-free graph whose edges have endpoints in range, the problem agrees
-- with 3-COLOR.
private theorem dec_target {d n : ℕ} (hd : 3 ≤ d) {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    cocomparabilityIntervalDimensionRecognitionDec d (bitEncode (target d n es)) =
      col3Dec (encodeE n es) := by
  classical
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, cocomparabilityIntervalDimensionRecognitionDec,
    bitDecode_bitEncode, decide_eq_true_iff, feasible_target_iff hd hb]
  exact and_congr (iff_of_true (wellFormed_sideEdges _ _)
    fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) Iff.rfl

/-! ### Polynomial-time tests -/

-- `PolyCount n` says that the number `n s` can be written in unary in polynomial time. These
-- counts are closed under truncated subtraction, division and remainder, and the tests below
-- under the Boolean connectives.


-- Some polynomial-time map decides `P`.
private def Decided (P : List Bool → Prop) : Prop :=
  ∃ f : List Bool → Bool, IsPolyTime f ∧ ∀ s, f s = true ↔ P s

section Tests

variable {P Q : List Bool → Prop} {a b : List Bool → ℕ}

private theorem Decided.not : Decided P → Decided fun s => ¬P s := by
  rintro ⟨f, hf, h⟩
  exact ⟨_, polyNotB hf, fun s => by simp [← h]⟩

private theorem Decided.and : Decided P → Decided Q → Decided fun s => P s ∧ Q s := by
  rintro ⟨f, hf, h⟩ ⟨g, hg, h'⟩
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, fun s => by simp [← h, ← h']⟩

private theorem Decided.or : Decided P → Decided Q → Decided fun s => P s ∨ Q s := by
  rintro ⟨f, hf, h⟩ ⟨g, hg, h'⟩
  exact ⟨_, IsPolyTime.combine Bool.or hf hg, fun s => by simp [← h, ← h']⟩

private theorem Decided.le (ha : PolyCount a) (hb : PolyCount b) : Decided fun s => a s ≤ b s :=
  ⟨_, ha.le hb, fun _ => decide_eq_true_iff⟩

private theorem Decided.lt (ha : PolyCount a) (hb : PolyCount b) : Decided fun s => a s < b s :=
  ⟨_, (ha.add (.const 1)).le hb, fun _ => decide_eq_true_iff⟩

private theorem Decided.eq (ha : PolyCount a) (hb : PolyCount b) : Decided fun s => a s = b s :=
  ⟨_, ha.eq hb, fun _ => decide_eq_true_iff⟩

private theorem polyIf {f : List Bool → List Bool} [DecidablePred P] (hP : Decided P)
    (hf : IsPolyTime f) : IsPolyTime fun s => if P s then f s else [] := by
  obtain ⟨g, hg, h⟩ := hP
  convert polyIte hg hf (polyConst []) using 2 with s
  simp only [h]

private theorem polyCount_comp (ha : PolyCount a) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyCount fun s => a (f s) :=
  hf.comp ha

private theorem polyCount_index : PolyCount fun s => (firstFrame s).length :=
  .length polyFirstFrame

-- A number is the count of the indices below it, so testing an index suffices.
private theorem polyCount_of_lt (hb : PolyCount b) (hle : ∀ s, a s ≤ b s)
    (h : Decided fun s => (firstFrame s).length < a (afterFrame s)) : PolyCount a := by
  have key (t m : ℕ) : (List.range m).flatMap (fun i => if i < t then [false] else []) =
      List.replicate (min m t) false := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      split_ifs with hm
      · rw [min_eq_left hm.le, min_eq_left (Nat.succ_le_of_lt hm), List.replicate_succ']
      · rw [min_eq_right (by omega), min_eq_right (by omega), List.append_nil]
  have := polyFlatMapRange (f := fun s i => if i < a s then [false] else []) hb
    (polyIf h (polyConst [false]))
  unfold PolyCount
  convert this using 2 with s
  rw [key, min_eq_right (hle s)]

private theorem polyCount_sub (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun s => a s - b s := by
  refine polyCount_of_lt ha (fun s => Nat.sub_le _ _) ?_
  obtain ⟨f, hf, h⟩ := Decided.lt (polyCount_index.add (polyCount_comp hb polyAfterFrame))
    (polyCount_comp ha polyAfterFrame)
  exact ⟨f, hf, fun s => (h s).trans Nat.lt_sub_iff_add_lt.symm⟩

private theorem polyCount_div (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun s => a s / b s := by
  refine polyCount_of_lt ha (fun s => Nat.div_le_self _ _) ?_
  have hb' := polyCount_comp hb polyAfterFrame
  obtain ⟨f, hf, h⟩ := (Decided.lt (.const 0) hb').and
    (Decided.le ((polyCount_index.add (.const 1)).mul hb') (polyCount_comp ha polyAfterFrame))
  refine ⟨f, hf, fun s => (h s).trans ?_⟩
  rcases Nat.eq_zero_or_pos (b (afterFrame s)) with h0 | h0
  · simp [h0]
  · exact (and_iff_right h0).trans (Nat.le_div_iff_mul_le h0).symm

private theorem polyCount_mod (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun s => a s % b s := by
  simpa only [Nat.mod_def] using polyCount_sub ha (hb.mul (polyCount_div ha hb))

end Tests

/-! ### Reading the graph -/

-- `reduceCsp` rewrites the unary encoding of a graph as a list with one item per vertex and a list
-- with one item per edge.


private def verts (x : List Bool) : ℕ :=
  (firstFrame (reduceCsp x)).length / (delimit (bitEncode cspColors)).length

private def edgesOf (x : List Bool) : List (ℕ × ℕ) := ((decodeE x).map Prod.snd).getD []

private theorem verts_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : verts (encodeE n es) = n := by
  have h : reduceCsp (encodeE n es) = delimit (bitEncode (List.replicate n cspColors)) ++
      bitEncode (cspOfGraph n es).2 := by
    simp only [reduceCsp, decodeE_encodeE]
    rfl
  have h0 : 0 < (delimit (bitEncode cspColors)).length := by
    rw [length_delimit]
    omega
  rw [verts, h, firstFrame_delimit, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  simp only [List.length_flatMap, List.map_replicate, List.sum_replicate, smul_eq_mul]
  exact Nat.mul_div_cancel n h0

private theorem edgesOf_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : edgesOf (encodeE n es) = es := by
  rw [edgesOf, decodeE_encodeE]
  rfl

private theorem polyCount_verts : PolyCount verts :=
  polyCount_div (.length (isPolyTime_reduceCsp.comp polyFirstFrame)) (.const _)

private theorem decided_mem_edgesOf {x : List Bool → List Bool} {i j : List Bool → ℕ}
    (hx : IsPolyTime x) (hi : PolyCount i) (hj : PolyCount j) :
    Decided fun s => (i s, j s) ∈ edgesOf (x s) := by
  let P (k e : List Bool) : Bool :=
    decide (Computability.decodeNat (firstFrame e) = Computability.decodeNat (firstFrame k)) &&
      decide (Computability.decodeNat (firstFrame (afterFrame e)) =
        Computability.decodeNat (afterFrame k))
  have hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s) :=
    .combine Bool.and
      (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
      (polyNatEq ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
        (polyFirstFrame.comp polyAfterFrame))
  refine ⟨_, polyAnyF hP (polyPack hi.binary hj.binary)
    ((hx.comp isPolyTime_reduceCsp).comp polyAfterFrame), fun s => ?_⟩
  simp only [Function.comp_apply, reduceCsp, edgesOf]
  cases decodeE (x s) with
  | none =>
    rw [show afterFrame (bitEncode noCsp) = (([] : List (List Bool)).map delimit).flatten from rfl,
      anyF, undelimitBlocks_flatten_delimit]
    simp
  | some g =>
    obtain ⟨n, es⟩ := g
    change anyF P _ (afterFrame (delimit (bitEncode (cspOfGraph n es).1) ++
      (((es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)).map bitEncode).map delimit).flatten)) =
        true ↔ (i s, j s) ∈ es
    rw [afterFrame_delimit, anyF, undelimitBlocks_flatten_delimit]
    have hP' (e : ℕ × ℕ) : P (delimit (bitEncode (i s)) ++ bitEncode (j s))
        (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) = true ↔ e = (i s, j s) := by
      rw [show bitEncode (e.1, e.2, cspEdgeRel e.1 e.2) = delimit (bitEncode e.1) ++
        (delimit (bitEncode e.2) ++ bitEncode (cspEdgeRel e.1 e.2)) from rfl]
      simp [P, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat, Prod.ext_iff]
    simp only [List.any_map, List.any_eq_true, Function.comp_apply, hP', exists_eq_right]

/-! ### Testing the edges of the instance -/

section Edges

variable {d : ℕ} {x : List Bool → List Bool} {W a b : List Bool → ℕ}

private theorem decided_slotAdj (hx : IsPolyTime x) (ha : PolyCount a) (hb : PolyCount b) :
    Decided fun s => SlotAdj d (edgesOf (x s)) (a s) (b s) := by
  have hd := PolyCount.const d
  have a₁ := polyCount_div ha hd
  have a₂ := polyCount_mod ha hd
  have b₁ := polyCount_div hb hd
  have b₂ := polyCount_mod hb hd
  exact ((Decided.eq a₂ b₂).not.and ((Decided.eq a₁ b₁).or
    ((Decided.le (.const 3) a₂).or (.le (.const 3) b₂)))).or
    ((Decided.eq a₂ (.const 0)).and ((Decided.eq b₂ (.const 0)).and
      ((decided_mem_edgesOf hx a₁ b₁).or (decided_mem_edgesOf hx b₁ a₁))))

private theorem decided_clash (hW : PolyCount W) (ha : PolyCount a) (hb : PolyCount b) :
    Decided fun s => Clash d (W s) (a s) (b s) :=
  have hD := hW.mul (.const d)
  (Decided.eq (polyCount_div ha hD) (polyCount_div hb hD)).and
    (Decided.eq (polyCount_div ha hW) (polyCount_div hb hW)).not

private theorem decided_cross (hx : IsPolyTime x) (hW : PolyCount W) (ha : PolyCount a)
    (hb : PolyCount b) :
    Decided fun s => Cross d (W s) (SlotAdj d (edgesOf (x s))) (a s) (b s) := by
  have hM := hW.mul hW
  have hM₂ := (PolyCount.const 2).mul hM
  have a₁ := polyCount_div ha hW
  have a₂ := polyCount_mod ha hW
  exact ((Decided.lt hb hM).and ((Decided.le ha hb).and (decided_clash hW ha hb).not)).or
    (((Decided.lt ha hM).and ((Decided.le hM hb).and ((Decided.lt hb hM₂).and
      ((Decided.eq hb (hM.add ((a₂.mul hW).add a₁))).and (decided_slotAdj hx a₁ a₂)).not))).or
    ((Decided.le hM ha).and ((Decided.lt hb hM₂).and ((Decided.le ha hb).and
      (decided_clash hW (polyCount_sub ha hM) (polyCount_sub hb hM)).not))))

private theorem polyCount_sideSize (hW : PolyCount W) : PolyCount fun s => sideSize (W s) :=
  ((PolyCount.const 2).mul (hW.mul hW)).add (.const 1)

private theorem decided_sideAdj (hx : IsPolyTime x) (hW : PolyCount W) (ha : PolyCount a)
    (hb : PolyCount b) : Decided fun s =>
      SideAdj (sideSize (W s)) (Cross d (W s) (SlotAdj d (edgesOf (x s)))) (a s) (b s) :=
  have hT := polyCount_sideSize hW
  (Decided.lt hb hT).or ((Decided.le hT ha).or (decided_cross hx hW ha (polyCount_sub hb hT)))

end Edges

/-! ### Writing the instance -/

open Classical in
private theorem bitEncode_sideEdges (T : ℕ) (R : ℕ → ℕ → Prop) :
    bitEncode (sideEdges T R) = (List.range (2 * T)).flatMap fun u =>
      (List.range (2 * T)).flatMap fun v =>
        if u < v ∧ SideAdj T R u v then delimit (bitEncode (u, v)) else [] := by
  have filter_flatMap (l : List (ℕ × ℕ)) (p : ℕ × ℕ → Prop) [DecidablePred p]
      (g : ℕ × ℕ → List Bool) :
      (l.filter fun e => decide (p e)).flatMap g = l.flatMap fun e => if p e then g e else [] := by
    induction l with
    | nil => rfl
    | cons e l ih => by_cases he : p e <;> simp [he, ih]
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, sideEdges, filter_flatMap]
  change (List.flatMap _ _).flatMap _ = _
  simp only [List.flatMap_assoc, List.flatMap_map]

private theorem polyTarget (d : ℕ) :
    IsPolyTime fun x => bitEncode (target d (verts x) (edgesOf x)) := by
  classical
  let T (x : List Bool) : ℕ := sideSize (d * verts x)
  let R (x : List Bool) : ℕ → ℕ → Prop := Cross d (d * verts x) (SlotAdj d (edgesOf x))
  have hW : PolyCount fun x => d * verts x := (PolyCount.const d).mul polyCount_verts
  have hN : PolyCount fun x => 2 * T x := (PolyCount.const 2).mul (polyCount_sideSize hW)
  -- one candidate edge `(u, v)`, with `v` and then `u` framed in front of `x`
  have hx := polyAfterFrame.comp polyAfterFrame
  have hu := polyCount_comp polyCount_index polyAfterFrame
  have hv := polyCount_index
  have hedge := polyIf ((Decided.lt hu hv).and
    (decided_sideAdj (d := d) hx (polyCount_comp hW hx) hu hv))
    ((polyPack hu.binary hv.binary).comp polyDelimit)
  have hedges := polyFlatMapRange (f := fun x u => (List.range (2 * T x)).flatMap fun v =>
    if u < v ∧ SideAdj (T x) (R x) u v then delimit (bitEncode (u, v)) else []) hN
    (polyFlatMapRange (polyCount_comp hN polyAfterFrame) hedge)
  convert polyPack hN.binary hedges using 2 with x
  exact congrArg _ (bitEncode_sideEdges _ _)

/-- **SAT reduces to RECOGNITION OF CO-COMPARABILITY GRAPHS OF POSETS OF INTERVAL DIMENSION AT
MOST `d` for every fixed `d ≥ 3`.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: H. L. Bodlaender, T. Kloks, D. Kratsch and H. Müller,
Treewidth and minimum fill-in on d-trapezoid graphs, J. Graph Algorithms Appl. 2(5) (1998), Section
1, p. 4 (recognition is NP-complete for every fixed $d \ge 3$), and Section 3, Theorem 14, p. 9 (the
d-trapezoid graphs are exactly the co-comparability graphs of posets of interval dimension at most
$d$). -/
public theorem satDec_polyManyOneRed_cocomparabilityIntervalDimensionRecognition (d : ℕ)
    (_hd : 3 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (cocomparabilityIntervalDimensionRecognitionDec d) := by
  refine ⟨_, isPolyTime_reduceCol.comp (polyTarget d), fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, verts_encodeE, edgesOf_encodeE,
    dec_target _hd hb]

end MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition
