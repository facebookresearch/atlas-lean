/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortSplit
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Drawing the split grid

Use the sum and difference of the grid coordinates as axes. Each path runs horizontally,
and every wire joins sites one vertical unit apart. A port has only one horizontal
neighbor and a middle site has no vertical neighbors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortSplit

open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open Construction Gadgets

/- An interior point of a unit interval with integer endpoints determines the interval,
even among closed intervals of length at most one with integer endpoints. -/
private theorem unit_interval {a b c d : ℤ} {t u : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hab : (a - b).natAbs = 1) (hcd : (c - d).natAbs ≤ 1)
    (he : (a : ℝ) + t * (b - a) = (c : ℝ) + u * (d - c)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have overlap {l r : ℤ} (hl : (l : ℝ) < (c : ℝ) + u * (d - c))
      (hr : (c : ℝ) + u * (d - c) < (r : ℝ)) :
      (l < c ∨ l < d) ∧ (c < r ∨ d < r) := by
    constructor
    · by_contra! h
      have h₁ : (c : ℝ) ≤ l := by exact_mod_cast h.1
      have h₂ : (d : ℝ) ≤ l := by exact_mod_cast h.2
      linarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr h₁),
        mul_nonneg hu (sub_nonneg.mpr h₂)]
    · by_contra! h
      have h₁ : (r : ℝ) ≤ c := by exact_mod_cast h.1
      have h₂ : (r : ℝ) ≤ d := by exact_mod_cast h.2
      linarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr h₁),
        mul_nonneg hu (sub_nonneg.mpr h₂)]
  rcases show a + 1 = b ∨ b + 1 = a by omega with h | h
  · have h' : (a : ℝ) + 1 = b := by exact_mod_cast h
    rw [← h', add_sub_cancel_left, mul_one] at he
    have := overlap (l := a) (r := b) (by linarith) (by linarith)
    omega
  · have h' : (b : ℝ) + 1 = a := by exact_mod_cast h
    rw [show (b : ℝ) - a = -1 by linarith] at he
    have := overlap (l := b) (r := a) (by linarith) (by linarith)
    omega

private theorem planar_of_unit {V : Type*} {G : SimpleGraph V} (p : V → ℤ × ℤ)
    (inj : Function.Injective p) (step : ∀ ⦃a b⦄, G.Adj a b → isGridEdge (p a) (p b)) :
    G.IsPlanar := by
  let f : V → ℝ × ℝ := fun v => ((p v).1, (p v).2)
  have fi : Function.Injective f := by
    intro a b h
    exact inj (Prod.ext (Int.cast_inj.mp (congrArg Prod.fst h))
      (Int.cast_inj.mp (congrArg Prod.snd h)))
  refine Or.inr ⟨f, fi, fun _ _ e => fi.ne e.ne, ?_⟩
  have endpoint {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
      (hne : ({a, b} : Set V) ≠ {c, d}) {z : ℝ × ℝ}
      (hz : z ∈ SimpleGraph.Segment (f a) (f b)) (hz' : z ∈ SimpleGraph.Segment (f c) (f d)) :
      z ∈ ({f a, f b} : Set (ℝ × ℝ)) := by
    obtain ⟨t, ht, ht', hx, hy⟩ := hz
    obtain ⟨u, hu, hu', hx', hy'⟩ := hz'
    rcases ht.eq_or_lt with h | ht
    · subst t
      exact Or.inl (Prod.ext (by simpa using hx) (by simpa using hy))
    rcases ht'.eq_or_lt with h | ht'
    · subst t
      exact Or.inr (Prod.ext (by simpa using hx) (by simpa using hy))
    exfalso
    apply hne
    rw [Set.pair_eq_pair_iff]
    have hab := step ab
    have hcd := step cd
    simp only [isGridEdge, decide_eq_true_eq] at hab hcd
    have ex := hx.symm.trans hx'
    have ey := hy.symm.trans hy'
    dsimp only [f] at ex ey
    rcases show ((p a).1 - (p b).1).natAbs = 1 ∨ ((p a).2 - (p b).2).natAbs = 1 by
      omega with h | h
    · have hpair := unit_interval ht ht' hu hu' h (by omega) ex
      have h₁ : (p a).2 = (p b).2 := by omega
      have h₂ : (p c).2 = (p d).2 := by omega
      simp only [h₁, h₂, sub_self, mul_zero, add_zero, Int.cast_inj] at ey
      rcases hpair with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact .inl ⟨inj (Prod.ext e (by omega)), inj (Prod.ext e' ey)⟩
      · exact .inr ⟨inj (Prod.ext e (by omega)), inj (Prod.ext e' (by omega))⟩
    · have hpair := unit_interval ht ht' hu hu' h (by omega) ey
      have h₁ : (p a).1 = (p b).1 := by omega
      have h₂ : (p c).1 = (p d).1 := by omega
      simp only [h₁, h₂, sub_self, mul_zero, add_zero, Int.cast_inj] at ex
      rcases hpair with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact .inl ⟨inj (Prod.ext (by omega) e), inj (Prod.ext ex e')⟩
      · exact .inr ⟨inj (Prod.ext (by omega) e), inj (Prod.ext (by omega) e')⟩
  intro a b c d ab cd hne z hz
  exact ⟨endpoint ab cd hne hz.1 hz.2, endpoint cd ab hne.symm hz.2 hz.1⟩

def height (n v : ℕ) : ℕ := ((gridCoord n v).1 + (gridCoord n v).2 + 6).toNat

theorem height_cast (n v : ℕ) :
    (height n v : ℤ) = (gridCoord n v).1 + (gridCoord n v).2 + 6 := by
  apply Int.toNat_of_nonneg
  unfold gridCoord
  split
  · have hb := varCoord_bounds ⟨v % varV, Nat.mod_lt _ (by decide)⟩
    have := Int.natCast_nonneg (v / varV)
    dsimp only [tileW] at hb ⊢
    omega
  · have hb := tileCoord_bounds ⟨(v - n * varV) % tileV, Nat.mod_lt _ (by decide)⟩
    have := Int.natCast_nonneg ((v - n * varV) / tileV / (2 * n))
    dsimp only [tileW, tileH] at hb ⊢
    omega

variable {I : DominatingSetInstance} {n : ℕ}

def Layout (I : DominatingSetInstance) (n : ℕ) : Prop :=
  ∀ e ∈ I.2.1, isGridEdge (gridCoord n e.1) (gridCoord n e.2)

theorem Layout.rising (hl : Layout I n) : Rising I (height n) := by
  intro e he
  have h := hl _ he
  simp only [isGridEdge, decide_eq_true_eq] at h
  have := height_cast n e.1
  have := height_cast n e.2
  omega

private def point (n : ℕ) {k : ℕ} (v : Fin (4 * k)) : ℤ × ℤ :=
  let p := gridCoord n (owner v)
  (3 * (p.1 + p.2) + (v.val % 4 : ℕ), p.1 - p.2)

private theorem point_site (n : ℕ) {k : ℕ} (a : Fin k) (i : Fin 4) :
    point n (site a i) = (3 * ((gridCoord n a).1 + (gridCoord n a).2) + i.val,
      (gridCoord n a).1 - (gridCoord n a).2) := by
  have hi : (site a i).val % 4 = i.val := by simp only [site]; omega
  simp only [point, owner_site, hi]

private theorem point_injective (n k : ℕ) : Function.Injective (point n (k := k)) := by
  intro u v he
  obtain ⟨a, i, rfl⟩ := exists_site u
  obtain ⟨b, j, rfl⟩ := exists_site v
  simp only [point_site, Prod.mk.injEq] at he
  have hab : a = b := Fin.ext (gridCoord_injective n (Prod.ext (by omega) (by omega)))
  have hij : i = j := by omega
  rw [hab, hij]

private theorem link_step (hl : Layout I n) {a b : Fin I.1} (e : Link I (height n) a b) :
    (gridCoord n a).1 + (gridCoord n a).2 + 1 = (gridCoord n b).1 + (gridCoord n b).2 ∧
    ((gridCoord n a).1 - (gridCoord n a).2 -
      ((gridCoord n b).1 - (gridCoord n b).2)).natAbs = 1 := by
  have := height_cast n a
  have := height_cast n b
  have ht := e.2
  rcases e.1.2 with h | h
  · have h' := hl (a.val, b.val) h
    simp only [isGridEdge, decide_eq_true_eq] at h'
    omega
  · have h' := hl (b.val, a.val) h
    simp only [isGridEdge, decide_eq_true_eq] at h'
    omega

private theorem neighbor (hl : Layout I n) {a : Fin I.1} {i : Fin 4} {v : Fin (4 * I.1)}
    (e : (Graph (split I (height n))).Adj (site a i) v) :
    let p := point n (site a i)
    let q := point n v
    (i.val < 3 ∧ q.1 = p.1 + 1 ∧ q.2 = p.2) ∨
    (0 < i.val ∧ q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    ((i = 0 ∨ i = 3) ∧ q.1 = p.1 ∧ (q.2 - p.2).natAbs = 1) := by
  obtain ⟨b, j, rfl⟩ := exists_site v
  simp only [point_site]
  rcases (adj_iff hl.rising a b i j).mp e with ⟨rfl, hij⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · omega
  · have := link_step hl h
    omega
  · have := link_step hl h
    omega

theorem planar (hl : Layout I n) : (Graph (split I (height n))).IsPlanar := by
  refine planar_of_unit (point n (k := I.1)) (point_injective n I.1) ?_
  intro a b e
  obtain ⟨c, i, rfl⟩ := exists_site (n := I.1) a
  have := neighbor hl e
  simp only [isGridEdge, decide_eq_true_eq]
  omega

open Classical in
theorem subcubic (hl : Layout I n) (v : Fin (4 * I.1)) :
    (Graph (split I (height n))).degree v ≤ 3 := by
  obtain ⟨a, i, rfl⟩ := exists_site v
  let p := point n (site a i)
  let choices : Finset (ℤ × ℤ) :=
    {if i = 3 then (p.1 - 1, p.2) else (p.1 + 1, p.2),
     if i = 0 ∨ i = 3 then (p.1, p.2 - 1) else (p.1 - 1, p.2), (p.1, p.2 + 1)}
  refine (Finset.card_le_card_of_injOn (point n (k := I.1)) (t := choices) ?_
    (point_injective n I.1).injOn).trans Finset.card_le_three
  intro w hw
  have e := SimpleGraph.mem_neighborFinset _ _ _ |>.mp hw
  have hp := neighbor hl e
  simp only [choices, p, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp only [Prod.ext_iff] <;> omega

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortSplit
