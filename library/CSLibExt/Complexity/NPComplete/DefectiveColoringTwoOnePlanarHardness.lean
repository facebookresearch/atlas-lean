/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DefectiveColoringTwoOnePlanarDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to (2,1)-DEFECTIVE COLORING of planar graphs

In a rectangular array, each column transmits a variable and each row checks a dense clause.
Two opposite-colored vertices in a tile each have room for one neighbor of their own color.
Joining both to the incoming flag and the complement of the outgoing flag forces the flag to
pass straight through. Omitting one edge lets the flag change to the value of a literal.
Two extra columns fix the flags at the ends of every clause to opposite colors. The top row
sets the relative colors of those columns without choosing a distinguished color.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveColoringTwoOnePlanar

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity DenseSAT

private abbrev Edges := List (ℕ × ℕ)
private abbrev Word := List Bool

/-! ### Local constraints -/

private inductive Tile where
  | wire | pos | neg | copy | invert

-- The west and north inputs are 0 and 1. The east and south outputs are 13 and 14.
-- The three copies of K₂,₃ invert 1 onto 3, 3 onto 14 and 2 onto 13, respectively.
private def core : Edges :=
  [(1, 3), (1, 5), (1, 6), (4, 3), (4, 5), (4, 6),
   (3, 8), (3, 9), (3, 14), (7, 8), (7, 9), (7, 14),
   (2, 11), (2, 12), (2, 13), (10, 11), (10, 12), (10, 13), (0, 1), (0, 3)]

private def edges (t : Tile) : Edges := core ++ match t with
  | .wire => [(2, 1), (2, 3)]
  | .pos => [(2, 1)]
  | .neg => [(2, 3)]
  | .copy => [(2, 1), (2, 3), (0, 5)]
  | .invert => [(2, 1), (2, 3), (0, 4)]

private def rule (t : Tile) (w n e : Bool) : Bool := match t with
  | .wire => e == w
  | .pos => e == w || e == n
  | .neg => e == w || e == !n
  | .copy => e == w && w == n
  | .invert => e == w && w == !n

private def paint (w n e : Bool) : ℕ → Bool
  | 0 => w
  | 1 | 4 | 8 | 9 | 14 => n
  | 3 | 5 | 6 | 7 => !n
  | 2 | 10 => !e
  | _ => e

private def arcs (es : Edges) : Edges := es ++ es.map Prod.swap

private theorem arc_iff {es : Edges} {x y : ℕ} :
    (x, y) ∈ arcs es ↔ (x, y) ∈ es ∨ (y, x) ∈ es := by
  simp [arcs]

private def Valid (es : Edges) (c : ℕ → Bool) : Prop :=
  ∀ ⦃x y z⦄, (x, y) ∈ arcs es → (x, z) ∈ arcs es → c x = c y → c x = c z → y = z

-- If the two hubs differ, two of the three common neighbors match the same hub.
-- Once the hubs agree, no common neighbor can match them both.
private theorem opposite {es : Edges} {c : ℕ → Bool} (h : Valid es c)
    (a b x y z : ℕ) (hab : a ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ax : (a, x) ∈ es) (ay : (a, y) ∈ es) (az : (a, z) ∈ es)
    (bx : (b, x) ∈ es) (by' : (b, y) ∈ es) (bz : (b, z) ∈ es) :
    c a = c b ∧ c x = !c a ∧ c y = !c a := by
  have pair {u v w : ℕ} (ne : v ≠ w) (uv : (u, v) ∈ es) (uw : (u, w) ∈ es) :
      ¬(c u = c v ∧ c u = c w) := fun p => ne (h (arc_iff.mpr (.inl uv))
        (arc_iff.mpr (.inl uw)) p.1 p.2)
  have leaf {u : ℕ} (au : (a, u) ∈ es) (bu : (b, u) ∈ es) :
      ¬(c u = c a ∧ c u = c b) := fun p => hab (h (arc_iff.mpr (.inr au))
        (arc_iff.mpr (.inr bu)) p.1 p.2)
  exact (show ∀ a b x y z : Bool,
    ¬(a = x ∧ a = y) → ¬(a = x ∧ a = z) → ¬(a = y ∧ a = z) →
    ¬(b = x ∧ b = y) → ¬(b = x ∧ b = z) → ¬(b = y ∧ b = z) →
    ¬(x = a ∧ x = b) → ¬(y = a ∧ y = b) → a = b ∧ x = !a ∧ y = !a by decide)
    _ _ _ _ _ (pair hxy ax ay) (pair hxz ax az) (pair hyz ay az)
    (pair hxy bx by') (pair hxz bx bz) (pair hyz by' bz) (leaf ax bx) (leaf ay by')

private theorem read_tile {t : Tile} {c : ℕ → Bool} (h : Valid (edges t) c) :
    c 14 = c 1 ∧ rule t (c 0) (c 1) (c 13) = true := by
  have hc : Valid core c := by
    have sub {x y : ℕ} (hm : (x, y) ∈ arcs core) : (x, y) ∈ arcs (edges t) := by
      rw [arc_iff] at hm ⊢
      exact hm.imp (List.mem_append_left _) (List.mem_append_left _)
    exact fun _ _ _ h₁ h₂ => h (sub h₁) (sub h₂)
  obtain ⟨h4, h3, h5⟩ := opposite hc 1 4 3 5 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 := (opposite hc 3 7 14 8 9 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  have h13 := (opposite hc 2 10 13 11 12 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  refine ⟨by simp [h14, h3], ?_⟩
  have hz (i : ℕ) (hi : (2, i) ∈ edges t) (hi' : (0, i) ∈ core) :
      ¬(c i = c 0 ∧ c i = c 2) := fun p => absurd (h (arc_iff.mpr (.inr
        (List.mem_append_left _ hi'))) (arc_iff.mpr (.inr hi)) p.1 p.2) (by decide)
  have extra (i : ℕ) (hi : (0, i) ∈ edges t) (h₁ : 1 ≠ i) (h₃ : 3 ≠ i) : c 0 ≠ c i := by
    intro he
    have aux (j : ℕ) (hj : (0, j) ∈ core) (hne : j ≠ i) : c 0 ≠ c j :=
      fun he' => hne (h (arc_iff.mpr (.inl (List.mem_append_left _ hj)))
        (arc_iff.mpr (.inl hi)) he' he)
    exact aux 3 (by decide) h₃ ((Bool.eq_not_of_ne (aux 1 (by decide) h₁)).trans h3.symm)
  have through (h₁ : (2, 1) ∈ edges t) (h₃ : (2, 3) ∈ edges t) : (!c 2) = c 0 := by
    have hneg := hz 3 h₃ (by decide)
    rw [h3] at hneg
    exact (show ∀ w n b : Bool, ¬(n = w ∧ n = b) → ¬((!n) = w ∧ (!n) = b) → (!b) = w
      by decide) _ _ _ (hz 1 h₁ (by decide)) hneg
  rw [h13]
  cases t with
  | pos =>
    exact (show ∀ w n b : Bool, ¬(n = w ∧ n = b) → rule .pos w n (!b) = true by decide)
      _ _ _ (hz 1 (by decide) (by decide))
  | neg =>
    have hneg := hz 3 (by decide) (by decide)
    rw [h3] at hneg
    exact (show ∀ w n b : Bool, ¬((!n) = w ∧ (!n) = b) → rule .neg w n (!b) = true by decide)
      _ _ _ hneg
  | wire => exact beq_iff_eq.mpr (through (by decide) (by decide))
  | copy =>
    rw [through (by decide) (by decide)]
    simpa [rule, h5] using Bool.eq_not_of_ne (extra 5 (by decide) (by decide) (by decide))
  | invert =>
    rw [through (by decide) (by decide), h4]
    simpa [rule] using Bool.eq_not_of_ne (extra 4 (by decide) (by decide) (by decide))

-- Both ends of a monochromatic edge belong to this tile, never to an output port.
private def matching (t : Tile) (w n e : Bool) : Edges :=
  (arcs (edges t)).filter fun a => paint w n e a.1 == paint w n e a.2

private theorem paint_ok (t : Tile) (w n e : Bool) (h : rule t w n e = true) :
    ((matching t w n e).map Prod.fst).Nodup ∧
    ∀ a ∈ matching t w n e, a.1 < 13 ∧ a.2 < 13 := by
  revert h
  cases t <;> cases w <;> cases n <;> cases e <;> decide

/-! ### Gluing tiles

Reserve thirteen vertices per tile, including an extra column and row for the outputs.
The first vertex of every listed edge belongs to the tile that emits it.
-/

private abbrev Board := ℕ → ℕ → Tile

private def site (n i j k : ℕ) := k + 13 * (j + (n + 1) * i)

private def pin (n i j k : ℕ) :=
  if k = 13 then site n i (j + 1) 0 else if k = 14 then site n (i + 1) j 1 else site n i j k

private def atSite {α : Type} (n : ℕ) (f : ℕ → ℕ → ℕ → α) (x : ℕ) :=
  f (x / 13 / (n + 1)) (x / 13 % (n + 1)) (x % 13)

private theorem at_site {α : Type} {n i j k : ℕ} (f : ℕ → ℕ → ℕ → α) (hj : j ≤ n)
    (hk : k < 13) : atSite n f (site n i j k) = f i j k := by
  simp [atSite, site, Nat.add_mul_mod_self_left, Nat.add_mul_div_left, Nat.mod_eq_of_lt hk,
    Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le hj)]

private theorem local_pin {n i j k : ℕ} (hk : k < 13) : pin n i j k = site n i j k := by
  simp [pin, show k ≠ 13 by omega, show k ≠ 14 by omega]

private theorem same_site {n i j k i' j' k' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (hk : k < 13) (hk' : k' < 13) (he : pin n i j k = pin n i' j' k') :
    i = i' ∧ j = j' ∧ k = k' := by
  rw [local_pin hk, local_pin hk'] at he
  have h := congrArg (atSite n fun a b c => (a, b, c)) he
  simpa only [at_site _ hj hk, at_site _ hj' hk', Prod.mk.injEq] using h

private theorem pin_inj {n i j x y : ℕ} (hj : j < n) (hx : x < 15) (hy : y < 15)
    (he : pin n i j x = pin n i j y) : x = y := by
  have inv (k : ℕ) (hk : k < 15) :
      atSite n (fun a b c => if a = i + 1 then 14 else if b = j + 1 then 13 else c)
        (pin n i j k) = k := by
    rcases show k = 13 ∨ k = 14 ∨ k < 13 by omega with rfl | rfl | h
    · rw [show pin n i j 13 = site n i (j+1) 0 by rfl, at_site _ hj (by decide)]
      simp
    · rw [show pin n i j 14 = site n (i+1) j 1 by rfl, at_site _ hj.le (by decide)]
      simp
    · rw [local_pin h, at_site _ hj.le h]
      simp
  exact (inv x hx).symm.trans (he ▸ inv y hy)

private def place (n i j : ℕ) (a : ℕ × ℕ) := (pin n i j a.1, pin n i j a.2)

private def block (n i j : ℕ) (t : Tile) := (edges t).map (place n i j)

private def grid (m n : ℕ) (T : Board) : DefectiveColoringTwoOnePlanarInstance :=
  (13 * ((n + 1) * (m + 1)), (List.range m).flatMap fun i =>
    (List.range n).flatMap fun j => block n i j (T i j))

private theorem bounds (t : Tile) : (edges t).Nodup ∧ ∀ a ∈ edges t,
    a.1 < 13 ∧ a.2 < 15 ∧ a.1 ≠ a.2 ∧ a.swap ∉ edges t := by cases t <;> decide

private theorem pins_lt {t : Tile} {x y : ℕ} (h : (x, y) ∈ arcs (edges t)) :
    x < 15 ∧ y < 15 := by
  rcases arc_iff.mp h with h | h <;> obtain ⟨h₁, h₂, -⟩ := (bounds t).2 _ h <;>
    dsimp at h₁ h₂ <;> omega

private theorem pin_lt {m n i j k : ℕ} (hi : i < m) (hj : j < n) (hk : k < 15) :
    pin n i j k < 13 * ((n + 1) * (m + 1)) := by
  have h (a b c : ℕ) (ha : a ≤ m) (hb : b ≤ n) (hc : c < 13) :
      site n a b c < 13 * ((n + 1) * (m + 1)) := by
    have := Nat.mul_le_mul_left (n + 1) ha
    rw [Nat.mul_succ]
    unfold site
    omega
  unfold pin
  split_ifs <;> apply h <;> omega

private theorem mem_grid {m n : ℕ} {T : Board} {a : ℕ × ℕ} :
    a ∈ (grid m n T).2 ↔ ∃ i < m, ∃ j < n, ∃ e ∈ edges (T i j), place n i j e = a := by
  simp only [grid, List.mem_flatMap, List.mem_range, block, List.mem_map]

private theorem arc_grid {m n x y : ℕ} {T : Board} :
    (x, y) ∈ arcs (grid m n T).2 ↔ ∃ i < m, ∃ j < n, ∃ a ∈ arcs (edges (T i j)),
      pin n i j a.1 = x ∧ pin n i j a.2 = y := by
  simp only [arc_iff, mem_grid, place, Prod.mk.injEq]
  constructor
  · rintro (⟨i, hi, j, hj, ⟨u, v⟩, he, h₁, h₂⟩ | ⟨i, hi, j, hj, ⟨u, v⟩, he, h₁, h₂⟩)
    · exact ⟨i, hi, j, hj, (u, v), arc_iff.mpr (.inl he), h₁, h₂⟩
    · exact ⟨i, hi, j, hj, (v, u), arc_iff.mpr (.inr he), h₂, h₁⟩
  · rintro ⟨i, hi, j, hj, ⟨u, v⟩, he, h₁, h₂⟩
    rcases arc_iff.mp he with he | he
    · exact .inl ⟨i, hi, j, hj, (u, v), he, h₁, h₂⟩
    · exact .inr ⟨i, hi, j, hj, (v, u), he, h₂, h₁⟩

private theorem block_inj {n i j i' j' : ℕ} {t t' : Tile} {a b : ℕ × ℕ}
    (hj : j < n) (hj' : j' < n) (ha : a ∈ edges t) (hb : b ∈ edges t')
    (he : place n i j a = place n i' j' b) : i = i' ∧ j = j' ∧ a = b := by
  obtain ⟨hx, hy, -⟩ := (bounds t).2 _ ha
  obtain ⟨hu, hv, -⟩ := (bounds t').2 _ hb
  obtain ⟨rfl, rfl, h⟩ := same_site hj.le hj'.le hx hu (congrArg Prod.fst he)
  exact ⟨rfl, rfl, Prod.ext h (pin_inj hj hy hv (congrArg Prod.snd he))⟩

private theorem grid_nodup (m n : ℕ) (T : Board) : (grid m n T).2.Nodup := by
  have disj {i j i' j' : ℕ} (hj : j < n) (hj' : j' < n) (hne : i ≠ i' ∨ j ≠ j') :
      (block n i j (T i j)).Disjoint (block n i' j' (T i' j')) := by
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hx'
    obtain ⟨rfl, rfl, -⟩ := block_inj hj hj' ha hb he.symm
    simp at hne
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have h := List.mem_range.mp hj
    exact List.Nodup.map_on (fun _ ha _ hb he => (block_inj h h ha hb he).2.2) (bounds _).1
  · exact (List.nodup_range (n := n)).imp_of_mem fun hj hj' ne =>
      disj (List.mem_range.mp hj) (List.mem_range.mp hj') (.inr ne)
  · apply List.nodup_range.imp
    intro i i' ne x hx hx'
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨j', hj', h'⟩ := List.mem_flatMap.mp hx'
    exact disj (List.mem_range.mp hj) (List.mem_range.mp hj') (.inl ne) h h'

private theorem grid_spec {m n : ℕ} {T : Board} {a : ℕ × ℕ} (ha : a ∈ (grid m n T).2) :
    a.1 < (grid m n T).1 ∧ a.2 < (grid m n T).1 ∧ a.1 ≠ a.2 ∧ a.swap ∉ (grid m n T).2 := by
  obtain ⟨i, hi, j, hj, e, he, rfl⟩ := mem_grid.mp ha
  obtain ⟨hx, hy, hne, hrev⟩ := (bounds _).2 _ he
  have hx' : e.1 < 15 := by omega
  refine ⟨pin_lt hi hj hx', pin_lt hi hj hy, fun h => hne (pin_inj hj hx' hy h), ?_⟩
  intro h
  obtain ⟨i', _, j', hj', f, hf, eq⟩ := mem_grid.mp h
  obtain ⟨hu, hv, -⟩ := (bounds _).2 _ hf
  have hfst : pin n i' j' f.1 = pin n i j e.2 := congrArg Prod.fst eq
  have hsnd : pin n i' j' f.2 = pin n i j e.1 := congrArg Prod.snd eq
  have mono {r s k : ℕ} (hk : k < 15) : s + (n + 1) * r ≤ pin n r s k / 13 := by
    unfold pin site
    split_ifs <;> rw [Nat.add_mul_div_left _ _ (by decide : 0 < 13)]
    · omega
    · rw [Nat.mul_succ]; omega
    · omega
  have home (r s k : ℕ) (hk : k < 13) : pin n r s k / 13 = s + (n + 1) * r := by
    rw [local_pin hk, site, Nat.add_mul_div_left _ _ (by decide : 0 < 13),
      Nat.div_eq_of_lt hk, zero_add]
  have hle := mono (r := i) (s := j) hy
  rw [← hfst, home _ _ _ hu] at hle
  have hge := mono (r := i') (s := j') hv
  rw [hsnd, home _ _ _ hx] at hge
  have hid := le_antisymm hge hle
  have ej := congrArg (· % (n + 1)) hid
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj.le),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj'.le)] at ej
  subst j'
  have ei := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (Nat.add_left_cancel hid)
  subst i'
  have ef : f = e.swap := Prod.ext (pin_inj hj (by omega) hy hfst) (pin_inj hj hv hx' hsnd)
  exact hrev (ef ▸ hf)

/-! ### From colorings to signals and back -/

private def Signals (m n : ℕ) (T : Board) : Prop :=
  ∃ (v : ℕ → Bool) (f : ℕ → ℕ → Bool), ∀ i < m, ∀ j < n,
    rule (T i j) (f i j) (v j) (f i (j + 1)) = true

private theorem valid_iff {m n : ℕ} {T : Board} :
    DefectiveColoringTwoOnePlanarFeasible (grid m n T) ↔
      ∃ c, Valid (grid m n T).2 c := by
  classical
  let G := grid m n T
  have ok {x y : ℕ} (h : (x, y) ∈ arcs G.2) : x < G.1 ∧ y < G.1 ∧ x ≠ y := by
    rcases arc_iff.mp h with h | h
    · exact ⟨(grid_spec h).1, (grid_spec h).2.1, (grid_spec h).2.2.1⟩
    · exact ⟨(grid_spec h).2.1, (grid_spec h).1, (grid_spec h).2.2.1.symm⟩
  have adj (u v : Fin G.1) : (Graph G).Adj u v ↔ (u.val, v.val) ∈ arcs G.2 := by
    rw [Graph, Karp.edgeGraph, SimpleGraph.fromRel_adj, ← arc_iff]
    exact and_iff_right_of_imp fun h eq => (ok h).2.2 (congrArg Fin.val eq)
  unfold DefectiveColoringTwoOnePlanarFeasible
  change (∃ c : Fin G.1 → Fin 2, ∀ v, (((Graph G).neighborFinset v).filter
    fun u => c u = c v).card ≤ 1) ↔ _
  simp only [Finset.card_le_one_iff, Finset.mem_filter, SimpleGraph.mem_neighborFinset, adj]
  constructor
  · rintro ⟨c, hc⟩
    let d := fun x => if h : x < G.1 then c ⟨x, h⟩ else 0
    refine ⟨fun x => decide (d x = 1), ?_⟩
    intro x y z xy xz hy hz
    have inj : Function.Injective (fun b : Fin 2 => decide (b = 1)) := by
      intro a b; revert a b; decide
    have eq := hc ⟨x, (ok xy).1⟩ (a := ⟨y, (ok xy).2.1⟩) (b := ⟨z, (ok xz).2.1⟩)
      ⟨xy, by simpa [d, (ok xy).1, (ok xy).2.1] using (inj hy).symm⟩
      ⟨xz, by simpa [d, (ok xy).1, (ok xz).2.1] using (inj hz).symm⟩
    exact congrArg Fin.val eq
  · rintro ⟨c, hc⟩
    let enc : Bool → Fin 2 := fun b => if b then 1 else 0
    have inj : Function.Injective enc := by unfold Function.Injective enc; decide
    refine ⟨fun v => enc (c v.val), ?_⟩
    rintro x a b ⟨ha, ea⟩ ⟨hb, eb⟩
    exact Fin.ext (hc ha hb (inj ea).symm (inj eb).symm)

private theorem read_grid {m n : ℕ} {T : Board} {c : ℕ → Bool} (h : Valid (grid m n T).2 c) :
    Signals m n T := by
  have tile (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) :
      Valid (edges (T i j)) (c ∘ pin n i j) := by
    intro x y z hy hz ey ez
    exact pin_inj hj (pins_lt hy).2 (pins_lt hz).2
      (h (arc_grid.mpr ⟨i, hi, j, hj, (x, y), hy, rfl, rfl⟩)
         (arc_grid.mpr ⟨i, hi, j, hj, (x, z), hz, rfl, rfl⟩) ey ez)
  refine ⟨fun j => c (site n 0 j 1), fun i j => c (site n i j 0), ?_⟩
  intro i hi j hj
  have eq : c (site n i j 1) = c (site n 0 j 1) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (read_tile (tile i (by omega) j hj)).1.trans (ih (by omega))
  dsimp only
  rw [← eq]
  exact (read_tile (tile i hi j hj)).2

private theorem write_grid {m n : ℕ} {T : Board} (h : Signals m n T) :
    ∃ c, Valid (grid m n T).2 c := by
  obtain ⟨v, f, hf⟩ := h
  let col := fun i j => paint (f i j) (v j) (f i (j + 1))
  let c := atSite n col
  have cp {i j k : ℕ} (hj : j < n) (hk : k < 15) : c (pin n i j k) = col i j k := by
    unfold c
    rcases show k = 13 ∨ k = 14 ∨ k < 13 by omega with rfl | rfl | h'
    · exact at_site col hj (by decide : 0 < 13)
    · exact at_site col hj.le (by decide : 1 < 13)
    · rw [local_pin h', at_site _ hj.le h']
  have mono {i j : ℕ} {a : ℕ × ℕ} (hj : j < n) (ha : a ∈ arcs (edges (T i j)))
      (he : c (pin n i j a.1) = c (pin n i j a.2)) :
      a ∈ matching (T i j) (f i j) (v j) (f i (j + 1)) := by
    rw [cp hj (pins_lt ha).1, cp hj (pins_lt ha).2] at he
    exact List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr he⟩
  refine ⟨c, ?_⟩
  intro x y z xy xz ey ez
  obtain ⟨i, hi, j, hj, a, ha, rfl, rfl⟩ := arc_grid.mp xy
  obtain ⟨u, hu, w, hw, b, hb, eq, rfl⟩ := arc_grid.mp xz
  rw [← eq] at ez
  have ma := mono hj ha ey
  have mb := mono hw hb ez
  have pa := paint_ok _ _ _ _ (hf i hi j hj)
  have pb := paint_ok _ _ _ _ (hf u hu w hw)
  obtain ⟨rfl, rfl, he⟩ := same_site hw.le hj.le (pb.2 _ mb).1 (pa.2 _ ma).1 eq
  rw [List.inj_on_of_nodup_map pa.1 mb ma he]

/-! ### A row of tiles for each clause -/

private def count (s : Word) := (decodeCNF s).length

private def occurs (s : Word) (i j : ℕ) (b : Bool) : Bool :=
  ((decodeCNF s)[i]?.bind fun c => c[j]?) == some (some b)

private def board (s : Word) (i j : ℕ) : Tile :=
  if j = 0 then .copy
  else if j = s.length + 1 then (if i = 0 then .invert else .copy)
  else if i = 0 then .wire
  else if occurs s (i - 1) (j - 1) true then .pos
  else if occurs s (i - 1) (j - 1) false then .neg
  else .wire

private def instanceOf (s : Word) := grid (count s + 1) (s.length + 2) (board s)

private theorem slot_rule {s : Word} {i j : ℕ} (hi : i < (decodeCNF s).length)
    (hj : j < s.length) (w n e : Bool) :
    rule (board s (i + 1) (j + 1)) w n e = true ↔
      e = w ∨ (decodeCNF s)[i][j]? = some (some (n == e)) := by
  simp only [board, Nat.succ_ne_zero, Nat.succ.injEq, hj.ne, ite_false, Nat.add_sub_cancel,
    occurs, List.getElem?_eq_getElem hi, Option.bind_some]
  generalize (decodeCNF s)[i][j]? = x
  revert x w n e
  decide

private theorem signals_of_sat {s : Word} (h : SAT s) :
    Signals (count s + 1) (s.length + 2) (board s) := by
  obtain ⟨a, ha⟩ := h
  let v := fun j => if j = 0 then false else if j = s.length + 1 then true
    else a.getD (j - 1) false
  have row (i : ℕ) : ∃ f : ℕ → Bool, i < count s + 1 → ∀ j < s.length + 2,
      rule (board s i j) (f j) (v j) (f (j + 1)) = true := by
    cases i with
    | zero =>
      refine ⟨fun _ => false, fun _ j _ => ?_⟩
      by_cases hj : j = 0
      · subst j; rfl
      by_cases hj' : j = s.length + 1
      · subst j; simp [board, v, rule]
      simp [board, hj, hj', rule]
    | succ i =>
      by_cases hi : i < (decodeCNF s).length
      · have hm := List.getElem_mem hi
        obtain ⟨k, b, hk, hb⟩ := ha _ hm
        have hlen := length_le_of_mem_decodeAux s [] _ hm
        have hs := (List.getElem?_eq_some_iff.mp hk).1
        have hks : k < s.length := by simp at hlen; omega
        -- Switch the flag just after one satisfied literal.
        refine ⟨fun j => decide (k + 1 < j), fun _ j hj => ?_⟩
        cases j with
        | zero => simp [board, v, rule]
        | succ j =>
          by_cases hj' : j = s.length
          · subst j
            simp [board, v, rule, hks, show k + 1 < s.length + 2 by omega]
          rw [slot_rule hi (by omega)]
          by_cases he : j = k
          · subst j
            right
            simp [v, hk, hks.ne, List.getD_eq_getElem?_getD, hb]
          · left; simp only [decide_eq_decide]; omega
      · exact ⟨fun _ => false, fun h' => False.elim (hi (Nat.lt_of_succ_lt_succ h'))⟩
  choose f hf using row
  exact ⟨v, f, hf⟩

private theorem sat_of_signals {s : Word}
    (h : Signals (count s + 1) (s.length + 2) (board s)) : SAT s := by
  obtain ⟨v, f, hf⟩ := h
  have left (i : ℕ) (hi : i < count s + 1) : f i 1 = v 0 := by
    have hh : f i 1 = f i 0 ∧ f i 0 = v 0 := by
      simpa [board, rule] using hf i hi 0 (by omega)
    exact hh.1.trans hh.2
  have top (j : ℕ) (hj : j ≤ s.length) : f 0 (j + 1) = v 0 := by
    induction j with
    | zero => exact left 0 (by omega)
    | succ j ih =>
      have hh := hf 0 (by omega) (j + 1) (by omega)
      simpa [board, rule, show j ≠ s.length by omega, ih (by omega)] using hh
  have opp : v 0 ≠ v (s.length + 1) := by
    have hh : f 0 (s.length + 2) = v 0 ∧ v 0 = !v (s.length + 1) := by
      simpa [board, rule, top _ le_rfl] using hf 0 (by omega) (s.length + 1) (by omega)
    rw [hh.2]
    simp
  let a := fun j => v (j + 1) == v (s.length + 1)
  refine ⟨(List.range s.length).map a, ?_⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hi' : i + 1 < count s + 1 := Nat.succ_lt_succ hi
  by_contra hn
  have stuck (j : ℕ) (hj : j ≤ s.length) : f (i + 1) (j + 1) ≠ v (s.length + 1) := by
    induction j with
    | zero => rw [left _ hi']; exact opp
    | succ j ih =>
      intro he
      have hs := hf (i + 1) hi' (j + 1) (by omega)
      rw [slot_rule hi (by omega), he] at hs
      rcases hs with he' | hit
      · exact ih (by omega) he'.symm
      · exact hn ⟨j, a j, hit, by rw [List.getElem?_map, List.getElem?_range hj]; rfl⟩
  have hr : f (i + 1) (s.length + 2) = f (i + 1) (s.length + 1) ∧
      f (i + 1) (s.length + 1) = v (s.length + 1) := by
    simpa [board, rule] using hf (i + 1) hi' (s.length + 1) (by omega)
  exact stuck _ le_rfl hr.2

/-! ### A straight-line drawing

Each tile occupies a square of side 32. The two output ports lie on the next tile's
boundary. Only the endpoints of a segment can meet a side of its square. Within the
square, check the side of each supporting line by integer determinants.
-/

private abbrev Point := ℤ × ℤ
private abbrev Plane := ℝ × ℝ

private def position : ℕ → Point
  | 0 => (0, 12)
  | 1 => (12, 0)
  | 2 => (24, 12)
  | 3 => (13, 24)
  | 4 => (8, 16)
  | 5 => (6, 10)
  | 6 => (10, 9)
  | 7 => (16, 28)
  | 8 => (16, 25)
  | 9 => (15, 27)
  | 10 => (26, 14)
  | 11 => (25, 16)
  | 12 => (25, 14)
  | 13 => (32, 12)
  | _ => (12, 32)

private noncomputable def translate (i j : ℕ) (a : Point) : Plane :=
  (32 * j + (a.1 : ℝ), 32 * i + (a.2 : ℝ))

private noncomputable def draw (n : ℕ) := atSite n fun i j k => translate i j (position k)

private theorem draw_pin {n i j k : ℕ} (hj : j < n) (hk : k < 15) :
    draw n (pin n i j k) = translate i j (position k) := by
  unfold draw
  rcases show k = 13 ∨ k = 14 ∨ k < 13 by omega with rfl | rfl | h
  · rw [show pin n i j 13 = site n i (j+1) 0 by rfl, at_site _ hj (by decide)]
    simp [translate, position]; ring
  · rw [show pin n i j 14 = site n (i+1) j 1 by rfl, at_site _ hj.le (by decide)]
    simp [translate, position]; ring
  · rw [local_pin h, at_site _ hj.le h]

private theorem draw_inj (n : ℕ) : Function.Injective (draw n) := by
  have box : ∀ k ∈ List.range 13, 0 ≤ (position k).1 ∧ (position k).1 < 32 ∧
      0 ≤ (position k).2 ∧ (position k).2 < 32 := by decide
  have unique : ∀ k ∈ List.range 13, ∀ l ∈ List.range 13,
      position k = position l → k = l := by decide
  intro x y he
  have hx := List.mem_range.mpr (Nat.mod_lt x (by decide : 0 < 13))
  have hy := List.mem_range.mpr (Nat.mod_lt y (by decide : 0 < 13))
  obtain ⟨xa, xb, xc, xd⟩ := box _ hx
  obtain ⟨ya, yb, yc, yd⟩ := box _ hy
  have ex : 32 * (↑(x / 13 % (n + 1)) : ℤ) + (position (x % 13)).1 =
      32 * ↑(y / 13 % (n + 1)) + (position (y % 13)).1 := by
    apply (Int.cast_injective (α := ℝ))
    push_cast
    exact congrArg Prod.fst he
  have ey : 32 * (↑(x / 13 / (n + 1)) : ℤ) + (position (x % 13)).2 =
      32 * ↑(y / 13 / (n + 1)) + (position (y % 13)).2 := by
    apply (Int.cast_injective (α := ℝ))
    push_cast
    exact congrArg Prod.snd he
  have hm := unique _ hx _ hy (Prod.ext (by omega) (by omega))
  have hdiv : x / 13 / (n + 1) = y / 13 / (n + 1) := by omega
  have hd := Nat.mod_add_div (x / 13) (n + 1)
  rw [hdiv] at hd
  have := Nat.mod_add_div (y / 13) (n + 1)
  omega

private def footprint := core ++ [(2, 1), (2, 3), (0, 5), (0, 4)]

private theorem on_tile (t : Tile) : ∀ e ∈ edges t, e ∈ footprint := by cases t <;> decide

private def det (a b c : Point) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def apart (a b c d : Point) : Bool :=
  decide (0 < det a b c * det a b d ∨
    (c = a ∨ c = b) ∧ det a b d ≠ 0 ∨ (d = a ∨ d = b) ∧ det a b c ≠ 0)

private def separated (e f : ℕ × ℕ) : Bool :=
  apart (position e.1) (position e.2) (position f.1) (position f.2)

-- One check covers the union of all five edge lists, including both possible extra edges.
private theorem drawing_check : ∀ e ∈ footprint, ∀ f ∈ footprint,
    e = f ∨ separated e f = true ∨ separated f e = true := by decide +kernel

private theorem local_meet {i j : ℕ} {a b c d : Point} {p : Plane}
    (h : apart a b c d = true)
    (hp : p ∈ SimpleGraph.Segment (translate i j a) (translate i j b))
    (hq : p ∈ SimpleGraph.Segment (translate i j c) (translate i j d)) :
    (p = translate i j a ∨ p = translate i j b) ∧
    (p = translate i j c ∨ p = translate i j d) := by
  obtain ⟨s, _, _, sx, sy⟩ := hp
  obtain ⟨t, ht, ht', tx, ty⟩ := hq
  have eq : (1 - t) * (det a b c : ℝ) + t * (det a b d : ℝ) = 0 := by
    simp only [translate] at sx sy tx ty
    unfold det
    push_cast
    linear_combination ((b.2 : ℝ) - a.2) * (tx - sx) - ((b.1 : ℝ) - a.1) * (ty - sy)
  unfold apart at h
  rw [decide_eq_true_eq] at h
  rcases h with h | ⟨h, hn⟩ | ⟨h, hn⟩
  · have h' : 0 < (det a b c : ℝ) * det a b d := by exact_mod_cast h
    have hn : (det a b c : ℝ) ≠ 0 := left_ne_zero_of_mul h'.ne'
    have hp' := sq_pos_of_ne_zero hn
    have he := congrArg (· * (det a b c : ℝ)) eq
    have hpos := mul_nonneg (sub_nonneg.mpr ht') hp'.le
    by_cases hz : t = 0
    · simp [hz, hn] at eq
    · linarith only [he, hpos, mul_pos (lt_of_le_of_ne ht (Ne.symm hz)) h']
  · have e : det a b c = 0 := by rcases h with rfl | rfl <;> unfold det <;> ring
    have ht0 : t = 0 := by simpa [e, hn] using eq
    have he : p = translate i j c := Prod.ext (by simpa [ht0] using tx) (by simpa [ht0] using ty)
    exact ⟨by rw [he]; rcases h with rfl | rfl <;> simp, .inl he⟩
  · have e : det a b d = 0 := by rcases h with rfl | rfl <;> unfold det <;> ring
    have ht1 : t = 1 := by symm; simpa [e, hn, sub_eq_zero] using eq
    have he : p = translate i j d := Prod.ext (by rw [tx, ht1]; ring) (by rw [ty, ht1]; ring)
    exact ⟨by rw [he]; rcases h with rfl | rfl <;> simp, .inr he⟩

private abbrev Span (x y : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ 32 ∧ 0 ≤ y ∧ y ≤ 32 ∧ 0 < x + y ∧ x + y < 64

private theorem span_check : ∀ e ∈ footprint, Span (position e.1).1 (position e.2).1 ∧
    Span (position e.1).2 (position e.2).2 := by decide

private theorem band {x y : ℤ} {z t : ℝ} {i : ℕ} (h : Span x y) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : z = 32 * i + x + t * (32 * i + y - (32 * i + x))) :
    32 * (i : ℝ) ≤ z ∧ z ≤ 32 * (i : ℝ) + 32 ∧
    (0 < t → t < 1 → 32 * (i : ℝ) < z ∧ z < 32 * (i : ℝ) + 32) := by
  have hr : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 32 ∧ 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 32 ∧
      0 < (x : ℝ) + y ∧ (x : ℝ) + y < 64 := by unfold Span at h; exact_mod_cast h
  obtain ⟨xa, xb, ya, yb, low, high⟩ := hr
  have a := mul_nonneg (sub_nonneg.mpr ht') xa
  have b := mul_nonneg ht ya
  have c := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr xb)
  have d := mul_nonneg ht (sub_nonneg.mpr yb)
  refine ⟨by linarith, by linarith, fun ht₀ ht₁ => ⟨?_, ?_⟩⟩
  · rcases lt_or_eq_of_le xa with h' | h'
    · linarith [mul_pos (sub_pos.mpr ht₁) h']
    · linarith [mul_pos ht₀ (show (0 : ℝ) < y by linarith)]
  · rcases lt_or_eq_of_le xb with h' | h'
    · linarith [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr h')]
    · linarith [mul_pos ht₀ (show (0 : ℝ) < 32 - y by linarith)]

private def Box (i j : ℕ) (p : Plane) : Prop :=
  (32 * (j : ℝ) ≤ p.1 ∧ p.1 ≤ 32 * (j : ℝ) + 32) ∧
  (32 * (i : ℝ) ≤ p.2 ∧ p.2 ≤ 32 * (i : ℝ) + 32)

private theorem band_unique {u v : ℕ} {x : ℝ} (hu : 32 * (u : ℝ) < x ∧ x < 32 * (u : ℝ) + 32)
    (hv : 32 * (v : ℝ) ≤ x ∧ x ≤ 32 * (v : ℝ) + 32) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have : (u : ℝ) + 1 ≤ v := by exact_mod_cast h
    linarith
  · exact h
  · have : (v : ℝ) + 1 ≤ u := by exact_mod_cast h
    linarith

private theorem in_box {e : ℕ × ℕ} {i j : ℕ} {p : Plane} (he : e ∈ footprint)
    (hp : p ∈ SimpleGraph.Segment (translate i j (position e.1)) (translate i j (position e.2))) :
    Box i j p ∧ ∀ u v, Box u v p → (i ≠ u ∨ j ≠ v) →
      p = translate i j (position e.1) ∨ p = translate i j (position e.2) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  obtain ⟨xa, xb, xu⟩ := band (i := j) (span_check _ he).1 ht ht' hx
  obtain ⟨ya, yb, yu⟩ := band (i := i) (span_check _ he).2 ht ht' hy
  refine ⟨⟨⟨xa, xb⟩, ya, yb⟩, fun u v huv hne => ?_⟩
  rcases ht.eq_or_lt with h | h
  · exact .inl (Prod.ext (by simpa [← h] using hx) (by simpa [← h] using hy))
  rcases ht'.eq_or_lt with h' | h'
  · exact .inr (Prod.ext (by rw [hx, h']; ring) (by rw [hy, h']; ring))
  exact False.elim (hne.elim (fun hne => hne (band_unique (yu h h') huv.2))
    (fun hne => hne (band_unique (xu h h') huv.1)))

private theorem edge_meet {m n : ℕ} {T : Board} {x y z w : ℕ} {p : Plane}
    (he : (x, y) ∈ (grid m n T).2) (hf : (z, w) ∈ (grid m n T).2)
    (hp : p ∈ SimpleGraph.Segment (draw n x) (draw n y))
    (hq : p ∈ SimpleGraph.Segment (draw n z) (draw n w)) :
    x = z ∧ y = w ∨ (p = draw n x ∨ p = draw n y) ∧ (p = draw n z ∨ p = draw n w) := by
  obtain ⟨i, _, j, hj, e, he₀, h⟩ := mem_grid.mp he
  obtain ⟨u, _, v, hv, f, hf₀, h'⟩ := mem_grid.mp hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
  obtain ⟨ex, ey, -⟩ := (bounds _).2 _ he₀
  obtain ⟨fx, fy, -⟩ := (bounds _).2 _ hf₀
  rw [draw_pin hj (show e.1 < 15 by omega), draw_pin hj ey] at hp ⊢
  rw [draw_pin hv (show f.1 < 15 by omega), draw_pin hv fy] at hq ⊢
  have a := on_tile _ _ he₀
  have b := on_tile _ _ hf₀
  by_cases eq : i = u ∧ j = v
  · obtain ⟨rfl, rfl⟩ := eq
    rcases drawing_check e a f b with rfl | hsep | hsep
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (local_meet hsep hp hq)
    · exact .inr (local_meet hsep hq hp).symm
  · obtain ⟨ha, ha'⟩ := in_box a hp
    obtain ⟨hb, hb'⟩ := in_box b hq
    exact .inr ⟨ha' _ _ hb (by omega), hb' _ _ ha (by omega)⟩

private theorem flip_segment {a b p : Plane} (h : p ∈ SimpleGraph.Segment a b) :
    p ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

private theorem planar (m n : ℕ) (T : Board) : (Graph (grid m n T)).IsPlanar := by
  let pos := fun x : Fin (grid m n T).1 => draw n x.val
  have inj : Function.Injective pos := fun _ _ h => Fin.ext (draw_inj n h)
  refine .inr ⟨pos, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro x y z w hxy hzw ne p hp
  obtain ⟨hp, hq⟩ := hp
  have neq (a b c d : Fin (grid m n T).1) (h : ({a, b} : Set _) ≠ {c, d}) :
      ¬(a.val = c.val ∧ b.val = d.val) := by
    rintro ⟨h₁, h₂⟩
    exact h (by rw [Fin.ext h₁, Fin.ext h₂])
  change (p = pos x ∨ p = pos y) ∧ (p = pos z ∨ p = pos w)
  rw [Graph, Karp.edgeGraph, SimpleGraph.fromRel_adj] at hxy hzw
  rcases hxy.2 with h | h <;> rcases hzw.2 with k | k
  · exact (edge_meet h k hp hq).resolve_left (neq _ _ _ _ ne)
  · have hn := neq x y w z (by rwa [Set.pair_comm w z])
    exact ((edge_meet h k hp (flip_segment hq)).resolve_left hn).imp_right Or.symm
  · have hn := neq y x z w (by rwa [Set.pair_comm y x])
    exact ((edge_meet h k (flip_segment hp) hq).resolve_left hn).imp_left Or.symm
  · have hn := neq y x w z (by rwa [Set.pair_comm y x, Set.pair_comm w z])
    exact ((edge_meet h k (flip_segment hp) (flip_segment hq)).resolve_left hn).imp Or.symm Or.symm

/-! ### Polynomial time

The clause and literal scans below adapt the private scans in
`MinimumDisjunctiveNormalForm.Hardness`. A scan either counts clause terminators or emits one
framed polarity mask per completed clause. The last, incomplete frame is never queried.
-/

open PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private def readSlot (emit : Option Bool → Word) : Option Bool → Bool → Option Bool × Word
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, emit none)
  | some true, b => (none, emit (some (!b)))

private def scanSlots (emit : Option Bool → Word) := scan (readSlot emit) (fun _ => []) none

private theorem scan_count (s : Word) (c : Clause) :
    scanSlots (fun _ => []) s = List.replicate (decodeAux s c).length false := by
  unfold scanSlots
  induction s, c using decodeAux.induct with
  | case1 r c ih | case2 r c ih | case3 _ r c ih =>
    simp [decodeAux, scan, readSlot, ih, List.replicate_succ]
  | case4 r c h₁ h₂ h₃ =>
    rw [decodeAux.eq_4 r c h₁ h₂ h₃]
    rcases r with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> simp_all [scan, readSlot]

private def emitBit (b : Bool) (o : Option Bool) := [true, o == some b]

private def mask (b : Bool) (c : Clause) := c.map fun o => o == some b

private theorem scan_masks (b : Bool) (s : Word) (c : Clause) :
    ∃ r, c.reverse.flatMap (emitBit b) ++ scanSlots (emitBit b) s =
      (decodeAux s c).flatMap (fun d => delimit (mask b d)) ++ r := by
  induction s, c using decodeAux.induct with
  | case1 s c ih =>
    obtain ⟨r, hr⟩ := ih
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append] at hr
    have he : scanSlots (emitBit b) (false :: false :: s) = false :: scanSlots (emitBit b) s := rfl
    refine ⟨r, ?_⟩
    rw [he, hr, decodeAux, List.flatMap_cons, DenseSAT.Converter.delimit_eq, mask, List.flatMap_map]
    simp only [List.append_assoc, List.cons_append]; rfl
  | case2 s c ih | case3 _ s c ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r, ?_⟩
    simpa only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc, decodeAux, scanSlots, scan, readSlot, List.nil_append] using hr
  | case4 s c h₁ h₂ h₃ =>
    rw [decodeAux.eq_4 s c h₁ h₂ h₃, List.flatMap_nil]
    exact ⟨_, rfl⟩

private theorem select_mask (b : Bool) (cs : CNF) (r : Word) (i : ℕ) (hi : i < cs.length) :
    firstFrame (afterFrame^[i] (cs.flatMap (fun d => delimit (mask b d)) ++ r)) =
      mask b cs[i] := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases i with
    | zero => simp
    | succ i => rw [Function.iterate_succ_apply, afterFrame_delimit]; exact ih i (by simpa using hi)

private theorem poly_count {s : Word → Word} (hs : IsPolyTime s) :
    PolyCount (fun x => count (s x)) := by
  have h : IsPolyTime (scanSlots (fun _ => [])) := polyScan _ _ _
  rw [show scanSlots (fun _ => []) = fun w => List.replicate (count w) false from
    funext fun w => scan_count w []] at h
  exact hs.comp h

private theorem poly_occurs {s : Word → Word} {i j : Word → ℕ} (hs : IsPolyTime s)
    (hi : PolyCount i) (hj : PolyCount j) (b : Bool) :
    IsPolyTime fun x => occurs (s x) (i x) (j x) b := by
  have hm : IsPolyTime (scanSlots (emitBit b)) := polyScan _ _ _
  have hc := polyCountIterate polyAfterFrame length_afterFrame_le hi (hs.comp hm)
  have hv := polyHead (polyCountIterate polyTail (by simp) hj (hc.comp polyFirstFrame))
  have hvalid := (hi.add (PolyCount.const 1)).le (poly_count hs)
  convert IsPolyTime.combine Bool.and hvalid hv using 2 with x
  simp only [Function.comp_apply, List.tail_iterate, count, List.headD_eq_head?_getD,
    List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
  by_cases h : i x < (decodeCNF (s x)).length
  · obtain ⟨r, hr⟩ := scan_masks b (s x) []
    change [] ++ _ = (decodeCNF (s x)).flatMap _ ++ r at hr
    rw [List.nil_append] at hr
    rw [hr, select_mask b _ _ _ h, occurs, List.getElem?_eq_getElem h, mask, List.getElem?_map]
    cases ht : (decodeCNF (s x))[i x][j x]? <;> simp [ht, show i x + 1 ≤ _ from h]
  · simp [occurs, h, show ¬i x + 1 ≤ (decodeCNF (s x)).length from h]

private theorem poly_pred {i : Word → ℕ} (hi : PolyCount i) : PolyCount (fun x => i x - 1) := by
  unfold PolyCount at hi
  simpa [Function.comp_def, PolyCount] using hi.comp polyTail

private theorem poly_pin {n i j : Word → ℕ} (hn : PolyCount n) (hi : PolyCount i)
    (hj : PolyCount j) (k : ℕ) : PolyCount fun x => pin (n x) (i x) (j x) k := by
  have base {u v : Word → ℕ} (hu : PolyCount u) (hv : PolyCount v) (l : ℕ) :
      PolyCount fun x => site (n x) (u x) (v x) l :=
    (PolyCount.const l).add ((PolyCount.const 13).mul
      (hv.add ((hn.add (PolyCount.const 1)).mul hu)))
  by_cases he : k = 13
  · subst k; exact base hi (hj.add (PolyCount.const 1)) 0
  by_cases hs : k = 14
  · subst k; exact base (hi.add (PolyCount.const 1)) hj 1
  simpa only [pin, he, hs, ite_false] using base hi hj k

private theorem poly_block {n i j : Word → ℕ} (hn : PolyCount n) (hi : PolyCount i)
    (hj : PolyCount j) (t : Tile) :
    IsPolyTime fun x => bitEncode (block (n x) (i x) (j x) t) := by
  unfold block
  induction edges t with
  | nil => exact polyConst []
  | cons a es ih =>
    simp only [List.map_cons, PolyRaw.encode_cons, place, PolyRaw.encode_pair]
    exact polyPack (polyPack (poly_pin hn hi hj a.1).binary (poly_pin hn hi hj a.2).binary) ih

private theorem poly_cell {s : Word → Word} {i j : Word → ℕ} (hs : IsPolyTime s)
    (hi : PolyCount i) (hj : PolyCount j) : IsPolyTime fun x =>
      bitEncode (block ((s x).length + 2) (i x) (j x) (board (s x) (i x) (j x))) := by
  have fixed := poly_block ((PolyCount.length hs).add (PolyCount.const 2)) hi hj
  have top := hi.eq (PolyCount.const 0)
  have hit := poly_occurs hs (poly_pred hi) (poly_pred hj)
  have h := polyIte (hj.eq (PolyCount.const 0)) (fixed .copy)
    (polyIte (hj.eq ((PolyCount.length hs).add (PolyCount.const 1)))
      (polyIte top (fixed .invert) (fixed .copy))
      (polyIte top (fixed .wire) (polyIte (hit true) (fixed .pos)
        (polyIte (hit false) (fixed .neg) (fixed .wire)))))
  convert h using 2 with x
  simp only [board, decide_eq_true_eq, apply_ite (bitEncode (α := Edges)), apply_ite (block _ _ _)]

private def reduce (s : Word) := bitEncode (instanceOf s)

private theorem poly_reduce : IsPolyTime reduce := by
  have hid : IsPolyTime (fun s : Word => s) := polyDecode polyEncode
  have hn := (PolyCount.length hid).add (PolyCount.const 2)
  have hm := (poly_count hid).add (PolyCount.const 1)
  unfold reduce
  simp only [instanceOf, grid, PolyRaw.encode_pair, PolyRaw.encode_flatMap]
  refine polyPack ((PolyCount.const 13).mul ((hn.add (PolyCount.const 1)).mul
    (hm.add (PolyCount.const 1)))).binary ?_
  let body := fun s i j => bitEncode (block (s.length + 2) i j (board s i j))
  apply polyFlatMapRange (f := fun s i => (List.range (s.length + 2)).flatMap (body s i)) hm
  apply polyFlatMapRange (f := fun x => body (afterFrame x) (firstFrame x).length)
    ((PolyCount.length polyAfterFrame).add (PolyCount.const 2))
  exact poly_cell (polyAfterFrame.comp polyAfterFrame)
    (PolyCount.length (polyAfterFrame.comp polyFirstFrame)) (PolyCount.length polyFirstFrame)

private theorem correct (s : Word) :
    denseSatDec s = defectiveColoringTwoOnePlanarDec (reduce s) := by
  have hw : WellFormed (instanceOf s) :=
    ⟨⟨grid_nodup _ _ _, fun _ h => grid_spec h⟩, planar _ _ _⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, defectiveColoringTwoOnePlanarDec, reduce, bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and]
  rw [instanceOf, valid_iff]
  exact ⟨fun h => write_grid (signals_of_sat h), fun ⟨_, h⟩ => sat_of_signals (read_grid h)⟩

/-- **SAT reduces to (2,1)-DEFECTIVE COLORING of planar graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Cowen, Goddard and Jesurum (1997). -/
public theorem satDec_polyManyOneRed_defectiveColoringTwoOnePlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec defectiveColoringTwoOnePlanarDec :=
  (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, poly_reduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.DefectiveColoringTwoOnePlanar
