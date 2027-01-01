/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuitDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.GroupTheory.Perm.Fin

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7

First reduce to 3SAT so that the directed path construction has at most three choices
in either direction. Close the path and give each vertex two seven-vertex selectors,
one for each direction, joined through a vertex of degree two. Finally replace each
vertex of this subcubic graph by a triangle. Two corners serve as ports, and the third
forces the tour to traverse the triangle. The extra links between ports connect each
neighborhood without allowing any new transitions between triangles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open SimpleGraph Finset

private abbrev Edges := List (ℕ × ℕ)

/-! ### Numbering the arcs at either end -/

private abbrev Digraph := ℕ → ℕ → Bool

private def close (s t : ℕ) (es : Edges) : Digraph := fun i j =>
  if decide (j = s) then decide (i = t) else
    if decide (i = t) then false else decide ((i, j) ∈ es)

private def Small (D : Digraph) :=
  ∀ x, ∃ S : Finset ℕ, S.card ≤ 3 ∧ ∀ y, D x y → y ∈ S

private def rank (D : Digraph) (n x y : ℕ) :=
  ((List.range n).filter fun z => D x z && decide (z < y)).length

variable {D : Digraph} {s t n : ℕ} {es : Edges}

private theorem rank_spec {x y : ℕ} (hy : y < n) (ha : D x y) :
    (Small D → rank D n x y < 3) ∧ ∀ z, y < z → rank D n x y < rank D n x z := by
  let L (k : ℕ) := (List.range n).filter fun u => D x u && decide (u < k)
  have mem (k u : ℕ) : u ∈ (L k).toFinset ↔ u < n ∧ D x u ∧ u < k := by simp [L]
  have card (k) : rank D n x k = (L k).toFinset.card :=
    (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
  rw [card]
  constructor
  · intro h
    obtain ⟨S, hc, hS⟩ := h x
    refine lt_of_lt_of_le (card_lt_card ⟨?_, ?_⟩) hc
    · exact fun u hu => hS u ((mem _ _).mp hu).2.1
    · exact fun hs => (lt_irrefl y) ((mem _ _).mp (hs (hS _ ha))).2.2
  · intro z hz
    rw [card]
    refine card_lt_card ⟨fun u hu => ?_, fun hs => ?_⟩
    · obtain ⟨hu, hd, hl⟩ := (mem _ _).mp hu
      exact (mem _ _).mpr ⟨hu, hd, hl.trans hz⟩
    · exact (lt_irrefl y) ((mem _ _).mp (hs ((mem _ _).mpr ⟨hy, ha, hz⟩))).2.2

private theorem rank_inj {x y z : ℕ} (hy : y < n) (hz : z < n) (a : D x y) (b : D x z)
    (e : rank D n x y = rank D n x z) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · exact ((rank_spec hy a).2 _ h).ne e |>.elim
  · exact h
  · exact ((rank_spec hz b).2 _ h).ne e.symm |>.elim

private theorem small_diamonds {φ : Cslib.Logic.LegacyPL.CNF} (h : is3 φ) (x : ℕ) :
    ∃ A B : Finset ℕ, A.card ≤ 3 ∧ B.card ≤ 3 ∧
      (∀ y, (x, y) ∈ hamEdges φ → y ∈ A) ∧ (∀ y, (y, x) ∈ hamEdges φ → y ∈ B) := by
  have three (a b c : ℕ) : ({a, b, c} : Finset ℕ).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (by rw [card_singleton])))
  by_cases hx : x < φ.length
  · -- A clause has at most one neighbor in each direction per literal.
    let dst (b : Bool) (l : ℕ × Bool) :=
      hpR φ.length ((hamVars φ).idxOf l.1) (3 * x + if l.2 = b then 2 else 1)
    let S (b : Bool) := (φ.getD x []).toFinset.image (dst b)
    have size (b) : (S b).card ≤ 3 := by
      refine card_image_le.trans ((List.toFinset_card_le _).trans ?_)
      rw [List.getD_eq_getElem _ _ hx]
      exact of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hx))
    refine ⟨S true, S false, size _, size _, ?_, ?_⟩
    all_goals
      intro y hy
      obtain ⟨i, hi, edges⟩ := mem_hamEdges.mp hy
      have := le_hpT φ.length i
      rcases edges with (h₁ | ⟨l, hl, h₁⟩) | ⟨j, hj, ⟨ha, h₁⟩ | ⟨ha, h₁⟩⟩
      all_goals simp only [hpR, hpT_succ] at h₁
      all_goals try omega
      all_goals
        have hxe : j = x := by omega
        subst j
        refine mem_image.mpr ⟨_, List.mem_toFinset.mpr ha, ?_⟩
        simp only [dst, idxOf_getD_hamVars hi, hpR]
        simp
        omega
  by_cases ht : ∃ i, x = hpT φ.length i
  · obtain ⟨i, rfl⟩ := ht
    refine ⟨_, _, three (hpR φ.length i 0) (hpR φ.length i (3 * φ.length)) 0,
      three (hpR φ.length (i - 1) 0) (hpR φ.length (i - 1) (3 * φ.length)) 0, ?_, ?_⟩
    · intro y hy
      simp only [mem_insert, mem_singleton]
      exact (hpT_arc hy).imp_right Or.inl
    · intro y hy
      obtain ⟨k, -, h₁ | ⟨hrow, he⟩ | ⟨l, hl, h₁⟩ | ⟨j, hj, h₁⟩⟩ := hamEdges_cases hy
      · exact (h₁.2.elim (fun e => hpR_ne_hpT (by omega) e.symm)
          (fun e => hpR_ne_hpT le_rfl e.symm)).elim
      · obtain rfl := hpT_inj he
        simp only [Nat.add_sub_cancel, mem_insert, mem_singleton]
        exact hrow.imp_right Or.inl
      · rcases h₁ with ⟨-, he⟩ | ⟨-, he⟩ <;> exact (hpR_ne_hpT (by omega) he.symm).elim
      · rcases h₁ with ⟨-, he⟩ | ⟨-, he | he⟩
        · omega
        all_goals exact (hpR_ne_hpT (by omega) he.symm).elim
  by_cases hr : ∃ i l, l ≤ 3 * φ.length ∧ x = hpR φ.length i l
  · obtain ⟨i, l, hl, rfl⟩ := hr
    let z (j) := if l = 0 ∨ l = 3 * φ.length then hpT φ.length j else l / 3
    have bound := three (hpR φ.length i (l + 1)) (hpR φ.length i (l - 1))
    refine ⟨_, _, bound (z (i + 1)), bound (z i), ?_, ?_⟩
    · intro y hy
      have := hamEdges_from_hpR hy hl
      simp only [mem_insert, mem_singleton, z]
      split <;> omega
    · intro y hy
      have := hamEdges_to_hpR hy hl
      simp only [mem_insert, mem_singleton, z]
      split <;> omega
  refine ⟨∅, ∅, by simp, by simp, ?_, ?_⟩
  all_goals
    intro y hy
    obtain ⟨i, -, h₁⟩ := hamEdges_cases hy
    simp only [not_exists, not_and] at ht hr
    grind

private theorem small_close {φ : Cslib.Logic.LegacyPL.CNF} (h : is3 φ) (s t : ℕ) :
    Small (close s t (hamEdges φ)) ∧ Small (flip (close s t (hamEdges φ))) := by
  constructor
  · intro x
    by_cases hx : x = t
    · exact ⟨{s}, by simp, fun y hy => by simpa [close, hx] using hy⟩
    obtain ⟨A, _, ha, _, hA, _⟩ := small_diamonds h x
    refine ⟨A, ha, fun y hy => hA _ ?_⟩
    unfold close at hy
    split at hy <;> simp_all
  · intro x
    by_cases hx : x = s
    · exact ⟨{t}, by simp, fun y hy => by simpa [flip, close, hx] using hy⟩
    obtain ⟨_, B, _, hb, _, hB⟩ := small_diamonds h x
    refine ⟨B, hb, fun y hy => hB _ ?_⟩
    simp [flip, close, hx] at hy
    grind

/-! ### The two selectors and the port graph -/

private abbrev Slot := Fin 15
private abbrev Node (n : ℕ) := Fin n × Slot
private abbrev Corner (n : ℕ) := Node n × Fin 3

-- Each selector is a hexagon with an extra vertex joined to positions 1 and 3.
-- Color each arc blue as well, so every vertex of degree three sees both colors.
private def red : Edges := [(0, 1), (2, 3), (4, 5), (7, 8), (9, 10), (11, 12), (6, 14), (13, 14)]
private def blue : Edges := [(1, 2), (3, 4), (0, 5), (1, 6), (3, 6),
  (8, 9), (10, 11), (7, 12), (8, 13), (10, 13)]

private def near (l : Edges) (i j : ℕ) : Bool := decide ((i, j) ∈ l) || decide ((j, i) ∈ l)
private def inside (i j : ℕ) : Bool := near red i j || near blue i j

private def joinArc (D : Digraph) (n x i y j : ℕ) : Bool :=
  D x y && decide (rank D n x y < 3) && decide (rank (flip D) n y x < 3) &&
    decide (i = 7 + 2 * rank D n x y) && decide (j = 2 * rank (flip D) n y x)

private def Across (D : Digraph) (x y : Node n) : Prop := joinArc D n x.1 x.2 y.1 y.2

private def Link (D : Digraph) (x y : Node n) : Prop :=
  (x.1 = y.1 ∧ inside x.2 y.2) ∨ Across D x y ∨ Across D y x

-- A link joins every pair of ports except the pair of light ports. Since both
-- ends have the same heavy port, traversing every triangle in order 0, 1, 2 works.
private def heavy (i j : ℕ) : ℕ := if near red i j then 2 else 0

private def Ports (D : Digraph) (x y : Corner n) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ Link D x.1 y.1 ∧ x.2 ≠ 1 ∧ y.2 ≠ 1 ∧
    (x.2.val = heavy x.1.2 y.1.2 ∨ y.2.val = heavy x.1.2 y.1.2)

private theorem join_spec {x y : Node n} (h : Across D x y) :
    D x.1 y.1 ∧ rank D n x.1 y.1 < 3 ∧ rank (flip D) n y.1 x.1 < 3 ∧
    x.2.val = 7 + 2 * rank D n x.1 y.1 ∧ y.2.val = 2 * rank (flip D) n y.1 x.1 := by
  simpa only [Across, joinArc, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

private theorem across_unique {x y z : Node n}
    (hy : Across D x y ∨ Across D y x) (hz : Across D x z ∨ Across D z x) : y = z := by
  rcases hy with h | h <;> rcases hz with h' | h'
  all_goals
    obtain ⟨a, b, c, d, e⟩ := join_spec h
    obtain ⟨f, g, i, j, k⟩ := join_spec h'
  · have he := rank_inj y.1.isLt z.1.isLt a f (by omega : rank D n x.1 y.1 = rank D n x.1 z.1)
    exact Prod.ext (Fin.ext he) (Fin.ext (by rw [he] at e; omega))
  · omega
  · omega
  · have he := rank_inj (D := flip D) (x := x.1) y.1.isLt z.1.isLt a f (by omega)
    exact Prod.ext (Fin.ext he) (Fin.ext (by rw [he] at d; omega))

private theorem near_symm (l : Edges) (i j : ℕ) : near l i j = near l j i := by
  unfold near
  rw [Bool.or_comm]

private theorem link_symm {x y : Node n} (h : Link D x y) : Link D y x := by
  unfold Link inside at *
  rw [near_symm red, near_symm blue]
  exact h.imp (And.imp_left Eq.symm) Or.symm

private theorem link_ne {x y : Node n} (h : Link D x y) : x ≠ y := by
  rintro rfl
  have irr : ∀ i : Slot, inside i i = false := by decide
  rcases h with ⟨-, h⟩ | h | h
  · simp [irr] at h
  all_goals have := join_spec h; omega

private theorem ports_symm {x y : Corner n} (h : Ports D x y) : Ports D y x := by
  unfold Ports heavy at *
  rw [near_symm red]
  rcases h with ⟨e, ne⟩ | ⟨a, b, c, d⟩
  · exact .inl ⟨e.symm, ne.symm⟩
  · exact .inr ⟨link_symm a, c, b, d.symm⟩

/-! ### Local connectivity and degrees -/

private def localSet (i : Slot) (a : Fin 3) : Finset (Slot × Fin 3) :=
  univ.filter fun p => (i = p.1 ∧ a ≠ p.2) ∨ inside i p.1 ∧ a ≠ 1 ∧ p.2 ≠ 1 ∧
    (a.val = heavy i p.1 ∨ p.2.val = heavy i p.1)

private def terminal (i : Slot) := i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨
  i.val = 7 ∨ i.val = 9 ∨ i.val = 11

private def extraSet (a : Fin 3) : Finset (Fin 3) :=
  univ.filter fun b => a ≠ 1 ∧ b ≠ 1 ∧ (a.val = 0 ∨ b.val = 0)

set_option maxHeartbeats 2000000 in
-- Count the possible neighbors of all 45 corners, including one arc at each terminal.
private theorem local_size : ∀ (i : Slot) (a : Fin 3),
    (localSet i a).card ≤ 7 ∧ (terminal i → (localSet i a).card + (extraSet a).card ≤ 7) := by
  unfold terminal
  decide +kernel

private theorem extra_spec {x y : Node n} (h : Across D x y ∨ Across D y x) :
    terminal x.2 ∧ heavy x.2 y.2 = 0 := by
  have free : ∀ i j : Slot, terminal i → terminal j → heavy i j = 0 := by
    unfold terminal
    decide +kernel
  have ht : terminal x.2 ∧ terminal y.2 := by
    rcases h with h | h <;> have := join_spec h <;> unfold terminal <;> omega
  exact ⟨ht.1, free _ _ ht.1 ht.2⟩

section Labeling

variable {m : ℕ} {G : SimpleGraph (Fin m)} {e : Corner n ≃ Fin m}

open Classical in
private theorem degree_bound (h : ∀ x y, G.Adj (e x) (e y) ↔ Ports D x y) (v : Fin m) :
    G.degree v ≤ 7 := by
  obtain ⟨⟨x, a⟩, rfl⟩ := e.surjective v
  let S := (localSet x.2 a).image fun p => e ((x.1, p.1), p.2)
  have hs : S.card ≤ (localSet x.2 a).card := card_image_le
  have step (w) (hw : w ∈ G.neighborFinset (e (x, a))) :
      w ∈ S ∨ ∃ y, (Across D x y ∨ Across D y x) ∧ ∃ b ∈ extraSet a, e (y, b) = w := by
    obtain ⟨⟨y, b⟩, rfl⟩ := e.surjective w
    rw [mem_neighborFinset, h] at hw
    change (x = y ∧ a ≠ b) ∨ Link D x y ∧ _ at hw
    rcases hw with ⟨rfl, hab⟩ | ⟨hxy | hxy, ha, hb, hc⟩
    · exact .inl (mem_image.mpr ⟨(x.2, b), mem_filter.mpr
        ⟨mem_univ _, .inl ⟨rfl, hab⟩⟩, rfl⟩)
    · exact .inl (mem_image.mpr ⟨(y.2, b), mem_filter.mpr
        ⟨mem_univ _, .inr ⟨hxy.2, ha, hb, hc⟩⟩, by simp [hxy.1]⟩)
    · exact .inr ⟨y, hxy, b, mem_filter.mpr ⟨mem_univ _, ha, hb, by
        simpa only [(extra_spec hxy).2] using hc⟩, rfl⟩
  rw [← card_neighborFinset_eq_degree]
  by_cases hz : ∃ z, Across D x z ∨ Across D z x
  · obtain ⟨z, hz⟩ := hz
    let T := (extraSet a).image fun b => e (z, b)
    refine (card_le_card (t := S ∪ T) ?_).trans (card_union_le _ _ |>.trans ?_)
    · intro w hw
      rcases step w hw with hS | ⟨y, hy, b, hb, rfl⟩
      · exact mem_union_left _ hS
      · obtain rfl := across_unique hy hz
        exact mem_union_right _ (mem_image_of_mem _ hb)
    · exact (Nat.add_le_add hs card_image_le).trans ((local_size _ _).2 (extra_spec hz).1)
  · apply le_trans _ (hs.trans (local_size _ _).1)
    exact card_le_card fun w hw => (step w hw).resolve_right fun ⟨y, hy, _⟩ => hz ⟨y, hy⟩

private theorem connected_neighbors (h : ∀ x y, G.Adj (e x) (e y) ↔ Ports D x y) (v : Fin m) :
    (G.induce (G.neighborSet v)).Connected := by
  obtain ⟨⟨x, a⟩, rfl⟩ := e.surjective v
  let c : Fin 3 := if a = 0 then 2 else 0
  have hc : a ≠ c := by unfold c; split <;> omega
  have hc' : c ≠ 1 := by unfold c; split <;> decide
  let z : G.neighborSet (e (x, a)) := ⟨e (x, c), (h _ _).mpr (.inl ⟨rfl, hc⟩)⟩
  let H := G.induce (G.neighborSet (e (x, a)))
  have reach (w) : H.Reachable w z := by
    obtain ⟨w, hw⟩ := w
    obtain ⟨⟨y, b⟩, rfl⟩ := e.surjective w
    let u : G.neighborSet (e (x, a)) := ⟨e (y, b), hw⟩
    change H.Reachable u z
    rcases (h _ _).mp hw with ⟨he, -⟩ | ⟨ha, h₁, h₂, _⟩
    · change x = y at he
      subst y
      by_cases he : b = c
      · subst b; exact .rfl
      exact Adj.reachable (induce_adj.mpr ((h _ _).mpr (.inl ⟨rfl, he⟩)))
    · let d : Fin 3 := ⟨heavy x.2 y.2, by unfold heavy; split <;> decide⟩
      have hd : d ≠ 1 := by
        simp only [d, ne_eq, Fin.ext_iff, heavy]
        split <;> decide
      let r : G.neighborSet (e (x, a)) :=
        ⟨e (y, d), (h _ _).mpr (.inr ⟨ha, h₁, hd, .inr rfl⟩)⟩
      have hz : H.Adj z r := induce_adj.mpr ((h _ _).mpr (.inr ⟨ha, hc', hd, .inr rfl⟩))
      by_cases he : b = d
      · subst b; exact hz.symm.reachable
      have hu : H.Adj u r := induce_adj.mpr ((h _ _).mpr (.inl ⟨rfl, he⟩))
      exact hu.reachable.trans hz.symm.reachable
  have : Nonempty (G.neighborSet (e (x, a))) := ⟨z⟩
  exact ⟨fun u w => (reach u).trans (reach w).symm⟩

end Labeling

/-! ### Expanding a path to a spanning cycle -/

private def Step (i j : Fin n) := j.val = i.val + 1 ∨ (i.val + 1 = n ∧ j.val = 0)

private theorem step_rotate {i j : Fin n} : Step i j ↔ finRotate n i = j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [Fin.ext_iff, coe_finRotate]
    simp only [Step, Fin.ext_iff, Fin.val_last]
    split <;> omega

-- The three paths from the root to the three possible terminals. Reverse the
-- first selector's path, pass through 14, then follow the second path forward.
private def route (r : Fin 3) : List ℕ :=
  if r = 0 then [6, 1, 2, 3, 4, 5, 0] else if r = 1 then [6, 3, 4, 5, 0, 1, 2]
  else [6, 3, 2, 1, 0, 5, 4]

private def order (a b : Fin 3) (i : Slot) : Slot :=
  let l := (route a).reverse ++ [14] ++ (route b).map (7 + ·)
  ⟨l.getD i 0 % 15, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000 in
-- Check all pairs of positions in each of the nine selector traversals in the kernel.
private theorem order_spec : ∀ a b : Fin 3,
    (order a b 0).val = 2 * a.val ∧ (order a b 14).val = 7 + 2 * b.val ∧
    ∀ i j, (order a b i = order a b j → i = j) ∧
      (j.val = i.val + 1 → inside (order a b i) (order a b j)) := by
  decide +kernel

private theorem path_cycle {p : List ℕ} (hp : IsHamPath n es s t p) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧
      ∀ i j, Step i j → close s t es (f i) (f j) := by
  obtain ⟨hd, rfl, hr, hs, ht, hc⟩ := hp
  let f (i : Fin p.length) : Fin p.length := ⟨p.get i, hr _ (p.get_mem i)⟩
  refine ⟨f, fun i j e => hd.injective_get (congrArg Fin.val e), ?_⟩
  have hn : p ≠ [] := by rintro rfl; simp at hs
  rw [List.head?_eq_some_head hn, List.head_eq_getElem, Option.some.injEq] at hs
  rw [List.getLast?_eq_some_getLast hn, List.getLast_eq_getElem, Option.some.injEq] at ht
  intro i j hij
  change close s t es (p.get i) (p.get j) = true
  rcases hij with h | ⟨hi, hj⟩
  · have hn₁ : p.get j ≠ s := by
      rw [← hs, List.get_eq_getElem, ne_eq, hd.getElem_inj_iff]; omega
    have hn₂ : p.get i ≠ t := by
      rw [← ht, List.get_eq_getElem, ne_eq, hd.getElem_inj_iff]; omega
    simp only [close, hn₁, hn₂, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    simpa only [List.get_eq_getElem, h] using (List.isChain_iff_getElem.mp hc i.val (by omega)).1
  · have hi' : i.val = p.length - 1 := by omega
    simp only [close, List.get_eq_getElem, hi', hj, hs, ht, decide_true, ↓reduceIte]

private theorem expand_links (ho : Small D) (hi : Small (flip D))
    {f : Fin n → Fin n} (hf : Function.Injective f) (h : ∀ i j, Step i j → D (f i) (f j)) :
    ∃ g : Fin (n * 15) → Node n, Function.Injective g ∧
      ∀ i j, Step i j → Link D (g i) (g j) := by
  let a (i : Fin n) : Fin 3 := ⟨rank (flip D) n (f i) (f ((finRotate n).symm i)),
    (rank_spec (D := flip D) (x := f i) (f _).isLt
      (h _ i (step_rotate.mpr (Equiv.apply_symm_apply _ _)))).1 hi⟩
  let b (i : Fin n) : Fin 3 := ⟨rank D n (f i) (f (finRotate n i)),
    (rank_spec (f _).isLt (h i _ (step_rotate.mpr rfl))).1 ho⟩
  let u (i : Fin (n * 15)) : Fin n := ⟨i.val / 15, by omega⟩
  let r (i : Fin (n * 15)) : Slot := ⟨i.val % 15, by omega⟩
  let g (i) : Node n := (f (u i), order (a (u i)) (b (u i)) (r i))
  refine ⟨g, ?_, ?_⟩
  · intro i j he
    have hu := hf (congrArg Prod.fst he)
    have hr := congrArg Prod.snd he
    simp only [g, hu] at hr
    have := ((order_spec _ _).2.2 _ _).1 hr
    simp only [u, r, Fin.ext_iff] at hu this
    exact Fin.ext (by omega)
  intro i j hij
  unfold Step at hij
  by_cases hlast : i.val % 15 = 14
  · have e : finRotate n (u i) = u j := step_rotate.mp (by dsimp only [Step, u]; omega)
    have ei : r i = 14 := Fin.ext (by simp [r, hlast])
    have ej : r j = 0 := Fin.ext (by dsimp [r]; omega)
    right; left
    simp only [Across, g, ei, ej, joinArc, Bool.and_eq_true, decide_eq_true_eq,
      (order_spec _ _).1, (order_spec _ _).2.1]
    have ha := h _ _ (step_rotate.mpr e)
    have he : (finRotate n).symm (u j) = u i := (Equiv.symm_apply_eq _).mpr e.symm
    refine ⟨⟨⟨⟨ha, (rank_spec (f _).isLt ha).1 ho⟩,
      (rank_spec (D := flip D) (x := f (u j)) (f _).isLt ha).1 hi⟩, ?_⟩, ?_⟩
    · simp only [b, e]
    · simp only [a, he]
  · have hu : u i = u j := Fin.ext (by dsimp only [u]; omega)
    left
    simp only [g, hu, true_and]
    exact ((order_spec _ _).2.2 _ _).2 (by dsimp only [r]; omega)

private theorem expand {G : SimpleGraph (Fin (n * 15 * 3))}
    {e : Corner n ≃ Fin (n * 15 * 3)} (hn : 0 < n)
    (h : ∀ x y, G.Adj (e x) (e y) ↔ Ports D x y)
    {g : Fin (n * 15) → Node n} (hg : Function.Injective g)
    (hl : ∀ i j, Step i j → Link D (g i) (g j)) : G.IsHamiltonian := by
  let u (i : Fin (n * 15 * 3)) : Fin (n * 15) := ⟨i.val / 3, by omega⟩
  let r (i : Fin (n * 15 * 3)) : Fin 3 := ⟨i.val % 3, by omega⟩
  let f (i) := e (g (u i), r i)
  have step (i j : Fin (n * 15 * 3)) (hij : (j - i).val = 1) : G.Adj (f i) (f j) := by
    have hs : Step i j := by
      unfold Step
      rcases lt_or_ge j i with hji | hji
      · rw [Fin.coe_sub_iff_lt.mpr hji] at hij; omega
      · rw [Fin.sub_val_of_le hji] at hij; omega
    unfold Step at hs
    apply (h _ _).mpr
    by_cases hi : i.val % 3 = 2
    · refine .inr ⟨hl _ _ (by dsimp only [Step, u]; omega), ?_, ?_, ?_⟩
      · simp [r, Fin.ext_iff, hi]
      · simp only [r, ne_eq, Fin.ext_iff]; omega
      · dsimp only [r, heavy]; split <;> omega
    · exact .inl ⟨congrArg g (show u i = u j from Fin.ext (by dsimp only [u]; omega)),
        show r i ≠ r j by simp only [r, ne_eq, Fin.ext_iff]; omega⟩
  rw [isHamiltonian_iff_cycleGraph_isContained (by simp; omega), Fintype.card_fin]
  refine ⟨⟨f, fun {i j} ha => (cycleGraph_adj'.mp ha).elim (fun h => (step j i h).symm)
    (step i j)⟩, ?_⟩
  intro i j he
  obtain ⟨hu, hr⟩ := Prod.mk.inj (e.injective he)
  have := hg hu
  simp only [u, r, Fin.ext_iff] at this hr
  exact Fin.ext (by omega)

/-! ### Contracting the triangles -/

private abbrev Full {α : Type} [Fintype α] (σ : Equiv.Perm α) :=
  σ.IsCycleOn (↑(univ : Finset α))

private theorem full_of_inj {α : Type} [Fintype α] {σ : Equiv.Perm α}
    (h : ∀ x, Function.Injective (fun i : Fin (Fintype.card α) => (σ ^ i.val) x)) : Full σ := by
  rw [Full, coe_univ]
  refine ⟨σ.bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨h x, Fintype.card_fin _⟩).surjective y
  exact ⟨i.val, by rw [zpow_natCast]; exact hi⟩

private theorem tour {m : ℕ} {G : SimpleGraph (Fin m)} {e : Corner n ≃ Fin m}
    (h : ∀ x y, G.Adj (e x) (e y) ↔ Ports D x y) (hm : 3 ≤ m) (hg : G.IsHamiltonian) :
    ∃ σ : Equiv.Perm (Corner n), Full σ ∧ ∀ x, Ports D x (σ x) := by
  rw [isHamiltonian_iff_cycleGraph_isContained (by simpa), Fintype.card_fin] at hg
  obtain ⟨f⟩ := hg
  let p := (Equiv.ofBijective f.toHom f.injective.bijective_of_finite).trans e.symm
  let σ := (p.symm.trans (finRotate m)).trans p
  have next (i) : σ (p i) = p (finRotate m i) := by simp [σ]
  have edge (i) : G.Adj (e (p i)) (e (p (finRotate m i))) := by
    simp only [p, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
    apply f.toHom.map_rel
    have : NeZero m := ⟨by omega⟩
    rw [cycleGraph_adj', finRotate_apply]
    right
    rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have full : Full (finRotate m) := by
    have he : {i | finRotate m i ≠ i} = (↑(univ : Finset (Fin m)) : Set _) := by
      ext i
      simp only [Set.mem_ofPred_eq, mem_coe, mem_univ, iff_true]
      exact fun hi => (edge i).ne (by rw [hi])
    unfold Full
    rw [← he]
    exact (isCycle_finRotate_of_le (by omega)).isCycleOn
  refine ⟨σ, full_of_inj ?_, ?_⟩
  · intro x i j eq
    obtain ⟨k, rfl⟩ := p.surjective x
    have orbit (l : ℕ) : (σ ^ l) (p k) = p ((finRotate m ^ l) k) := by
      induction l with
      | zero => simp
      | succ l ih => rw [pow_succ', pow_succ' (finRotate m), Equiv.Perm.mul_apply, ih, next]; rfl
    dsimp only at eq
    rw [orbit, orbit] at eq
    have hcard := Fintype.card_congr p
    exact Fin.ext (full.injOn_pow_apply (mem_univ k) (x₁ := i.val) (x₂ := j.val)
      (by simpa only [Set.mem_Iio, card_univ, hcard] using i.isLt)
      (by simpa only [Set.mem_Iio, card_univ, hcard] using j.isLt) (p.injective eq))
  · intro x
    obtain ⟨i, rfl⟩ := p.surjective x
    rw [next]
    exact (h _ _).mp (edge _)

private theorem different {α : Type} [Fintype α] {σ : Equiv.Perm α} (h : Full σ)
    (hc : 2 < Fintype.card α) (x : α) : σ x ≠ σ⁻¹ x := by
  intro he
  have := h.injOn_pow_apply (mem_univ x) (x₁ := 2) (x₂ := 0)
    (by simpa) (by simp; omega) (by simp [pow_two, he])
  omega

private theorem contract_triangles {σ : Equiv.Perm (Corner n)} (hs : Full σ)
    (ha : ∀ x, Ports D x (σ x)) :
    ∃ τ : Equiv.Perm (Node n), Full τ ∧ ∀ x, Link D x (τ x) := by
  let c (v : Node n) : Corner n := (v, 1)
  have near (v : Node n) : (σ (c v)).1 = v ∧ (σ (c v)).2 ≠ 1 ∧
      (σ⁻¹ (c v)).1 = v ∧ (σ⁻¹ (c v)).2 ≠ 1 := by
    have h₁ := ha (c v)
    have h₂ := ha (σ⁻¹ (c v))
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h₂
    simp only [Ports, c, ne_eq, not_true_eq_false, and_false, false_and, or_false] at h₁ h₂
    exact ⟨h₁.1.symm, Ne.symm h₁.2, h₂⟩
  have force {u : Corner n} (hu : u.2 ≠ 1) : σ u = c u.1 ∨ σ⁻¹ u = c u.1 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := near u.1
    have hne := different hs (by have := u.1.1.isLt; simp [Corner, Node]; omega) (c u.1)
    have ne : (σ (c u.1)).2 ≠ (σ⁻¹ (c u.1)).2 :=
      fun h => hne (Prod.ext (h₁.trans h₃.symm) h)
    rcases show u.2 = (σ⁻¹ (c u.1)).2 ∨ u.2 = (σ (c u.1)).2 by omega with he | he
    · left
      exact σ.eq_symm_apply.mp (Prod.ext h₃.symm he)
    · right
      exact σ.symm_apply_eq.mpr (Prod.ext h₁.symm he)
  let next (v) := (σ (σ (c v))).1
  have step (v) : Link D v (next v) ∧ (σ ^ 3) (c v) = c (next v) := by
    obtain ⟨h₁, h₂, -⟩ := near v
    have far : next v ≠ v := by
      intro he
      have hne : σ (σ (c v)) ≠ c v := by
        intro eq
        exact different hs (by have := v.1.isLt; simp [Corner, Node]; omega) (c v)
          (σ.apply_eq_iff_eq.mp (by simpa using eq))
      have hn : (σ (σ (c v))).2 ≠ 1 := fun e => hne (Prod.ext he e)
      have h₃ := (force hn).resolve_right (by
        simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact fun e => h₂ (congrArg Prod.snd e))
      rw [show (σ (σ (c v))).1 = v from he] at h₃
      have := hs.injOn_pow_apply (mem_univ (c v)) (x₁ := 3) (x₂ := 0)
        (by have := v.1.isLt; simp [Corner, Node]; omega)
        (by have := v.1.isLt; simp [Corner, Node]; omega)
        (by simpa [pow_succ'] using h₃)
      omega
    obtain ⟨hl, -, hn, -⟩ := (ha (σ (c v))).resolve_left (fun e => far (e.1.symm.trans h₁))
    rw [h₁] at hl
    refine ⟨hl, ?_⟩
    simpa [pow_succ'] using (force hn).resolve_right (by
      simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
      exact fun e => h₂ (congrArg Prod.snd e))
  have inj : Function.Injective next := by
    intro x y he
    have := (σ ^ 3).injective (show (σ ^ 3) (c x) = (σ ^ 3) (c y) by
      rw [(step x).2, (step y).2, he])
    exact congrArg Prod.fst this
  let τ := Equiv.ofBijective next inj.bijective_of_finite
  refine ⟨τ, full_of_inj ?_, fun v => (step v).1⟩
  intro v i j he
  have orbit (k : ℕ) : (σ ^ (3 * k)) (c v) = c ((τ ^ k) v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, (step _).2, pow_succ']
      rfl
  dsimp only at he
  have := hs.injOn_pow_apply (mem_univ (c v)) (x₁ := 3 * i.val) (x₂ := 3 * j.val)
    (by have hi := i.isLt; simp [Corner, Node] at hi ⊢; omega)
    (by have hj := j.isLt; simp [Corner, Node] at hj ⊢; omega)
    (by dsimp only; rw [orbit, orbit, he])
  exact Fin.ext (by omega)

/-! ### A selector has only one entrance -/

-- If every point of a finite set other than x has its predecessor inside, the
-- first |S| points starting at x are exactly S. No disjoint cycle can be left over.
private theorem consecutive {α : Type} [Fintype α] {σ : Equiv.Perm α}
    (h : Full σ) {S : Finset α} {x : α} (hx : x ∈ S)
    (entry : ∀ y ∈ S, σ⁻¹ y ∉ S → y = x) {k : ℕ} (hk : k < Fintype.card α) :
    (σ ^ k) x ∈ S ↔ k < S.card := by
  classical
  let f (i : ℕ) := (σ ^ i) x
  have inj {i j : ℕ} (hi : i < Fintype.card α) (hj : j < Fintype.card α) (e : f i = f j) :
      i = j := h.injOn_pow_apply (mem_univ x) (x₁ := i) (x₂ := j) (by simpa) (by simpa) e
  have init {j : ℕ} (hj : j < Fintype.card α) (hy : f j ∈ S) : ∀ i ≤ j, f i ∈ S := by
    induction j with
    | zero => simpa [f] using hx
    | succ j ih =>
      have prev : f j ∈ S := by
        by_contra hn
        have eq := entry _ hy (by simpa [f, pow_succ'] using hn)
        have := inj hj (by omega : 0 < Fintype.card α) (by simpa [f] using eq)
        omega
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hl
      · exact hy
      · exact ih (by omega) prev i (by omega)
  constructor
  · intro hy
    have hle : (range (k + 1)).card ≤ S.card := by
      refine card_le_card_of_injOn f ?_ ?_
      · exact fun i hi => init hk hy i (Nat.le_of_lt_succ (mem_range.mp hi))
      · intro i hi j hj he
        have := mem_range.mp hi
        have := mem_range.mp hj
        exact inj (by omega) (by omega) he
    simpa using hle
  · intro hl
    by_contra hn
    have sub : S ⊆ (range k).image f := by
      intro y hy
      obtain ⟨i, hi, eq⟩ := h.exists_pow_eq (mem_univ x) (mem_univ y)
      rw [card_univ] at hi
      refine mem_image.mpr ⟨i, mem_range.mpr (lt_of_not_ge fun hik => ?_), eq⟩
      exact hn (init hi (by change (σ ^ i) x ∈ S; rwa [eq]) k hik)
    exact (not_le.mpr hl) ((card_le_card sub).trans (card_image_le.trans (card_range _).le))

-- Three interior vertices have three distinct successors among the four terminals.
-- Only the remaining terminal can receive a predecessor from outside.
private theorem one_entry {α : Type} [DecidableEq α] {σ : Equiv.Perm α}
    {T I : Finset α} (ht : T.card = 4) (hi : I.card = 3)
    (forward : ∀ i ∈ I, σ i ∈ T) (backward : ∀ i ∈ I, σ⁻¹ i ∈ T)
    {x : α} (hx : x ∈ T ∪ I) (hp : σ⁻¹ x ∉ T ∪ I) :
    ∀ y ∈ T ∪ I, σ⁻¹ y ∉ T ∪ I → y = x := by
  have sub : I.image σ ⊆ T := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact forward i hi
  have unique : (T \ I.image σ).card ≤ 1 := by
    rw [card_sdiff_of_subset sub, card_image_of_injective _ σ.injective, ht, hi]
  have free {y} (hy : y ∈ T ∪ I) (he : σ⁻¹ y ∉ T ∪ I) : y ∈ T \ I.image σ := by
    refine mem_sdiff.mpr ⟨(mem_union.mp hy).resolve_right
      (fun h => he (mem_union_left _ (backward _ h))), ?_⟩
    intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact he (by simpa using (mem_union_right T hi))
  exact fun y hy he => card_le_one.mp unique y (free hy he) x (free hx hp)

private def ends (b : Bool) : Finset Slot :=
  if b then {7, 9, 11, 13} else {0, 2, 4, 6}

private def middle (b : Bool) : Finset Slot :=
  if b then {8, 10, 12} else {1, 3, 5}

private def half (x : Fin n) (b : Bool) :=
  (ends b).image (Prod.mk x) ∪ (middle b).image (Prod.mk x)

private def bridge (x : Fin n) : Node n := (x, 14)

private theorem half_card (x : Fin n) (b : Bool) : (half x b).card = 7 := by
  rw [half, ← image_union, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  revert b
  decide

private theorem half_mem {x : Fin n} {b : Bool} {v : Node n} : v ∈ half x b ↔
    v.1 = x ∧ (if b then 7 ≤ v.2.val ∧ v.2.val < 14 else v.2.val < 7) := by
  have aux : ∀ (b : Bool) (i : Slot), i ∈ ends b ∪ middle b ↔
      (if b then 7 ≤ i.val ∧ i.val < 14 else i.val < 7) := by decide
  obtain ⟨y, j⟩ := v
  rw [half, ← image_union]
  simp [aux, eq_comm, and_comm]

private theorem middle_link {x : Fin n} {b : Bool} {u v : Node n}
    (hu : u ∈ (middle b).image (Prod.mk x)) (h : Link D u v) :
    v ∈ (ends b).image (Prod.mk x) := by
  have aux : ∀ (b : Bool) (i j : Slot), i ∈ middle b → inside i j → j ∈ ends b := by
    decide +kernel
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  rcases h with ⟨he, ha⟩ | h
  · exact mem_image.mpr ⟨v.2, aux _ _ _ hi ha, Prod.ext he rfl⟩
  · have dis : ∀ (b : Bool) (i : Slot), i ∈ middle b → ¬terminal i := by
      unfold terminal
      decide
    exact (dis _ _ hi (extra_spec h).1).elim

variable {σ : Equiv.Perm (Node n)}

private theorem reverse_links (ha : ∀ v, Link D v (σ v)) (v) : Link D v (σ⁻¹ v) := by
  simpa using link_symm (ha (σ⁻¹ v))

private theorem unique_entry (ha : ∀ v, Link D v (σ v)) {x : Fin n} {b : Bool}
    {v : Node n} (hv : v ∈ half x b) (hp : σ⁻¹ v ∉ half x b) :
    ∀ u ∈ half x b, σ⁻¹ u ∉ half x b → u = v := by
  have inj : Function.Injective (Prod.mk x : Slot → Node n) := fun _ _ h => (Prod.mk.inj h).2
  exact one_entry (by rw [card_image_of_injective _ inj]; cases b <;> decide)
    (by rw [card_image_of_injective _ inj]; cases b <;> decide)
    (fun i hi => middle_link hi (ha i)) (fun i hi => middle_link hi (reverse_links ha i)) hv hp

private theorem traverse (hs : Full σ) (ha : ∀ v, Link D v (σ v)) {x : Fin n} {b : Bool}
    {v : Node n} (hv : v ∈ half x b) (hp : σ⁻¹ v ∉ half x b) :
    (σ ^ 6) v ∈ half x b ∧ σ ((σ ^ 6) v) ∉ half x b := by
  have aux (i : ℕ) (hi : i ≤ 7) : (σ ^ i) v ∈ half x b ↔ i < 7 := by
    rw [consecutive hs hv (unique_entry ha hv hp) (by have := x.isLt; simp [Node]; omega),
      half_card]
  refine ⟨(aux 6 (by decide)).mpr (by decide), fun h => ?_⟩
  exact (lt_irrefl 7) ((aux 7 le_rfl).mp (by rw [show 7 = 6 + 1 from rfl, pow_succ']; exact h))

private theorem bridge_neighbors (hs : Full σ) (ha : ∀ v, Link D v (σ v)) (x : Fin n) :
    (σ (bridge x) = (x, 13) ∧ σ⁻¹ (bridge x) = (x, 6)) ∨
    (σ (bridge x) = (x, 6) ∧ σ⁻¹ (bridge x) = (x, 13)) := by
  have aux {v} (h : Link D (bridge x) v) : v = (x, 13) ∨ v = (x, 6) := by
    rcases h with ⟨he, h⟩ | h
    · have pair : ∀ j : Slot, inside 14 j → j = 13 ∨ j = 6 := by decide
      exact (pair v.2 h).imp (Prod.ext he.symm) (Prod.ext he.symm)
    · exact (show ¬terminal (14 : Slot) by unfold terminal; decide) (extra_spec h).1 |>.elim
  have := different hs (by have := x.isLt; simp [Node]; omega) (bridge x)
  exact (aux (ha _)).elim (fun e => .inl ⟨e, (aux (reverse_links ha _)).resolve_left
    (fun e' => this (e.trans e'.symm))⟩) (fun e => .inr ⟨e,
      (aux (reverse_links ha _)).resolve_right (fun e' => this (e.trans e'.symm))⟩)

-- From an outgoing selector the only possible exit is an arc into an incoming selector.
private theorem cross {x : Fin n} {u v : Node n} (hu : u ∈ half x true)
    (hv : v ∉ half x true) (he : v ≠ bridge x) (h : Link D u v) : Across D u v := by
  obtain ⟨hx, hi⟩ := half_mem.mp hu
  simp only [↓reduceIte] at hi
  rcases h with ⟨e, h⟩ | h | h
  · have aux : ∀ i j : Slot, 7 ≤ i.val → i.val < 14 → inside i j → 7 ≤ j.val := by
      decide +kernel
    have hy := aux _ _ hi.1 hi.2 h
    have eq := e.symm.trans hx
    have hj : v.2 ≠ 14 := fun h => he (Prod.ext eq h)
    have hlo := (show ∀ i : Slot, i ≠ 14 → i.val < 14 by decide) _ hj
    exact (hv (half_mem.mpr ⟨eq, by simp [hy, hlo]⟩)).elim
  · exact h
  · have := join_spec h
    omega

private theorem advance (hs : Full σ) (ha : ∀ v, Link D v (σ v)) {x : Fin n}
    (hx : σ (bridge x) = (x, 13)) : ∃ y : Fin n, D x y ∧
    (σ ^ 15) (bridge x) = bridge y ∧ σ (bridge y) = (y, 13) := by
  let u := (σ ^ 6) (σ (bridge x))
  let v := σ u
  have start : σ (bridge x) ∈ half x true := by rw [hx, half_mem]; exact ⟨rfl, by simp⟩
  obtain ⟨hu, hv⟩ := traverse hs ha start (by simp [half_mem, bridge])
  have prev := ((bridge_neighbors hs ha x).resolve_right (by simp [hx])).2
  have ne : v ≠ bridge x := by
    intro e
    have he : u = (x, 6) := (σ.eq_symm_apply.mpr e).trans prev
    change u ∈ half x true at hu
    simp [he, half_mem] at hu
  have arc := join_spec (cross hu hv ne (ha u))
  let y := v.1
  have hin : v ∈ half y false := by
    refine half_mem.mpr ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, v, u]
    omega
  have hout : σ⁻¹ v ∉ half y false := by
    have hu' := (half_mem.mp hu).2
    simp only [↓reduceIte] at hu'
    intro h
    have mem : u ∈ half y false := by simpa [v] using h
    exact (not_lt.mpr hu'.1) (half_mem.mp mem).2
  have go := (bridge_neighbors hs ha y).resolve_right (by
    intro h
    have eq := unique_entry ha hin hout (σ (bridge y)) (by rw [h.1, half_mem]; exact ⟨rfl, by simp⟩)
      (by simp [half_mem, bridge])
    have := σ.injective eq
    have := congrArg Prod.snd this
    change (bridge y).2 = u.2 at this
    have hu' := (half_mem.mp hu).2
    simp only [↓reduceIte] at hu'
    have lt : u.2.val < 14 := hu'.2
    rw [← this] at lt
    exact (lt_irrefl 14) lt)
  obtain ⟨hw, hnext⟩ := traverse hs ha hin hout
  have hw' : (σ ^ 6) v = σ⁻¹ (bridge y) := by
    apply unique_entry (reverse_links ha) (x := y) (b := false) _ _ _ hw
    · simpa using hnext
    · rw [go.2, half_mem]; exact ⟨rfl, by simp⟩
    · simp [half_mem, bridge]
  refine ⟨y, ?_, ?_, go.1⟩
  · rw [← (half_mem.mp hu).1]
    exact arc.1
  · have ret : σ ((σ ^ 6) v) = bridge y := by rw [hw']; simp
    simpa only [v, u, pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using ret

-- Read the source first and sample every fifteenth vertex. The only arc back
-- to the source starts at the prescribed target, even in the one-vertex case.
private theorem sample_path (hs : Full σ) (ha : ∀ v, Link (close s t es) v (σ v))
    (hsn : s < n) (hx : σ (bridge ⟨s, hsn⟩) = (⟨s, hsn⟩, 13)) :
    ∃ p, IsHamPath n es s t p := by
  let z := bridge (n := n) ⟨s, hsn⟩
  let w (i : ℕ) := (σ ^ (15 * i)) z
  let v (i) := (w i).1
  have step (i : ℕ) : w (i + 1) = (σ ^ 15) (w i) := by
    unfold w
    rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply]
  have run (i : ℕ) : w i = bridge (v i) ∧ σ (w i) = (v i, 13) := by
    induction i with
    | zero => simpa [w, v, z, bridge] using hx
    | succ i ih =>
      obtain ⟨y, -, e, hy⟩ := advance hs ha (x := v i) (by rw [← ih.1]; exact ih.2)
      have eq : w (i + 1) = bridge y := by rw [step, ih.1, e]
      simp only [v, eq]
      exact ⟨rfl, hy⟩
  have link (i : ℕ) : close s t es (v i) (v (i + 1)) = true := by
    obtain ⟨y, he, e, -⟩ := advance hs ha (x := v i) (by rw [← (run i).1]; exact (run i).2)
    rw [show v (i + 1) = y by unfold v; rw [step, (run i).1, e]; rfl]
    exact he
  have unique {i j : ℕ} (hi : i < n) (hj : j < n) (he : (v i).val = (v j).val) : i = j := by
    have eq : w i = w j := by rw [(run i).1, (run j).1, Fin.ext he]
    have := hs.injOn_pow_apply (mem_univ z) (x₁ := 15 * i) (x₂ := 15 * j)
      (by simp [Node]; omega) (by simp [Node]; omega) eq
    omega
  have first : (v 0).val = s := by simp [v, w, z, bridge]
  have last : (v (n - 1)).val = t := by
    have ret : w n = z := by simpa [w, Node, Nat.mul_comm] using hs.pow_card_apply (mem_univ z)
    have endpt : (v n).val = s := by unfold v; rw [ret]; rfl
    simpa [close, Nat.sub_add_cancel (by omega : 1 ≤ n), endpt] using link (n - 1)
  let p := List.ofFn (fun i : Fin n => (v i.val).val)
  have hp : p ≠ [] := by simp [p]; omega
  refine ⟨p, List.nodup_ofFn.mpr (fun i j he => Fin.ext (unique i.isLt j.isLt he)),
    List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact (v _).isLt
  · rw [List.head?_eq_some_head hp, List.head_eq_getElem]
    simp [p, first]
  · rw [List.getLast?_eq_some_getLast hp, List.getLast_eq_getElem]
    simp [p, last]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [p, List.length_ofFn, List.getElem_ofFn] at hi ⊢
    have hne : (v (i + 1)).val ≠ s := fun he => Nat.succ_ne_zero i
      (unique hi (by omega : 0 < n) (he.trans first.symm))
    have he := link i
    simp [close, hne] at he
    exact ⟨by grind, (v _).isLt, (v _).isLt⟩

private theorem contract (hs : Full σ) (ha : ∀ v, Link (close s t es) v (σ v))
    (hsn : s < n) : ∃ p, IsHamPath n es s t p := by
  rcases bridge_neighbors hs ha ⟨s, hsn⟩ with h | h
  · exact sample_path hs ha hsn h.1
  · exact sample_path hs.inv (reverse_links ha) hsn h.2

/-! ### The edge list -/

private def raw (D : Digraph) (n x i a y j b : ℕ) : Bool :=
  let same := decide (x = y)
  let link := (same && inside i j) || joinArc D n x i y j || joinArc D n y j x i
  (same && decide (i = j) && !(decide (a = b))) ||
    (link && !(decide (a = 1)) && !(decide (b = 1)) &&
      (decide (a = heavy i j) || decide (b = heavy i j)))

private def keep (D : Digraph) (n u v : ℕ) : Bool :=
  decide (u < v) && raw D n (u / 3 / 15) (u / 3 % 15) (u % 3)
    (v / 3 / 15) (v / 3 % 15) (v % 3)

private def instanceOf (D : Digraph) (n : ℕ) : HamiltonianCycleUndirectedInstance :=
  let l := List.range (n * 15 * 3)
  (n * 15 * 3, (l ×ˢ l).filter fun e => keep D n e.1 e.2)

private def label : Corner n ≃ Fin (n * 15 * 3) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

private theorem mem_edges {u v : ℕ} : (u, v) ∈ (instanceOf D n).2 ↔
    (u < n * 15 * 3 ∧ v < n * 15 * 3) ∧ u < v ∧
    raw D n (u / 3 / 15) (u / 3 % 15) (u % 3) (v / 3 / 15) (v / 3 % 15) (v % 3) := by
  simp only [instanceOf, List.mem_filter, List.mem_product, List.mem_range, keep,
    Bool.and_eq_true, decide_eq_true_eq]

private theorem raw_label (D : Digraph) (p q : Corner n) :
    raw D n ((label p).val / 3 / 15) ((label p).val / 3 % 15) ((label p).val % 3)
      ((label q).val / 3 / 15) ((label q).val / 3 % 15) ((label q).val % 3) ↔ Ports D p q := by
  have size (x : Corner n) : (label x).val = x.2.val + 3 * (x.1.2.val + 15 * x.1.1.val) := rfl
  have fst (x : Corner n) : (label x).val / 3 / 15 = x.1.1.val := by rw [size]; omega
  have snd (x : Corner n) : (label x).val / 3 % 15 = x.1.2.val := by rw [size]; omega
  have thd (x : Corner n) : (label x).val % 3 = x.2.val := by rw [size]; omega
  rw [fst, snd, thd, fst, snd, thd]
  simp only [raw, Ports, Link, Across, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Prod.ext_iff, ne_eq, Fin.ext_iff,
    and_assoc, or_assoc, Fin.val_one]

private theorem graph_label (D : Digraph) (p q : Corner n) :
    (Graph (instanceOf D n)).Adj (label p) (label q) ↔ Ports D p q := by
  change (edgeGraph (n * 15 * 3) (instanceOf D n).2).Adj (label p) (label q) ↔ _
  rw [edgeGraph, fromRel_adj, mem_edges, mem_edges, raw_label, raw_label]
  simp only [Fin.isLt, and_self, true_and]
  constructor
  · exact fun h => h.2.elim And.right (fun h => ports_symm h.2)
  · intro h
    have ne : p ≠ q := by
      rintro rfl
      exact h.elim (fun h => h.2 rfl) (fun h => link_ne h.1 rfl)
    have hn := label.injective.ne ne
    refine ⟨hn, ?_⟩
    exact (lt_or_gt_of_ne hn).elim (fun h' => .inl ⟨h', h⟩) (fun h' => .inr ⟨h', ports_symm h⟩)

private theorem wellFormed (D : Digraph) (hn : 0 < n) : WellFormed (instanceOf D n) := by
  refine ⟨⟨show 0 < n * 15 * 3 by omega, (List.nodup_range.product List.nodup_range).filter _, ?_⟩,
    degree_bound (graph_label D), connected_neighbors (graph_label D)⟩
  rintro ⟨u, v⟩ he
  obtain ⟨⟨hu, hv⟩, hl, -⟩ := mem_edges.mp he
  exact ⟨hu, hv, hl.ne, fun he => hl.not_ge (mem_edges.mp he).2.1.le⟩

private theorem correct (hs : s < n) (ho : Small (close s t es))
    (hi : Small (flip (close s t es))) :
    hamPathDec (Path.encodeP s t n es) =
      locallyConnectedHamiltonianCircuitDec (bitEncode (instanceOf (close s t es) n)) := by
  have hn : 0 < n := by omega
  rw [Bool.eq_iff_iff, hamPathDec_encodeP, locallyConnectedHamiltonianCircuitDec,
    bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wellFormed _ hn, true_and]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨f, hf, h⟩ := path_cycle hp
    obtain ⟨g, hg, hl⟩ := expand_links ho hi hf h
    exact ⟨show 3 ≤ n * 15 * 3 by omega, expand hn (graph_label _) hg hl⟩
  · rintro ⟨hm, hg⟩
    obtain ⟨σ, hσ, ha⟩ := tour (graph_label (n := n) (close s t es)) hm hg
    obtain ⟨τ, hτ, hb⟩ := contract_triangles hσ ha
    exact contract hτ hb hs

/-! ### Computing the instance -/

-- As in the reduction to chordal graphs, a unary field is a list of empty words.
-- Keep n in this form until after enumerating the labels: a binary input value
-- by itself would not give a polynomial bound on the length of the range.
private abbrev Unary := List (List Bool)
private abbrev Input := Unary × Unary × Unary × List (Unary × Unary)

private def build (p : Input) : HamiltonianCycleUndirectedInstance :=
  instanceOf (close p.1.length p.2.1.length (p.2.2.2.map fun e => (e.1.length, e.2.length)))
    p.2.2.1.length

section Computation

variable {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]

private theorem polyFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun a : α × β => p a.1 a.2) : PolyRaw fun a => (l a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a e => if p a e then [e] else []) hl
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons e es ih => cases he : p a e <;> simp [he, ih]

private theorem polyEq {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => decide (x a = y a) := (hx.pair hy).comp PolyRaw.natEq

private theorem polyLt {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => decide (x a < y a) := (hx.pair hy).comp PolyRaw.natLt

private theorem polyNot {p : α → Bool} (h : PolyRaw p) : PolyRaw fun a => !(p a) :=
  PolyRaw.boolOp (fun u _ => !u) h h

private theorem polyMem {l : α → Edges} {x y : α → ℕ} (hl : PolyRaw l) (hx : PolyRaw x)
    (hy : PolyRaw y) : PolyRaw fun a => decide ((x a, y a) ∈ l a) := by
  have hp := polyFilter (p := fun a e => decide (e.1 = x a) && decide (e.2 = y a)) hl
    (PolyRaw.boolOp Bool.and (polyEq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp hx))
      (polyEq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hy)))
  refine (polyLt (.const 0) (hp.comp PolyRaw.length)).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_pos_iff_exists_mem, Prod.exists]

private theorem polyNear (l : Edges) {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => near l (x a) (y a) :=
  PolyRaw.boolOp Bool.or (polyMem (.const l) hx hy) (polyMem (.const l) hy hx)

private theorem polyClose {s t x y : α → ℕ} {l : α → Edges} (hs : PolyRaw s) (ht : PolyRaw t)
    (hl : PolyRaw l) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => close (s a) (t a) (l a) (x a) (y a) :=
  (polyEq hy hs).ite (polyEq hx ht) ((polyEq hx ht).ite (.const false) (polyMem hl hx hy))

private theorem polyRank {B : α → Digraph} {l : α → Unary} {x y : α → ℕ}
    (hl : PolyRaw l) (hy : PolyRaw y) (h : PolyRaw fun a : α × ℕ => B a.1 (x a.1) a.2) :
    PolyRaw fun a => rank (B a) (l a).length (x a) (y a) :=
  (polyFilter (p := fun a z => B a (x a) z && decide (z < y a)) (hl.comp PolyRaw.rangeLength)
    (PolyRaw.boolOp Bool.and h (polyLt PolyRaw.snd (PolyRaw.fst.comp hy)))).comp PolyRaw.length

private theorem polyJoin {s t x i y j : α → ℕ} {l : α → Edges} {m : α → Unary}
    (hs : PolyRaw s) (ht : PolyRaw t) (hl : PolyRaw l) (hm : PolyRaw m) (hx : PolyRaw x)
    (hi : PolyRaw i) (hy : PolyRaw y) (hj : PolyRaw j) : PolyRaw fun a =>
    joinArc (close (s a) (t a) (l a)) (m a).length (x a) (i a) (y a) (j a) := by
  let B (a) := close (s a) (t a) (l a)
  have ho := polyRank (B := B) (x := x) hm hy
    (polyClose (PolyRaw.fst.comp hs) (PolyRaw.fst.comp ht) (PolyRaw.fst.comp hl)
      (PolyRaw.fst.comp hx) PolyRaw.snd)
  have hr := polyRank (B := fun a => flip (B a)) (x := y) hm hx
    (polyClose (PolyRaw.fst.comp hs) (PolyRaw.fst.comp ht) (PolyRaw.fst.comp hl)
      PolyRaw.snd (PolyRaw.fst.comp hy))
  have mul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := BinaryNatArith.natMul_raw
  have add : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := BinaryNatArith.natAdd_raw
  have u := ((PolyRaw.const 7).pair (((PolyRaw.const 2).pair ho).comp mul)).comp add
  have v := ((PolyRaw.const 2).pair hr).comp mul
  have h := PolyRaw.boolOp Bool.and (polyClose hs ht hl hx hy) (polyLt ho (.const 3))
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and h (polyLt hr (.const 3))) (polyEq hi u)) (polyEq hj v)

private theorem polyKeep {s t u v : α → ℕ} {l : α → Edges} {m : α → Unary}
    (hs : PolyRaw s) (ht : PolyRaw t) (hl : PolyRaw l) (hm : PolyRaw m)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw fun z =>
    keep (close (s z) (t z) (l z)) (m z).length (u z) (v z) := by
  have md : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := BinaryNatArith.natMod_raw
  have dv : PolyRaw (fun p : ℕ × ℕ => p.1 / p.2) := BinaryNatArith.natDiv_raw
  have p := (hu.pair (.const 3)).comp dv
  have q := (hv.pair (.const 3)).comp dv
  have x := (p.pair (.const 15)).comp dv
  have y := (q.pair (.const 15)).comp dv
  have i := (p.pair (.const 15)).comp md
  have j := (q.pair (.const 15)).comp md
  have a := (hu.pair (.const 3)).comp md
  have b := (hv.pair (.const 3)).comp md
  have r := polyNear red i j
  have c := r.ite (.const 2) (.const 0)
  have internal := PolyRaw.boolOp Bool.and (polyEq x y)
    (PolyRaw.boolOp Bool.or r (polyNear blue i j))
  have link := PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or internal
    (polyJoin hs ht hl hm x i y j)) (polyJoin hs ht hl hm y j x i)
  have twin := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (polyEq x y) (polyEq i j))
    (polyNot (polyEq a b))
  have both := PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and link (polyNot (polyEq a (.const 1))))
    (polyNot (polyEq b (.const 1)))
  have external := PolyRaw.boolOp Bool.and both (PolyRaw.boolOp Bool.or (polyEq a c) (polyEq b c))
  exact PolyRaw.boolOp Bool.and (polyLt hu hv) (PolyRaw.boolOp Bool.or twin external)

end Computation

private theorem polyBuild : PolyRaw build := by
  have hs : PolyRaw (fun p : Input => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have ht : PolyRaw (fun p : Input => p.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length
  have hn : PolyRaw (fun p : Input => p.2.2.1) := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have he : PolyRaw (fun p : Input => p.2.2.2.map fun e => (e.1.length, e.2.length)) :=
    PolyRaw.listMap (f := fun _ (e : Unary × Unary) => (e.1.length, e.2.length))
      ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd)
      (PolyRaw.snd.comp ((PolyRaw.fst.comp PolyRaw.length).pair (PolyRaw.snd.comp PolyRaw.length)))
  have copies := PolyRaw.listFlatMap (f := fun _ _ => List.replicate 45 true) hn (.const _)
  have size (l : Unary) :
      (l.flatMap fun _ => List.replicate 45 true).length = l.length * 15 * 3 := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons, List.length_append, List.length_replicate, ih,
        List.length_cons]; omega
  let labels (p : Input) := List.range (p.2.2.1.length * 15 * 3)
  have hr : PolyRaw labels :=
    (copies.comp PolyRaw.rangeLength).congr fun p => congrArg List.range (size p.2.2.1)
  have pairs : PolyRaw (fun p => labels p ×ˢ labels p) :=
    PolyRaw.listFlatMap (f := fun p x => (labels p).map (Prod.mk x)) hr
      (PolyRaw.listMap (f := fun p y => (p.2, y)) (PolyRaw.fst.comp hr)
        ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  refine ((copies.comp PolyRaw.length).congr fun p => size p.2.2.1).pair ?_
  apply polyFilter (p := fun p e => keep (close p.1.length p.2.1.length
    (p.2.2.2.map fun q => (q.1.length, q.2.length))) p.2.2.1.length e.1 e.2) pairs
  exact polyKeep (PolyRaw.fst.comp hs) (PolyRaw.fst.comp ht) (PolyRaw.fst.comp he)
    (PolyRaw.fst.comp hn) (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)

/-! ### Reading the unary PATH encoding -/

open StreamScan Cslib.CookLevin

-- The framing scan follows the chordal Hamiltonian circuit reduction. Header
-- fields are single lists. An edge is a framed pair, so the first endpoint
-- needs two levels of framing and the second needs only one.
private def unary (k : ℕ) : Unary := List.replicate k []

private def frame (q : Fin 5) (b : Bool) : Fin 5 × List Bool :=
  if q = 3 then
    if b then (3, [true, true, true, false]) else (4, [true, false])
  else if b then (q, [true, false]) else (if q = 4 then 3 else q + 1, [false])

private def reframe (q : Fin 5) := scan frame (fun _ => []) q

private theorem header (q q' : Fin 5) (hq : q ≠ 3) (hn : (frame q false).1 = q')
    (k : ℕ) (r : List Bool) : reframe q (List.replicate k true ++ false :: r) =
      delimit (bitEncode (unary k)) ++ reframe q' r := by
  induction k with
  | zero =>
    change (frame q false).2 ++ reframe (frame q false).1 r = [false] ++ reframe q' r
    rw [hn]
    simp [frame, hq]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have e : frame q true = (q, [true, false]) := by simp [frame, hq]
    unfold reframe at ih ⊢
    rw [scan, e]
    simp only [ih, unary, List.replicate_succ, PolyRaw.encode_cons, PolyRaw.encode_nil, delimit,
      List.cons_append, List.nil_append]

private theorem pair_frame (u v : ℕ) (r : List Bool) :
    reframe 3 (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (bitEncode (unary u, unary v)) ++ reframe 3 r := by
  induction u with
  | zero =>
    change true :: false :: reframe 4 (List.replicate v true ++ false :: r) = _
    rw [header 4 3 (by decide) rfl]
    rfl
  | succ u ih =>
    rw [List.replicate_succ, List.cons_append]
    change true :: true :: true :: false :: reframe 3
      (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) = _
    rw [ih]
    simp only [PolyRaw.encode_pair, unary, List.replicate_succ, PolyRaw.encode_cons,
      PolyRaw.encode_nil, delimit, List.cons_append, List.nil_append]

private def fields (s t n : ℕ) (es : Edges) : Input :=
  (unary s, unary t, unary n, es.map fun e => (unary e.1, unary e.2))

private theorem reframe_path (s t n : ℕ) (es : Edges) :
    reframe 0 (Path.encodeP s t n es) = bitEncode (fields s t n es) := by
  have edges (l : Edges) : reframe 3 (edgeBits l) =
      bitEncode (l.map fun e => (unary e.1, unary e.2)) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨u, v⟩ := e
      rw [HamVerify.edgeBits_cons, pair_frame, ih, List.map_cons, PolyRaw.encode_cons]
  rw [Path.encodeP, encodeE_eq, header 0 1 (by decide) rfl,
    header 1 2 (by decide) rfl, header 2 3 (by decide) rfl, edges]
  rfl

private theorem short_input (x : List Bool) {φ : Cslib.Logic.LegacyPL.CNF}
    (h : decodeCNF (reduce3 x) = some φ) : is3 φ = true := by
  rw [decodeCNF_eq_some_iff] at h
  unfold reduce3 at h
  split at h
  · exact encodeCNF_injective h ▸ is3_to3 _
  · exact (encodeCNF_ne_nil _ h.symm).elim

private theorem short_sat (x : List Bool) : satDec x = satDec (reduce3 x) := by
  classical
  rw [satDec_eq_sat3Dec_reduce3, Bool.eq_iff_iff, sat3Dec, satDec, decide_eq_true_iff]
  simp only [ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  constructor
  · exact fun ⟨φ, e, _, h⟩ => ⟨φ, e, h⟩
  · exact fun ⟨φ, e, h⟩ => ⟨φ, e, short_input x ((decodeCNF_eq_some_iff _ _).mpr e.symm), h⟩

/-- **SAT reduces to HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Gordon, Orlovich, Potts
and Strusevich (2011). -/
public theorem satDec_polyManyOneRed_locallyConnectedHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec locallyConnectedHamiltonianCircuitDec := by
  obtain ⟨F, hF, hbuild⟩ := polyBuild
  have hr : IsPolyTime (reframe 0) := polyScan _ _ _
  refine ⟨F ∘ reframe 0 ∘ reduceHam ∘ reduce3,
    ((isPolyTime_reduce3.comp isPolyTime_reduceHam).comp hr).comp hF, fun x => ?_⟩
  have spec {s t n : ℕ} {es : Edges} (hs : s < n)
      (h : Small (close s t es) ∧ Small (flip (close s t es))) :
      hamPathDec (Path.encodeP s t n es) =
        locallyConnectedHamiltonianCircuitDec (F (reframe 0 (Path.encodeP s t n es))) := by
    rw [reframe_path, hbuild, correct hs h.1 h.2]
    simp [build, fields, unary, Function.comp_def]
  rw [short_sat x, satDec_eq_hamPathDec_reduceHam]
  simp only [Function.comp_apply, reduceHam]
  split
  next φ h =>
    exact spec (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _))) (small_close (short_input x h) _ _)
  next =>
    exact spec (s := 0) (t := 0) (n := 2) (es := []) (by decide)
      (small_close (φ := []) rfl 0 0)

end MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit
