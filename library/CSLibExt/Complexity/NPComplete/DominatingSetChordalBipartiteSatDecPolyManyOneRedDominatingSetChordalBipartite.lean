/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetChordalBipartiteDefs

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.List.FinRange
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sum
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# SAT reduces to DOMINATING SET on chordal bipartite graphs

The theorem `satDec_polyManyOneRed_dominatingSetChordalBipartite` reduces SAT via VERTEX
COVER. The target graph has a complete bipartite core with one vertex for each original
vertex on one shore and two vertices for each original edge on the other. A shared
neighbor forces a choice for each edge. Its two paths of length three give a lower bound
on the number of choices. An endpoint in the cover saves a choice on its path. Each
path closes to a four-cycle with its core edge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalBipartite

open DominatingSet
open SimpleGraph
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private inductive Vertex (n m : ℕ)
  | hub (b : Bool)
  | leaf (b : Bool)
  | original (u : Fin n)
  | edge (e : Fin m) (b : Bool)
  | demand (e : Fin m)
  | outer (e : Fin m) (b : Bool)
  | inner (e : Fin m) (b : Bool)
  deriving DecidableEq

variable {n m : ℕ}

private def leftCore : Vertex n m → Prop
  | .hub false | .original _ => True
  | _ => False

private def rightCore : Vertex n m → Prop
  | .hub true | .edge _ _ => True
  | _ => False

private def shore : Vertex n m → Bool
  | .hub b => b
  | .leaf b => !b
  | .edge _ _ | .outer _ _ => true
  | _ => false

private theorem leftCore_cases (v : Vertex n m) :
    leftCore v ↔ v = .hub false ∨ ∃ u, v = .original u := by
  cases v <;> (try cases ‹Bool›) <;> simp [leftCore]

private theorem rightCore_cases (v : Vertex n m) :
    rightCore v ↔ v = .hub true ∨ ∃ e b, v = .edge e b := by
  cases v <;> (try cases ‹Bool›) <;> simp [rightCore]

/-- Direct each edge from the left shore to the right shore. -/
private def link (p : Fin m → Bool → Fin n) (v w : Vertex n m) : Prop :=
  (leftCore v ∧ rightCore w) ∨
  (v = .hub false ∧ w = .leaf false) ∨
  (v = .leaf true ∧ w = .hub true) ∨
  (∃ e b, v = .demand e ∧ w = .edge e b) ∨
  (∃ e b, v = .original (p e b) ∧ w = .outer e b) ∨
  (∃ e b, v = .inner e b ∧ w = .outer e b) ∨
  (∃ e b, v = .inner e b ∧ w = .edge e b)

private theorem link_shore {p : Fin m → Bool → Fin n} {v w : Vertex n m}
    (h : link p v w) : shore v = false ∧ shore w = true := by
  rcases h with ⟨hl, hr⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ |
    ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
  · rcases (leftCore_cases v).mp hl with rfl | ⟨_, rfl⟩ <;>
      rcases (rightCore_cases w).mp hr with rfl | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩

private def gadget (p : Fin m → Bool → Fin n) : SimpleGraph (Vertex n m) where
  Adj v w := link p v w ∨ link p w v
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v h => by
    have hl := link_shore (h.elim id id)
    simp_all⟩

private theorem gadget_bipartite (p : Fin m → Bool → Fin n) : (gadget p).IsBipartite := by
  refine ⟨⟨fun v => if shore v then 1 else 0, ?_⟩⟩
  intro v w h
  change link p v w ∨ link p w v at h
  rcases h with h | h <;> obtain ⟨hl, hr⟩ := link_shore h <;> simp [hl, hr]

private theorem leaf_adj (p : Fin m → Bool → Fin n) (b : Bool) (v : Vertex n m) :
    (gadget p).Adj (.leaf b) v ↔ v = .hub b := by
  cases b <;> cases v <;> (try cases ‹Bool›) <;> simp [gadget, link, leftCore, rightCore]

private theorem demand_adj (p : Fin m → Bool → Fin n) (e : Fin m) (v : Vertex n m) :
    (gadget p).Adj (.demand e) v ↔ v = .edge e false ∨ v = .edge e true := by
  cases v <;> (try cases ‹Bool›) <;> simp [gadget, link, leftCore, rightCore, eq_comm]

private theorem outer_adj (p : Fin m → Bool → Fin n) (e : Fin m) (b : Bool) (v : Vertex n m) :
    (gadget p).Adj (.outer e b) v ↔ v = .original (p e b) ∨ v = .inner e b := by
  cases b <;> cases v <;> (try cases ‹Bool›) <;>
    simp [gadget, link, leftCore, rightCore, eq_comm, and_comm]

private theorem inner_adj (p : Fin m → Bool → Fin n) (e : Fin m) (b : Bool) (v : Vertex n m) :
    (gadget p).Adj (.inner e b) v ↔ v = .edge e b ∨ v = .outer e b := by
  cases b <;> cases v <;> (try cases ‹Bool›) <;>
    simp [gadget, link, leftCore, rightCore, eq_comm, and_comm]

private theorem core_adj {p : Fin m → Bool → Fin n} {v w : Vertex n m}
    (hv : leftCore v) (hw : rightCore w) : (gadget p).Adj v w :=
  Or.inl (Or.inl ⟨hv, hw⟩)

private theorem cycle_neighbors {k : ℕ} [NeZero k] (hk : 6 ≤ k) (i j : Fin k) :
    (cycleGraph k).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  change j ∈ (cycleGraph (r + 2)).neighborSet i ↔ _
  rw [cycleGraph_neighborSet]
  simp [or_comm]

private theorem two_ne_zero {k : ℕ} [NeZero k] (hk : 6 ≤ k) : (2 : Fin k) ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 2 < k)] at he

open Fin.CommRing in
private theorem cycle_open_path {k : ℕ} [NeZero k] (hk : 6 ≤ k) {a b c d : Fin k}
    (hab : (cycleGraph k).Adj a b) (hbc : (cycleGraph k).Adj b c)
    (hcd : (cycleGraph k).Adj c d) (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (cycleGraph k).Adj a d := by
  intro had
  rw [cycle_neighbors hk] at hab hbc hcd had
  have h₂ := two_ne_zero hk
  have h₄ : (4 : Fin k) ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 4 < k)] at he
  rcases hab with hab | hab <;> rcases hbc with hbc | hbc
  · rcases hcd with hcd | hcd
    · rcases had with had | had
      · exact h₂ (by linear_combination had - hcd - hbc - hab)
      · exact h₄ (by linear_combination had - hcd - hbc - hab)
    · exact hbd (by linear_combination -hcd - hbc)
  · exact hac (by linear_combination -hbc - hab)
  · exact hac (by linear_combination -hbc - hab)
  · rcases hcd with hcd | hcd
    · exact hbd (by linear_combination -hcd - hbc)
    · rcases had with had | had
      · exact h₄ (by linear_combination hcd + hbc + hab - had)
      · exact h₂ (by linear_combination hcd + hbc + hab - had)

set_option maxHeartbeats 800000 in
-- The induced embedding is analyzed at both internal vertices of each possible path.
open Fin.CommRing in
private theorem gadget_chordal (p : Fin m → Bool → Fin n) (k : ℕ) (hk : 6 ≤ k) :
    ¬ (cycleGraph k).IsIndContained (gadget p) := by
  intro ⟨f⟩
  let instNeZeroCycle : NeZero k := ⟨by omega⟩
  have neighbors (i : Fin k) :
      (gadget p).Adj (f i) (f (i + 1)) ∧ (gadget p).Adj (f i) (f (i - 1)) :=
    ⟨f.map_adj_iff.mpr ((cycle_neighbors hk _ _).mpr (Or.inl rfl)),
      f.map_adj_iff.mpr ((cycle_neighbors hk _ _).mpr (Or.inr rfl))⟩
  have distinct (i : Fin k) : f (i + 1) ≠ f (i - 1) := by
    intro h
    exact two_ne_zero hk (by linear_combination (f.injective h))
  have forced {i : Fin k} {v w : Vertex n m}
      (h : ∀ x, (gadget p).Adj (f i) x → x = v ∨ x = w) :
      (f (i + 1) = v ∧ f (i - 1) = w) ∨ (f (i + 1) = w ∧ f (i - 1) = v) := by
    rcases h _ (neighbors i).1 with hv | hw <;>
      rcases h _ (neighbors i).2 with hv' | hw'
    · exact (distinct i (hv.trans hv'.symm)).elim
    · exact Or.inl ⟨hv, hw'⟩
    · exact Or.inr ⟨hw, hv'⟩
    · exact (distinct i (hw.trans hw'.symm)).elim
  have excludesOuterInner (i j : Fin k) (e : Fin m) (b : Bool)
      (ho : f i = Vertex.outer e b) (hi : f j = Vertex.inner e b)
      (hij : (cycleGraph k).Adj i j) : False := by
    obtain ⟨a, ha, hao, hai⟩ : ∃ a : Fin k, f a = Vertex.original (p e b) ∧
        (cycleGraph k).Adj a i ∧ a ≠ j := by
      rcases forced (i := i) (by
        intro x h
        exact (outer_adj p e b x).mp (ho ▸ h)) with h | h
      · refine ⟨i + 1, h.1, ((cycle_neighbors hk _ _).mpr (Or.inl rfl)).symm, ?_⟩
        intro he
        rw [he, hi] at h
        cases h.1
      · refine ⟨i - 1, h.2, ((cycle_neighbors hk _ _).mpr (Or.inr rfl)).symm, ?_⟩
        intro he
        rw [he, hi] at h
        cases h.2
    obtain ⟨d, hd, hid, hdo⟩ : ∃ d : Fin k, f d = Vertex.edge e b ∧
        (cycleGraph k).Adj j d ∧ i ≠ d := by
      rcases forced (i := j) (by
        intro x h
        exact (inner_adj p e b x).mp (hi ▸ h)) with h | h
      · refine ⟨j + 1, h.1, (cycle_neighbors hk _ _).mpr (Or.inl rfl), ?_⟩
        intro he
        rw [← he, ho] at h
        cases h.1
      · refine ⟨j - 1, h.2, (cycle_neighbors hk _ _).mpr (Or.inr rfl), ?_⟩
        intro he
        rw [← he, ho] at h
        cases h.2
    apply cycle_open_path hk hao hij hid hai hdo
    apply f.map_adj_iff.mp
    rw [ha, hd]
    exact core_adj trivial trivial
  have ordinary (i : Fin k) : leftCore (f i) ∨ rightCore (f i) ∨ ∃ e, f i = .demand e := by
    cases hv : f i with
    | hub b => cases b <;> simp [leftCore, rightCore]
    | original u => exact Or.inl trivial
    | edge e b => exact Or.inr (Or.inl trivial)
    | leaf b =>
      have hn (x) (h : (gadget p).Adj (f i) x) := (leaf_adj p b x).mp (hv ▸ h)
      exact (distinct i ((hn _ (neighbors i).1).trans (hn _ (neighbors i).2).symm)).elim
    | demand e => exact Or.inr (Or.inr ⟨e, rfl⟩)
    | outer e b =>
      rcases forced (i := i) (fun x h => (outer_adj p e b x).mp (hv ▸ h)) with h | h
      · exact (excludesOuterInner i (i - 1) e b hv h.2
          ((cycle_neighbors hk _ _).mpr (Or.inr rfl))).elim
      · exact (excludesOuterInner i (i + 1) e b hv h.1
          ((cycle_neighbors hk _ _).mpr (Or.inl rfl))).elim
    | inner e b =>
      rcases forced (i := i) (fun x h => (inner_adj p e b x).mp (hv ▸ h)) with h | h
      · exact (excludesOuterInner (i - 1) i e b h.2 hv
          ((cycle_neighbors hk _ _).mpr (Or.inr rfl)).symm).elim
      · exact (excludesOuterInner (i + 1) i e b h.1 hv
          ((cycle_neighbors hk _ _).mpr (Or.inl rfl)).symm).elim
  have lc {v : Vertex n m} (h : leftCore v) : shore v = false := by
    cases v <;> simp_all [leftCore, shore]
    split at h <;> simp_all
  have rc {v : Vertex n m} (h : rightCore v) : shore v = true := by
    cases v <;> simp_all [rightCore, shore]
    split at h <;> simp_all
  have core (i : Fin k) : leftCore (f i) ∨ rightCore (f i) := by
    rcases ordinary i with h | h | ⟨e, he⟩
    · exact Or.inl h
    · exact Or.inr h
    have choices := forced (i := i) (fun x h => (demand_adj p e x).mp (he ▸ h))
    let a := i - 1
    let c := i + 1
    let d := c + 1
    have hao : (cycleGraph k).Adj a i :=
      ((cycle_neighbors hk i a).mpr (Or.inr rfl)).symm
    have hoc : (cycleGraph k).Adj i c := (cycle_neighbors hk i c).mpr (Or.inl rfl)
    have hcd : (cycleGraph k).Adj c d := (cycle_neighbors hk c d).mpr (Or.inl rfl)
    have hac : a ≠ c := fun h => distinct i (congrArg f h.symm)
    have hid : i ≠ d := fun h => two_ne_zero hk (by dsimp [d, c] at h; linear_combination -h)
    have hab {b : Bool} (h : f c = Vertex.edge e b) : leftCore (f d) := by
      have hcd' := f.map_adj_iff.mpr hcd
      rw [h] at hcd'
      rcases ordinary d with hd | hd | ⟨j, hj⟩
      · exact hd
      · have hright : shore (Vertex.edge (n := n) e b) = true := rfl
        have hd' := rc hd
        rcases hcd' with hcd' | hcd' <;> have hh := link_shore hcd' <;>
          simp_all
      · rw [hj] at hcd'
        have hj' := (demand_adj p j _).mp hcd'.symm
        have heq : j = e := by rcases hj' with hj' | hj' <;> cases hj' <;> rfl
        have : i = d := f.injective (he.trans (heq ▸ hj).symm)
        exact (hid this).elim
    have had : (gadget p).Adj (f a) (f d) := by
      rcases choices with h | h
      · rw [h.2]
        exact (core_adj (p := p) (w := .edge e true) (hab h.1) trivial).symm
      · rw [h.2]
        exact (core_adj (p := p) (w := .edge e false) (hab h.1) trivial).symm
    exact (cycle_open_path hk hao hoc hcd hac hid (f.map_adj_iff.mp had)).elim
  have opposite {i j : Fin k} (h : (cycleGraph k).Adj i j) :
      shore (f i) ≠ shore (f j) := by
    rcases f.map_adj_iff.mpr h with h | h <;>
      obtain ⟨ha, hb⟩ := link_shore h <;> simp [ha, hb]
  have h01 := (cycle_neighbors hk (0 : Fin k) 1).mpr (Or.inl (by simp))
  have add12 : (1 : Fin k) + 1 = 2 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega : 2 < k)]
  have add23 : (2 : Fin k) + 1 = 3 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
      Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt (by omega : 3 < k)]
  have h12 := (cycle_neighbors hk (1 : Fin k) 2).mpr (Or.inl add12.symm)
  have h23 := (cycle_neighbors hk (2 : Fin k) 3).mpr (Or.inl add23.symm)
  have neq : (0 : Fin k) ≠ 2 ∧ (1 : Fin k) ≠ 3 := by
    constructor <;> intro h <;> have he := congrArg Fin.val h <;>
      simp [Nat.mod_eq_of_lt (by omega : 1 < k),
        Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt (by omega : 3 < k)] at he
  apply cycle_open_path hk h01 h12 h23 neq.1 neq.2
  apply f.map_adj_iff.mp
  have h03 : shore (f 0) ≠ shore (f 3) := by
    have := opposite h01
    have := opposite h12
    have := opposite h23
    grind
  rcases core 0 with ha | ha <;> rcases core 3 with hb | hb
  · exact (h03 ((lc ha).trans (lc hb).symm)).elim
  · exact core_adj ha hb
  · exact (core_adj hb ha).symm
  · exact (h03 ((rc ha).trans (rc hb).symm)).elim

private def Covers (p : Fin m → Bool → Fin n) (C : Finset (Fin n)) : Prop :=
  ∀ e, p e false ∈ C ∨ p e true ∈ C

private def Dominates {α : Type} (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v, ∃ u ∈ S, u = v ∨ G.Adj v u

private theorem dominates_iff_cover (p : Fin m → Bool → Fin n) (k : ℕ) :
    (∃ S, S.card ≤ k + 2 * m + 2 ∧ Dominates (gadget p) S) ↔
    ∃ C, C.card ≤ k ∧ Covers p C := by
  classical
  constructor
  · rintro ⟨S, hS, hd⟩
    let C := S.preimage Vertex.original (fun _ _ _ _ h => Vertex.original.inj h)
    have orig (u) : u ∈ C ↔ Vertex.original u ∈ S := Finset.mem_preimage
    let missed := Finset.univ.filter fun e : Fin m => p e false ∉ C ∧ p e true ∉ C
    have miss (e) : e ∈ missed ↔ p e false ∉ C ∧ p e true ∉ C := by simp [missed]
    let T := ((Finset.univ : Finset Bool).disjSum C).disjSum
      ((Finset.univ : Finset (Fin m × Bool)).disjSum missed)
    let bin : Vertex n m → (Bool ⊕ Fin n) ⊕ ((Fin m × Bool) ⊕ Fin m)
      | .hub b | .leaf b => .inl (.inl b)
      | .original u => .inl (.inr u)
      | .inner e b | .outer e b => .inr (.inl (e, b))
      | .demand e => .inr (.inr e)
      | .edge e b => if e ∈ missed then .inr (.inr e) else .inr (.inl (e, b))
    have count : T.card ≤ S.card := by
      refine (Finset.card_le_card ?_ : T.card ≤ (S.image bin).card).trans Finset.card_image_le
      intro a ha
      rcases a with (b | u) | (eb | e)
      · obtain ⟨v, hv, rfl | h⟩ := hd (Vertex.leaf b)
        · exact Finset.mem_image.mpr ⟨_, hv, rfl⟩
        · obtain rfl := (leaf_adj p b v).mp h
          exact Finset.mem_image.mpr ⟨_, hv, rfl⟩
      · exact Finset.mem_image.mpr ⟨_, (orig u).mp (by simpa [T] using ha), rfl⟩
      · obtain ⟨e, b⟩ := eb
        by_cases he : e ∈ missed
        · obtain ⟨v, hv, rfl | h⟩ := hd (Vertex.outer e b)
          · exact Finset.mem_image.mpr ⟨_, hv, rfl⟩
          · rcases (outer_adj p e b v).mp h with rfl | rfl
            · cases b
              · exact (((miss e).mp he).1 ((orig _).mpr hv)).elim
              · exact (((miss e).mp he).2 ((orig _).mpr hv)).elim
            · exact Finset.mem_image.mpr ⟨_, hv, rfl⟩
        · obtain ⟨v, hv, rfl | h⟩ := hd (Vertex.inner e b)
          · exact Finset.mem_image.mpr ⟨_, hv, rfl⟩
          · rcases (inner_adj p e b v).mp h with rfl | rfl
            · exact Finset.mem_image.mpr ⟨_, hv, by simp [bin, he]⟩
            · exact Finset.mem_image.mpr ⟨_, hv, rfl⟩
      · have he : e ∈ missed := by simpa [T] using ha
        obtain ⟨v, hv, rfl | h⟩ := hd (Vertex.demand e)
        · exact Finset.mem_image.mpr ⟨_, hv, rfl⟩
        · rcases (demand_adj p e v).mp h with rfl | rfl <;>
            exact Finset.mem_image.mpr ⟨_, hv, by simp [bin, he]⟩
    simp only [T, Finset.card_disjSum, Finset.card_univ, Fintype.card_bool,
      Fintype.card_prod, Fintype.card_fin] at count
    refine ⟨C ∪ missed.image (fun e => p e false), ?_, fun e => ?_⟩
    · have hc := Finset.card_union_le C (missed.image (fun e => p e false))
      have hm := Finset.card_image_le (s := missed) (f := fun e => p e false)
      omega
    · by_cases hm : e ∈ missed
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
      · by_cases hf : p e false ∈ C
        · exact Or.inl (Finset.mem_union_left _ hf)
        · by_cases ht : p e true ∈ C
          · exact Or.inr (Finset.mem_union_left _ ht)
          · exact (hm ((miss e).mpr ⟨hf, ht⟩)).elim
  · rintro ⟨C, hC, hc⟩
    let b (e : Fin m) : Bool := if p e false ∈ C then false else true
    have chosen (e) : p e (b e) ∈ C := by
      unfold b
      split
      · assumption
      · exact (hc e).resolve_left (by assumption)
    let useArm (x : Fin m × Bool) : Vertex n m :=
      if x.2 = b x.1 then .edge x.1 x.2 else .inner x.1 x.2
    let arms : Finset (Vertex n m) := Finset.univ.image useArm
    let hubs : Finset (Vertex n m) := {.hub false, .hub true}
    let S := C.image Vertex.original ∪ (hubs ∪ arms)
    have hHub (x : Bool) : Vertex.hub x ∈ S := by
      cases x <;> simp [S, hubs]
    have hOrig (u) (hu : u ∈ C) : Vertex.original u ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
    have hUse (e : Fin m) (x : Bool) : useArm (e, x) ∈ S :=
      Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hEdge (e : Fin m) : Vertex.edge e (b e) ∈ S := by
      simpa [useArm] using hUse e (b e)
    have hInner (e : Fin m) (x : Bool) (h : x ≠ b e) : Vertex.inner e x ∈ S := by
      simpa [useArm, h] using hUse e x
    refine ⟨S, ?_, ?_⟩
    · have h₁ := Finset.card_union_le (C.image Vertex.original) (hubs ∪ arms)
      have h₂ := Finset.card_union_le hubs arms
      have h₃ := Finset.card_image_le (s := C) (f := Vertex.original (m := m))
      have h₄ : arms.card ≤ 2 * m := by
        simpa [arms, Nat.mul_comm] using
          (Finset.card_image_le (s := Finset.univ) (f := useArm))
      have h₅ : hubs.card = 2 := by simp [hubs]
      change S.card ≤ _
      dsimp only [S]
      omega
    · intro v
      cases v with
      | hub x => exact ⟨_, hHub x, Or.inl rfl⟩
      | leaf x => exact ⟨_, hHub x, Or.inr ((leaf_adj p x _).mpr rfl)⟩
      | original u => exact ⟨_, hHub true, Or.inr (core_adj trivial trivial)⟩
      | edge e x => exact ⟨_, hHub false,
          Or.inr (core_adj (p := p) (v := .hub false) (w := .edge e x) trivial trivial).symm⟩
      | demand e =>
        refine ⟨_, hEdge e, Or.inr ((demand_adj p e _).mpr ?_)⟩
        cases b e <;> simp
      | outer e x =>
        by_cases h : x = b e
        · subst x
          exact ⟨_, hOrig _ (chosen e), Or.inr ((outer_adj p e _ _).mpr (Or.inl rfl))⟩
        · exact ⟨_, hInner e x h, Or.inr ((outer_adj p e _ _).mpr (Or.inr rfl))⟩
      | inner e x =>
        by_cases h : x = b e
        · subst x
          exact ⟨_, hEdge e, Or.inr ((inner_adj p e _ _).mpr (Or.inl rfl))⟩
        · exact ⟨_, hInner e x h, Or.inl rfl⟩

private def port (n e t : ℕ) : ℕ := 4 + n + 7 * e + t

private def tag (b : Bool) : ℕ := if b then 1 else 0

private def vertexNumber : Vertex n m → ℕ
  | .hub b => tag b
  | .leaf b => 2 + tag b
  | .original u => 4 + u.val
  | .demand e => port n e.val 0
  | .edge e b => port n e.val (1 + tag b)
  | .outer e b => port n e.val (3 + tag b)
  | .inner e b => port n e.val (5 + tag b)

private theorem number_lt (v : Vertex n m) : vertexNumber v < 4 + n + 7 * m := by
  cases v <;> simp only [vertexNumber, tag, port]
  all_goals try split
  all_goals try have := (‹Fin n›).isLt
  all_goals try have := (‹Fin m›).isLt
  all_goals omega

private theorem number_inj : Function.Injective (vertexNumber (n := n) (m := m)) := by
  intro v w h
  cases v <;> cases w <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;>
    simp only [vertexNumber, port, tag, Bool.false_eq_true, ite_true, ite_false] at h
  all_goals try have := (‹Fin n›).isLt
  all_goals try have := (‹Fin m›).isLt
  all_goals try simp only [Vertex.hub.injEq, Vertex.leaf.injEq, Vertex.original.injEq,
    Vertex.demand.injEq, Vertex.edge.injEq, Vertex.outer.injEq, Vertex.inner.injEq,
    Fin.ext_iff, and_true]
  all_goals omega

private def label (v : Vertex n m) : Fin (4 + n + 7 * m) :=
  ⟨vertexNumber v, number_lt v⟩

private theorem label_bijective : Function.Bijective (label (n := n) (m := m)) := by
  refine ⟨fun _ _ h => number_inj (congrArg Fin.val h), fun v => ?_⟩
  have hv := v.isLt
  by_cases h₀ : v.val < 4
  · interval_cases h : v.val
    · exact ⟨.hub false, Fin.ext h.symm⟩
    · exact ⟨.hub true, Fin.ext h.symm⟩
    · exact ⟨.leaf false, Fin.ext h.symm⟩
    · exact ⟨.leaf true, Fin.ext h.symm⟩
  · by_cases h₁ : v.val < 4 + n
    · refine ⟨.original ⟨v.val - 4, by omega⟩, Fin.ext ?_⟩
      simp only [label, vertexNumber]
      omega
    · let e : Fin m := ⟨(v.val - (4 + n)) / 7, by omega⟩
      have ht : (v.val - (4 + n)) % 7 < 7 := Nat.mod_lt _ (by decide)
      have parts : port n e.val ((v.val - (4 + n)) % 7) = v.val := by
        dsimp [port, e]
        omega
      interval_cases h : (v.val - (4 + n)) % 7
      · exact ⟨.demand e, Fin.ext (by
          simpa only [h, label, vertexNumber, tag, Bool.false_eq_true, ite_true, ite_false]
            using parts)⟩
      · exact ⟨.edge e false, Fin.ext (by
          simpa only [h, label, vertexNumber, tag, Bool.false_eq_true, ite_true, ite_false]
            using parts)⟩
      · exact ⟨.edge e true, Fin.ext (by
          simpa only [h, label, vertexNumber, tag, Bool.false_eq_true, ite_true, ite_false]
            using parts)⟩
      · exact ⟨.outer e false, Fin.ext (by
          simpa only [h, label, vertexNumber, tag, Bool.false_eq_true, ite_true, ite_false]
            using parts)⟩
      · exact ⟨.outer e true, Fin.ext (by
          simpa only [h, label, vertexNumber, tag, Bool.false_eq_true, ite_true, ite_false]
            using parts)⟩
      · exact ⟨.inner e false, Fin.ext (by
          simpa only [h, label, vertexNumber, tag, Bool.false_eq_true, ite_true, ite_false]
            using parts)⟩
      · exact ⟨.inner e true, Fin.ext (by
          simpa only [h, label, vertexNumber, tag, Bool.false_eq_true, ite_true, ite_false]
            using parts)⟩

private abbrev Arc (n m : ℕ) := Vertex n m × Vertex n m

private def hubArcs (n m : ℕ) : List (Arc n m) :=
  [(.hub false, .hub true), (.hub false, .leaf false), (.leaf true, .hub true)] ++
    (List.finRange n).map fun u => (.original u, .hub true)

private def armArcs (p : Fin m → Bool → Fin n) (e : Fin m) (b : Bool) : List (Arc n m) :=
  [(.hub false, .edge e b), (.demand e, .edge e b), (.original (p e b), .outer e b),
    (.inner e b, .outer e b), (.inner e b, .edge e b)] ++
      (List.finRange n).map fun u => (.original u, .edge e b)

private def arcs (p : Fin m → Bool → Fin n) : List (Arc n m) :=
  hubArcs n m ++ (List.finRange m).flatMap fun e => armArcs p e false ++ armArcs p e true

private theorem mem_hubArcs {v w : Vertex n m} :
    (v, w) ∈ hubArcs n m ↔
    (v = .hub false ∧ w = .hub true) ∨ (v = .hub false ∧ w = .leaf false) ∨
      (v = .leaf true ∧ w = .hub true) ∨ ∃ u, v = .original u ∧ w = .hub true := by
  simp [hubArcs, eq_comm, and_comm]

private theorem mem_armArcs {p : Fin m → Bool → Fin n} {e : Fin m} {b : Bool}
    {v w : Vertex n m} :
    (v, w) ∈ armArcs p e b ↔
    (v = .hub false ∧ w = .edge e b) ∨ (v = .demand e ∧ w = .edge e b) ∨
    (v = .original (p e b) ∧ w = .outer e b) ∨ (v = .inner e b ∧ w = .outer e b) ∨
    (v = .inner e b ∧ w = .edge e b) ∨ ∃ u, v = .original u ∧ w = .edge e b := by
  simp [armArcs, eq_comm, and_comm]

private theorem mem_arcs {p : Fin m → Bool → Fin n} {v w : Vertex n m} :
    (v, w) ∈ arcs p ↔ link p v w := by
  simp only [arcs, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro (h | ⟨e, h | h⟩)
    · rcases mem_hubArcs.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;>
        simp [link, leftCore, rightCore]
    · rcases mem_armArcs.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> simp [link, leftCore, rightCore]
    · rcases mem_armArcs.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> simp [link, leftCore, rightCore]
  · intro h
    have addArm (e : Fin m) (b : Bool) (hb : (v, w) ∈ armArcs p e b) :
        (v, w) ∈ hubArcs n m ∨ ∃ e, (v, w) ∈ armArcs p e false ∨
          (v, w) ∈ armArcs p e true := by
      cases b
      · exact Or.inr ⟨e, Or.inl hb⟩
      · exact Or.inr ⟨e, Or.inr hb⟩
    rcases h with ⟨hl, hr⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, b, rfl, rfl⟩ |
      ⟨e, b, rfl, rfl⟩ | ⟨e, b, rfl, rfl⟩ | ⟨e, b, rfl, rfl⟩
    · rcases (leftCore_cases v).mp hl with rfl | ⟨u, rfl⟩ <;>
        rcases (rightCore_cases w).mp hr with rfl | ⟨e, b, rfl⟩
      · exact Or.inl (mem_hubArcs.mpr (by simp))
      · exact addArm e b (mem_armArcs.mpr (by simp))
      · exact Or.inl (mem_hubArcs.mpr (by simp))
      · exact addArm e b (mem_armArcs.mpr (by simp))
    · exact Or.inl (mem_hubArcs.mpr (by simp))
    · exact Or.inl (mem_hubArcs.mpr (by simp))
    all_goals exact addArm e b (mem_armArcs.mpr (by simp))

private theorem arm_right {p : Fin m → Bool → Fin n} {e : Fin m} {b : Bool}
    {a : Arc n m} (ha : a ∈ armArcs p e b) : a.2 = .edge e b ∨ a.2 = .outer e b := by
  obtain ⟨v, w⟩ := a
  have hm := mem_armArcs.mp ha
  tauto

private theorem hub_right {a : Arc n m} (ha : a ∈ hubArcs n m) :
    a.2 = .hub true ∨ a.2 = .leaf false := by
  obtain ⟨v, w⟩ := a
  have hm := mem_hubArcs.mp ha
  tauto

private theorem arm_nodup (p : Fin m → Bool → Fin n) (e : Fin m) (b : Bool) :
    (armArcs p e b).Nodup := by
  rw [armArcs, List.nodup_append]
  refine ⟨by simp, (List.nodup_finRange _).map (fun _ _ h => by simpa using h), ?_⟩
  simp

private theorem arcs_nodup (p : Fin m → Bool → Fin n) : (arcs p).Nodup := by
  rw [arcs, List.nodup_append, List.nodup_flatMap]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hubArcs, List.nodup_append]
    refine ⟨by simp, (List.nodup_finRange _).map (fun _ _ h => by simpa using h), by simp⟩
  · intro e _
    rw [List.nodup_append]
    refine ⟨arm_nodup p e false, arm_nodup p e true, ?_⟩
    intro a ha _ hb rfl
    rcases arm_right ha with h | h <;> rcases arm_right hb with h' | h' <;>
      simp_all
  · apply (List.nodup_finRange m).imp
    intro a b hab x hx hy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy <;>
      rcases arm_right hx with h | h <;> rcases arm_right hy with h' | h' <;> simp_all
  · intro a ha _ hd rfl
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hd
    rcases hub_right ha with h | h <;> rcases List.mem_append.mp he with he | he <;>
      rcases arm_right he with h' | h' <;> simp_all

private def instanceOf (p : Fin m → Bool → Fin n) (k : ℕ) : DominatingSetInstance :=
  (4 + n + 7 * m, (arcs p).map fun a => (vertexNumber a.1, vertexNumber a.2), k + 2 * m + 2)

private theorem arc_code_inj :
    Function.Injective (fun a : Arc n m => (vertexNumber a.1, vertexNumber a.2)) :=
  fun _ _ h => Prod.ext (number_inj (congrArg Prod.fst h)) (number_inj (congrArg Prod.snd h))

private theorem mem_code {p : Fin m → Bool → Fin n} {k : ℕ} {v w : Vertex n m} :
    (vertexNumber v, vertexNumber w) ∈ (instanceOf p k).2.1 ↔ link p v w := by
  simp only [instanceOf, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    have h : a = (v, w) := arc_code_inj he
    exact mem_arcs.mp (h ▸ ha)
  · exact fun h => ⟨(v, w), mem_arcs.mpr h, rfl⟩

private noncomputable def gadgetIso (p : Fin m → Bool → Fin n) (k : ℕ) :
    gadget p ≃g Graph (instanceOf p k) where
  toEquiv := Equiv.ofBijective label label_bijective
  map_rel_iff' := by
    intro a b
    change ((Cslib.Complexity.Karp.edgeGraph _ _).Adj (label a) (label b)) ↔ _
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    change (label a ≠ label b ∧
      ((vertexNumber a, vertexNumber b) ∈ (instanceOf p k).2.1 ∨
        (vertexNumber b, vertexNumber a) ∈ (instanceOf p k).2.1)) ↔ _
    rw [mem_code, mem_code]
    exact ⟨And.right, fun h => ⟨fun he => (gadget p).irrefl (label_bijective.1 he ▸ h), h⟩⟩

private theorem instance_wellFormed (p : Fin m → Bool → Fin n) (k : ℕ) :
    WellFormed (instanceOf p k) := by
  refine ⟨⟨(arcs_nodup p).map arc_code_inj, ?_⟩, ?_, ?_, by simp [instanceOf]⟩
  · intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
    have h := link_shore (mem_arcs.mp hab)
    refine ⟨number_lt a, number_lt b, fun he => ?_, fun hb => ?_⟩
    · have := number_inj he
      simp_all
    · have h' := link_shore ((mem_code (p := p) (k := k)).mp hb)
      simp_all
  · obtain ⟨c⟩ := gadget_bipartite p
    exact ⟨c.comp (gadgetIso p k).symm.toHom⟩
  · intro j hj h
    obtain ⟨f⟩ := h
    exact gadget_chordal p j hj ⟨(gadgetIso p k).symm.toEmbedding.comp f⟩

private theorem instance_feasible (p : Fin m → Bool → Fin n) (k : ℕ) :
    DominatingSetFeasible (instanceOf p k) ↔ ∃ C, C.card ≤ k ∧ Covers p C := by
  rw [← dominates_iff_cover p k]
  let f := gadgetIso p k
  constructor
  · rintro ⟨S, hS, hd⟩
    let emb := f.symm.toEquiv.toEmbedding
    refine ⟨S.map emb, ?_, fun v => ?_⟩
    · rw [Finset.card_map emb]
      exact hS
    · rcases hd (f v) with h | ⟨u, hu, ha⟩
      · exact ⟨_, Finset.mem_map.mpr ⟨_, h, rfl⟩, Or.inl (f.symm_apply_apply v)⟩
      · refine ⟨_, Finset.mem_map.mpr ⟨_, hu, rfl⟩, Or.inr ?_⟩
        change (gadget p).Adj v (f.symm u)
        simpa only [f.symm_apply_apply] using f.symm.map_adj_iff.mpr ha.symm
  · rintro ⟨S, hS, hd⟩
    let emb := f.toEquiv.toEmbedding
    refine ⟨S.map emb, ?_, fun v => ?_⟩
    · rw [Finset.card_map emb]
      exact hS
    · obtain ⟨u, hu, he | ha⟩ := hd (f.symm v)
      · refine Or.inl (Finset.mem_map.mpr ⟨u, hu, ?_⟩)
        change f u = v
        rw [he, f.apply_symm_apply]
      · refine Or.inr ⟨f u, Finset.mem_map.mpr ⟨_, hu, rfl⟩, ?_⟩
        simpa using f.map_adj_iff.mpr ha.symm

open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polySize polyLengthLe)
open Computability (encodeNat decodeNat)

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyLengthLE {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => decide ((f x).length ≤ (g x).length) :=
  (polyPair hg hf).comp polyLengthLe

@[simp] private theorem afterFrame_single (x : Bits) : afterFrame (delimit x) = [] := by
  simpa only [List.append_nil] using afterFrame_delimit x []

-- At argument length L, reserve L * p(L) bits. Removing a counter bit releases
-- at least p(L - 1) bits, enough to prepend the output for the next argument.
private noncomputable def tableState (p : Polynomial ℕ) (arg acc : Bits) : Bits :=
  delimit arg ++ (delimit (List.replicate ((Polynomial.X * p).eval arg.length) false) ++ acc)

private theorem polyTableState (p : Polynomial ℕ) {a t : Bits → Bits}
    (ha : IsPolyTime a) (ht : IsPolyTime t) : IsPolyTime fun s => tableState p (a s) (t s) :=
  polyPack ha (polyPack (ha.comp (polySize (Polynomial.X * p))) ht)

private noncomputable def tableStep (p : Polynomial ℕ) (emit : Bits → Bits) (s : Bits) : Bits :=
  let arg := firstFrame s
  let counter := afterFrame arg
  let nextArg := delimit (firstFrame arg) ++ counter.tail
  let next := tableState p nextArg (emit nextArg ++ afterFrame (afterFrame s))
  if counter.isEmpty then s else if next.length ≤ s.length then next else s

private theorem polyTableStep (p : Polynomial ℕ) {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (tableStep p emit) := by
  have counter := polyFirstFrame.comp polyAfterFrame
  have arg := polyPack (polyFirstFrame.comp polyFirstFrame) (counter.comp polyTail)
  have next := polyTableState p arg
    (polyAppend (arg.comp he) (polyAfterFrame.comp polyAfterFrame))
  have step := polyIte (counter.comp polyIsEmpty) polyId
    (polyIte (polyLengthLE next polyId) next polyId)
  unfold tableStep
  simpa [Function.comp_def] using step

private theorem tableState_shrinks (p : Polynomial ℕ) {a b y : Bits} (acc : Bits)
    (hab : a.length = b.length + 1) (hy : y.length ≤ p.eval b.length) :
    (tableState p b (y ++ acc)).length ≤ (tableState p a acc).length := by
  have hp := MetaMathlibExt.TM2Composition.eval_mono p (by omega : b.length ≤ a.length)
  have reserve : b.length * p.eval b.length + y.length ≤ a.length * p.eval a.length := calc
    _ ≤ b.length * p.eval b.length + p.eval b.length := Nat.add_le_add_left hy _
    _ = a.length * p.eval b.length := by rw [hab, Nat.succ_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ hp
  simp only [tableState, List.length_append, length_delimit, List.length_replicate,
    Polynomial.eval_mul, Polynomial.eval_X]
  omega

private theorem table_run (emit : Bits → Bits) (p : Polynomial ℕ)
    (h : ∀ s, (emit s).length ≤ p.eval s.length) (x : Bits) (i : ℕ) (acc : Bits) (q : ℕ)
    (hq : i ≤ q) : afterFrame (afterFrame
      ((tableStep p emit)^[q] (tableState p (delimit x ++ List.replicate i false) acc))) =
      (List.range i).flatMap (fun j => emit (delimit x ++ List.replicate j false)) ++ acc := by
  induction i generalizing q acc with
  | zero =>
    rw [List.replicate_zero, Function.iterate_fixed (f := tableStep p emit)
      (by simp [tableStep, tableState])]
    simp [tableState]
  | succ i ih =>
    cases q with
    | zero => omega
    | succ q =>
      let u := List.replicate i false
      let arg := delimit x ++ u
      have bound := tableState_shrinks (a := delimit x ++ false :: u) (b := arg) p acc
        (by simp [arg, Nat.add_assoc]) (h arg)
      have step : tableStep p emit (tableState p (delimit x ++ false :: u) acc) =
          tableState p arg (emit arg ++ acc) := by
        unfold tableState at bound
        simp only [tableStep, tableState, firstFrame_delimit, afterFrame_delimit,
          List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons]
        exact ite_eq_left bound
      rw [List.replicate_succ, Function.iterate_succ_apply, step, ih _ q (by omega)]
      simp [List.range_succ, arg, u, List.append_assoc]

private theorem polyRangeEmit {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {x u : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u) :
    IsPolyTime fun s => (List.range (u s).length).flatMap (f (x s)) := by
  let emit (s : Bits) := f (firstFrame s) (afterFrame s).length
  obtain ⟨p, hp⟩ := hf.length_bound
  let zeroes (v : Bits) := List.replicate v.length false
  have hz : IsPolyTime zeroes := by simpa [zeroes] using (polySize Polynomial.X)
  have hi := polyTableState p (polyPack hx (hu.comp hz)) (polyConst [])
  have hs := (polyTableStep p (emit := emit) hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    dsimp only [tableStep]
    split
    · omega
    · split <;> omega)
  convert (hi.comp hs).comp (polyAfterFrame.comp polyAfterFrame) using 2 with s
  have hlen : (u s).length ≤
      (bitEncode (tableState p (delimit (x s) ++ zeroes (u s)) [])).length + 1 := by
    simp [length_bitEncode_bits, tableState, length_delimit, zeroes]
    omega
  symm
  simpa [Function.comp_def, emit, zeroes] using
    table_run emit p hp (x s) (u s).length [] _ hlen

private theorem binaryLength : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  let p : Polynomial ℕ := Polynomial.C 710 * Polynomial.X + Polynomial.C 306
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ p rfl
  intro x
  let S : (j : EmitSS.K) → List (EmitSS.Γ j) :=
    Function.update (fun _ => []) EmitSS.K.A (x.map fun _ => EmitSS.U)
  have h : S .A = MetaMathlibExt.TM2Program.cnt EmitSS.U x.length := by
    simp [S, MetaMathlibExt.TM2Program.cnt]
  obtain ⟨v, T, hr, ht, _⟩ := UnaryNat.run_raw x.length [] false S h rfl rfl rfl rfl
  exact ⟨v, T, by simpa [S, p] using hr, by simpa using ht⟩

private theorem polyAffine {f : Bits → Bits} (hf : IsPolyTime f) (a b : ℕ) :
    IsPolyTime fun x => encodeNat (a + b * decodeNat (f x)) := by
  simpa using
    (polyEncodeAdd (polyConst (encodeNat a)) (polyEncodeMul (polyConst (encodeNat b)) hf))

private def packet (a b : ℕ) : Bits := delimit (bitEncode (a, b))

private theorem polyPacket {a b : Bits → ℕ}
    (ha : IsPolyTime fun x => encodeNat (a x)) (hb : IsPolyTime fun x => encodeNat (b x)) :
    IsPolyTime fun x => packet (a x) (b x) :=
  (polyPack ha hb).comp polyDelimit

private def spokes (n r : ℕ) : Bits :=
  (List.range n).flatMap fun u => packet (4 + u) r

private theorem polySpokes {u : Bits → Bits} {r : Bits → ℕ} (hu : IsPolyTime u)
    (hr : IsPolyTime fun s => encodeNat (r s)) :
    IsPolyTime fun s => spokes (u s).length (r s) := by
  have hl := polyAfterFrame.comp binaryLength
  have ha : IsPolyTime fun s => encodeNat (4 + (afterFrame s).length) := by
    simpa using polyAffine hl 4 1
  exact polyRangeEmit (f := fun x i => packet (4 + i) (r x))
    (polyPacket ha (polyFirstFrame.comp hr)) polyId hu

private def unaryStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, false => (1, [])
  | 0, true => (0, [])
  | 1, false => (2, [])
  | 1, true => (1, [true])
  | _, _ => (2, [])

private def unaryN : Bits → Bits := scan unaryStep (fun _ => []) 0

private theorem unaryN_ok (k n : ℕ) (bits : Bits) :
    unaryN (encodeKG k n bits) = List.replicate n true := by
  have stop (t : Bits) : scan unaryStep (fun _ => []) 2 t = [] := by
    induction t with
    | nil => rfl
    | cons b t ih => cases b <;> simpa [scan, unaryStep] using ih
  have middle (n : ℕ) : scan unaryStep (fun _ => []) 1
      (List.replicate n true ++ false :: bits) = List.replicate n true := by
    induction n with
    | zero => simp [scan, unaryStep, stop]
    | succ n ih => simp [List.replicate_succ, scan, unaryStep, ih]
  induction k with
  | zero => simpa [unaryN, encodeKG, scan, unaryStep] using middle n
  | succ k ih => simpa [unaryN, encodeKG, List.replicate_succ, scan, unaryStep] using ih

private def edgeField (c : Bits) : Bits := firstFrame (afterFrame (afterFrame c))

private def budgetField (c : Bits) : Bits := firstFrame (afterFrame (afterFrame (afterFrame c)))

private def edgeMarks (c : Bits) : Bits := marks [true] (edgeField c)

private theorem polyEdgeField : IsPolyTime edgeField :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyEdgeMarks : IsPolyTime edgeMarks := polyEdgeField.comp (polyBlocks _ _ _)

private def endpointNat (c : Bits) (i : ℕ) (b : Bool) : ℕ :=
  let payload := frameAt (encodeNat i) (edgeField c)
  decodeNat (if b then afterFrame payload else firstFrame payload)

private def armOutput (c : Bits) (i : ℕ) (b : Bool) : Bits :=
  let n := (firstFrame c).length
  let pick := port n i (1 + tag b)
  let outer := port n i (3 + tag b)
  let inner := port n i (5 + tag b)
  packet 0 pick ++ packet (port n i 0) pick ++ packet (4 + endpointNat c i b) outer ++
    packet inner outer ++ packet inner pick ++ spokes n pick

private theorem polyArmOutput (b : Bool) :
    IsPolyTime fun s => armOutput (firstFrame s) (afterFrame s).length b := by
  have hn := (polyFirstFrame.comp polyFirstFrame).comp binaryLength
  have hi := polyAfterFrame.comp binaryLength
  have hj := polyAffine hi 4 7
  have base : IsPolyTime fun s =>
      encodeNat (port (firstFrame (firstFrame s)).length (afterFrame s).length 0) := by
    simpa [port, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using polyEncodeAdd hn hj
  have atPort (t : ℕ) : IsPolyTime fun s =>
      encodeNat (port (firstFrame (firstFrame s)).length (afterFrame s).length t) := by
    simpa [port] using polyEncodeAdd base (polyConst (encodeNat t))
  have hp := atPort (1 + tag b)
  have ho := atPort (3 + tag b)
  have ha := atPort (5 + tag b)
  have hPayload := polyFrameAt hi (polyFirstFrame.comp polyEdgeField)
  have he : IsPolyTime fun s => encodeNat (4 + endpointNat (firstFrame s) (afterFrame s).length b)
      := by
    cases b
    · simpa [endpointNat, Function.comp_def] using polyAffine (hPayload.comp polyFirstFrame) 4 1
    · simpa [endpointNat, Function.comp_def] using polyAffine (hPayload.comp polyAfterFrame) 4 1
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (polyPacket (polyConst (encodeNat 0)) hp) (polyPacket base hp)) (polyPacket he ho))
    (polyPacket ha ho)) (polyPacket ha hp))
    (polySpokes (polyFirstFrame.comp polyFirstFrame) hp)

private def encodeGadget (c : Bits) : Bits :=
  let n := (firstFrame c).length
  let m := (edgeMarks c).length
  let hubs := packet 0 1 ++ packet 0 2 ++ packet 3 1 ++ spokes n 1
  let arms := (List.range m).flatMap fun i => armOutput c i false ++ armOutput c i true
  delimit (encodeNat (4 + n + 7 * m)) ++
    (delimit (hubs ++ arms) ++ encodeNat (decodeNat (budgetField c) + 2 * m + 2))

private theorem polyEncodeGadget : IsPolyTime encodeGadget := by
  have hm := polyEdgeMarks.comp binaryLength
  have hubs := polyAppend (polyConst (packet 0 1 ++ packet 0 2 ++ packet 3 1))
    (polySpokes polyFirstFrame (polyConst (encodeNat 1)))
  have arms := polyRangeEmit (f := fun c i => armOutput c i false ++ armOutput c i true)
    (polyAppend (polyArmOutput false) (polyArmOutput true)) polyId polyEdgeMarks
  apply polyPack _ (polyPack (polyAppend hubs arms) _)
  · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      polyEncodeAdd (polyAffine hm 4 7) (polyFirstFrame.comp binaryLength)
  · have budget : IsPolyTime budgetField := polyAfterFrame.comp polyEdgeField
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      polyEncodeAdd (polyAffine hm 2 2) budget

private def output (c : Bits) : Bits :=
  if (afterFrame c).isEmpty then [] else
    if (firstFrame c).length < decodeNat (budgetField c) then [] else encodeGadget c

private def convert (x : Bits) : Bits := output (delimit (unaryN x) ++ cliqueToDensest x)

private theorem polyConvert : IsPolyTime convert := by
  have budget : IsPolyTime budgetField := polyAfterFrame.comp polyEdgeField
  have fits := polyNatLt (polyFirstFrame.comp binaryLength) budget
  have guarded : IsPolyTime output := by
    unfold output
    simpa [Function.comp_def] using polyIte (polyAfterFrame.comp polyIsEmpty)
      (polyConst []) (polyIte fits (polyConst []) polyEncodeGadget)
  apply IsPolyTime.comp _ guarded
  exact polyPack (polyScan unaryStep _ 0)
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest

private theorem source_bounds {n : ℕ} {bits : Bits} {a : ℕ × ℕ}
    (h : a ∈ edgesOfBits n bits) : a.1 < a.2 ∧ a.2 < n := by
  obtain ⟨⟨e, b⟩, he, hr⟩ := List.mem_filterMap.mp h
  cases b
  · cases hr
  · cases Option.some.inj hr
    exact mem_pairs.mp (List.of_mem_zip he).1

private def endpoints (n : ℕ) (bits : Bits) (e : Fin (edgesOfBits n bits).length)
    (b : Bool) : Fin n :=
  let a := (edgesOfBits n bits)[e.val]
  have ha := source_bounds (List.getElem_mem (l := edgesOfBits n bits) e.isLt)
  if b then ⟨a.2, ha.2⟩ else ⟨a.1, ha.1.trans ha.2⟩

private theorem covers_iff_vertexCover {n : ℕ} {bits : Bits}
    (hl : bits.length = (pairs n).length) (C : Finset (Fin n)) :
    Covers (endpoints n bits) C ↔ (toGraph n bits).IsVertexCover ↑C := by
  classical
  let labels := C.image Fin.val
  have label_mem (v : Fin n) : v.val ∈ labels ↔ v ∈ C := by
    constructor
    · rintro hv
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hv
      exact Fin.ext he ▸ hu
    · exact Finset.mem_image_of_mem _
  let P (e : ℕ × ℕ) : Prop := e.1 ∈ labels ∨ e.2 ∈ labels
  have indexed : Covers (endpoints n bits) C ↔ ∀ e ∈ edgesOfBits n bits, P e := by
    have each (j : Fin (edgesOfBits n bits).length) :
        (endpoints n bits j false ∈ C ∨ endpoints n bits j true ∈ C) ↔
          P ((edgesOfBits n bits)[j.val]) := by
      rw [← label_mem (endpoints n bits j false), ← label_mem (endpoints n bits j true)]
      rfl
    constructor
    · intro h a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (each ⟨j, hj⟩).mp (h ⟨j, hj⟩)
    · intro h j
      exact (each j).mpr (h _ (List.getElem_mem _))
  rw [indexed]
  let test (e : ℕ × ℕ) (b : Bool) := decide (b = true → P e)
  have filtered : (∀ e ∈ edgesOfBits n bits, P e) ↔
      ((pairs n).zip bits).all (fun eb => test eb.1 eb.2) = true := by
    rw [List.all_eq_true]
    constructor
    · rintro h ⟨e, b⟩ hzip
      simp only [test, decide_eq_true_eq]
      rintro rfl
      exact h e (List.mem_filterMap.mpr ⟨(e, true), hzip, rfl⟩)
    · intro h e he
      obtain ⟨⟨a, b⟩, hab, ha⟩ := List.mem_filterMap.mp he
      cases b
      · cases ha
      · cases Option.some.inj ha
        exact (of_decide_eq_true (h _ hab)) rfl
  rw [filtered, KGVerify.all_zip_pairs hl test]
  simp only [test, decide_eq_true_eq]
  constructor
  · intro h u v huv
    obtain ⟨hne, ha⟩ := huv
    have hn : u.val ≠ v.val := fun he => hne (Fin.ext he)
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact (h u.val v.val hlt v.isLt ha).imp (label_mem u).mp (label_mem v).mp
    · have hs := (show (toGraph n bits).Adj u v from ⟨hne, ha⟩).symm
      exact ((h v.val u.val hlt u.isLt hs.2).imp (label_mem v).mp (label_mem u).mp).symm
  · intro h u v huv hv ha
    have hc := h (v := ⟨u, huv.trans hv⟩) (w := ⟨v, hv⟩)
      ⟨fun he => huv.ne (congrArg Fin.val he), ha⟩
    exact hc.imp (label_mem _).mpr (label_mem _).mpr

private theorem cover_size {n k : ℕ} {bits : Bits} (h : k ≤ n) :
    (∃ C : Finset (Fin n), C.card = k ∧ (toGraph n bits).IsVertexCover ↑C) ↔
    ∃ C : Finset (Fin n), C.card ≤ k ∧ (toGraph n bits).IsVertexCover ↑C := by
  constructor
  · rintro ⟨C, rfl, hC⟩
    exact ⟨C, le_rfl, hC⟩
  · rintro ⟨C, hC, hc⟩
    obtain ⟨D, hCD, _, hD⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ C) hC (by simpa using h)
    exact ⟨D, hD, hc.subset hCD⟩

private theorem range_codes {l : ℕ} {α : Type} (f : ℕ → List α) (g : Fin l → List α)
    (h : ∀ i, f i.val = g i) :
    (List.range l).flatMap f = (List.finRange l).flatMap g := by
  have he : (List.finRange l).map Fin.val = List.range l := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [← he, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => h i)

private theorem budgetField_prepared (u : Bits) (n k t : ℕ) (es : List (ℕ × ℕ)) :
    budgetField (delimit u ++ bitEncode (n, es, k, t)) = encodeNat k := by
  unfold budgetField
  rw [afterFrame_delimit]
  change firstFrame (afterFrame (afterFrame
    (delimit (bitEncode n) ++ (delimit (bitEncode es) ++
      (delimit (bitEncode k) ++ bitEncode t))))) = _
  simp

private theorem output_correct (n k : ℕ) (bits : Bits) (hk : k ≤ n) :
    output (delimit (List.replicate n true) ++ bitEncode
      (n, edgesOfBits n bits, k, k.choose 2)) = bitEncode (instanceOf (endpoints n bits) k) := by
  let es := edgesOfBits n bits
  let c := delimit (List.replicate n true) ++ bitEncode (n, es, k, k.choose 2)
  have first : firstFrame c = List.replicate n true := firstFrame_delimit _ _
  have second : afterFrame c = bitEncode (n, es, k, k.choose 2) := afterFrame_delimit _ _
  have edges : edgeField c = bitEncode es := by
    change firstFrame (afterFrame (afterFrame c)) = _
    rw [second]
    change firstFrame (afterFrame
      (delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)))) = _
    simp
  have budget := budgetField_prepared (List.replicate n true) n k (k.choose 2) es
  have count : (edgeMarks c).length = es.length := by
    unfold edgeMarks
    rw [edges]
    change (marks [true] ((es.map bitEncode).map delimit).flatten).length = _
    rw [marks_frames, List.flatten_replicate_singleton]
    simp
  have endpoint (i : Fin es.length) (b : Bool) :
      endpointNat c i.val b = (endpoints n bits i b).val := by
    have h := frameAt_decode (bitDecode_bitEncode es) (j := encodeNat i.val) (by simp)
    rw [← edges] at h
    have hf := decode_pair_fields h
    cases b
    · have hs := hf.1
      change some (decodeNat _) = _ at hs
      simpa [endpointNat, endpoints, es, Computability.decode_encodeNat] using Option.some.inj hs
    · have hs := hf.2
      change some (decodeNat _) = _ at hs
      simpa [endpointNat, endpoints, es, Computability.decode_encodeNat] using Option.some.inj hs
  have nonempty : (afterFrame c).isEmpty = false := by
    rw [second]
    change (delimit (bitEncode n) ++ bitEncode (es, k, k.choose 2)).isEmpty = false
    cases bitEncode n <;> rfl
  change output c = _
  change budgetField c = encodeNat k at budget
  simp only [output, encodeGadget, first, List.length_replicate, count, budget,
    Computability.decode_encodeNat, nonempty, Bool.false_eq_true, ite_false, Nat.not_lt.mpr hk]
  have data : packet 0 1 ++ packet 0 2 ++ packet 3 1 ++ spokes n 1 ++
        (List.range es.length).flatMap (fun i => armOutput c i false ++ armOutput c i true) =
      bitEncode ((arcs (endpoints n bits)).map fun a =>
        (vertexNumber a.1, vertexNumber a.2)) := by
    change _ = (((arcs (endpoints n bits)).map
      (fun a => (vertexNumber a.1, vertexNumber a.2))).map (bitEncode (α := ℕ × ℕ)) |>.map
        delimit).flatten
    simp only [List.map_map, ← List.flatMap_def, Function.comp_def, arcs,
      List.flatMap_append, List.flatMap_assoc]
    have spokeList (r : ℕ) :
        (List.finRange n).flatMap (fun u => packet (4 + u.val) r) = spokes n r :=
      (range_codes (fun u => packet (4 + u) r) (fun u => packet (4 + u.val) r)
        (fun _ => rfl)).symm
    have hh :
        packet 0 1 ++ packet 0 2 ++ packet 3 1 ++ spokes n 1 =
          (hubArcs n es.length).flatMap
            (fun a => packet (vertexNumber a.1) (vertexNumber a.2)) := by
      simp only [hubArcs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.flatMap_map, vertexNumber]
      simp [tag, spokeList, List.append_assoc]
    rw [hh]
    congr 1
    refine range_codes _ _ fun i => ?_
    have arm (b : Bool) :
        armOutput c i.val b = (armArcs (endpoints n bits) i b).flatMap
          (fun a => packet (vertexNumber a.1) (vertexNumber a.2)) := by
      simp only [armOutput, first, List.length_replicate, endpoint, armArcs, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, vertexNumber]
      simp [tag, spokeList, List.append_assoc]
    simp only [arm false, arm true, packet]
  rw [data]
  rfl

private theorem preserves (x : Bits) : vertexCoverDec x = dominatingSetChordalBipartiteDec
    (convert x) := by
  have hno : dominatingSetChordalBipartiteDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    have hc : convert x = [] := by simp [convert, cliqueToDensest, hx, output]
    rw [hc, hno]
    exact kgDec_of_decodeKG_eq_none hx
  | some z =>
    obtain ⟨k, n, bits⟩ := z
    obtain rfl := (decodeKG_eq_some_iff.mp hx).symm
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hl : bits.length = (pairs n).length
    · rw [and_iff_right hl]
      by_cases hk : k ≤ n
      · have hc : convert (encodeKG k n bits) = bitEncode (instanceOf (endpoints n bits) k) := by
          unfold convert
          simp only [unaryN_ok, cliqueToDensest, hx, ite_eq_left hl]
          exact output_correct n k bits hk
        rw [hc]
        simp only [dominatingSetChordalBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq,
          true_and, instance_wellFormed, instance_feasible]
        rw [cover_size hk]
        exact exists_congr fun C => and_congr_right fun _ =>
          (covers_iff_vertexCover hl C).symm
      · have hc : convert (encodeKG k n bits) = [] := by
          simp only [convert, cliqueToDensest, hx, ite_eq_left hl, unaryN_ok, output,
            firstFrame_delimit, List.length_replicate, budgetField_prepared,
            Computability.decode_encodeNat,
            ite_eq_left (Nat.lt_of_not_ge hk), ite_self]
        rw [hc, hno, Bool.false_eq_true, iff_false]
        rintro ⟨C, hc, _⟩
        have := Finset.card_le_univ C
        exact hk (by simpa [hc] using this)
    · have hc : convert (encodeKG k n bits) = [] := by
        simp [convert, cliqueToDensest, hx, hl, output]
      simp [hl, hc, hno]

/-- **SAT reduces to DOMINATING SET on chordal bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Müller and Brandstädt (1987). -/
public theorem satDec_polyManyOneRed_dominatingSetChordalBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetChordalBipartiteDec
    := by
  exact ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨convert, polyConvert, preserves⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalBipartite
