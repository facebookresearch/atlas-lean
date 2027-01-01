/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.ColorLogic
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.LocalGraphs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeDefs

/-!
# Allocating the vertices of a circuit

A block reserves forty labels. Its row, color, position, and tag determine its
address. Wire interiors are numbered above all base components. Reserving the
unused labels as isolated vertices avoids any need to decode a row number.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit

open Cslib.Complexity.Karp
open GraphColoring (GraphColoringInstance)

/-- The vertex or edge index, color, position, and constructor tag of a box, with zero in unused
color and position fields. -/
def Box.coords : Box → ℕ × ℕ × ℕ × ℕ
  | .tap v c i => (v, c, i, 0)
  | .first v => (v, 0, 0, 1)
  | .second v => (v, 0, 0, 2)
  | .truth v => (v, 0, 0, 3)
  | .test j c => (j, c, 0, 4)
  | .unit j c => (j, c, 0, 5)
  | .chain v c i => (v, c, i, 6)
  | .feed v c => (v, c, 0, 7)
  | .join v => (v, 0, 0, 8)
  | .force v => (v, 0, 0, 9)
  | .left j c => (j, c, 0, 10)
  | .right j c => (j, c, 0, 11)
  | .fix j c => (j, c, 0, 12)

/-- The size of one address range: `n + m` rows, three colors, `2 * m + 1` positions, thirteen
tags, and forty local labels per tag. -/
def span (n m : ℕ) := (n + m) * 3 * (2 * m + 1) * 13 * 40

/-- The address of local label `i` obtained by packing the box coordinates in mixed radix and
offsetting wire addresses by `span n m`. -/
def addr (n m : ℕ) (b : Box) (i : ℕ) :=
  let q := b.coords
  (if b.kind.wire then span n m else 0) +
    (((q.1 * 3 + q.2.1) * (2 * m + 1) + q.2.2.1) * 13 + q.2.2.2) * 40 + i

/-- The global vertex label. The first four vertices of a wire use the corresponding vertices of
its connected ports, and all other vertices use their own addresses. -/
def label (n m : ℕ) (e : Input) (b : Box) (i : ℕ) :=
  if b.kind.wire ∧ i < 4 then
    let p := b.port e (i / 2)
    addr n m p.1 (2 * p.2 + i % 2)
  else addr n m b i

/-- The edge list of a box with both endpoints of each local edge replaced by their global
labels. -/
def block (n m : ℕ) (e : Input) (b : Box) : Edges :=
  b.kind.edges.map (Prod.map (label n m e b) (label n m e b))

/-- The three-color instance on `2 * span n m` vertices with the edge lists of all boxes
concatenated in order. -/
def graph (n m : ℕ) (e : Input) : GraphColoringInstance :=
  (2 * span n m, (boxes n m).flatMap (block n m e), 3)

variable {n m : ℕ} {e : Input} {a b : Box} {i j : ℕ}

private theorem coords_bound (hb : b ∈ boxes n m) :
    b.coords.1 < n + m ∧ b.coords.2.1 < 3 ∧ b.coords.2.2.1 < 2 * m + 1 ∧
      b.coords.2.2.2 < 13 := by
  rw [mem_boxes] at hb
  cases b <;> simp [Box.coords, Box.InRange] at hb ⊢ <;> omega

private theorem coords_inj (h : a.coords = b.coords) : a = b := by
  cases a <;> cases b <;> simp [Box.coords] at h <;> grind

/-- `Nat.mul_add_lt_iff_of_lt` with zero remainder on the right. -/
private theorem row_lt {x y d r : ℕ} (h : x < y) (hr : r < d) : x * d + r < y * d :=
  (Nat.mul_add_lt_iff_of_lt hr (Nat.zero_lt_of_lt hr)).2 (Or.inl h)

private theorem addr_bound (hb : b ∈ boxes n m) (hi : i < 40) :
    addr n m b i < 2 * span n m ∧
      (b.kind.wire = false → addr n m b i < span n m) ∧
      (b.kind.wire = true → span n m ≤ addr n m b i) := by
  obtain ⟨hv, hc, ht, hk⟩ := coords_bound hb
  have h := row_lt (row_lt (row_lt (row_lt hv hc) ht) hk) hi
  unfold addr span
  dsimp only
  split <;> grind

private theorem addr_unique (ha : a ∈ boxes n m) (hb : b ∈ boxes n m)
    (hi : i < 40) (hj : j < 40)
    (h : addr n m a i = addr n m b j) : a = b ∧ i = j := by
  have hw : a.kind.wire = b.kind.wire := by
    have h₁ := addr_bound ha hi
    have h₂ := addr_bound hb hj
    cases hwa : a.kind.wire <;> cases hwb : b.kind.wire <;> grind
  obtain ⟨_, ca, ta, ka⟩ := coords_bound ha
  obtain ⟨_, cb, tb, kb⟩ := coords_bound hb
  simp only [addr, hw] at h
  have hrow : a.coords.1 * 3 + a.coords.2.1 = b.coords.1 * 3 + b.coords.2.1 := by
    rcases lt_trichotomy (a.coords.1 * 3 + a.coords.2.1) (b.coords.1 * 3 + b.coords.2.1)
      with lt | eq | gt
    · have := row_lt lt ta
      omega
    · exact eq
    · have := row_lt gt tb
      omega
  rw [hrow] at h
  exact ⟨coords_inj (by ext <;> omega), by omega⟩

private theorem label_port (e : Input) (b : Box) (i : ℕ) (hi : i < b.kind.ports)
    (k : ℕ) (hk : k < 2) :
    label n m e b (2 * i + k) = addr n m (b.port e i).1 (2 * (b.port e i).2 + k) := by
  have hd : (2 * i + k) / 2 = i := by omega
  have hr : (2 * i + k) % 2 = k := by omega
  by_cases hw : b.kind.wire = true
  · have hp : b.kind.ports = 2 := by cases b <;> simp_all [Box.kind, Kind.wire, Kind.ports]
    simp [label, hw, show 2 * i + k < 4 by omega, hd, hr]
  · have hp : b.port e i = (b, i) := by cases b <;> simp_all [Box.kind, Kind.wire, Box.port]
    simp [label, hw, hp]

/-- Each wire has exactly two ports. -/
theorem wire_ports {k : Kind} (h : k.wire) : k.ports = 2 := by
  cases k <;> simp_all [Kind.wire, Kind.ports]

private theorem ports_le (k : Kind) : k.ports ≤ 3 := by cases k <;> decide

private theorem plug {n m : ℕ} {e : Input} (he : Bounded n m e) (ha : a ∈ boxes n m)
    (hi : a.kind.wire ∧ i < 4) :
    (a.port e (i / 2)).1 ∈ boxes n m ∧ (a.port e (i / 2)).1.kind.wire = false ∧
    2 * (a.port e (i / 2)).2 + i % 2 < 2 * (a.port e (i / 2)).1.kind.ports ∧
    2 * (a.port e (i / 2)).2 + i % 2 < 40 := by
  obtain ⟨h, w, p⟩ := port_bound he ha (i := i / 2) (by rw [wire_ports hi.1]; omega)
  have := ports_le (a.port e (i / 2)).1.kind
  exact ⟨h, w, by omega, by omega⟩

/-- For bounded input and listed boxes, local indices below `40` with equal global labels either
name the same box and index or are both port vertices with exactly one box a wire. -/
theorem collision (he : Bounded n m e) (ha : a ∈ boxes n m) (hb : b ∈ boxes n m)
    (hi : i < 40) (hj : j < 40) (h : label n m e a i = label n m e b j) :
    a = b ∧ i = j ∨ a.kind.wire ≠ b.kind.wire ∧ i < 2 * a.kind.ports ∧
      j < 2 * b.kind.ports := by
  unfold label at h
  split_ifs at h with w v v
  · obtain ⟨p, _, _, r⟩ := plug he ha w
    obtain ⟨q, _, _, s⟩ := plug he hb v
    obtain ⟨l, u⟩ := addr_unique p q r s h
    have heq : a.port e (i / 2) = b.port e (j / 2) := Prod.ext l (by omega)
    obtain ⟨rfl, d⟩ := port_unique e ha hb w.1 v.1 (by omega) (by omega) heq
    exact Or.inl ⟨rfl, by omega⟩
  · obtain ⟨p, hw, ht, r⟩ := plug he ha w
    obtain ⟨rfl, rfl⟩ := addr_unique p hb r hj h
    exact Or.inr ⟨by simp [w.1, hw], by rw [wire_ports w.1]; omega, ht⟩
  · obtain ⟨q, hw, ht, r⟩ := plug he hb v
    obtain ⟨rfl, rfl⟩ := addr_unique q ha r hi h.symm
    exact Or.inr ⟨by simp [v.1, hw], ht, by rw [wire_ports v.1]; omega⟩
  · exact Or.inl (addr_unique ha hb hi hj h)

/-- For bounded input, the global labels of a listed box are injective on local indices below
`40`. -/
theorem label_inj (he : Bounded n m e) (hb : b ∈ boxes n m) (hi : i < 40) (hj : j < 40)
    (h : label n m e b i = label n m e b j) : i = j :=
  ((collision he hb hb hi hj h).resolve_right fun x => x.1 rfl).2

private theorem block_good (he : Bounded n m e) (hb : b ∈ boxes n m) :
    (block n m e b).Nodup ∧ ∀ p ∈ block n m e b, p.1 < p.2 ∧ p.2 < 2 * span n m := by
  obtain ⟨nd, good⟩ := b.kind.good
  constructor
  · apply nd.map_on
    intro p hp q hq h
    obtain ⟨lt, h₁, _⟩ := good p hp
    obtain ⟨lt', h₂, _⟩ := good q hq
    exact Prod.ext (label_inj he hb (lt.trans h₁) (lt'.trans h₂) (congrArg Prod.fst h))
      (label_inj he hb h₁ h₂ (congrArg Prod.snd h))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨lt, h₁, h₂⟩ := good q hq
    have hl : label n m e b q.2 = addr n m b q.2 := by
      simp [label, show ¬ (b.kind.wire ∧ q.2 < 4) from fun h => (h₂ h.1).not_gt h.2]
    rw [Prod.map_fst, Prod.map_snd, hl]
    refine ⟨?_, (addr_bound hb h₁).1⟩
    unfold label
    split
    · rename_i w
      obtain ⟨ha, hw, _, hi⟩ := plug he hb w
      exact lt_of_lt_of_le ((addr_bound ha hi).2.1 hw) ((addr_bound hb h₁).2.2 w.1)
    · exact Nat.add_lt_add_left lt _

/-- For bounded input, the constructed edge list has distinct endpoints in range on every edge,
with neither repeated nor reversed edges. -/
theorem graph_good (he : Bounded n m e) : GraphColoring.WellFormed (graph n m e) := by
  have sorted (p) (h : p ∈ (graph n m e).2.1) : p.1 < p.2 ∧ p.2 < 2 * span n m := by
    obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp h
    exact (block_good he hb).2 p hp
  constructor
  · apply List.nodup_flatMap.mpr
    refine ⟨fun b hb => (block_good he hb).1, ?_⟩
    apply List.Pairwise.imp_of_mem _ (boxes_nodup n m)
    intro a b ha hb hne
    apply List.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨r, hr, h⟩ := List.mem_map.mp hp
    obtain ⟨-, h₁, w₁⟩ := a.kind.good.2 r hr
    obtain ⟨-, h₂, w₂⟩ := b.kind.good.2 q hq
    obtain ⟨hw, hi, hj⟩ := (collision he ha hb h₁ h₂ (congrArg Prod.snd h)).resolve_left
      fun x => hne x.1
    cases hwa : a.kind.wire with
    | true => rw [wire_ports hwa] at hi; exact (w₁ hwa).not_gt hi
    | false =>
      have hwb : b.kind.wire = true := by grind
      rw [wire_ports hwb] at hj
      exact (w₂ hwb).not_gt hj
  · intro p hp
    obtain ⟨hlt, hb⟩ := sorted p hp
    exact ⟨hlt.trans hb, hb, hlt.ne, fun h => hlt.asymm (sorted _ h).1⟩

/-- `List.forall_mem_flatMap` and `List.forall_mem_map` for the labeled edge lists. -/
private theorem blocks_proper (n m : ℕ) (e : Input) (f : Paint) :
    ColProper f (graph n m e).2.1 ↔
      ∀ b ∈ boxes n m, ColProper (f ∘ label n m e b) b.kind.edges := by
  simp only [ColProper, graph, block, List.forall_mem_flatMap, List.forall_mem_map,
    Prod.map_fst, Prod.map_snd, Function.comp_apply]

private theorem assemble (n m : ℕ) (c : Box → Paint) :
    ∃ f : Paint, ∀ b ∈ boxes n m, ∀ i < 40, f (addr n m b i) = c b i := by
  let X := {p : Box × ℕ // p.1 ∈ boxes n m ∧ p.2 < 40}
  let loc : X → ℕ := fun p => addr n m p.val.1 p.val.2
  have hinj : Function.Injective loc := by
    intro x y h
    obtain ⟨a, b⟩ := addr_unique x.property.1 y.property.1 x.property.2 y.property.2 h
    exact Subtype.ext (Prod.ext a b)
  let colors : X → Color := fun p => c p.val.1 p.val.2
  exact ⟨Function.extend loc colors (fun _ => 0), fun b hb i hi =>
    hinj.extend_apply colors (fun _ => 0) ⟨(b, i), hb, hi⟩⟩

private theorem signal_label (n m : ℕ) (e : Input) (b : Box) (f : Paint) (i : ℕ)
    (hi : i < b.kind.ports) : signal (f ∘ label n m e b) i =
      signal (f ∘ addr n m (b.port e i).1) (b.port e i).2 := by
  unfold signal
  simp only [Function.comp_apply]
  rw [label_port e b i hi 1 (by decide)]
  have h := label_port (n := n) (m := m) e b i hi 0 (by decide)
  simp only [Nat.add_zero] at h
  rw [h]

/-- For bounded input, the constructed edge list admits a proper three-coloring exactly when the
circuit admits a satisfying signal assignment. -/
theorem proper_iff (he : Bounded n m e) :
    (∃ f, ColProper f (graph n m e).2.1) ↔ ∃ s, Satisfies n m e s := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun p => signal (f ∘ addr n m p.1) p.2, fun b hb => ?_⟩
    exact (b.kind.congr (signal_label n m e b f)).mp
      (b.kind.sound _ ((blocks_proper n m e f).mp hf b hb))
  rintro ⟨s, hs⟩
  have bases (b : Box) : ∃ g : Paint, b ∈ boxes n m → b.kind.wire = false →
      ColProper g b.kind.edges ∧ ∀ j < b.kind.ports, signal g j = s (b, j) := by
    by_cases h : b ∈ boxes n m ∧ b.kind.wire = false
    · have hp : b.port e = fun i => (b, i) := by
        have := h.2
        funext i
        cases b <;> simp_all [Box.kind, Kind.wire, Box.port]
      have h₀ := hs b h.1
      rw [hp] at h₀
      obtain ⟨g, hg⟩ := b.kind.base h.2 _ h₀
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨fun _ => 0, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose c hc using bases
  obtain ⟨f, hf⟩ := assemble n m c
  have ok (b : Box) (hb : b ∈ boxes n m) : b.kind.Accepts (signal (f ∘ label n m e b)) := by
    refine (b.kind.congr ?_).mpr (hs b hb)
    intro j hj
    rw [signal_label n m e b f j hj]
    obtain ⟨ha, hw, hlt⟩ := port_bound he hb hj
    have := ports_le (b.port e j).1.kind
    change _ = s (b.port e j)
    rw [← (hc _ ha hw).2 _ hlt]
    unfold signal
    simp only [Function.comp_apply]
    rw [hf _ ha _ (by omega), hf _ ha _ (by omega)]
  have extend (b : Box) : ∃ g : Paint, b ∈ boxes n m → ColProper g b.kind.edges ∧
      (b.kind.wire = false → g = c b) ∧
      (b.kind.wire = true → ∀ i < 4, g i = f (label n m e b i)) := by
    by_cases hb : b ∈ boxes n m
    · cases hw : b.kind.wire with
      | false => exact ⟨c b, fun _ => ⟨(hc b hb hw).1, fun _ => rfl, by simp⟩⟩
      | true =>
        obtain ⟨g, hg, ht⟩ := b.kind.extend hw _ (ok b hb)
        exact ⟨g, fun _ => ⟨hg, by simp, fun _ => ht⟩⟩
    · exact ⟨fun _ => 0, fun h => (hb h).elim⟩
  choose d hd using extend
  obtain ⟨g, hg⟩ := assemble n m d
  refine ⟨g, (blocks_proper n m e g).mpr fun b hb => ?_⟩
  have matchLabel (i) (hi : i < 40) : g (label n m e b i) = d b i := by
    by_cases w : b.kind.wire ∧ i < 4
    · rw [(hd _ hb).2.2 w.1 _ w.2]
      obtain ⟨ha, hw, _, hj⟩ := plug he hb w
      simp only [label, w.1, w.2, true_and, ↓reduceIte]
      rw [hg _ ha _ hj, (hd _ ha).2.1 hw, hf _ ha _ hj]
    · simpa only [label, w, ite_false] using hg b hb i hi
  intro p hp
  obtain ⟨lt, h, _⟩ := b.kind.good.2 p hp
  simp only [Function.comp_apply, matchLabel _ (lt.trans h), matchLabel _ h]
  exact (hd b hb).1 p hp

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit
