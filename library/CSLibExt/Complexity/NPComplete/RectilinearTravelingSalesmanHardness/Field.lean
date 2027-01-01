/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Network

/-!
# Enumerating the tiles of a network

An arm is identified by its position and direction at the signal end of the
connection. The lists of gates and signals can be emitted independently in any
order. If cells are distinct, matching the sets of arm addresses gives a
bijection without any search for paths by the encoder.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv BitstringEncoding

@[expose] public section

/-- Cell and direction at a signal. -/
abbrev Pin := Cell × Fin 4

/-- The address of a tile arm at the signal end. At a gate, cross the
seam and turn around to find it. -/
def Tile.pin (t : Tile) (signal : Bool) (i : t.shape.Arm) : Pin :=
  let d := t.shape.face t.rot i
  if signal then (t.cell, d) else (t.read i, d + 2)

/-- The addresses occupied by a list of tiles, all signals or all gates. -/
def pins (ts : List Tile) (signal : Bool) : Set Pin :=
  {k | ∃ t ∈ ts, ∃ i, t.pin signal i = k}

/-- Enumerate the five connections per arm if a gate, the five pairs of
spokes per arm if a signal. Place each point in the given cell. -/
def Tile.points (t : Tile) (signal : Bool) : List Diamond :=
  (List.finRange t.shape.arity).flatMap fun i => (List.finRange 5).flatMap fun j =>
    let put (z : Route) := z.points.map (place t.cell t.rot)
    if signal then put (t.shape.spoke (i, j) true) ++ put (t.shape.spoke (i, j) false)
    else put (t.shape.bridge (i, j))

/-- Emit constraints followed by signals. -/
def field (g s : List Tile) : List Diamond :=
  g.flatMap (·.points false) ++ s.flatMap (·.points true)

end

namespace Field

private theorem injective {l : List Tile} (h : (l.map Tile.cell).Nodup) :
    Function.Injective fun i => (l.get i).cell := by
  intro i j he
  have he' := (List.nodup_iff_injective_getElem.mp h)
    (a₁ := (⟨i.val, by simp⟩ : Fin (l.map Tile.cell).length))
    (a₂ := ⟨j.val, by simp⟩) (by simpa using he)
  exact Fin.ext (congrArg (Fin.val (n := (l.map Tile.cell).length)) he')

private def addr (l : List Tile) (b : Bool) (i : Ports l.get) : Pin :=
  (l.get i.1).pin b i.2

private theorem addr_inj {l : List Tile} (h : (l.map Tile.cell).Nodup) (b : Bool) :
    Function.Injective (addr l b) := by
  rintro ⟨i, a⟩ ⟨j, d⟩ he
  have hd : (l.get i).shape.face (l.get i).rot a = (l.get j).shape.face (l.get j).rot d := by
    have := congrArg Prod.snd he
    cases b <;> simpa [addr, Tile.pin] using this
  have hc : (l.get i).cell = (l.get j).cell := by
    have := congrArg Prod.fst he
    cases b
    · change (l.get i).read a = (l.get j).read d at this
      unfold Tile.read at this
      rw [hd] at this
      exact add_right_cancel this
    · exact this
  obtain rfl := injective h hc
  have aux (m : Shape) : ∀ (r : Fin 4) (u v : m.Arm), m.face r u = m.face r v → u = v := by
    cases m <;> decide +kernel
  rw [aux _ _ _ _ hd]

private theorem addr_range (l : List Tile) (b : Bool) : Set.range (addr l b) = pins l b := by
  ext k
  constructor
  · rintro ⟨⟨i, a⟩, rfl⟩
    exact ⟨_, l.get_mem i, a, rfl⟩
  · rintro ⟨t, ht, a, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨⟨i, a⟩, rfl⟩

private theorem pair {g s : List Tile} (hg : (g.map Tile.cell).Nodup)
    (hs : (s.map Tile.cell).Nodup) (hp : pins g false = pins s true) :
    ∃ e : Ports s.get ≃ Ports g.get, ∀ i, addr g false (e i) = addr s true i := by
  rw [← addr_range, ← addr_range] at hp
  have hex (i) : ∃ j, addr g false j = addr s true i := by
    change addr s true i ∈ Set.range (addr g false)
    rw [hp]
    exact Set.mem_range_self _
  choose f hf using hex
  have hi : Function.Injective f := by
    intro i j he
    apply addr_inj hs true
    rw [← hf, ← hf, he]
  have hu : Function.Surjective f := by
    intro j
    have : addr g false j ∈ Set.range (addr s true) := by rw [← hp]; exact Set.mem_range_self _
    obtain ⟨i, he⟩ := this
    exact ⟨i, addr_inj hg false ((hf i).trans he)⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hu⟩, hf⟩

variable {l : List Tile} {A : Type*} [Fintype A]

private theorem total (p : Panels (Fin l.length) A) (hp : p.tile = l.get) (b : Bool) :
    (l.flatMap (·.points b)).length =
      ∑ i : A × Fin 5, if b then (p.piece i (some true)).size + (p.piece i (some false)).size
      else (p.piece i none).size := by
  rw [List.length_flatMap, ← Fin.sum_univ_fun_getElem, Fintype.sum_prod_type,
    ← Equiv.sum_comp p.label, Fintype.sum_sigma]
  have count {n : ℕ} (f : Fin n → List Diamond) :
      ((List.finRange n).flatMap f).length = ∑ i, (f i).length := by
    rw [List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  change ((l.get i).points b).length = _
  rw [← hp, Tile.points, count]
  apply Finset.sum_congr rfl
  intro j _
  rw [count]
  apply Finset.sum_congr rfl
  intro k _
  have he : (p.label ⟨i, j⟩, k) = p.slot i (j, k) := rfl
  rw [he, Panels.bridge_slot, Panels.spoke_slot, Panels.spoke_slot]
  cases b <;> simp [Piece.size]

omit [Fintype A] in
private theorem member (p : Panels (Fin l.length) A) (hp : p.tile = l.get)
    (x : A × Fin 5) (d : Option Bool) (y : Diamond) (hy : y ∈ (p.piece x d).path.points) :
    place (p.piece x d).cell (p.piece x d).rot y ∈ l.flatMap (·.points d.isSome) := by
  obtain ⟨i, ⟨j, k⟩, rfl⟩ := p.slot_surj x
  have hi : p.tile i ∈ l := hp.symm ▸ l.get_mem i
  refine List.mem_flatMap.mpr ⟨_, hi, ?_⟩
  unfold Tile.points
  refine List.mem_flatMap.mpr ⟨_, List.mem_finRange j, List.mem_flatMap.mpr
    ⟨_, List.mem_finRange k, ?_⟩⟩
  cases d with
  | none =>
    rw [Panels.bridge_slot] at hy ⊢
    exact List.mem_map_of_mem hy
  | some b =>
    rw [Panels.spoke_slot] at hy ⊢
    cases b
    · exact List.mem_append_right _ (List.mem_map_of_mem hy)
    · exact List.mem_append_left _ (List.mem_map_of_mem hy)

/-- Let a nonempty list of gates and a list of signals occupy distinct cells
and have matching sets of arm addresses. Assume the inputs are connected and
each signal meets at most one nonbinary gate arm, as in `Linked`. The tile
enumeration then encodes a yes-instance exactly when all gates can be
satisfied. This applies `Facing.accepts_iff` after pairing the addresses. -/
public theorem tour_iff (g s : List Tile) (hne : g ≠ [])
    (hd : ((g ++ s).map Tile.cell).Nodup) (hp : pins g false = pins s true)
    (hk : Linked g.get) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud (field g s))) = true ↔
      ∃ v, ∀ t ∈ g, Tile.accepts t v := by
  rw [List.map_append, List.nodup_append] at hd
  obtain ⟨e, he⟩ := pair hd.1 hd.2.1 hp
  let G : Panels (Fin g.length) (Ports g.get) := ⟨g.get, injective hd.1, Equiv.refl _⟩
  let S : Panels (Fin s.length) (Ports g.get) := ⟨s.get, injective hd.2.1, e⟩
  have hf : Facing G S := by
    constructor
    · intro i j
      exact hd.2.2 _ (List.mem_map_of_mem (g.get_mem i.1))
        _ (List.mem_map_of_mem (s.get_mem (e.symm j).1))
    · intro i
      have eq := (he (e.symm i)).symm
      rw [e.apply_symm_apply] at eq
      exact Prod.mk.inj eq
  have : Nonempty (Ports g.get) :=
    ⟨⟨⟨0, List.length_pos_iff.mpr hne⟩, 0⟩⟩
  have hl : (field g s).length = ∑ i, (Facing.parts G S i).size := by
    rw [field, List.length_append, total G rfl, total S rfl, ← Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type (fun i => (Facing.parts G S i).size)]
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, Facing.parts]
    rfl
  rw [hf.accepts_iff hk _ hl]
  · refine exists_congr fun v => ⟨fun hv t ht => ?_, fun hv i => hv _ (g.get_mem i)⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    exact hv i
  · rintro ⟨x, _ | b⟩ y hy
    · exact List.mem_append_left _ (member G rfl x none y hy)
    · exact List.mem_append_right _ (member S rfl x (some b) y hy)

end Field

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
