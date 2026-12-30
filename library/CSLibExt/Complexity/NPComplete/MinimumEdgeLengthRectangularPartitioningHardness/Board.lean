/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Wires

/-!
# Unit links transmit contact bits

The two bends on the way out of a small core each invert the bit. Thus only the core
constraints and agreement across an ordinary grid edge remain. A missing link carries zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid

open Core

/-- A bit on each side of an occupied site. The bits obey the local rule, agree on every
unit link, and are false where a positive or negative link is missing. -/
public structure Net.Flow (G : Net) (f : Cell → Ports) : Prop where
  /-- Rule at each occupied site. -/
  rule : ∀ p ∈ G.sites, allowed (if G.large p then 4 else 3) (f p)
  /-- An active output has a successor. -/
  out : ∀ p ∈ G.sites, ∀ v, f p v true → step p v ∈ G.sites
  /-- An active input has a predecessor. -/
  input : ∀ q ∈ G.sites, ∀ v, f q v false → ∃ p ∈ G.sites, step p v = q
  /-- Both ends of a unit link carry the same bit. -/
  agree : ∀ p ∈ G.sites, ∀ v, step p v ∈ G.sites → f p v true = f (step p v) v false

variable {G : Net} {p q : Cell} {a b : Tag} {v : Bool} {K : Finset Edge}

private theorem core_live (hp : p ∈ G.sites) : G.Live p none := ⟨hp, by simp⟩

private theorem bend_live (hp : p ∈ G.sites) (hv : step p v ∈ G.sites)
    (hx : G.large p = false) (s : Bool) : G.Live p (some (v, s)) := by
  refine ⟨hp, fun w c h => ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨hx, hv⟩

private theorem last_live (hp : p ∈ G.sites) (hv : step p v ∈ G.sites) :
    G.Live p (lastTag (G.large p) v) := by
  cases hx : G.large p
  · exact bend_live hp hv hx true
  · exact core_live hp

private theorem exit_wire (G : Net) (p : Cell) (v : Bool) :
    G.Wire p (lastTag (G.large p) v) (step p v) none v := .inr (.inr ⟨rfl, rfl, rfl⟩)

private theorem turn_wire (G : Net) (p : Cell) (v : Bool) :
    G.Wire p (some (v, false)) p (some (v, true)) (!v) := .inr (.inl ⟨rfl, by simp, by simp⟩)

private theorem enter_wire (G : Net) (p : Cell) (v : Bool) :
    G.Wire p none p (some (v, false)) v := .inl ⟨rfl, rfl, rfl⟩

private theorem core_rule (G : Net) (p : Cell) (s : Ports) :
    (G.tile p none).rule s ↔ allowed (if G.large p then 4 else 3) s := by
  cases h : G.large p <;> simp [Tile.rule, Net.tile, h]

private theorem bend_zero (hg : G.Spaced) (hk : K ⊆ adj (board G.tiles)) {d : Bool}
    (ha : G.Live p (some (v, d))) (s : Bool) :
    (G.tile p (some (v, d))).bits K (if s == d then !v else v) s = false := by
  rw [← Bool.not_eq_true, Tile.bits_iff]
  intro h
  obtain ⟨q, b, _, hw⟩ := hg.bridge ha (hk h)
  have hx := (ha.2 _ _ rfl).1
  cases v <;> cases d <;> cases s <;> simp [Net.Wire, lastTag, hx] at hw

private theorem transmit (hg : G.Spaced) (hk : K ⊆ adj (board G.tiles))
    (hr : ∀ t ∈ G.tiles, t.rule (t.bits K)) (hp : p ∈ G.sites) (hv : step p v ∈ G.sites) :
    (G.tile p none).bits K v true = (G.tile (step p v) none).bits K v false := by
  have link {p q : Cell} {a b : Tag} {w : Bool} (hb : G.Live q b)
      (hw : G.Wire p a q b w) : (G.tile p a).bits K w true = (G.tile q b).bits K w false := by
    unfold Tile.bits
    rw [hw.faces hb]
  apply Eq.trans _ (link (core_live hv) (exit_wire G p v))
  cases hx : G.large p
  case true => rfl
  have h₁ := bend_live hp hv hx false
  have h₂ := bend_live hp hv hx true
  rw [link h₁ (enter_wire G p v)]
  change _ = (G.tile p (some (v, true))).bits K v true
  have ht := link h₂ (turn_wire G p v)
  have hw₁ : weight ((G.tile p (some (v, false))).bits K) = 1 := hr _ h₁.mem
  have hw₂ : weight ((G.tile p (some (v, true))).bits K) = 1 := hr _ h₂.mem
  have a := bend_zero hg hk h₁ false
  have b := bend_zero hg hk h₁ true
  have c := bend_zero hg hk h₂ false
  have d := bend_zero hg hk h₂ true
  rw [Bool.eq_iff_iff, ← Bool.toNat_eq_one, ← Bool.toNat_eq_one]
  cases v <;> simp only [Bool.not_false, Bool.not_true, beq_iff_eq, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte] at a b c d ht <;>
    simp only [weight, a, b, c, d, ht, Bool.toNat_false] at hw₁ hw₂ <;> omega

private theorem read_flow (hg : G.Spaced) (hk : K ⊆ adj (board G.tiles))
    (hr : ∀ t ∈ G.tiles, t.rule (t.bits K)) : G.Flow (fun p => (G.tile p none).bits K) := by
  refine ⟨fun p hp => (core_rule _ _ _).mp (hr _ (core_live hp).mem), ?_, ?_,
    fun _ hp _ hv => transmit hg hk hr hp hv⟩
  · intro p hp v h
    obtain ⟨q, a, ha, hw⟩ := hg.bridge (core_live hp) (hk (Tile.bits_iff.mp h))
    change G.Wire p none q a v at hw
    rcases hw with ⟨rfl, _, rfl⟩ | ⟨_, he, _⟩ | ⟨rfl, _, _⟩
    · exact (ha.2 _ _ rfl).2
    · cases he
    · exact ha.1
  · intro q hq v h
    obtain ⟨p, a, ha, hw⟩ := hg.bridge (core_live hq) (hk (Tile.bits_iff.mp h))
    change G.Wire p a q none v at hw
    rcases hw with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨he, _, _⟩
    · cases he
    · cases he
    · exact ⟨_, ha.1, he⟩

private def send (f : Cell → Ports) (p : Cell) : Tag → Ports
  | none => f p
  | some (v, d) => fun w s => if s == d then w == v && f p v true else w != v && !f p v true

variable {f : Cell → Ports}

private theorem send_rule (hf : G.Flow f) (ha : G.Live p a) :
    (G.tile p a).rule (send f p a) := by
  rcases a with _ | ⟨v, b⟩
  · exact (core_rule G p _).mpr (hf.rule _ ha.1)
  change weight (send f p (some (v, b))) = 1
  cases h : f p v true <;> cases v <;> cases b <;> simp [weight, send, h]

private theorem send_agree (hf : G.Flow f) (ha : G.Live p a) (hb : G.Live q b)
    (hw : G.Wire p a q b v) : send f p a v true = send f q b v false := by
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [send]
  · simp [send]
  · have he := hf.agree _ ha.1 v hb.1
    cases hx : G.large p <;> simp [lastTag, send, he]

private theorem send_adj (hf : G.Flow f) (ha : G.Live p a) {s : Bool}
    (h : send f p a v s) : (G.tile p a).face v s ∈ adj (board G.tiles) := by
  have input {p q : Cell} {a b : Tag} {w : Bool} (ha : G.Live p a) (hb : G.Live q b)
      (hw : G.Wire p a q b w) : (G.tile q b).face w false ∈ adj (board G.tiles) := by
    rw [← hw.faces hb]
    exact hw.adj ha hb
  rcases a with _ | ⟨w, d⟩
  · cases s
    · obtain ⟨u, hu, rfl⟩ := hf.input p ha.1 v h
      exact input (last_live hu ha.1) ha (exit_wire G u v)
    · have hv := hf.out _ ha.1 v h
      cases hx : G.large p
      · exact (enter_wire G p v).adj ha (bend_live ha.1 hv hx _)
      · have h' := (exit_wire G p v).adj (last_live ha.1 hv) (core_live hv)
        simpa only [lastTag, hx, ↓reduceIte] using h'
  · obtain ⟨hx, hw⟩ := ha.2 _ _ rfl
    have h₁ := bend_live ha.1 hw hx false
    have h₂ := bend_live ha.1 hw hx true
    have he := (exit_wire G p w).adj (last_live ha.1 hw) (core_live hw)
    rw [lastTag, ite_eq_right (by simp [hx])] at he
    have a₁ := input (core_live ha.1) h₁ (enter_wire G p w)
    have a₂ := (turn_wire G p w).adj h₁ h₂
    cases d <;> cases s <;> cases w <;> cases v <;> simp [send] at h <;> first
      | exact he
      | exact a₁
      | exact a₂

private theorem encode (hg : G.Spaced) (hf : G.Flow f) :
    ∃ K ⊆ adj (board G.tiles), ∀ p a, G.Live p a → (G.tile p a).bits K = send f p a := by
  classical
  let K := (adj (board G.tiles)).filter fun e =>
    ∃ p a, G.Live p a ∧ (G.tile p a).face e.2 true = e ∧ send f p a e.2 true
  have inside {p a} (ha : G.Live p a) (v : Bool) :
      ((G.tile p a).face v true).1 ∈ (G.tile p a).region := by
    have lay := hg.layout
    obtain ⟨he, hi, _⟩ := Layout.face_spec (lay.size _ ha.mem) (lay.pad _ ha.mem) v true
    change ((G.tile p a).face v true).1 = _ at he
    rw [he]
    exact Tile.add_mem_region.mpr hi
  have out {p a} (ha : G.Live p a) (v : Bool) :
      (G.tile p a).face v true ∈ K ↔ send f p a v true := by
    constructor
    · intro h
      obtain ⟨_, q, b, hb, he, hs⟩ := Finset.mem_filter.mp h
      change (G.tile q b).face v true = (G.tile p a).face v true at he
      have hu := inside hb v
      rw [he] at hu
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg.unique ha hb (inside ha v) hu)
      exact hs
    · intro h
      exact Finset.mem_filter.mpr ⟨send_adj hf ha h, p, a, ha, rfl, h⟩
  refine ⟨K, Finset.filter_subset _ _, fun p a ha => ?_⟩
  funext v s
  rw [Bool.eq_iff_iff, Tile.bits_iff]
  cases s
  case true => exact out ha v
  by_cases hx : (G.tile p a).face v false ∈ adj (board G.tiles)
  · obtain ⟨q, b, hb, hw⟩ := hg.bridge ha hx
    change G.Wire q b p a v at hw
    rw [← hw.faces ha, out hb, send_agree hf hb ha hw]
  · exact iff_of_false (fun h => hx (Finset.mem_filter.mp h).1) (fun h => hx (send_adj hf ha h))

/-- For any duplicate-free enumeration of the skew board of a spaced net, a partition
within the cut budget exists exactly when a flow matches the bits on the unit links. -/
public theorem Net.Spaced.feasible (hg : G.Spaced) {P : List Cell} (hp : P.toFinset = board G.tiles)
    (hn : P.Nodup) : MinimumEdgeLengthRectangularPartitioningFeasible (P, budget G.tiles) ↔
      ∃ f, G.Flow f := by
  rw [hg.layout.feasible hp hn]
  constructor
  · rintro ⟨K, hk, hr⟩
    exact ⟨_, read_flow hg hk hr⟩
  · rintro ⟨f, hf⟩
    obtain ⟨K, hk, he⟩ := encode hg hf
    refine ⟨K, hk, fun t ht => ?_⟩
    obtain ⟨p, a, ha, rfl⟩ := Net.mem_tiles.mp ht
    rw [he p a ha]
    exact send_rule hf ha

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid
