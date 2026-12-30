/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.BundleGraph

/-!
# Restoring the sectors of each switch

There is one marker at each switch and no passage or disk can
occupy its square. Replace each marker by the source sectors of
that switch and recover the full chart of the incidence cables.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Lanes Positions Schedule Incidence Arm Tiles

variable {m k : ℕ} {b : List Bool}

/-- All cables of an array as a single function. -/
noncomputable def network (m k : ℕ) (b : List Bool) : Line m k b → Cable := route

private noncomputable def tails (m k : ℕ) (b : List Bool) :=
  ∑ e : Line m k b, (↑(tailStamps (route e)) : Multiset Stamp)

private noncomputable def source (e : Line m k b) : Stamp :=
  ⟨(route e).start, .first (route e).src⟩

/-- Apply `Multiset.sum_map_singleton` to the stamps indexed by a finite type. -/
private theorem singles {α : Type} [Fintype α] (f : α → Stamp) :
    (∑ i, ({f i} : Multiset Stamp)) = Finset.univ.val.map f := by
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map f), Multiset.map_map]
  rfl

private theorem city_eq (m k : ℕ) (b : List Bool) :
    city m k b = (Finset.univ : Finset (Index m k)).val.map mark + tails m k b := by
  rw [city_count, singles]
  rfl

private theorem chart_eq (m k : ℕ) (b : List Bool) :
    chart (network m k b) =
      (Finset.univ : Finset (Line m k b)).val.map source + tails m k b := by
  rw [chart, ← singles, tails, ← Finset.sum_add_distrib]
  rfl

private theorem mark_mem (b : List Bool) (x : Index m k) : mark x ∈ city m k b := by
  rw [city_eq, Multiset.mem_add, Multiset.mem_map]
  exact Or.inl ⟨x, Finset.mem_univ _, rfl⟩

private theorem mark_inj (b : List Bool) {x y : Index m k}
    (h : (mark x).pose.addr = (mark y).pose.addr) : x = y := by
  have hn := (city_ok m k b).distinct
  rw [city_eq, Multiset.nodup_add] at hn
  have he := (city_ok m k b).agree _ (mark_mem b x) _ (mark_mem b y) h
  have ht : (mark x).pose.spin = (mark y).pose.spin := congrArg Prod.snd he
  have hp : (mark x).pose = (mark y).pose := by
    exact congrArg₂ Pose.mk h ht
  have eq : mark x = mark y := congrArg (fun p : Pose => (⟨p, .first (.five 0)⟩ : Stamp)) hp
  exact Multiset.inj_on_of_nodup_map hn.1 x (Finset.mem_univ _) y (Finset.mem_univ _) eq

private theorem source_pose (e : Line m k b) :
    (source e).pose = (mark (position e)).pose := by
  cases e with
  | clause x => exact (live_source x).1
  | _ => rfl

private theorem sector_shape (e : Line m k b) :
    (source e).part.shape = if active b (position e) then Shape.s5 else Shape.s4 := by
  change (route e).src.shape = _
  cases e with
  | clause x => rw [(live_source x).2, position, x.property]; rfl
  | innerOut x | outerOut x | outerIn x | innerIn x =>
    simp only [position, route, ring, transport, binary]
    by_cases ha : active b x = true <;> simp [branch, ha, Source.shape]

private theorem sector_unique {e f : Line m k b} (he : position e = position f)
    (h : (route e).src = (route f).src) : e = f := by
  rcases e with x | x | ⟨x, hx⟩ | x | x <;>
    rcases f with y | y | ⟨y, hy⟩ | y | y <;> change x = y at he <;> subst y <;> try rfl
  all_goals
    try simp only [fun z => (live_source (b := b) (m := m) (k := k) z).2] at h
    simp only [route, ring, transport, binary] at h
    cases h' : active b x <;> rw [h'] at h <;> contradiction

private theorem sources_ok (m k : ℕ) (b : List Bool) :
    Compatible ((Finset.univ : Finset (Line m k b)).val.map source) := by
  have inj {e f : Line m k b} (h : (source e).pose.addr = (source f).pose.addr) :
      position e = position f :=
    mark_inj b (by rwa [source_pose, source_pose] at h)
  refine ⟨Finset.univ.nodup.map ?_, ?_⟩
  · intro e f h
    exact sector_unique (inj (by rw [h])) (Share.first.inj (congrArg Stamp.part h))
  · intro a ha d hd h
    obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨f, _, rfl⟩ := Multiset.mem_map.mp hd
    rw [Stamp.glyph, Stamp.glyph, sector_shape, sector_shape, source_pose, source_pose, inj h]

private theorem tail_mem {a : Stamp} (h : a ∈ tails m k b) : a ∈ city m k b := by
  rw [city_eq]
  exact Multiset.mem_add.mpr (Or.inr h)

private theorem tail_shape {a : Stamp} (h : a ∈ tails m k b) : a.part.shape ≠ .s5 := by
  obtain ⟨e, _, he⟩ := Multiset.mem_sum.mp h
  rcases List.mem_append.mp (Multiset.mem_coe.mp he) with ha | ha
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    change r.part.shape ≠ _
    cases r.part <;> simp [Pass.shape]
  · obtain rfl := List.mem_singleton.mp ha
    change (route e).dst.shape ≠ _
    cases (route e).dst <;> simp [Sink.shape]

private theorem different {a d : Stamp}
    (ha : a ∈ (Finset.univ : Finset (Line m k b)).val.map source)
    (hd : d ∈ tails m k b) : a.pose.addr ≠ d.pose.addr := by
  obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp ha
  rw [source_pose]
  intro he
  have hg := (city_ok m k b).agree _ (tail_mem hd) _ (mark_mem b (position e)) he.symm
  exact tail_shape hd (congrArg Prod.fst hg)

private theorem compatible (m k : ℕ) (b : List Bool) :
    Compatible (chart (network m k b)) := by
  have hs := sources_ok m k b
  have hc := city_ok m k b
  have hn := hc.distinct
  rw [city_eq, Multiset.nodup_add] at hn
  rw [chart_eq]
  refine ⟨Multiset.nodup_add.mpr ⟨hs.distinct, hn.2.1, Multiset.disjoint_left.mpr
    (fun {_} h h' => different h h' rfl)⟩, ?_⟩
  intro a ha d hd e
  rcases Multiset.mem_add.mp ha with ha | ha <;> rcases Multiset.mem_add.mp hd with hd | hd
  · exact hs.agree _ ha _ hd e
  · exact (different ha hd e).elim
  · exact (different hd ha e.symm).elim
  · exact hc.agree _ (tail_mem ha) _ (tail_mem hd) e

/-- All translated shares stay within the district bounds. -/
theorem chart_district {a : Stamp} (ha : a ∈ chart (network m k b)) : district m k a := by
  rw [chart_eq, Multiset.mem_add] at ha
  rcases ha with ha | ha
  · obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp ha
    have h := city_district (mark_mem b (position e))
    unfold district
    rw [source_pose]
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hz => ?_⟩
    have hb := (h.2.2.2.2 hz).2.1
    contradiction
  · exact city_district (tail_mem ha)

/-- The incidence system and all its cables give a compatible weave
for every rectangular array. -/
theorem weave (m k : ℕ) (b : List Bool) : Weave (diagram m k b) (network m k b) :=
  ⟨compatible m k b, route_fits, route_front, route_rear, fun _ => rfl⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
