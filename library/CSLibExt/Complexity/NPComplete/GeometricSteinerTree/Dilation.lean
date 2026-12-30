/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Board
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanDefs

/-! # Separating the junctions in a lattice diagram -/

@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal
open RectilinearTravelingSalesman (rectilinearDist)

namespace Board

variable {C H : Type} [DecidableEq C]

/-- The point `p` multiplied by three. -/
def trip (p : Pt) : Pt := (3*p.1, 3*p.2)

/-- The four unit neighbours of `p`. -/
def cross (p : Pt) : Finset Pt :=
  {p + (1, 0), p - (1, 0), p + (0, 1), p - (0, 1)}

/-- The point `p` and its four unit neighbours. -/
def plus (p : Pt) := insert p (cross p)

/-- The `L₁` distance `RectilinearTravelingSalesman.rectilinearDist` between two points. -/
abbrev gap (p q : Pt) : ℕ := rectilinearDist p q

/-- The points of `cross u` are the unit neighbours of `u`. -/
theorem mem_cross {u v : Pt} : v ∈ cross u ↔ UnitAdj u v := by
  refine ⟨?_, mem_gridNbrs_of_unitAdj⟩
  intro h
  simp only [cross, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [UnitAdj]

/-- Two points are unit neighbours iff their `gap` is one. -/
theorem unit_iff_gap {u v : Pt} : UnitAdj u v ↔ gap u v = 1 := by
  rw [← mem_cross]
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  simp only [cross, Finset.mem_insert, Finset.mem_singleton, Prod.mk_add_mk, Prod.mk_sub_mk,
    Prod.mk.injEq, rectilinearDist]
  omega

private theorem mem_plus {u v : Pt} : v ∈ plus u ↔ gap u v ≤ 1 := by
  rw [plus, Finset.mem_insert, mem_cross, unit_iff_gap]
  simp only [Prod.ext_iff, rectilinearDist]
  omega

/-- The conditions for regions `f` and junction points `pos` to draw `b` before scaling by three. -/
structure Plan (b : Board C H) (f : C → Finset Pt) (pos : H → Pt) : Prop where
  nonempty : ∀ c ∈ b.all, (f c).Nonempty
  connected : ∀ c ∈ b.all, Floods (f c)
  separate : ∀ c ∈ b.all, ∀ d ∈ b.all, ∀ p ∈ f c, ∀ q ∈ f d, gap p q ≤ 1 → c = d
  vacant : ∀ h ∈ b.holes, pos h ∉ b.Pts f
  inputs : ∀ h ∈ b.holes, Adjacent f (b.parent h) (pos h)
  outputs : ∀ h ∈ b.holes, ∀ c ∈ b.ports h, Adjacent f c (pos h)

/-- Conditions on `b.test`: at most two labels per value, no parent as value, ports inherited. -/
structure Charge (b : Board C H) : Prop where
  limited : ∀ d, (b.labels.filter fun c => b.test c = d).card ≤ 2
  no_parent : ∀ h ∈ b.holes, ∀ c ∈ b.labels, b.test c ≠ b.parent h
  inherited : ∀ h ∈ b.holes, ∀ c ∈ b.labels, b.test c ∈ b.ports h → c ∈ b.ports h

/-- The region `f c` scaled by three, thickened, and extended towards its junctions. -/
def enlarged (b : Board C H) (f : C → Finset Pt) (pos : H → Pt) (c : C) :=
  ((f c).biUnion fun p => plus (trip p)) ∪
  b.holes.biUnion fun h => ((cross (pos h)) ∩ f c).image fun p => trip (pos h) + (p - pos h)

variable {b : Board C H} {f : C → Finset Pt} {pos : H → Pt} {c d : C} {p q : Pt}

section Basic
omit [DecidableEq C]

private theorem big_mem (hp : p ∈ f c) (hq : gap (trip p) q ≤ 1) :
    q ∈ b.enlarged f pos c :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, mem_plus.mpr hq⟩)

private theorem stub_mem {h : H} (hh : h ∈ b.holes) (hp : p ∈ f c) (he : UnitAdj p (pos h)) :
    trip (pos h) + (p - pos h) ∈ b.enlarged f pos c :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hh, Finset.mem_image.mpr
    ⟨p, Finset.mem_inter.mpr ⟨mem_cross.mpr (unitAdj_comm.mp he), hp⟩, rfl⟩⟩)

private theorem mem_big {u : Pt} (hu : u ∈ b.enlarged f pos c) :
    ∃ p ∈ f c, gap (trip p) u ≤ 2 ∧
      (gap (trip p) u > 1 → ∃ h ∈ b.holes, UnitAdj p (pos h) ∧ u = trip (pos h) + (p - pos h)) := by
  rcases Finset.mem_union.mp hu with hb | hs
  · obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp hb
    have := mem_plus.mp he
    exact ⟨p, hp, by omega, fun hg => by omega⟩
  obtain ⟨h, hh, hm⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hp, hf⟩ := Finset.mem_inter.mp hp
  have he := unitAdj_comm.mp (mem_cross.mp hp)
  refine ⟨p, hf, ?_, fun _ => ⟨_, hh, he, rfl⟩⟩
  rw [unit_iff_gap] at he
  simp only [trip, rectilinearDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  omega

private theorem centre_mem (hp : p ∈ f c) : trip p ∈ b.enlarged f pos c :=
  big_mem hp (by simp [rectilinearDist])

private theorem big_adj {h : H} (he : Adjacent f c (pos h)) (hh : h ∈ b.holes) :
    Adjacent (b.enlarged f pos) c (trip (pos h)) := by
  obtain ⟨p, hp, he⟩ := he
  refine ⟨_, stub_mem hh hp he, ?_⟩
  rw [unit_iff_gap] at he ⊢
  simp only [trip, rectilinearDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  omega

private theorem big_flood (hc : Floods (f c)) : Floods (b.enlarged f pos c) := by
  intro r hr
  have same (p q : Pt) (hp : p ∈ b.enlarged f pos c) (hq : q ∈ b.enlarged f pos c)
      (he : gap p q ≤ 1) : r p ↔ r q := by
    by_cases heq : p = q
    · rw [heq]
    have e : UnitAdj p q := by
      rw [unit_iff_gap]
      simp only [Prod.ext_iff, rectilinearDist] at he heq ⊢
      omega
    exact ⟨hr p hp q hq e, hr q hq p hp (unitAdj_comm.mp e)⟩
  have cube (p u : Pt) (hp : p ∈ f c) (hu : u ∈ b.enlarged f pos c)
      (he : gap (trip p) u ≤ 2) : r (trip p) ↔ r u := by
    obtain ⟨z, hz, hz'⟩ : ∃ z, gap (trip p) z ≤ 1 ∧ gap z u ≤ 1 := by
      by_cases h : gap (trip p) u ≤ 1
      · exact ⟨u, h, by simp [rectilinearDist]⟩
      rcases (show u.1 > (trip p).1 ∨ u.1 < (trip p).1 ∨ u.2 > (trip p).2 ∨ u.2 < (trip p).2 by
        unfold gap rectilinearDist at h; omega) with e|e|e|e
      · exact ⟨((trip p).1+1,(trip p).2), by simp only [rectilinearDist] at *; omega⟩
      · exact ⟨((trip p).1-1,(trip p).2), by simp only [rectilinearDist] at *; omega⟩
      · exact ⟨((trip p).1,(trip p).2+1), by simp only [rectilinearDist] at *; omega⟩
      · exact ⟨((trip p).1,(trip p).2-1), by simp only [rectilinearDist] at *; omega⟩
    exact (same _ _ (centre_mem hp) (big_mem hp hz) hz).trans (same _ _ (big_mem hp hz) hu hz')
  have adj : ClosedOn (f c) (fun p => r (trip p)) := by
    intro p hp q hq hadj h
    let a := trip p + (q - p)
    let d := trip q + (p - q)
    have e : gap (trip p) a ≤ 1 ∧ gap (trip q) d ≤ 1 ∧ gap a d ≤ 1 := by
      rw [unit_iff_gap] at hadj
      simp only [a, d, rectilinearDist, trip, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub] at *
      omega
    exact (same _ _ (centre_mem hq) (big_mem hq e.2.1) e.2.1).mpr
      ((same _ _ (big_mem hp e.1) (big_mem hq e.2.1) e.2.2).mp
        ((same _ _ (centre_mem hp) (big_mem hp e.1) e.1).mp h))
  intro u hu hru v hv
  obtain ⟨p, hp, hpu, _⟩ := mem_big hu
  obtain ⟨q, hq, hqv, _⟩ := mem_big hv
  exact (cube q v hq hv hqv).mp (hc _ adj _ hp ((cube p u hp hu hpu).mpr hru) _ hq)

end Basic

private theorem gap_tri (p q r : Pt) : gap p r ≤ gap p q + gap q r := by
  unfold gap rectilinearDist; omega

omit [DecidableEq C] in
private theorem gap_trip (p q : Pt) : gap (trip p) (trip q) = 3 * gap p q := by
  simp only [rectilinearDist, trip]
  omega

omit [DecidableEq C] in
private theorem gap_symm (p q : Pt) : gap p q = gap q p := by unfold gap rectilinearDist; omega

private theorem surround (g : b.Plan f pos) (hb : b.Correct) {h : H} (hh : h ∈ b.holes)
    (hp : UnitAdj p (pos h)) : ∃ c ∈ insert (b.parent h) (b.ports h), p ∈ f c := by
  classical
  let s := insert (b.parent h) (b.ports h)
  have hall {c : C} (hc : c ∈ s) : c ∈ b.all := by
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hb.parent_mem _ hh
    exact Finset.mem_insert_of_mem (hb.subset _ hh hc)
  have hsize : s.card = 4 := by
    have hn : b.parent h ∉ b.ports h := fun hm => lt_irrefl _ (hb.lower _ hh _ hm)
    rw [show s = insert (b.parent h) (b.ports h) from rfl, Finset.card_insert_of_notMem hn,
      hb.three _ hh]
  have hmem (c : {a // a ∈ s}) : ∃ q ∈ f c.val, q ∈ cross (pos h) := by
    have hv : Adjacent f c.val (pos h) := by
      rcases Finset.mem_insert.mp c.property with h | hc
      · rw [h]; exact g.inputs _ hh
      · exact g.outputs _ hh _ hc
    obtain ⟨q, hq, hq'⟩ := hv
    exact ⟨q, hq, mem_cross.mpr (unitAdj_comm.mp hq')⟩
  choose u hu hv using hmem
  have hinj : Function.Injective u := by
    intro a z haz
    exact Subtype.ext (g.separate _ (hall a.property) _ (hall z.property) _ (hu a) _ (hu z)
      (by rw [haz]; simp [rectilinearDist]))
  have he : s.attach.image u = cross (pos h) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v h
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      exact hv _
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hsize]
      exact Finset.card_le_four
  have hm := mem_cross.mpr (unitAdj_comm.mp hp)
  rw [← he] at hm
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
  exact ⟨_, a.property, hu a⟩

private theorem hole_near_unique (g : b.Plan f pos) (hb : b.Correct) {h k : H}
    (hh : h ∈ b.holes) (hk : k ∈ b.holes) (h1 : gap (trip (pos h)) q ≤ 2)
    (h2 : gap (trip (pos k)) q ≤ 2) : pos h = pos k := by
  have ht := gap_tri (trip (pos h)) q (trip (pos k))
  rw [gap_trip, gap_symm q] at ht
  by_contra hne
  have he : UnitAdj (pos k) (pos h) := by
    rw [unit_iff_gap, gap_symm]
    have hn : gap (pos h) (pos k) ≠ 0 := by
      simp only [Prod.ext_iff, rectilinearDist] at hne ⊢; omega
    omega
  obtain ⟨c, hc, hm⟩ := surround g hb hh he
  apply g.vacant _ hk
  refine Finset.mem_biUnion.mpr ⟨c, ?_, hm⟩
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact hb.parent_mem h hh
  exact Finset.mem_insert_of_mem (hb.subset _ hh hc)

private theorem near_stub (g : b.Plan f pos) (hc : c ∈ b.all) (hd : d ∈ b.all) (hne : c ≠ d)
    (hu : Adjacent (b.enlarged f pos) c q) (hv : Adjacent (b.enlarged f pos) d q) :
    ∃ h ∈ b.holes, gap (trip (pos h)) q ≤ 2 ∧ Adjacent f c (pos h) := by
  obtain ⟨u, hu, hqu⟩ := hu
  obtain ⟨v, hv, hqv⟩ := hv
  obtain ⟨p, hp, hpu, hs⟩ := mem_big hu
  obtain ⟨r, hr, hrv, _⟩ := mem_big hv
  have hsep : 1 < gap p r := lt_of_not_ge fun h => hne (g.separate _ hc _ hd _ hp _ hr h)
  have h2 : gap (trip p) u > 1 := by
    have ht := gap_tri (trip p) q (trip r)
    have ht₁ := gap_tri (trip p) u q
    have ht₂ := gap_tri (trip r) v q
    rw [gap_trip, gap_symm q] at ht
    rw [unit_iff_gap] at hqu hqv
    omega
  obtain ⟨h, hh, he, rfl⟩ := hs h2
  refine ⟨h, hh, ?_, p, hp, he⟩
  refine (gap_tri _ _ _).trans (b := gap (trip (pos h)) (trip (pos h) + (p - pos h)) +
    gap (trip (pos h) + (p - pos h)) q) ?_
  rw [unit_iff_gap] at he hqu
  rw [hqu]
  simp only [rectilinearDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at he ⊢
  omega

/-- For a correct board with `Charge`, a `Plan` scaled by three and enlarged is a `Drawing`. -/
theorem Plan.drawing (g : b.Plan f pos) (hb : b.Correct) (hc : b.Charge) :
    b.Drawing (b.enlarged f pos) (trip ∘ pos) where
  nonempty := fun c h => by
    obtain ⟨p, hp⟩ := g.nonempty c h
    exact ⟨_, centre_mem hp⟩
  connected := fun c h => big_flood (g.connected c h)
  separate := by
    intro c hc d hd u hu v hv he
    obtain ⟨p, hp, hpu, _⟩ := mem_big hu
    obtain ⟨r, hr, hrv, _⟩ := mem_big hv
    apply g.separate _ hc _ hd _ hp _ hr
    have ht := gap_tri (trip p) u (trip r)
    have ht' := gap_tri u v (trip r)
    rw [gap_trip] at ht
    rw [gap_symm v] at ht'
    have : gap u v ≤ 1 := he.elim (fun h => by rw [h]; simp [rectilinearDist])
      (fun e => (unit_iff_gap.mp e).le)
    omega
  inputs := fun h hh => big_adj (g.inputs h hh) hh
  outputs := fun h hh c hcp => big_adj (g.outputs h hh c hcp) hh
  classify := by
    classical
    intro q _
    let t := b.touches (b.enlarged f pos) q
    by_cases hlt : t.card < 3
    · exact Or.inl hlt
    right
    have stub (c : C) (h : c ∈ t) :
        ∃ k ∈ b.holes, gap (trip (pos k)) q ≤ 2 ∧ Adjacent f (b.test c) (pos k) := by
      obtain ⟨hcl, hcu⟩ := Finset.mem_filter.mp h
      obtain ⟨d, hd, hne⟩ : ∃ d ∈ t, b.test c ≠ b.test d := by
        by_contra! he
        have hsub : t ⊆ b.labels.filter fun d => b.test d = b.test c := by
          intro d hd
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (he _ hd).symm⟩
        exact hlt (Nat.lt_succ_of_le ((Finset.card_le_card hsub).trans (hc.limited _)))
      obtain ⟨hdl, hdu⟩ := Finset.mem_filter.mp hd
      exact near_stub g (Finset.mem_insert_of_mem (hb.test_mem _ hcl))
        (Finset.mem_insert_of_mem (hb.test_mem _ hdl)) hne hcu hdu
    obtain ⟨c, h⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    obtain ⟨k, hk, hq, _⟩ := stub c h
    refine ⟨k, hk, ?_⟩
    intro d hd
    obtain ⟨l, hl, hlq, p, hp, he⟩ := stub d hd
    rw [hole_near_unique g hb hl hk hlq hq] at he
    obtain ⟨a, ha, hpa⟩ := surround g hb hk he
    have hdl := (Finset.mem_filter.mp hd).1
    have ha' : a ∈ b.all := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hb.parent_mem _ hk
      exact Finset.mem_insert_of_mem (hb.subset _ hk ha)
    have heq := g.separate _ (Finset.mem_insert_of_mem (hb.test_mem _ hdl)) _ ha' _ hp _ hpa
      (by simp [rectilinearDist])
    rw [← heq] at ha
    exact hc.inherited k hk d hdl ((Finset.mem_insert.mp ha).resolve_left (hc.no_parent _ hk _ hdl))

/-- Enlarging a `Plan` of a correct board gives pluses at scaled points and crosses at junctions. -/
theorem Plan.enlarged_pts (g : b.Plan f pos) (hb : b.Correct) :
    b.Pts (b.enlarged f pos) = ((b.Pts f).biUnion fun p => plus (trip p)) ∪
      b.holes.biUnion (fun h => cross (trip (pos h))) := by
  ext q
  constructor
  · intro hq
    obtain ⟨c, hc, hcq⟩ := Finset.mem_biUnion.mp hq
    rcases Finset.mem_union.mp hcq with hp | hh
    · obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_biUnion.mpr ⟨_, hc, hp⟩, he⟩)
    · obtain ⟨h, hmem, ht⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hmem, mem_cross.mpr ?_⟩)
      have := mem_cross.mp (Finset.mem_inter.mp hp).1
      rw [unit_iff_gap] at this ⊢
      simp only [rectilinearDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at this ⊢
      omega
  intro hq
  rcases Finset.mem_union.mp hq with hp | hh
  · obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨c, hc, hcp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨_, hc, big_mem hcp (mem_plus.mp he)⟩
  obtain ⟨h, hh, he⟩ := Finset.mem_biUnion.mp hh
  let p := pos h + (q - trip (pos h))
  have hp : UnitAdj p (pos h) := by
    have := mem_cross.mp he
    rw [unit_iff_gap] at this ⊢
    simp only [p, rectilinearDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at this ⊢
    omega
  obtain ⟨c, hc, hcp⟩ := surround g hb hh hp
  have hall : c ∈ b.all := by
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hb.parent_mem _ hh
    exact Finset.mem_insert_of_mem (hb.subset _ hh hc)
  refine Finset.mem_biUnion.mpr ⟨_, hall, ?_⟩
  simpa [p] using stub_mem hh hcp hp

end Board
end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal
