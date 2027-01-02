/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Grid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Realizing a grid tree

A grid point in an elementary interval is an endpoint. Two parallel elementary edges
sharing an interior point therefore coincide, and a transverse intersection has grid
coordinates. The sum of the coordinates grades the quiver of the resulting edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

private abbrev Arc := (ℝ × ℝ) × (ℝ × ℝ)
private def realPt (p : Point) : ℝ × ℝ := (p.1, p.2)
private def realize (e : GridEdge) : Arc := (realPt e.1, realPt e.2)

private def UnitEdge (X Y : Finset ℕ) (e : GridEdge) : Prop :=
  (e.1.2 = e.2.2 ∧ adjacent X e.1.1 e.2.1) ∨ (e.1.1 = e.2.1 ∧ adjacent Y e.1.2 e.2.2)

private def Inside (X Y : Finset ℕ) (e : GridEdge) : Prop :=
  e.1.1 ∈ X ∧ e.1.2 ∈ Y ∧ e.2.1 ∈ X ∧ e.2.2 ∈ Y

variable {X Y : Finset ℕ} {e f : GridEdge} {z : ℝ × ℝ}

private theorem within (h : UnitEdge X Y e) (hz : z ∈ segment ℝ (realPt e.1) (realPt e.2)) :
    (e.1.1 : ℝ) ≤ z.1 ∧ z.1 ≤ e.2.1 ∧ (e.1.2 : ℝ) ≤ z.2 ∧ z.2 ≤ e.2.2 := by
  have hle : realPt e.1 ≤ realPt e.2 := by
    simp only [realPt, Prod.mk_le_mk, Nat.cast_le]
    rcases h with ⟨he, hlt, _⟩ | ⟨he, hlt, _⟩ <;> omega
  have h' := segment_subset_Icc hle hz
  exact ⟨h'.1.1, h'.2.1, h'.1.2, h'.2.2⟩

private theorem common_coord {a b c d : ℕ} {t : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : adjacent X a b) (h' : c = d ∨ adjacent X c d)
    (hu : (a : ℝ) ≤ t) (hv : t ≤ b) (hu' : (c : ℝ) ≤ t) (hv' : t ≤ d) :
    (t = a ∨ t = b) ∨ (a = c ∧ b = d ∧ c ≠ d) := by
  by_cases ht : t = a ∨ t = b
  · exact Or.inl ht
  have h₁ : c < b := Nat.cast_lt (α := ℝ) |>.mp
    (hu'.trans_lt (lt_of_le_of_ne hv (fun he => ht (.inr he))))
  have h₂ : a < d := Nat.cast_lt (α := ℝ) |>.mp
    ((lt_of_le_of_ne hu (fun he => ht (.inl he.symm))).trans_le hv')
  have hca := (h.2 _ hc).resolve_right (not_le_of_gt h₁)
  have hbd := (h.2 _ hd).resolve_left (not_le_of_gt h₂)
  rcases h' with he | ⟨hcd, h'⟩
  · omega
  exact Or.inr ⟨le_antisymm ((h' _ ha).resolve_right (not_le_of_gt h₂)) hca,
    le_antisymm hbd ((h' _ hb).resolve_left (not_le_of_gt h₁)), hcd.ne⟩

private theorem endpoint (he : UnitEdge X Y e) (hf : UnitEdge X Y f)
    (ie : Inside X Y e) (iF : Inside X Y f) (hne : e ≠ f)
    (hz : z ∈ segment ℝ (realPt e.1) (realPt e.2))
    (hw : z ∈ segment ℝ (realPt f.1) (realPt f.2)) :
    z ∈ ({realPt e.1, realPt e.2} : Set (ℝ × ℝ)) := by
  obtain ⟨x₀, x₁, y₀, y₁⟩ := within he hz
  obtain ⟨u₀, u₁, v₀, v₁⟩ := within hf hw
  obtain ⟨ea, eb, ec, ed⟩ := ie
  obtain ⟨fa, fb, fc, fd⟩ := iF
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases he with ⟨ey, ex⟩ | ⟨ex, ey⟩
  · have hy : z.2 = e.1.2 := le_antisymm (ey.symm ▸ y₁) y₀
    have hu : f.1.1 = f.2.1 ∨ adjacent X f.1.1 f.2.1 := hf.symm.imp And.left And.right
    rcases common_coord ea ec fa fc ex hu x₀ x₁ u₀ u₁ with (ht | ht) | ⟨h₁, h₂, h₃⟩
    · exact Or.inl (Prod.ext ht hy)
    · exact Or.inr (Prod.ext ht (hy.trans (congrArg Nat.cast ey)))
    have fy := (hf.resolve_right fun h => h₃ h.1).1
    have hy' : z.2 = f.1.2 := le_antisymm (fy.symm ▸ v₁) v₀
    have hyf := Nat.cast_injective (R := ℝ) (hy.symm.trans hy')
    exact (hne (Prod.ext (Prod.ext h₁ hyf) (Prod.ext h₂ (ey.symm.trans (hyf.trans fy))))).elim
  · have hx : z.1 = e.1.1 := le_antisymm (ex.symm ▸ x₁) x₀
    have hv : f.1.2 = f.2.2 ∨ adjacent Y f.1.2 f.2.2 := hf.imp And.left And.right
    rcases common_coord eb ed fb fd ey hv y₀ y₁ v₀ v₁ with (ht | ht) | ⟨h₁, h₂, h₃⟩
    · exact Or.inl (Prod.ext hx ht)
    · exact Or.inr (Prod.ext (hx.trans (congrArg Nat.cast ex)) ht)
    have fx := (hf.resolve_left fun h => h₃ h.1).1
    have hx' : z.1 = f.1.1 := le_antisymm (fx.symm ▸ u₁) u₀
    have hxf := Nat.cast_injective (R := ℝ) (hx.symm.trans hx')
    exact (hne (Prod.ext (Prod.ext hxf h₁) (Prod.ext (ex.symm.trans (hxf.trans fx)) h₂))).elim

private theorem buildTree (es : List GridEdge) (h : ∀ e ∈ es, UnitEdge X Y e)
    (hn : (es.map Prod.snd).Nodup)
    (hp : ∀ e ∈ es, e.1 ∈ (0, 0) :: es.map Prod.snd) :
    ∃ A : @Quiver.Arborescence (vertices (es.map realize)) (edgeQuiver (es.map realize)),
      A.root = origin (es.map realize) := by
  let T := es.map realize
  let _ := edgeQuiver T
  let height (a : vertices T) := ⌊a.val.1⌋₊ + ⌊a.val.2⌋₊
  refine ⟨Quiver.arborescenceMk (origin T) height ?_ ?_ ?_, rfl⟩
  · intro a b ab
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (show (a.val, b.val) ∈ T from ab.down)
    have ha : a.val = realPt e.1 := (congrArg Prod.fst heq).symm
    have hb : b.val = realPt e.2 := (congrArg Prod.snd heq).symm
    simp only [height, ha, hb, realPt, Nat.floor_natCast]
    rcases h e he with ⟨he', hl, _⟩ | ⟨he', hl, _⟩ <;> omega
  · intro a b c ac bc
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (show (a.val, c.val) ∈ T from ac.down)
    obtain ⟨f, hf, hfq⟩ := List.mem_map.mp (show (b.val, c.val) ∈ T from bc.down)
    have eq : realPt e.2 = realPt f.2 :=
      (congrArg Prod.snd heq).trans (congrArg Prod.snd hfq).symm
    have ep : e.2 = f.2 := by
      simp only [realPt, Prod.mk.injEq, Nat.cast_inj] at eq
      exact Prod.ext eq.1 eq.2
    have h₁ : e = f := List.inj_on_of_nodup_map hn he hf ep
    subst f
    have hab : a = b := Subtype.ext (congrArg Prod.fst (heq.symm.trans hfq))
    subst b
    refine ⟨rfl, heq_of_eq ?_⟩
    cases ac
    cases bc
    rfl
  · intro b
    have hprev : b.val = (0, 0) ∨ ∃ a, (a, b.val) ∈ T := by
      rcases b.property with hz | ⟨e, he, hbe⟩
      · exact Or.inl hz
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      have hor (q : Point) (hq : b.val = realPt q) (hm : q ∈ (0, 0) :: es.map Prod.snd) :
          b.val = (0, 0) ∨ ∃ a, (a, b.val) ∈ T := by
        rcases List.mem_cons.mp hm with rfl | hq'
        · exact Or.inl (by simpa only [realPt, Nat.cast_zero] using hq)
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq'
        exact Or.inr ⟨realPt d.1, by rw [hq]; exact List.mem_map_of_mem (f := realize) hd⟩
      rcases hbe with hl | hr
      · exact hor f.1 hl (hp f hf)
      · exact hor f.2 hr (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    rcases hprev with h₀ | ⟨a, ha⟩
    · exact Or.inl (Subtype.ext h₀)
    exact Or.inr ⟨⟨a, Or.inr ⟨_, ha, Or.inl rfl⟩⟩, ⟨PLift.up ha⟩⟩

/-- If the edge list forms a grid tree for the instance on the two given axes within its budget,
the instance admits a feasible rectilinear Steiner arborescence. -/
public theorem GridTree.feasible {i : RectilinearSteinerArborescenceInstance}
    {es : List GridEdge} (h : GridTree X Y i es) : RectilinearSteinerArborescenceFeasible i := by
  obtain ⟨ht, hb, hn, he, hk⟩ := h
  have hdir : ∀ e ∈ es, UnitEdge X Y e := fun e h => (he e h).2
  have hbox (e) (h : e ∈ es) : Inside X Y e := by
    have hl := hb _ (he e h).1
    exact ⟨hl.1, hl.2, hb e.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem h))⟩
  have hnd := (List.nodup_cons.mp hn).2
  refine ⟨es.map realize, ⟨?_, ?_, ?_, buildTree _ hdir hnd (fun e h => (he e h).1), ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨e, h, rfl⟩ := List.mem_map.mp ha
    simp only [IsRectilinearEdge, realize, realPt, Nat.cast_inj, Nat.cast_lt]
    exact (hdir e h).imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  · refine (List.nodup_map_iff ?_).mpr (List.Nodup.of_map Prod.snd hnd)
    intro e f hef
    simp only [realize, realPt, Prod.mk.injEq, Nat.cast_inj] at hef
    exact Prod.ext (Prod.ext hef.1.1 hef.1.2) (Prod.ext hef.2.1 hef.2.2)
  · intro a ha b hb' hab z hz
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp ha
    obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hb'
    have hne : e ≠ f := fun h => hab (congrArg realize h)
    exact ⟨endpoint (hdir e he') (hdir f hf') (hbox e he') (hbox f hf') hne hz.1 hz.2,
      endpoint (hdir f hf') (hdir e he') (hbox f hf') (hbox e he') hne.symm hz.2 hz.1⟩
  · intro p hp
    rcases List.mem_cons.mp (ht p hp) with rfl | hm
    · exact Or.inl (by simp)
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hm
    exact Or.inr ⟨_, List.mem_map_of_mem he', Or.inr rfl⟩
  · have hcost := (Nat.cast_le (α := ℝ)).mpr hk
    rw [Nat.cast_list_sum, List.map_map] at hcost
    rw [List.map_map]
    refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left ?_)) hcost
    intro e h
    have hle : e.1.1 ≤ e.2.1 ∧ e.1.2 ≤ e.2.2 := by
      rcases hdir e h with ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩ <;> omega
    simp only [Function.comp_apply, edgeLength, distStep, realize, realPt, Nat.cast_add,
      Nat.cast_sub hle.1, Nat.cast_sub hle.2]

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
