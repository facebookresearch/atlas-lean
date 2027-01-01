/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Grid
import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Snap
import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Tree
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Refining weak grid paths to a tree

Split steps at intervening grid coordinates. Delete unreachable edges and keep one incoming
edge per target. Any reachable nonorigin point is a target, so this retains a parent for
every nonorigin point used by a retained edge, regardless of the order of deletion.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

private abbrev Walk (E : List GridEdge) := Relation.ReflTransGen (fun a b => (a, b) ∈ E)

private def Elementary (X Y : Finset ℕ) (e : GridEdge) : Prop :=
  (e.2.1 ∈ X ∧ e.2.2 ∈ Y) ∧ ((e.1.2 = e.2.2 ∧ adjacent X e.1.1 e.2.1) ∨
    (e.1.1 = e.2.1 ∧ adjacent Y e.1.2 e.2.2))

variable {X Y : Finset ℕ}

private theorem cut {a b : Point} (h : WeakStep X Y (a, b)) (hne : a ≠ b)
    (hu : ¬Elementary X Y (a, b)) :
    ∃ c, WeakStep X Y (a, c) ∧ WeakStep X Y (c, b) ∧
      0 < distStep (a, c) ∧ 0 < distStep (c, b) ∧
      distStep (a, c) + distStep (c, b) = distStep (a, b) := by
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩, hx, hy, hor⟩ := h
  rcases hor with h' | h'
  · have ht : a.2 < b.2 := lt_of_le_of_ne hy fun he => hne (Prod.ext h' he)
    have hn : ¬∀ t ∈ Y, t ≤ a.2 ∨ b.2 ≤ t := fun h =>
      hu ⟨⟨hc, hd⟩, Or.inr ⟨h', ht, h⟩⟩
    obtain ⟨t, hm⟩ := not_forall.mp hn
    obtain ⟨hY, hlt⟩ := not_imp.mp hm
    have ht' : a.2 < t ∧ t < b.2 := by omega
    refine ⟨(a.1, t), ⟨⟨ha, hb⟩, ⟨ha, hY⟩, le_rfl, ht'.1.le, .inl rfl⟩,
      ⟨⟨ha, hY⟩, ⟨hc, hd⟩, hx, ht'.2.le, .inl h'⟩, ?_⟩
    simp only [distStep]
    omega
  · have ht : a.1 < b.1 := lt_of_le_of_ne hx fun he => hne (Prod.ext he h')
    have hn : ¬∀ t ∈ X, t ≤ a.1 ∨ b.1 ≤ t := fun h =>
      hu ⟨⟨hc, hd⟩, Or.inl ⟨h', ht, h⟩⟩
    obtain ⟨t, hm⟩ := not_forall.mp hn
    obtain ⟨hX, hlt⟩ := not_imp.mp hm
    have ht' : a.1 < t ∧ t < b.1 := by omega
    refine ⟨(t, a.2), ⟨⟨ha, hb⟩, ⟨hX, hb⟩, ht'.1.le, le_rfl, .inr rfl⟩,
      ⟨⟨hX, hb⟩, ⟨hc, hd⟩, ht'.2.le, hy, .inr h'⟩, ?_⟩
    simp only [distStep]
    omega

private theorem subdivide (a b : Point) (h : WeakStep X Y (a, b)) :
    ∃ E : List GridEdge, (∀ e ∈ E, Elementary X Y e) ∧
      (E.map distStep).sum = distStep (a, b) ∧ Walk E a b := by
  by_cases he : a = b
  · subst b
    exact ⟨[], by simp, by simp [distStep], .refl⟩
  by_cases hu : Elementary X Y (a, b)
  · exact ⟨[(a, b)], by simpa, by simp, .single List.mem_cons_self⟩
  obtain ⟨c, h₁, h₂, hp, hq, hs⟩ := cut h he hu
  obtain ⟨L, hl, hlc, hlw⟩ := subdivide a c h₁
  obtain ⟨R, hr, hrc, hrw⟩ := subdivide c b h₂
  refine ⟨L ++ R, fun e h => (List.mem_append.mp h).elim (hl e) (hr e), ?_, ?_⟩
  · rw [List.map_append, List.sum_append, hlc, hrc, hs]
  · have hw : Walk (L ++ R) a c :=
      Relation.ReflTransGen.mono (fun _ _ h => List.mem_append_left R h) _ _ hlw
    exact hw.trans (Relation.ReflTransGen.mono (fun _ _ h => List.mem_append_right L h) _ _ hrw)
termination_by distStep (a, b)
decreasing_by all_goals omega

private theorem splitAll (es : List GridEdge) (h : ∀ e ∈ es, WeakStep X Y e) :
    ∃ E : List GridEdge, (∀ e ∈ E, Elementary X Y e) ∧
      (E.map distStep).sum = (es.map distStep).sum ∧ ∀ e ∈ es, Walk E e.1 e.2 := by
  induction es with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨L, hl, hlc, hlw⟩ := subdivide e.1 e.2 (h e List.mem_cons_self)
    obtain ⟨R, hr, hrc, hrw⟩ := ih fun f h' => h f (List.mem_cons_of_mem _ h')
    refine ⟨L ++ R, fun f h' => (List.mem_append.mp h').elim (hl f) (hr f), ?_, ?_⟩
    · rw [List.map_append, List.sum_append, hlc, hrc, List.map_cons, List.sum_cons]
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact Relation.ReflTransGen.mono (fun _ _ h => List.mem_append_left R h) _ _ hlw
      · exact Relation.ReflTransGen.mono (fun _ _ h => List.mem_append_right L h) _ _ (hrw f hf')

/-- Lift `List.dedup_sublist` on targets back to edges via `List.sublist_map_iff`. -/
private theorem thin (es : List GridEdge) :
    ∃ E : List GridEdge, E.Sublist es ∧ (E.map Prod.snd).Nodup ∧
      es.map Prod.snd ⊆ E.map Prod.snd := by
  obtain ⟨E, hs, he⟩ := List.sublist_map_iff.mp (List.dedup_sublist (es.map Prod.snd))
  refine ⟨E, hs, ?_⟩
  rw [← he]
  exact ⟨List.nodup_dedup _, List.subset_dedup _⟩

/-- If the finite axes contain zero and every terminal coordinate on its respective axis,
feasibility is equivalent to the existence of an edge list forming a grid tree on those axes
within the instance budget. -/
public theorem grid_iff (X Y : Finset ℕ) (i : RectilinearSteinerArborescenceInstance)
    (hx : 0 ∈ X) (hy : 0 ∈ Y) (ht : ∀ p ∈ i.1, p.1 ∈ X ∧ p.2 ∈ Y) :
    RectilinearSteinerArborescenceFeasible i ↔ ∃ es, GridTree X Y i es := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.feasible⟩
  obtain ⟨E, hE, hcost, hp⟩ := snap hx hy ht h
  obtain ⟨F, hF, hfc, hrepl⟩ := splitAll E hE
  let reachable (p : Point) := Walk F (0, 0) p
  let L := F.filter fun e => decide (reachable e.1)
  obtain ⟨G, hg, hn, hm⟩ := thin L
  have hsub : G.Sublist F := hg.trans List.filter_sublist
  have point (q : Point) (hq : reachable q) : q ∈ (0, 0) :: G.map Prod.snd := by
    rcases hq.cases_tail with h₀ | ⟨a, ha, he⟩
    · exact List.mem_cons.mpr (.inl h₀)
    have hL : (a, q) ∈ L := List.mem_filter.mpr ⟨he, decide_eq_true ha⟩
    exact List.mem_cons_of_mem _ (hm (List.mem_map_of_mem hL))
  refine ⟨G, ?_, ?_, List.nodup_cons.mpr ⟨?_, hn⟩, ?_, ?_⟩
  · intro p hpt
    exact point p (Relation.reflTransGen_closed (fun a b hab => hrepl (a, b) hab) _ _ (hp p hpt))
  · intro p hpt
    rcases List.mem_cons.mp hpt with rfl | hm'
    · exact ⟨hx, hy⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm'
    exact (hF _ (hsub.subset he)).1
  · intro h₀
    obtain ⟨e, he, heq⟩ := List.mem_map.mp h₀
    have he1 := congrArg Prod.fst heq
    have he2 := congrArg Prod.snd heq
    rcases (hF _ (hsub.subset he)).2 with ⟨_, hlt, _⟩ | ⟨_, hlt, _⟩ <;> omega
  · intro e he
    have ha := of_decide_eq_true (List.mem_filter.mp (hg.subset he)).2
    exact ⟨point _ ha, (hF e (hsub.subset he)).2⟩
  · exact ((hsub.map distStep).sum_le_sum fun _ _ => Nat.zero_le _).trans (hfc.le.trans hcost)

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
