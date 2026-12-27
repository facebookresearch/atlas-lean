/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.GetD

/-!
# SAT reduces to HOSPITALS/RESIDENTS WITH COUPLES via 3-coloring
-/

namespace MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples

open Cslib.Complexity.Karp

private abbrev Edge := ℕ × ℕ
private abbrev Couple := Edge × List Edge
private abbrev Assignment := ℕ → Option ℕ

-- A vertex couple occupies two of three unit-capacity hospitals. The vacancy is its color.
private def a (v : ℕ) := 2 * v + 5
private def b (v : ℕ) := 2 * v + 6
private def slot (v k : ℕ) := 3 * v + k + 2

private def vertex (v : ℕ) : Couple :=
  ((a v, b v), [(slot v 1, slot v 2), (slot v 2, slot v 0), (slot v 0, slot v 1)])

private def ranking (v k : ℕ) :=
  if k = 1 then [b v, a v, 0, 1] else [a v, b v, 0, 1]

private def row (j : ℕ) := (1, ranking (j / 3) (j % 3))

-- Couple (0,1) tests each edge for a common vacancy. The diagonal pairs put both testers
-- on every hospital's list without admitting a joint move to a single unit-capacity site.
private def arcs (n : ℕ) (es : List Edge) := ((List.range n).map fun v => (v, v)) ++ es

private def tests (n : ℕ) (es : List Edge) :=
  (arcs n es).flatMap fun e => (List.range 3).map fun k => (slot e.1 k, slot e.2 k)

private def tester (n : ℕ) (es : List Edge) : Couple := ((0, 1), tests n es ++ [(0, 1)])

private def guard : Couple := ((2, 3), [(0, 1)])

-- Without the testers at home, resident 4 and the guard couple have no stable matching.
-- This two-hospital obstruction is the negative example in the tests for the definitions.
private def market (n : ℕ) (es : List Edge) : HospitalsResidentsWithCouplesInstance :=
  ((1, [0, 2, 4]) :: (1, [1, 4, 3]) :: (List.range (3 * n)).map row,
    [(4, [0, 1])], tester n es :: guard :: (List.range n).map vertex)

variable {n : ℕ} {es : List Edge} {v k : ℕ} {M : Assignment}

private theorem mem_tests {p : Edge} : p ∈ tests n es ↔
    ∃ e ∈ arcs n es, ∃ k < 3, (slot e.1 k, slot e.2 k) = p := by
  simp only [tests, List.mem_flatMap, List.mem_map, List.mem_range]

private theorem not_home : (0, 1) ∉ tests n es := by
  rintro h
  obtain ⟨e, _, k, _, he⟩ := mem_tests.mp h
  simp [slot] at he

private theorem diagonal (hv : v < n) (hk : k < 3) :
    (slot v k, slot v k) ∈ tests n es :=
  mem_tests.mpr ⟨(v, v), List.mem_append_left _ (List.mem_map.mpr
    ⟨v, List.mem_range.mpr hv, rfl⟩), k, hk, rfl⟩

private theorem nodup_tests (hd : es.Nodup) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    (tests n es).Nodup := by
  have ha : (arcs n es).Nodup := by
    apply List.Nodup.append (List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).1)) hd
    rintro _ h he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact hne _ he rfl
  apply List.nodup_flatMap.mpr
  refine ⟨fun e _ => List.nodup_range.map ?_, ha.imp ?_⟩
  · intro i j h
    simp only [Prod.mk.injEq, slot] at h
    omega
  · intro e f hne p he hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hf
    simp only [List.mem_range, Prod.mk.injEq, slot] at hi hj heq
    exact hne (Prod.ext (by omega) (by omega))

private theorem market_length : (market n es).1.length = 3 * n + 2 := by simp [market]

private theorem hospital_cases {h : ℕ} (hh : h < (market n es).1.length) :
    h = 0 ∨ h = 1 ∨ ∃ v < n, ∃ k < 3, h = slot v k := by
  rw [market_length] at hh
  by_cases h0 : h = 0 ∨ h = 1
  · exact h0.imp_right Or.inl
  exact Or.inr (Or.inr ⟨(h - 2) / 3, by omega, (h - 2) % 3, by omega, by unfold slot; omega⟩)

private theorem slot_info (hv : v < n) (hk : k < 3) :
    capacity (market n es) (slot v k) = 1 ∧
      hospitalPrefs (market n es) (slot v k) = ranking v k := by
  have h : 3 * v + k < ((List.range (3 * n)).map row).length := by simp; omega
  have he : (market n es).1.getD (slot v k) (0, []) = (1, ranking v k) := by
    change ((List.range (3 * n)).map row).getD (3 * v + k) (0, []) = _
    rw [List.getD_eq_getElem _ _ h, List.getElem_map, List.getElem_range, row,
      show (3 * v + k) / 3 = v by omega, show (3 * v + k) % 3 = k by omega]
  simp only [capacity, hospitalPrefs, he, and_self]

private theorem people : residents (market n es) =
    4 :: 0 :: 1 :: 2 :: 3 :: (List.range n).flatMap (fun v => [a v, b v]) := by
  simp [residents, market, tester, guard, vertex, List.flatMap_map]

private theorem nodup_people : (residents (market n es)).Nodup := by
  have h : ((List.range n).flatMap fun v => [a v, b v]).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun v _ => by simp [a, b], List.nodup_range.imp ?_⟩
    intro i j hij x hx hy
    simp [a, b] at hx hy
    omega
  rw [people]
  simp only [List.nodup_cons, List.mem_cons, h, List.mem_flatMap, List.not_mem_nil, or_false]
  simp [a, b]

private theorem mem_couples {c : Couple} : c ∈ (market n es).2.2 ↔
    c = tester n es ∨ c = guard ∨ ∃ v < n, vertex v = c := by
  simp [market]

private theorem local_prefs (hv : v < n) (hk : k < 3) {r : ℕ} :
    r ∈ hospitalPrefs (market n es) (slot v k) ↔ r = a v ∨ r = b v ∨ r = 0 ∨ r = 1 := by
  rw [(slot_info hv hk).2]
  unfold ranking
  split <;> simp [or_left_comm]

private theorem arc_bounds (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {e : Edge}
    (he : e ∈ arcs n es) : e.1 < n ∧ e.2 < n := by
  rcases List.mem_append.mp he with h | h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_range.mp hv, List.mem_range.mp hv⟩
  exact hb e h

private theorem valid (hd : es.Nodup) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (market n es) := by
  have bounds := @arc_bounds n es (fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)
  have home : (0, 1) ∈ (tester n es).2 := List.mem_append_right _ List.mem_cons_self
  have mon := (mem_couples (n := n) (es := es)).mpr (Or.inl rfl)
  have g := (mem_couples (n := n) (es := es)).mpr (Or.inr (Or.inl rfl))
  refine ⟨?_, ?_, ?_, nodup_people, ?_, ?_, ?_⟩
  · intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · decide
    rcases List.mem_cons.mp hh with rfl | hh
    · decide
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hh
    simp only [row, ranking]
    split <;> simp [a, b]
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    simp [market_length]
  · intro c hc
    rcases mem_couples.mp hc with rfl | rfl | ⟨v, hv, rfl⟩
    · refine ⟨Nat.zero_ne_one, (nodup_tests hd fun e h => (hb e h).2.2).append
        (List.nodup_singleton _) ?_, ?_⟩
      · exact fun _ h hm => not_home (List.mem_singleton.mp hm ▸ h)
      · intro p hp
        rw [market_length]
        rcases List.mem_append.mp hp with ht | h
        · obtain ⟨e, he, k, hk, rfl⟩ := mem_tests.mp ht
          have := bounds he
          dsimp [slot]; omega
        · obtain rfl := List.mem_singleton.mp h
          dsimp; omega
    · simp [guard, market_length]
    · simp [vertex, a, b, slot, market_length]
      omega
  · intro h hh r hr
    rcases hospital_cases hh with rfl | rfl | ⟨v, hv, k, hk, rfl⟩
    · change r ∈ [0, 2, 4] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inr ⟨_, mon, .inl ⟨rfl, _, home, rfl⟩⟩
      · exact .inr ⟨_, g, .inl ⟨rfl, _, List.mem_cons_self, rfl⟩⟩
      · exact .inl ⟨_, List.mem_cons_self, rfl, List.mem_cons_self⟩
    · change r ∈ [1, 4, 3] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inr ⟨_, mon, .inr ⟨rfl, _, home, rfl⟩⟩
      · exact .inl ⟨_, List.mem_cons_self, rfl, by simp⟩
      · exact .inr ⟨_, g, .inr ⟨rfl, _, List.mem_cons_self, rfl⟩⟩
    · have d : (slot v k, slot v k) ∈ (tester n es).2 :=
        List.mem_append_left _ (diagonal hv hk)
      have vc := (mem_couples (n := n) (es := es)).mpr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
      rcases (local_prefs hv hk).mp hr with rfl | rfl | rfl | rfl
      · refine .inr ⟨_, vc, .inl ⟨rfl, ?_⟩⟩
        simp [vertex, slot]; omega
      · refine .inr ⟨_, vc, .inr ⟨rfl, ?_⟩⟩
        simp [vertex, slot]; omega
      · exact .inr ⟨_, mon, .inl ⟨rfl, _, d, rfl⟩⟩
      · exact .inr ⟨_, mon, .inr ⟨rfl, _, d, rfl⟩⟩
  · intro s hs h hh
    obtain rfl := List.mem_singleton.mp hs
    change h ∈ [0, 1] at hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp [market, hospitalPrefs]
  · intro c hc p hp
    rcases mem_couples.mp hc with rfl | rfl | ⟨v, hv, rfl⟩
    · rcases List.mem_append.mp hp with ht | h
      · obtain ⟨e, he, k, hk, rfl⟩ := mem_tests.mp ht
        obtain ⟨hu, hv⟩ := bounds he
        exact ⟨(local_prefs hu hk).mpr (.inr (.inr (.inl rfl))),
          (local_prefs hv hk).mpr (.inr (.inr (.inr rfl)))⟩
      · obtain rfl := List.mem_singleton.mp h
        simp [tester, market, hospitalPrefs]
    · obtain rfl := List.mem_singleton.mp hp
      simp [guard, market, hospitalPrefs]
    · simp only [vertex, List.mem_cons, List.not_mem_nil, or_false] at hp
      have both (i j : ℕ) (hi : i < 3) (hj : j < 3) :
          a v ∈ hospitalPrefs (market n es) (slot v i) ∧
          b v ∈ hospitalPrefs (market n es) (slot v j) :=
        ⟨(local_prefs hv hi).mpr (.inl rfl), (local_prefs hv hj).mpr (.inr (.inl rfl))⟩
      rcases hp with rfl | rfl | rfl
      · exact both 1 2 (by decide) (by decide)
      · exact both 2 0 (by decide) (by decide)
      · exact both 0 1 (by decide) (by decide)

/-! ### Reading colors from a stable matching -/

private theorem occupant {i : HospitalsResidentsWithCouplesInstance} {h r : ℕ}
    (hw : WellFormed i) (hm : IsMatching i M) (hr : r ∈ assigned i M h) :
    r ∈ hospitalPrefs i h := by
  obtain ⟨hr, he⟩ := List.mem_filter.mp hr
  have eq := of_decide_eq_true he
  unfold residents at hr
  rcases List.mem_append.mp hr with hsingle | hpair
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsingle
    have hacc := hm.1 s hs
    rw [eq] at hacc
    exact hw.2.2.2.2.2.1 s hs h hacc
  obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hm.2.1 c hc with ⟨ha, hb⟩ | ⟨p, hp, ha, hb⟩
  · rcases hr with rfl | rfl
    · simp [ha] at eq
    · simp [hb] at eq
  have listed := hw.2.2.2.2.2.2 c hc p hp
  rcases hr with rfl | rfl
  · exact Option.some.inj (ha.symm.trans eq) ▸ listed.1
  · exact Option.some.inj (hb.symm.trans eq) ▸ listed.2

private theorem tester_home (hw : WellFormed (market n es)) (hm : IsMatching (market n es) M)
    (st : IsMMStable (market n es) M) : M 0 = some 0 ∧ M 1 = some 1 := by
  by_contra away
  have absent : M 0 ≠ some 0 ∧ M 1 ≠ some 1 := by
    rcases hm.2.1 _ (mem_couples.mpr (.inl rfl)) with ⟨h₀, h₁⟩ | ⟨p, hp, h₀, h₁⟩
    · change M 0 = none at h₀
      change M 1 = none at h₁
      simp [h₀, h₁]
    rcases List.mem_append.mp hp with ht | h
    · obtain ⟨e, _, k, _, rfl⟩ := mem_tests.mp ht
      simp only [tester] at h₀ h₁
      simp [h₀, h₁, slot]
    obtain rfl := List.mem_singleton.mp h
    exact (away ⟨h₀, h₁⟩).elim
  have h4 := hm.1 (4, [0, 1]) List.mem_cons_self
  change (match M 4 with | none => True | some h => h ∈ ([0, 1] : List ℕ)) at h4
  have single (h) (he : M 4 = some h) : h ∈ ([0, 1] : List ℕ) := by rwa [he] at h4
  have occ {r h} (hr : r ∈ assigned (market n es) M h) := occupant hw hm hr
  have mem (r h) (hr : r ∈ [2, 3, 4]) (he : M r = some h) :
      r ∈ assigned (market n es) M h := by
    refine List.mem_filter.mpr ⟨?_, decide_eq_true he⟩
    rw [people]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  rcases hm.2.1 _ (mem_couples.mpr (.inr (.inl rfl))) with ⟨h₂, h₃⟩ | ⟨p, hp, h₂, h₃⟩
  · change M 2 = none at h₂
    change M 3 = none at h₃
    by_cases h : M 4 = some 0
    · apply st.2.2
      refine ⟨guard, mem_couples.mpr (.inr (.inl rfl)), (0, 1), List.mem_cons_self,
        by simp [guard, h₂], by simp [guard, h₃], by simp [guard, CouplePrefers, h₂],
        .inl ⟨Nat.zero_ne_one, .inr ⟨4, mem 4 0 (by decide) h, ?_⟩, .inl ?_⟩⟩
      · change Prefers [0, 2, 4] 2 4
        simp [Prefers]
      · have empty : assigned (market n es) M 1 = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro r hr
          have ha : r ∈ [1, 4, 3] := occ hr
          have he := of_decide_eq_true (List.mem_filter.mp hr).2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact absent.2 he
          · simp [h] at he
          · simp [h₃] at he
        change (assigned (market n es) M 1).length < 1
        simp [empty]
    · apply st.1
      refine ⟨(4, [0, 1]), List.mem_cons_self, 0, List.mem_cons_self, ?_, .inl ?_⟩
      · cases he : M 4 with
        | none => trivial
        | some j =>
          have hj := single j he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl
          · exact (h he).elim
          · simp [Prefers]
      · have empty : assigned (market n es) M 0 = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro r hr
          have ha : r ∈ [0, 2, 4] := occ hr
          have he := of_decide_eq_true (List.mem_filter.mp hr).2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact absent.1 he
          · simp [h₂] at he
          · exact h he
        change (assigned (market n es) M 0).length < 1
        simp [empty]
  · obtain rfl := List.mem_singleton.mp hp
    change M 2 = some 0 at h₂
    change M 3 = some 1 at h₃
    have unplaced : M 4 = none := by
      cases he : M 4 with
      | none => rfl
      | some j =>
        have hj := single j he
        have tooMany (r : ℕ) (hr : r = 2 ∨ r = 3) (hrj : M r = some j) (hj' : j < 2) : False := by
          have hnd : [r, 4].Nodup := by simp; omega
          have sub : [r, 4] ⊆ assigned (market n es) M j := by
            simp [mem _ _ (by simp; tauto : r ∈ [2, 3, 4]) hrj, mem 4 j (by decide) he]
          have ht := (hnd.length_le_of_subset sub).trans (hm.2.2 j (by rw [market_length]; omega))
          interval_cases j <;> exact (by change 2 ≤ 1 at ht; omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact (tooMany 2 (.inl rfl) h₂ (by decide)).elim
        · exact (tooMany 3 (.inr rfl) h₃ (by decide)).elim
    apply st.1
    refine ⟨(4, [0, 1]), List.mem_cons_self, 1, by simp, by simp [unplaced],
      .inr ⟨3, mem 3 1 (by decide) h₃, ?_⟩⟩
    change Prefers [1, 4, 3] 4 3
    simp [Prefers]

private theorem slot_only (hw : WellFormed (market n es)) (hm : IsMatching (market n es) M)
    (home : M 0 = some 0 ∧ M 1 = some 1) (hv : v < n) (hk : k < 3) {r : ℕ}
    (hr : r ∈ assigned (market n es) M (slot v k)) : r = a v ∨ r = b v := by
  have hp := (local_prefs hv hk).mp (occupant hw hm hr)
  have he := of_decide_eq_true (List.mem_filter.mp hr).2
  rcases hp with h | h | rfl | rfl
  · exact .inl h
  · exact .inr h
  · simp [home.1, slot] at he
  · simp [home.2, slot] at he

private theorem read_colors (hw : WellFormed (market n es))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : HospitalsResidentsWithCouplesFeasible (market n es)) : ∃ f, ColProper f es := by
  obtain ⟨M, hm, st⟩ := hf
  have home := tester_home hw hm st
  have vacant (v : ℕ) : ∃ i : Fin 3, v < n → Undersubscribed (market n es) M (slot v i) := by
    by_cases hv : v < n
    · have free (i : Fin 3) (ha : M (a v) ≠ some (slot v i))
          (hb : M (b v) ≠ some (slot v i)) : Undersubscribed (market n es) M (slot v i) := by
        have empty : assigned (market n es) M (slot v i) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro r hr
          have he := of_decide_eq_true (List.mem_filter.mp hr).2
          rcases slot_only hw hm home hv i.isLt hr with rfl | rfl
          · exact ha he
          · exact hb he
        rw [Undersubscribed, empty, (slot_info hv i.isLt).1]
        decide
      rcases hm.2.1 _ (mem_couples.mpr (.inr (.inr ⟨v, hv, rfl⟩))) with
        ⟨ha, hb⟩ | ⟨p, hp, ha, hb⟩
      · simp only [vertex] at ha hb
        exact ⟨0, fun _ => free 0 (by simp [ha]) (by simp [hb])⟩
      · simp only [vertex, List.mem_cons, List.not_mem_nil, or_false] at hp
        simp only [vertex] at ha hb
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, fun _ => free 0 (by simp [ha, slot]) (by simp [hb, slot])⟩
        · exact ⟨1, fun _ => free 1 (by simp [ha, slot]) (by simp [hb, slot])⟩
        · exact ⟨2, fun _ => free 2 (by simp [ha, slot]) (by simp [hb, slot])⟩
    exact ⟨0, fun h => (hv h).elim⟩
  choose f hf using vacant
  refine ⟨f, fun e he eq => st.2.2 ?_⟩
  obtain ⟨hu, hv, hne⟩ := hb e he
  let p := (slot e.1 (f e.1), slot e.2 (f e.1))
  have hp : p ∈ tests n es := mem_tests.mpr ⟨e, List.mem_append_right _ he, _, (f e.1).isLt, rfl⟩
  have ht : p ∈ (tester n es).2 := List.mem_append_left _ hp
  refine ⟨tester n es, mem_couples.mpr (.inl rfl), p, ht, by simp [tester, home.1, p, slot],
    by simp [tester, home.2, p, slot], ?_, .inl ⟨?_, .inl (hf _ hu), .inl ?_⟩⟩
  · simp only [CouplePrefers, tester, home.1, home.2]
    refine ⟨ht, List.mem_append_right _ List.mem_cons_self, ?_⟩
    rw [List.idxOf_append_of_mem hp, List.idxOf_append_of_notMem not_home]
    simpa using List.idxOf_lt_length_iff.mpr hp
  · simp [p, slot, hne]
  · dsimp [p]
    rw [eq]
    exact hf _ hv

/-! ### Placing couples from a coloring -/

private def place (f : ℕ → Fin 3) (r : ℕ) : Option ℕ :=
  if r < 2 then some r else if r < 5 then none else
    let v := (r - 5) / 2
    some (slot v (((f v).val + 1 + (r - 5) % 2) % 3))

variable {f : ℕ → Fin 3}

private theorem place_a (f : ℕ → Fin 3) (v : ℕ) :
    place f (a v) = some (slot v (((f v).val + 1) % 3)) := by
  simp only [place, a, ite_eq_right (show ¬2 * v + 5 < 2 by omega),
    ite_eq_right (show ¬2 * v + 5 < 5 by omega), show (2 * v + 5 - 5) / 2 = v by omega,
    show (2 * v + 5 - 5) % 2 = 0 by omega, Nat.add_zero]

private theorem place_b (f : ℕ → Fin 3) (v : ℕ) :
    place f (b v) = some (slot v (((f v).val + 2) % 3)) := by
  simp only [place, b, ite_eq_right (show ¬2 * v + 6 < 2 by omega),
    ite_eq_right (show ¬2 * v + 6 < 5 by omega), show (2 * v + 6 - 5) / 2 = v by omega,
    show (2 * v + 6 - 5) % 2 = 1 by omega]

private theorem unique_place {r s h : ℕ} (hr : place f r = some h) (hs : place f s = some h) :
    r = s := by
  simp only [place, slot] at hr hs
  split_ifs at hr hs <;> simp only [Option.some.injEq] at hr hs <;> try omega
  have he : (r - 5) / 2 = (s - 5) / 2 := by omega
  rw [he] at hr
  omega

private theorem placed {h r : ℕ} (hr : r ∈ residents (market n es)) (he : place f r = some h) :
    assigned (market n es) (place f) h = [r] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (nodup_people.filter _) (List.nodup_singleton _)).mpr
  intro s
  rw [List.mem_singleton, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => unique_place h.2 he, by rintro rfl; exact ⟨hr, he⟩⟩

private theorem placed_a (hv : v < n) :
    assigned (market n es) (place f) (slot v (((f v).val + 1) % 3)) = [a v] := by
  apply placed _ (place_a _ _)
  rw [people]
  have hr : a v ∈ (List.range n).flatMap (fun u => [a u, b u]) :=
    List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_cons_self⟩
  exact List.mem_append_right [4, 0, 1, 2, 3] hr

private theorem placed_b (hv : v < n) :
    assigned (market n es) (place f) (slot v (((f v).val + 2) % 3)) = [b v] := by
  apply placed _ (place_b _ _)
  rw [people]
  have hr : b v ∈ (List.range n).flatMap (fun u => [a u, b u]) :=
    List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, by simp⟩
  exact List.mem_append_right [4, 0, 1, 2, 3] hr

private theorem placed_zero : assigned (market n es) (place f) 0 = [0] :=
  placed (by simp [people]) rfl

private theorem placed_one : assigned (market n es) (place f) 1 = [1] :=
  placed (by simp [people]) rfl

private theorem matching (hw : WellFormed (market n es)) (f : ℕ → Fin 3) :
    IsMatching (market n es) (place f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    trivial
  · intro c hc
    rcases mem_couples.mp hc with rfl | rfl | ⟨v, _, rfl⟩
    · exact .inr ⟨(0, 1), List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨(slot v (((f v).val + 1) % 3), slot v (((f v).val + 2) % 3)),
        ?_, place_a f v, place_b f v⟩
      have h : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 := by omega
      rcases h with h | h | h <;> simp [vertex, h]
  · intro h hh
    have pos : 0 < capacity (market n es) h := by
      rw [capacity, List.getD_eq_getElem _ _ hh]
      exact (hw.1 _ (List.getElem_mem hh)).1
    by_cases hn : assigned (market n es) (place f) h = []
    · simp [hn]
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨hr, he⟩ := List.mem_filter.mp hr
    rw [placed hr (of_decide_eq_true he)]
    exact pos

-- The testers rank below both local residents. They can move to a slot only if it is free.
private theorem no_priority (hw : WellFormed (market n es)) (hv : v < n) (hk : k < 3)
    {r : ℕ} (hr : r = 0 ∨ r = 1) :
    ¬ PrefersToSome (market n es) (slot v k) r (assigned (market n es) (place f) (slot v k)) := by
  rintro ⟨s, hs, hp⟩
  have ho := slot_only hw (matching hw f) ⟨rfl, rfl⟩ hv hk hs
  rw [(slot_info hv hk).2] at hp
  unfold ranking at hp
  split at hp <;> rcases ho with rfl | rfl <;> rcases hr with rfl | rfl <;>
    simp [Prefers, a, b] at hp

private theorem vacancy_color (hv : v < n) (hk : k < 3)
    (hu : Undersubscribed (market n es) (place f) (slot v k)) : (f v).val = k := by
  rw [Undersubscribed, (slot_info hv hk).1] at hu
  by_contra hne
  have cases : k = ((f v).val + 1) % 3 ∨ k = ((f v).val + 2) % 3 := by omega
  rcases cases with rfl | rfl
  · simp [placed_a hv] at hu
  · simp [placed_b hv] at hu

-- At a vertex, a better pair would have to displace one of the couple's own members
-- from a hospital where that member is ranked first.
private theorem vertex_refusal (hv : v < n) {p : Edge} (hp : p ∈ (vertex v).2)
    (hbetter : CouplePrefers (place f) (vertex v) p) :
    p.1 ≠ p.2 ∧
    (¬ (Undersubscribed (market n es) (place f) p.1 ∨
        PrefersToSome (market n es) p.1 (a v) (assigned (market n es) (place f) p.1)) ∨
     ¬ (Undersubscribed (market n es) (place f) p.2 ∨
        PrefersToSome (market n es) p.2 (b v) (assigned (market n es) (place f) p.2))) := by
  have ha := placed_a (f := f) (es := es) hv
  have hb := placed_b (f := f) (es := es) hv
  have h : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 := by omega
  simp only [vertex, List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [CouplePrefers, vertex, place_a, place_b] at hbetter
  rcases h with h | h | h <;> rcases hp with rfl | rfl | rfl <;>
    simp [h, Prefers, slot] at hbetter
  · refine ⟨by simp [slot], .inr ?_⟩
    have hi := slot_info (es := es) hv (by decide : 2 < 3)
    simp only [h] at ha
    change assigned _ _ (slot v 2) = _ at ha
    simp [Undersubscribed, PrefersToSome, Prefers, ha, hi.1, hi.2, ranking]
  · refine ⟨by simp [slot], .inl ?_⟩
    have hi := slot_info (es := es) hv (by decide : 1 < 3)
    simp only [h] at hb
    change assigned _ _ (slot v 1) = _ at hb
    simp [Undersubscribed, PrefersToSome, Prefers, hb, hi.1, hi.2, ranking]
  · refine ⟨by simp [slot], .inr ?_⟩
    have hi := slot_info (es := es) hv (by decide : 0 < 3)
    simp only [h] at ha
    change assigned _ _ (slot v 0) = _ at ha
    simp [Undersubscribed, PrefersToSome, Prefers, ha, hi.1, hi.2, ranking]

private theorem no_one_move (n : ℕ) (es : List Edge) (f : ℕ → Fin 3) :
    ¬ BlockedByCoupleAndHospital (market n es) (place f) := by
  rintro ⟨c, hc, h⟩
  rcases mem_couples.mp hc with rfl | rfl | ⟨v, _, rfl⟩
  · have both (p : Edge) (hp : p ∈ (tester n es).2)
        (hbetter : Prefers (tester n es).2 p (0, 1)) : p.1 ≠ 0 ∧ p.2 ≠ 1 := by
      rcases List.mem_append.mp hp with ht | he
      · obtain ⟨e, _, i, _, rfl⟩ := mem_tests.mp ht
        simp [slot]
      obtain rfl := List.mem_singleton.mp he
      exact (lt_irrefl _ hbetter.2.2).elim
    simp only [show place f (tester n es).1.1 = some 0 from rfl,
      show place f (tester n es).1.2 = some 1 from rfl] at h
    rcases h with ⟨p, hp, h, hbetter, _⟩ | ⟨p, hp, h, hbetter, _⟩
    · exact (both p hp hbetter).2 h
    · exact (both p hp hbetter).1 h
  · exact h
  · simp only [vertex, place_a, place_b] at h
    have he : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 := by omega
    rcases he with he | he | he <;> simp [he, Prefers, slot] at h

private theorem stable (hw : WellFormed (market n es))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hf : ColProper f es) :
    IsMMStable (market n es) (place f) := by
  refine ⟨?_, no_one_move _ _ _, ?_⟩
  · rintro ⟨s, hs, h, hh, _, offer⟩
    obtain rfl := List.mem_singleton.mp hs
    change h ∈ [0, 1] at hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;>
      simp only [Undersubscribed, PrefersToSome, placed_zero, placed_one] at offer <;>
      simp [Prefers, hospitalPrefs, capacity, market] at offer
  rintro ⟨c, hc, p, hp, hx, _, better, accept⟩
  rcases mem_couples.mp hc with rfl | rfl | ⟨v, hv, rfl⟩
  · rcases List.mem_append.mp hp with ht | he
    · obtain ⟨e, he, k, hk, rfl⟩ := mem_tests.mp ht
      obtain ⟨hu, hv⟩ := arc_bounds hb he
      have first := no_priority (f := f) hw hu hk (Or.inl rfl : 0 = 0 ∨ 0 = 1)
      have second := no_priority (f := f) hw hv hk (Or.inr rfl : 1 = 0 ∨ 1 = 1)
      rcases accept with ⟨hne, left, right⟩ | ⟨_, h⟩ | ⟨eq, _, h | h⟩ | ⟨_, _, r, hr, h, _⟩
      · have eq := Fin.ext ((vacancy_color hu hk (left.resolve_right first)).trans
          (vacancy_color hv hk (right.resolve_right second)).symm)
        rcases List.mem_append.mp he with loop | edge
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp loop
          exact hne rfl
        exact hf e edge eq
      · dsimp only at h
        rw [(slot_info hu hk).1] at h
        omega
      · exact first h
      · rw [eq] at h
        exact second h
      · exact first ⟨r, hr, h⟩
    · obtain rfl := List.mem_singleton.mp he
      exact hx rfl
  · obtain rfl := List.mem_singleton.mp hp
    rcases accept with ⟨_, h, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩
    · simp only [Undersubscribed, PrefersToSome, placed_zero] at h
      simp [market, guard, capacity, hospitalPrefs, Prefers] at h
    all_goals exact Nat.zero_ne_one eq
  · obtain ⟨hne, refuse⟩ := vertex_refusal (es := es) hv hp better
    rcases accept with ⟨_, left, right⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩
    · exact refuse.elim (· left) (· right)
    all_goals exact hne eq

/-! ### Polynomial time on the binary market encoding -/

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding
open GraphColoring.Hardness GraphColoring.Transducer

private theorem polyVertex : PolyRaw vertex := by
  have ha : PolyRaw a := ((PolyRaw.const 2).natMul PolyRaw.id).natAdd (.const 5)
  have hb : PolyRaw b := ((PolyRaw.const 2).natMul PolyRaw.id).natAdd (.const 6)
  have hs (k : ℕ) : PolyRaw (fun v => slot v k) :=
    (((PolyRaw.const 3).natMul PolyRaw.id).natAdd (.const k)).natAdd (.const 2)
  exact (ha.pair hb).pair (((hs 1).pair (hs 2)).cons (((hs 2).pair (hs 0)).cons
    (((hs 0).pair (hs 1)).singleton)))

private theorem polyRow : PolyRaw row := by
  have hv : PolyRaw (fun j : ℕ => j / 3) := PolyRaw.id.natDiv (.const 3)
  have ha : PolyRaw (fun j : ℕ => a (j / 3)) := ((PolyRaw.const 2).natMul hv).natAdd (.const 5)
  have hb : PolyRaw (fun j : ℕ => b (j / 3)) := ((PolyRaw.const 2).natMul hv).natAdd (.const 6)
  have hk : PolyRaw (fun j : ℕ => j % 3) :=
    (PolyRaw.id.pair (.const 3)).comp BinaryNatArith.natMod_raw
  have test := (hk.pair (.const 1)).comp PolyRaw.natEq
  have rank := test.ite (hb.cons (ha.cons (.const [0, 1]))) (ha.cons (hb.cons (.const [0, 1])))
  exact ((PolyRaw.const 1).pair rank).congr fun j => by simp [row, ranking]

private theorem polyEdge : PolyRaw (fun e : Edge =>
    (List.range 3).map fun k => (slot e.1 k, slot e.2 k)) := by
  have hi : PolyRaw (fun p : Edge × ℕ => p.1.1) := PolyRaw.fst.comp .fst
  have hj : PolyRaw (fun p : Edge × ℕ => p.1.2) := PolyRaw.fst.comp .snd
  refine PolyRaw.listMap (f := fun (e : Edge) k => (slot e.1 k, slot e.2 k)) (.const _) ?_
  exact ((((PolyRaw.const 3).natMul hi).natAdd .snd).natAdd (.const 2)).pair
    ((((PolyRaw.const 3).natMul hj).natAdd .snd).natAdd (.const 2))

-- Keep the unary graph word alongside the simple graph produced by the GRAPH COLORING
-- transducer. Three times the word length suffices for all its vertices, including new ones.
-- This avoids enumerating a range given by an unbounded binary input.
private abbrev Input := List Bool × GraphColoring.GraphColoringInstance

private theorem polyMarket : PolyRaw (fun x : Input => market (3 * x.1.length) x.2.2.1) := by
  have hl : PolyRaw (fun x : Input => x.1.length) := PolyRaw.fst.comp .length
  have hn := (PolyRaw.const 3).natMul hl
  have bound (x : Input) : x.1.length ≤ (bitEncode x).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list x.1
    omega
  have vs := hn.range (Polynomial.C 3 * Polynomial.X)
    (fun x => by simpa using Nat.mul_le_mul_left 3 (bound x))
  have hs := ((PolyRaw.const 3).natMul hn).range (Polynomial.C 3 * (Polynomial.C 3 * Polynomial.X))
    (fun x => by simpa using Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 3 (bound x)))
  have edges : PolyRaw (fun x : Input => x.2.2.1) := PolyRaw.snd.comp .snd_fst
  have loops := vs.listMap (f := fun _ v => (v, v)) (.pair .snd .snd)
  have checks : PolyRaw (fun x : Input => tests (3 * x.1.length) x.2.2.1) :=
    (loops.append edges).listFlatMap
      (f := fun _ (e : Edge) => (List.range 3).map fun k => (slot e.1 k, slot e.2 k))
      (.comp .snd polyEdge)
  have mon : PolyRaw (fun x : Input => tester (3 * x.1.length) x.2.2.1) :=
    (PolyRaw.const ((0, 1) : Edge)).pair (checks.append (.const [(0, 1)]))
  have rows := hs.listMap (f := fun _ => row) (.comp .snd polyRow)
  have couples := vs.listMap (f := fun _ => vertex) (.comp .snd polyVertex)
  exact ((PolyRaw.const (1, [0, 2, 4])).cons ((PolyRaw.const (1, [1, 4, 3])).cons rows)).pair
    ((PolyRaw.const [(4, [0, 1])]).pair (mon.cons ((PolyRaw.const guard).cons couples)))

private theorem enough_vertices (n : ℕ) (es : List Edge) :
    n + 3 * es.length ≤ 3 * (encodeE n es).length := by
  induction es with
  | nil => simp [encodeE]; omega
  | cons e es ih => simp [encodeE] at ih ⊢; omega

private theorem correct (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = hospitalsResidentsWithCouplesDec
      (bitEncode (market (3 * (encodeE n es).length) (gad n es))) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  obtain ⟨hd, he⟩ := gad_good n es n le_rfl hr
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e h => ⟨(he e h).2.1, (he e h).2.2.1, (he e h).2.2.2.1⟩
  have bound := enough_vertices n es
  have hm : ∀ e ∈ gad n es, e.1 < 3 * (encodeE n es).length ∧
      e.2 < 3 * (encodeE n es).length ∧ e.1 ≠ e.2 := fun e h =>
    ⟨(hg e h).1.trans_le bound, (hg e h).2.1.trans_le bound, (hg e h).2.2⟩
  have hw := valid hd hm
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, ← colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hg]
  simp only [hospitalsResidentsWithCouplesDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  exact ⟨fun ⟨f, hf⟩ => ⟨place f, matching hw f,
    stable hw (fun e h => ⟨(hm e h).1, (hm e h).2.1⟩) hf⟩, read_colors hw hm⟩

/-- **SAT reduces to HOSPITALS/RESIDENTS WITH COUPLES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Ronn (1990); McDermid and Manlove (2010); Biró, Manlove and
McBride (2014), Definition 1 and Theorem 1. -/
public theorem satDec_polyManyOneRed_hospitalsResidentsWithCouples :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hospitalsResidentsWithCouplesDec := by
  obtain ⟨F, hF, henc⟩ := polyMarket
  have packed := FrameLoop.polyPack
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode (α := List Bool)) isPolyTime_convF
  refine ⟨_, isPolyTime_reduceCol.comp (packed.comp hF), fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol]
  simp only [Function.comp_apply, hx, convF_encodeE]
  rw [← PolyRaw.encode_pair, henc]
  exact correct hb

end MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples
