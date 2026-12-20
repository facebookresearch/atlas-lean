/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthDefs
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality

/-!
# Ranked bags for TREEWIDTH

Root a decomposition and order vertices by the depth of their first occurrence. The bag of `u`
keeps `u` and just the earlier vertices that occur with `u`. Its earlier vertices occur together
in the bag of the last of them. Conversely those links towards earlier bags form a decomposition
once an empty root is added.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Treewidth

open SimpleGraph TreewidthDuality

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

private theorem common_bag {N : ℕ} {T : SimpleGraph (Fin N)} {β : Fin N → Finset (Fin n)}
    (hT : T.IsTree) (hc : ∀ v, (T.induce {x | v ∈ β x}).Connected)
    (r : Fin N) (m : Fin n → Fin N) (hm : ∀ v, v ∈ β (m v))
    (hmin : ∀ v t, v ∈ β t → T.dist r (m v) ≤ T.dist r t)
    {u v : Fin n} (hd : T.dist r (m v) ≤ T.dist r (m u)) {t : Fin N}
    (hu : u ∈ β t) (hv : v ∈ β t) : v ∈ β (m u) := by
  classical
  obtain ⟨p, hp, hpu⟩ := exists_isPath_mem_support_of_dist_min hT (hc u) (hm u) hu (hmin u)
  obtain ⟨q, hq, hqv⟩ := exists_isPath_mem_support_of_dist_min hT (hc v) (hm v) hv (hmin v)
  have he : q = p := congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path r t).elim ⟨q, hq⟩ ⟨p, hp⟩)
  subst q
  -- The earlier top is on the prefix ending at the later top.
  rw [← p.take_spec hqv, Walk.mem_support_append_iff] at hpu
  rcases hpu with h | h
  · by_cases heq : m u = m v
    · rw [heq]; exact hm v
    let a := p.takeUntil (m v) hqv
    obtain ⟨w, hw, hwlen⟩ := hT.connected.exists_path_of_dist r (m v)
    have ha : a = w := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path r (m v)).elim ⟨a, hp.takeUntil hqv⟩ ⟨w, hw⟩)
    have hs := congrArg Walk.length (a.take_spec h)
    rw [Walk.length_append] at hs
    have hpos : 0 < (a.dropUntil (m u) h).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne heq)
    have hle := T.dist_le (a.takeUntil (m u) h)
    have hlen : a.length = T.dist r (m v) := ha ▸ hwlen
    omega
  · exact mem_of_path_of_connected_induce hT.isAcyclic (hc v) (hm v) hv (hp.dropUntil hqv) h

/-- A decomposition with bags of size at most `k + 1` gives ranks at most `n` and a set of at
most `k` vertices per vertex. Each edge is recorded at an endpoint, and every nonempty set is
contained in a lower-ranked vertex's bag (that vertex together with its set). -/
public theorem TreewidthAtMost.rankedBags (h : TreewidthAtMost G k) :
    ∃ (d : Fin n → ℕ) (B : Fin n → Finset (Fin n)),
      (∀ u, d u ≤ n) ∧ (∀ u, (B u).card ≤ k) ∧
      (∀ u v, G.Adj u v → v ∈ B u ∨ u ∈ B v) ∧
      ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p) := by
  classical
  obtain ⟨N, T, β, ⟨hT, hv, he, hc⟩, hw⟩ := h
  obtain ⟨r⟩ := hT.connected.nonempty
  let m := fun v => Function.argminOn (T.dist r) {x | v ∈ β x} (hv v)
  have hm : ∀ v, v ∈ β (m v) := fun v =>
    Function.argminOn_mem (f := T.dist r) {x | v ∈ β x} (hv v)
  let depth := fun v => T.dist r (m v)
  have hmin : ∀ v t, v ∈ β t → depth v ≤ T.dist r t := fun v _ ht =>
    Function.argminOn_le (f := T.dist r) {x | v ∈ β x} ht
  let before (v u : Fin n) := depth v < depth u ∨ depth v = depth u ∧ v.val < u.val
  let L (u : Fin n) := Finset.univ.filter fun v => before v u
  let d (u : Fin n) := (L u).card
  have hlt (v u : Fin n) (hvu : before v u) : d v < d u := by
    apply Finset.card_lt_card
    simp only [Finset.ssubset_def, Finset.subset_iff, L, Finset.mem_filter, Finset.mem_univ,
      true_and, before] at *
    exact ⟨fun w hw => by omega, fun h => by have := h hvu; omega⟩
  have huniq (v u : Fin n) (hne : v ≠ u) (hle : d v ≤ d u) : d v < d u := by
    apply hlt
    by_contra hnot
    exact (not_lt_of_ge hle) (hlt u v (by unfold before at *; omega))
  have hcommon (u v : Fin n) (hle : d v ≤ d u) {t} (hu : u ∈ β t) (hv : v ∈ β t) :
      v ∈ β (m u) := by
    have hdepth : depth v ≤ depth u := le_of_not_gt fun h => (not_lt_of_ge hle) (hlt u v (.inl h))
    exact common_bag hT hc r m hm hmin hdepth hu hv
  let B (u : Fin n) := (β (m u)).filter fun v => d v < d u
  refine ⟨d, B, fun u => by simpa [d] using (L u).card_le_univ, ?_, ?_, ?_⟩
  · intro u
    have hs : insert u (B u) ⊆ β (m u) := Finset.insert_subset (hm u) (Finset.filter_subset ..)
    have hcard := (Finset.card_le_card hs).trans (hw (m u))
    rw [Finset.card_insert_of_notMem (by simp [B])] at hcard
    omega
  · intro u v huv
    obtain ⟨t, hu, hv⟩ := he u v huv
    rcases le_total (d v) (d u) with hle | hle
    · exact Or.inl (Finset.mem_filter.mpr ⟨hcommon u v hle hu hv, huniq v u huv.ne.symm hle⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hcommon v u hle hv hu, huniq u v huv.ne hle⟩)
  · intro u
    rcases (B u).eq_empty_or_nonempty with h0 | hne
    · exact Or.inl h0
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (B u) d hne
    obtain ⟨hpm, hpd⟩ := Finset.mem_filter.mp hp
    refine Or.inr ⟨p, hpd, fun v hv => Finset.mem_insert.mpr ?_⟩
    by_cases h : v = p
    · exact Or.inl h
    have hle := hmax v hv
    exact Or.inr (Finset.mem_filter.mpr
      ⟨hcommon p v hle hpm (Finset.mem_filter.mp hv).1, huniq v p h hle⟩)

/-- Ranked bags covering every edge give a tree decomposition of width at most `k` if each
bag adds at most `k` vertices to its owner and that set is empty or included in some
lower-ranked bag. The extra empty root also handles the graph on no vertices. -/
public theorem treewidthAtMost_of_rankedBags (d : Fin n → ℕ) (B : Fin n → Finset (Fin n))
    (hw : ∀ u, (B u).card ≤ k) (he : ∀ u v, G.Adj u v → v ∈ B u ∨ u ∈ B v)
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) : TreewidthAtMost G k := by
  classical
  let β : Fin (n + 1) → Finset (Fin n) := Fin.cases ∅ (fun v => insert v (B v))
  let rank : Fin (n + 1) → ℕ := Fin.cases 0 (fun v => d v + 1)
  have choosePar (u : Fin n) : ∃ p, rank p < rank u.succ ∧ B u ⊆ β p := by
    rcases hp u with h | ⟨p, hd, hs⟩
    · exact ⟨0, by simp [rank], by simp [h]⟩
    · exact ⟨p.succ, by simpa [rank] using hd, by simpa [β] using hs⟩
  choose par hpar using choosePar
  let F : ParentTree := {
    Node := Fin (n + 1)
    root := 0
    parent := Fin.cases 0 par
    depth := rank
    fixed := rfl
    down := by
      intro t
      cases t using Fin.cases with
      | zero => exact fun h => (h rfl).elim
      | succ u => exact fun _ => (hpar u).1 }
  have own (u : Fin n) : u ∈ β u.succ := by simp [β]
  refine ⟨n + 1, F.graph, β, ⟨F.isTree, fun v => ⟨v.succ, own v⟩, ?_, ?_⟩, ?_⟩
  · intro u v huv
    rcases he u v huv with h | h
    · exact ⟨u.succ, own u, by simp [β, h]⟩
    · exact ⟨v.succ, by simp [β, h], own v⟩
  · intro v
    let S := {x | v ∈ β x}
    let root : S := ⟨v.succ, own v⟩
    have reach : ∀ x : S, (F.graph.induce S).Reachable root x := by
      intro z
      induction z using (measure (fun x : S => rank x.val)).wf.induction
      rename_i x ih
      by_cases hx : x.val = v.succ
      · rw [show x = root from Subtype.ext hx]
      have step : x.val ≠ F.root ∧ F.parent x.val ∈ S := by
        obtain ⟨x, h⟩ := x
        change v ∈ β x at h
        cases x using Fin.cases with
        | zero => simp [β] at h
        | succ u =>
          simp only [β, Fin.cases_succ, Finset.mem_insert] at h
          have hne : v ≠ u := fun e => hx (congrArg Fin.succ e.symm)
          exact ⟨Fin.succ_ne_zero _, (hpar u).2 (h.resolve_left hne)⟩
      let y : S := ⟨_, step.2⟩
      have hadj : (F.graph.induce S).Adj y x := (F.adj_parent step.1).symm
      exact (ih y (F.down _ step.1)).trans hadj.reachable
    exact (connected_iff_exists_forall_reachable ..).mpr ⟨root, reach⟩
  · intro x
    cases x using Fin.cases with
    | zero => simp [β]
    | succ u =>
      simp only [β, Fin.cases_succ]
      exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (hw u) 1)

end MetaMathlibExt.Complexity.NPComplete.Treewidth
