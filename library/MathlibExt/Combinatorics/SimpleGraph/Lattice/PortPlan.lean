/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TreeExits

/-!
# Reducing a labeled square lattice to ordered ports

Assign a label to each used edge. A word records the labels of the open ends, in
boundary order. Visiting a marked site uses one end and emits at most three in its
place. Unmarked sites with two equal labels simply pass the label on. When all ends
are paired, the nesting of the boundary permits closing adjacent equal labels.
-/

@[expose] public section

namespace StatMech.Lattice

variable {α : Type*}

/-- A sequence of port operations starting with a given list of labels, visiting each
site in the given finite set once, and ending with no open ports. `I x w` specifies
which incident label lists are allowed at `x`, including the incoming label if any. -/
inductive PortPlan (I : Site 2 → List α → Prop) : Finset (Site 2) → List α → Prop where
  | done : PortPlan I ∅ []
  | start {S x t} (fresh : x ∉ S) (bound : t.length ≤ 4) (inc : I x t)
      (next : PortPlan I S t) : PortPlan I (insert x S) []
  | visit {S x t} (l r : List α) (a : α) (fresh : x ∉ S) (bound : t.length ≤ 3)
      (inc : I x (a :: t)) (next : PortPlan I S (l ++ t ++ r)) :
      PortPlan I (insert x S) (l ++ a :: r)
  | close {S} (l r : List α) (a : α) (next : PortPlan I S (l ++ r)) :
      PortPlan I S (l ++ a :: a :: r)

variable {I : Site 2 → List α → Prop} {C : Dart → Option α}
  {S M : Finset (Site 2)} {L : List Dart}

private lemma close_interval (hC : ∀ e : Dart, C e.rev = C e) (h : ExitBoundary S L)
    (m : List Dart) (hi : m <:+: L) (hm : ∀ d ∈ m, C d ≠ none → d.rev ∈ m)
    (l r : List α) (hp : PortPlan I M (l ++ r)) : PortPlan I M (l ++ m.filterMap C ++ r) := by
  match m with
  | [] => simpa using hp
  | d :: ds =>
    have hn := h.nodup.sublist hi.sublist
    cases hc : C d with
    | none =>
      rw [List.filterMap_cons_none hc]
      refine close_interval hC h ds (List.IsInfix.trans ⟨[d], [], by simp⟩ hi) ?_ l r hp
      intro e he hec
      rcases List.mem_cons.mp (hm e (by simp [he]) hec) with eq | hr
      · exact (hec ((hC e).symm.trans (eq ▸ hc))).elim
      · exact hr
    | some a =>
      have hne : d.rev ≠ d := fun e => d.adj.ne (congrArg Dart.tail e).symm
      have hr := (List.mem_cons.mp (hm d (by simp) (by simp [hc]))).resolve_left hne
      obtain ⟨u, v, heq⟩ := List.mem_iff_append.mp hr
      rw [heq] at hi hn hm ⊢
      have iu : d :: (u ++ [d.rev]) <:+: L := List.IsInfix.trans ⟨[], v, by simp⟩ hi
      have hu (e : Dart) (he : e ∈ u) (hec : C e ≠ none) : e.rev ∈ u := by
        apply h.nested iu he
        exact h.source e.rev (hi.sublist.subset (hm e (by simp [he]) hec))
      have hv (e : Dart) (he : e ∈ v) (hec : C e ≠ none) : e.rev ∈ v := by
        have hr' := hm e (by simp [he]) hec
        rw [List.nodup_cons, List.nodup_append, List.nodup_cons] at hn
        simp only [List.mem_cons, List.mem_append] at hr'
        rcases hr' with heq | he' | heq | hv'
        · have heb : e = d.rev := congrArg Dart.rev heq
          exact (hn.2.2.1.1 (heb ▸ he)).elim
        · have hh := hu _ he' (by rwa [hC])
          exact (hn.2.2.2 _ hh e (by simp [he]) rfl).elim
        · have heb : e = d := congrArg Dart.rev heq
          exact (hn.1 (by simp [← heb, he])).elim
        · exact hv'
      have ihv := close_interval hC h v (List.IsInfix.trans ⟨d :: (u ++ [d.rev]), [],
        by simp⟩ hi) hv l r hp
      rw [List.filterMap_cons_some hc, List.filterMap_append,
        List.filterMap_cons_some ((hC d).trans hc)]
      have ih := close_interval hC h u (List.IsInfix.trans ⟨[d], d.rev :: v,
        by simp⟩ hi) hu (l ++ [a]) (a :: (v.filterMap C ++ r)) (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            PortPlan.close l (v.filterMap C ++ r) a (by simpa [List.append_assoc] using ihv))
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih
termination_by m.length
decreasing_by
  · simp
  · simp [heq]; omega
  · simp [heq]

/-- Once no labeled exit points outside the visited set, its boundary word can be
removed using adjacent pairs alone, before executing any plan starting at the empty word. -/
theorem ExitBoundary.close_ports (h : ExitBoundary S L) (hC : ∀ e : Dart, C e.rev = C e)
    (hi : ∀ d ∈ L, C d ≠ none → d.head ∈ S) (hp : PortPlan I M []) :
    PortPlan I M (L.filterMap C) := by
  simpa using close_interval hC h L ⟨[], [], by simp⟩
    (fun d hd hc => h.inside _ hd (hi d hd hc)) [] [] hp

/-- Label lists obtained by reading all outgoing darts of `x`, in any order, and
omitting unused directions. -/
def IncidentPorts (C : Dart → Option α) (x : Site 2) (w : List α) : Prop :=
  ∃ t : List Dart, t.Nodup ∧ (∀ d, d ∈ t ↔ d.tail = x) ∧ t.filterMap C = w

private lemma visit_sites (hC : ∀ e : Dart, C e.rev = C e)
    (hu : ∀ x ∉ M, ∀ a t, IncidentPorts C x (a :: t) → t = [a])
    (R : Finset (Site 2)) {S : Finset (Site 2)} {L : List Dart} (h : ExitBoundary S L)
    (hd : ∀ x ∈ S, x ∉ R)
    (hc : ∀ e : Dart, C e ≠ none → e.tail ∈ S ∨ e.tail ∈ R → e.head ∈ S ∨ e.head ∈ R) :
    PortPlan (IncidentPorts C) (R ∩ M) (L.filterMap C) := by
  classical
  by_cases hex : ∃ d ∈ L, C d ≠ none ∧ d.head ∉ S
  · obtain ⟨d, he, hne, hnew⟩ := hex
    have hR := (hc d hne (.inl (h.source d he))).resolve_left hnew
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp he
    obtain ⟨t, ht, hm, hb⟩ := h.attach hnew
    have ih := visit_sites hC hu (R.erase d.head) hb (by
      intro x hx hx'
      obtain ⟨h₁, h₂⟩ := Finset.mem_erase.mp hx'
      exact hd x ((Finset.mem_insert.mp hx).resolve_left h₁) h₂) (by
        intro e hw hy
        simp only [Finset.mem_insert, Finset.mem_erase] at hy ⊢
        by_cases hz : e.head = d.head
        · exact .inl (.inl hz)
        have hh : e.tail ∈ S ∨ e.tail ∈ R := by
          rcases hy with (eq | hy) | hy
          · exact .inr (eq.symm ▸ hR)
          · exact .inl hy
          · exact .inr hy.2
        exact (hc e hw hh).elim (fun h' => .inl (.inr h')) (fun h' => .inr ⟨hz, h'⟩))
    obtain ⟨a, ha⟩ : ∃ a, C d = some a := by
      cases heq : C d with
      | none => exact (hne heq).elim
      | some a => exact ⟨a, rfl⟩
    have inc : IncidentPorts C d.head (a :: t.filterMap C) := by
      refine ⟨d.rev :: t, List.nodup_cons.mpr ⟨by simp [hm], ?_⟩, ?_,
        List.filterMap_cons_some ((hC d).trans ha)⟩
      · exact hb.nodup.of_append_left.of_append_right
      · intro e
        rw [List.mem_cons, hm]
        constructor
        · rintro (rfl | he')
          · rfl
          · exact he'.1
        · intro he'
          exact or_iff_not_imp_left.mpr fun hn => ⟨he', hn⟩
    rw [List.filterMap_append, List.filterMap_cons_some ha]
    rw [Finset.erase_inter, List.filterMap_append, List.filterMap_append] at ih
    by_cases hmark : d.head ∈ M
    · have hv := Finset.mem_inter.mpr ⟨hR, hmark⟩
      have p := PortPlan.visit (l.filterMap C) (r.filterMap C) a (Finset.notMem_erase _ _)
        ((List.length_filterMap_le C t).trans ht.le) inc ih
      rwa [Finset.insert_erase hv] at p
    · rw [Finset.erase_eq_of_notMem (fun h' => hmark (Finset.mem_inter.mp h').2),
        hu _ hmark _ _ inc, List.append_assoc] at ih
      exact ih
  · have hall (e : Dart) (he : e ∈ L) (hw : C e ≠ none) : e.head ∈ S := by
      by_contra hn
      exact hex ⟨e, he, hw, hn⟩
    apply h.close_ports hC hall
    by_cases hdone : R ∩ M = ∅
    · rw [hdone]; exact .done
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
    have hxR := (Finset.mem_inter.mp hx).1
    obtain ⟨b, hb, hn⟩ := exists_singleton_exitBoundary x
    have hrest (e : Dart) (hw : C e ≠ none) (hr : e.tail ∈ R) : e.head ∈ R := by
      apply (hc e hw (.inr hr)).resolve_left
      intro hs
      have he := h.outside e.rev hs (fun h' => hd _ h' hr)
      exact hd _ (hall e.rev he (by rwa [hC])) hr
    have ih := visit_sites hC hu (R.erase x) hb (by simp) (by
      intro e hw hy
      simp only [Finset.mem_singleton, Finset.mem_erase] at hy ⊢
      have ht : e.tail ∈ R := hy.elim (fun heq => heq.symm ▸ hxR) And.right
      exact or_iff_not_imp_left.mpr fun hn' => ⟨hn', hrest e hw ht⟩)
    rw [Finset.erase_inter] at ih
    have inc : IncidentPorts C x (b.filterMap C) := by
      refine ⟨b, hb.nodup, fun e => ⟨fun he => Finset.mem_singleton.mp (hb.source _ he), ?_⟩, rfl⟩
      intro ht
      exact hb.outside _ (Finset.mem_singleton.mpr ht) fun he =>
        e.adj.ne (ht.trans (Finset.mem_singleton.mp he).symm)
    have p := PortPlan.start (Finset.notMem_erase _ _)
      ((List.length_filterMap_le C b).trans hn.le) inc ih
    rwa [Finset.insert_erase hx] at p
termination_by R.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem hR
  · exact Finset.card_erase_lt_of_mem hxR

/-- A finite undirected labeling of the square lattice admits a port plan for its marked
sites if every used unmarked site carries exactly two incidences of a single label.
For a marking by path endpoints, the labels can distinguish segments with the same ends. -/
theorem portPlan_of_lattice (U : Finset (Site 2)) (hM : M ⊆ U)
    (hC : ∀ e : Dart, C e.rev = C e) (hs : ∀ e : Dart, C e ≠ none → e.tail ∈ U)
    (hu : ∀ x ∉ M, ∀ a t, IncidentPorts C x (a :: t) → t = [a]) :
    PortPlan (IncidentPorts C) M [] := by
  have h : ExitBoundary ∅ [] := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  have p := visit_sites hC hu U h (by simp) fun e he _ =>
    .inr (hs e.rev (by rwa [hC]))
  rwa [Finset.inter_eq_right.mpr hM, List.filterMap_nil] at p

end StatMech.Lattice
