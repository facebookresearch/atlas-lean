/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import Mathlib.Data.Finset.Preimage

/-!
# The incidence graph for DOMINATING SET

Add a hub `0` adjacent to a leaf `1` and all the original vertices (shifted by two).
Each edge gets a fresh vertex adjacent only to its endpoints. The leaf costs one unit of
the domination budget, and an edge vertex chosen by a dominating set can pay for one of
its endpoints in a cover.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

/-- Give the edges in `es` consecutive names starting at `c`, joining each new vertex to
both endpoints of its edge after shifting the original vertex labels by two. -/
@[expose] public def incidenceLinks : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | c, e :: es => (e.1 + 2, c) :: (e.2 + 2, c) :: incidenceLinks (c + 1) es

/-- On `n + 2 + es.length` vertices, join the hub `0` to the leaf `1` and the original
vertices `2` through `n + 1`. Add `incidenceLinks` starting at `n + 2`, with budget `k + 1`.
The input pairs are used as given, without checking their endpoints. -/
@[expose] public def incidenceInstance (n k : ℕ) (es : List (ℕ × ℕ)) : DominatingSetInstance :=
  (n + 2 + es.length, ((List.range (n + 1)).map fun j => (0, j + 1)) ++
    incidenceLinks (n + 2) es, k + 1)

private theorem mem_links (a b c : ℕ) (es : List (ℕ × ℕ)) :
    (a, b) ∈ incidenceLinks c es ↔ ∃ j, ∃ hj : j < es.length,
      b = c + j ∧ (a = es[j].1 + 2 ∨ a = es[j].2 + 2) := by
  induction es generalizing c with
  | nil => simp [incidenceLinks]
  | cons e es ih =>
    rw [incidenceLinks, List.mem_cons, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨j, hj, rfl, h⟩)
      · cases h; exact ⟨0, by simp, rfl, Or.inl rfl⟩
      · cases h; exact ⟨0, by simp, rfl, Or.inr rfl⟩
      · exact ⟨j + 1, by simpa, by omega, h⟩
    · rintro ⟨_ | j, hj, rfl, h⟩
      · rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨j, by simpa using hj, by omega, h⟩)

private theorem mem_spokes (n a b : ℕ) :
    (a, b) ∈ ((List.range (n + 1)).map fun j => (0, j + 1)) ↔
      a = 0 ∧ 0 < b ∧ b < n + 2 := by
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; omega
  · rintro ⟨rfl, hb, h⟩; exact ⟨b - 1, by omega, rfl, by omega⟩

private theorem links_nodup (c : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < e.2) : (incidenceLinks c es).Nodup := by
  induction es generalizing c with
  | nil => simp [incidenceLinks]
  | cons e es ih =>
    have he := h e (by simp)
    have hn (a : ℕ) : (a, c) ∉ incidenceLinks (c + 1) es := by
      rw [mem_links]; rintro ⟨j, _, hj, _⟩; omega
    rw [incidenceLinks, List.nodup_cons, List.mem_cons, List.nodup_cons]
    exact ⟨not_or.mpr ⟨fun h => by simp at h; omega, hn _⟩, hn _,
      ih _ (fun f hf => h f (List.mem_cons_of_mem _ hf))⟩

private theorem formed {n k : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (incidenceInstance n k es) := by
  have inc (a b : ℕ) (hab : (a, b) ∈ (incidenceInstance n k es).2.1) :
      a < b ∧ b < n + 2 + es.length := by
    simp only [incidenceInstance, List.mem_append, mem_spokes, mem_links] at hab
    rcases hab with hs | ⟨j, hj, rfl, he⟩
    · omega
    · have := h _ (List.getElem_mem hj); omega
  constructor
  · refine List.nodup_append.mpr ⟨List.nodup_range.map (by intro i j hij; simpa using hij),
      links_nodup _ _ (fun e he => (h e he).1), ?_⟩
    rintro ⟨a, b⟩ ha _ hb rfl
    rw [mem_spokes] at ha
    obtain ⟨j, _, hj, _⟩ := (mem_links _ _ _ _).mp hb
    omega
  · rintro ⟨a, b⟩ hab
    have ⟨hlt, hb⟩ := inc a b hab
    exact ⟨hlt.trans hb, hb, hlt.ne, fun hba => hlt.not_gt (inc _ _ hba).1⟩

private theorem feasible_iff {n k : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    DominatingSetFeasible (incidenceInstance n k es) ↔
      ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  let N := n + 2 + es.length
  let E := (incidenceInstance n k es).2.1
  have edge (a b : ℕ) : (a, b) ∈ E ↔ (a = 0 ∧ 0 < b ∧ b < n + 2) ∨
      ∃ j, ∃ hj : j < es.length, b = n + 2 + j ∧ (a = es[j].1 + 2 ∨ a = es[j].2 + 2) := by
    simp only [E, incidenceInstance, List.mem_append, mem_spokes, mem_links]
  change (∃ D : Finset (Fin N), D.card ≤ k + 1 ∧ ∀ v : Fin N, v ∈ D ∨
    ∃ u ∈ D, u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)) ↔ _
  constructor
  · rintro ⟨D, hd, dom⟩
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ D, z.val < 2 := by
      rcases dom ⟨1, by unfold N; omega⟩ with hz | ⟨u, hu, _, ha⟩
      · exact ⟨_, hz, by simp⟩
      · refine ⟨u, hu, ?_⟩
        simp only [edge] at ha
        rcases ha with (hs | ⟨j, _, hj, _⟩) | (hs | ⟨j, _, _, hj⟩) <;> omega
    -- Discard one witness for the leaf. Each remaining edge vertex contributes its
    -- first endpoint; original vertices contribute their unshifted labels.
    let pick (u : Fin N) := if u.val < n + 2 then u.val - 2 else
      (es.getD (u.val - (n + 2)) (0, 0)).1
    refine ⟨(D.erase z).image pick, Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem hz]; omega), ?_⟩
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    let t : Fin N := ⟨n + 2 + j, by unfold N; omega⟩
    rcases dom t with ht | ⟨u, hu, _, ha⟩
    · left
      have ht' : t.val = n + 2 + j := rfl
      refine Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨by omega, ht⟩, ?_⟩
      simp [pick, t, List.getElem?_eq_getElem hj]
    · have ht : t.val = n + 2 + j := rfl
      simp only [edge] at ha
      have he' := h _ (List.getElem_mem hj)
      have hu' : u.val = es[j].1 + 2 ∨ u.val = es[j].2 + 2 := by
        rcases ha with (hs | ⟨i, hi, hi', hiu⟩) | (hs | ⟨i, hi, _, hit⟩)
        · omega
        · obtain rfl : i = j := by omega
          exact hiu
        · omega
        · have := h _ (List.getElem_mem hi); omega
      have hm : pick u ∈ (D.erase z).image pick := Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨by omega, hu⟩)
      have hp : pick u = u.val - 2 := ite_eq_left (by omega)
      rw [hp] at hm
      rcases hu' with ha | ha
      · left; simpa [ha] using hm
      · right; simpa [ha] using hm
  · rintro ⟨S, hs, cov⟩
    let T := insert 0 (S.image (· + 2))
    refine ⟨T.preimage Fin.val Fin.val_injective.injOn, ?_, ?_⟩
    · rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans hs) 1))
    intro v
    by_cases hv : v.val = 0
    · left; simp [T, hv]
    right
    by_cases hv' : v.val < n + 2
    · refine ⟨⟨0, by unfold N; omega⟩, by simp [T], fun h => hv (congrArg Fin.val h.symm),
        Or.inl ?_⟩
      exact (edge _ _).mpr (Or.inl ⟨rfl, by omega, hv'⟩)
    let j := v.val - (n + 2)
    have hj : j < es.length := by unfold j; unfold N at *; omega
    have hb := h _ (List.getElem_mem hj)
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ S, a = es[j].1 ∨ a = es[j].2 := by
      rcases cov _ (List.getElem_mem hj) with h₁ | h₂
      · exact ⟨_, h₁, Or.inl rfl⟩
      · exact ⟨_, h₂, Or.inr rfl⟩
    refine ⟨⟨a + 2, by unfold N; omega⟩, Finset.mem_preimage.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)), ?_, Or.inl ?_⟩
    · intro h'
      have : a + 2 = v.val := congrArg Fin.val h'
      omega
    exact (edge _ _).mpr (Or.inr ⟨j, hj, by unfold j; omega, by simp [ha']⟩)

/-- For a full adjacency table and `k ≤ n`, the incidence instance is well formed and feasible
exactly when the graph has a vertex cover of size exactly `k`. -/
public theorem incidenceInstance_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    (WellFormed (incidenceInstance n k (edgesOfBits n bits)) ∧
      DominatingSetFeasible (incidenceInstance n k (edgesOfBits n bits))) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  have h := fun e (he : e ∈ edgesOfBits n bits) => edge_increasing he
  rw [and_iff_right (formed h), feasible_iff h]
  constructor
  · rintro ⟨S, hs, cov⟩
    let T : Finset (Fin n) := S.preimage Fin.val Fin.val_injective.injOn
    have ht : T.card ≤ k := by
      unfold T
      rw [Finset.card_preimage]; exact (Finset.card_filter_le _ _).trans hs
    obtain ⟨s, hts, _, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) ht
      (by simpa using hk)
    refine ⟨s, hc, ?_⟩
    have ordered (i j : Fin n) (hij : i < j) (ha : (toGraph n bits).Adj i j) : i ∈ s ∨ j ∈ s :=
      (cov _ ((mem_edges hb hij j.isLt).mpr ha.2)).imp
        (fun hi => hts (Finset.mem_preimage.mpr hi)) (fun hj => hts (Finset.mem_preimage.mpr hj))
    intro i j ha
    rcases lt_or_gt_of_ne ha.ne with hij | hij
    · exact ordered i j hij ha
    · exact (ordered j i hij ha.symm).symm
  · rintro ⟨s, rfl, cov⟩
    refine ⟨s.image Fin.val, Finset.card_image_le, ?_⟩
    rintro ⟨u, v⟩ he
    have ⟨huv, hv⟩ := h _ he
    have ha : (toGraph n bits).Adj ⟨u, huv.trans hv⟩ ⟨v, hv⟩ :=
      ⟨fun h' => huv.ne (congrArg Fin.val h'), (mem_edges hb huv hv).mp he⟩
    exact (cov ha).imp (fun hu => Finset.mem_image_of_mem Fin.val hu)
      (fun hv => Finset.mem_image_of_mem Fin.val hv)

end MetaMathlibExt.Complexity.NPComplete.DominatingSet
