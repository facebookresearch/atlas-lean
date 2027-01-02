/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Snapping
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ranked certificates for rectilinear Steiner trees

Each record contains the codes of a child and its parent, its rank, and the cost
of the suffix starting at this record. Parent rank decreases, while consecutive
suffix costs pay exactly the rectilinear length of the current link. The root has
a zero-cost loop. Only the input coverage test compares points by value.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Rooted

open Cslib.Complexity.PolynomialEncoding.ListChecks
open Finset SimpleGraph

abbrev Code := (ℕ × ℕ) × (ℕ × ℕ)

abbrev Link := (Code × Code) × ℕ

abbrev Entry := Link × ℕ

def site (v : Code) := (toInt v.1, toInt v.2)

def len (t : Link) := (rectilinear (site t.1.1) (site t.1.2)).toNat

def step (e f : Entry) := decide (e.2 = f.2 + len e.1)

def accepts (i : RectilinearSteinerTreeInstance) (r : Code) (c : List Entry) :=
  chainTo step c 0 &&
  c.all (fun e ↦ decide (e.2 ≤ i.2) &&
    (decide (e.1.1.2 = r) || c.any fun u ↦
      decide (u.1.1.1 = e.1.1.2) && decide (u.1.2 < e.1.2))) &&
  i.1.all (fun z ↦ c.any fun e ↦ decide (site e.1.1.1 = site z))

private def tag : List Link → List Entry
  | [] => []
  | t :: ts => (t, (ts.map len).sum + len t) :: tag ts

private theorem len_eq (l : Link) :
    (len l : ℤ) = rectilinear (site l.1.1) (site l.1.2) :=
  Int.toNat_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem chain_cost (e : Entry) (l : List Entry) (h : chainTo step (e :: l) 0) :
    ((e :: l).map fun t ↦ len t.1).sum = e.2 := by
  induction l generalizing e with
  | nil =>
    simp [chainTo_def, step] at h
    simpa using h.symm
  | cons f l ih =>
    rw [chainTo_def] at h
    have hf := (Bool.and_eq_true _ _ |>.mp h).2
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true] at hf
    have he : e.2 = f.2 + len e.1 := of_decide_eq_true hf.1
    have ht : chainTo step (f :: l) 0 := by
      simp only [chainTo_def, List.tail_cons, Bool.and_eq_true]
      exact ⟨by simp, hf.2⟩
    rw [List.map_cons, List.sum_cons, ih _ ht, Nat.add_comm, he]

private theorem tag_spec (l : List Link) : (tag l).map Prod.fst = l ∧
    (∀ e ∈ tag l, e.2 ≤ (l.map len).sum) ∧ (l ≠ [] → chainTo step (tag l) 0) := by
  induction l with
  | nil => simp [tag]
  | cons t l ih =>
    refine ⟨by simp [tag, ih.1], ?_, ?_⟩
    · rw [tag, List.forall_mem_cons, List.map_cons, List.sum_cons]
      exact ⟨(Nat.add_comm _ _).le, fun e he ↦ (ih.2.1 e he).trans (Nat.le_add_left _ _)⟩
    intro _
    cases l with
    | nil => simp [tag, chainTo_def, step]
    | cons u l =>
      have ht := ih.2.2 (by simp)
      simp only [chainTo_def, tag, List.tail_cons, List.cons_append, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true] at ht ⊢
      exact ⟨by simp, by simp [step, Nat.add_comm], ht.2⟩

/-- On an integer point list and a natural budget, a passing list of ranked links
with the specified root witnesses feasibility, including when point codes repeat. -/
theorem cert_sound {i : RectilinearSteinerTreeInstance} {r : Code} {c : List Entry}
    (h : accepts i r c) : RectilinearSteinerTreeFeasible i := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨chain, ok⟩, cov⟩ := h
  refine feasible_of_ranked c (site r) (fun e ↦ site e.1.1.1) (fun e ↦ site e.1.1.2)
    (fun e ↦ e.1.2) ?_ ?_ ?_
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Or.inr (cov z hz)
  · intro e he
    rcases (ok e he).2 with h | ⟨u, hu, h, hn⟩
    · exact Or.inl (congrArg site h)
    · exact Or.inr ⟨u, hu, congrArg site h, hn⟩
  cases c with
  | nil => simp [chainTo_def] at chain
  | cons e l =>
    have hl := (chain_cost e l chain).le.trans (ok e List.mem_cons_self).1
    have hcast := Nat.cast_le (α := ℤ) |>.mpr hl
    rw [Nat.cast_list_sum, List.map_map] at hcast
    simpa only [Function.comp_def, len_eq] using hcast

private theorem parent_sum {V : Finset (ℤ × ℤ)} (T : SimpleGraph V) (r : V) (par : V → V)
    (hp : par r = r)
    (h : ∀ v, v ≠ r → T.Adj v (par v) ∧ T.dist r (par v) < T.dist r v) :
    (∑ v, rectilinear v.val (par v).val) ≤ totalWeight T := by
  classical
  rw [totalWeight_eq_sum, ← sum_erase _ (a := r) (by simp [hp, rectilinear])]
  refine sum_le_sum_of_injOn (fun v ↦ s(v, par v)) ?_ ?_ (fun _ _ ↦ le_rfl)
    (fun e _ _ ↦ edgeWeight_nonneg e)
  · intro v hv w hw he
    rcases Sym2.eq_iff.mp he with he | ⟨he, hf⟩
    · exact he.1
    have h₁ := (h v (mem_erase.mp hv).1).2
    have h₂ := (h w (mem_erase.mp hw).1).2
    rw [hf] at h₁
    rw [← he] at h₂
    omega
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr (h v (mem_erase.mp hv).1).1

/-- From a feasible integer instance, choose an accepted certificate with at most the
squared list length plus one entries. All ranks are bounded by the squared list length,
all suffix costs by the budget, and all point codes satisfy any predicate holding on
the zero code and all recombinations of input coordinates. -/
theorem cert_complete {i : RectilinearSteinerTreeInstance} (h : RectilinearSteinerTreeFeasible i)
    (ok : Code → Prop) (zero : ok 0) (grid : ∀ a ∈ i.1, ∀ b ∈ i.1, ok (a.1, b.2)) :
    ∃ r c, accepts i r c ∧ c.length ≤ i.1.length ^ 2 + 1 ∧ ok r ∧
      ∀ e ∈ c, ok e.1.1.1 ∧ ok e.1.1.2 ∧ e.1.2 ≤ i.1.length ^ 2 ∧ e.2 ≤ i.2 := by
  classical
  by_cases empty : i.1 = []
  · refine ⟨0, [0], ?_, by simp, zero, ?_⟩
    · simp [accepts, empty, chainTo_def, step, len, site, rectilinear, toInt]
    · simp [zero]
  have ne : (points i).Nonempty := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ empty
    exact ⟨site v, List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)⟩
  obtain ⟨V, inc, box, T, ht, hw⟩ := compressed ne h
  have card : V.card ≤ i.1.length ^ 2 := by
    have hp : (points i).card ≤ i.1.length := by
      simpa [points] using (i.1.map fun p ↦ (toInt p.1, toInt p.2)).toFinset_card_le
    refine (card_le_card box).trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (card_image_le.trans hp) (card_image_le.trans hp)
  have code (v : V) : ∃ z, site z = v.val ∧ ok z := by
    obtain ⟨hx, hy⟩ := mem_product.mp (box v.property)
    obtain ⟨a, ha, hax⟩ := mem_image.mp hx
    obtain ⟨b, hb, hby⟩ := mem_image.mp hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    exact ⟨(u.1, w.2), Prod.ext hax hby, grid _ hu _ hw⟩
  choose repr hrepr hok using code
  obtain ⟨r⟩ := ht.connected.nonempty
  have parent (v : V) : ∃ u, (v = r → u = r) ∧
      (v ≠ r → T.Adj v u ∧ T.dist r u < T.dist r v) := by
    by_cases h : v = r
    · exact ⟨r, fun _ ↦ rfl, fun k ↦ (k h).elim⟩
    obtain ⟨p, ha, hd⟩ := exists_parent ht.connected h
    exact ⟨p, fun e ↦ (h e).elim, fun _ ↦ ⟨ha, by omega⟩⟩
  choose par hr hp using parent
  let link (v : V) : Link := ((repr v, repr (par v)), T.dist r v)
  let l := (univ : Finset V).toList.map link
  have cost : (l.map len).sum ≤ i.2 := by
    have bound := (parent_sum T r par (hr r rfl) hp).trans hw
    apply (Nat.cast_le (α := ℤ)).mp
    simpa only [l, List.map_map, sum_map_toList, Nat.cast_sum, Function.comp_apply,
      len_eq, link, hrepr] using bound
  obtain ⟨proj, small, chain⟩ := tag_spec l
  have listed (v : V) : ∃ e ∈ tag l, e.1 = link v := by
    apply (List.mem_map (f := Prod.fst)).mp
    rw [proj]
    exact List.mem_map.mpr ⟨v, by simp, rfl⟩
  have origin (e : Entry) (he : e ∈ tag l) : ∃ v, link v = e.1 := by
    have hmem : e.1 ∈ l := proj ▸ List.mem_map_of_mem (f := Prod.fst) he
    obtain ⟨v, -, hv⟩ := List.mem_map.mp hmem
    exact ⟨v, hv⟩
  have length : (tag l).length = V.card := by
    simpa [l] using congrArg List.length proj
  refine ⟨repr r, tag l, ?_, by omega, hok r, ?_⟩
  · have hl : l ≠ [] := List.ne_nil_of_mem
      (List.mem_map.mpr ⟨r, by simp, rfl⟩ : link r ∈ l)
    simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨chain hl, fun e he ↦ ⟨(small e he).trans cost, ?_⟩⟩, ?_⟩
    · obtain ⟨v, hv⟩ := origin e he
      rw [← hv]
      by_cases eq : v = r
      · exact Or.inl (congrArg repr (hr v eq))
      obtain ⟨u, hu, hu'⟩ := listed (par v)
      refine Or.inr ⟨u, hu, ?_⟩
      rw [hu']
      exact ⟨rfl, (hp v eq).2⟩
    · intro z hz
      let v : V := ⟨site z, inc (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩))⟩
      obtain ⟨e, he, he'⟩ := listed v
      refine ⟨e, he, ?_⟩
      rw [he']
      exact hrepr v
  · intro e he
    obtain ⟨v, hv⟩ := origin e he
    rw [← hv]
    obtain ⟨p, path, hd⟩ := (ht.connected r v).exists_path_of_dist
    have lt : p.length < V.card := by simpa using path.length_lt
    exact ⟨hok _, hok _, show T.dist r v ≤ _ by omega, (small e he).trans cost⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Rooted
