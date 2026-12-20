/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Finset.Sort

/-!
# Line graphs given by endpoint pairs

Every line graph on `Fin n` has its vertices labelled by distinct unordered pairs of distinct
natural numbers below `2 * n`, two distinct vertices being adjacent exactly when their pairs share
an endpoint, obtained by ranking the endpoints of the root edges. The converse, that such labels
make a graph a line graph, is `ThreeColorabilityLineGraphs.to_lineGraph` in `CSLibExt`.
Polynomially bounded certificates for line graphs list such pairs only for the endpoints in the
input edge list.

Source: the root and ranking arguments are adapted from
`CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP`. The support and
extension arguments below generalize that module's constructions to arbitrary row data.
-/

public section

namespace MetaMathlibExt.LineGraphRoots

/-- Two unordered pairs `s(a, b)` and `s(c, d)` have a common element exactly when one of the
four endpoint matches `a = c`, `a = d`, `b = c` or `b = d` holds. -/
theorem exists_mem_sym2_mk_iff {α : Type*} (a b c d : α) :
    (∃ t, t ∈ s(a, b) ∧ t ∈ s(c, d)) ↔ a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]
  tauto

/-- For two families `a b : Fin n → α` in a linear order, some map `r : α → ℕ` sends every value
`a v` and `b v` below `2 * n` and preserves and reflects the order between any two of these
values. -/
theorem exists_rank {α : Type} [LinearOrder α] {n : ℕ} (a b : Fin n → α) :
    ∃ r : α → ℕ, (∀ v, r (a v) < 2 * n ∧ r (b v) < 2 * n) ∧
      ∀ u v, ∀ x ∈ [a u, b u], ∀ y ∈ [a v, b v], (r x ≤ r y ↔ x ≤ y) := by
  let S := Finset.univ.image a ∪ Finset.univ.image b
  have hc : S.card ≤ 2 * n := by
    apply (Finset.card_union_le _ _).trans
    simpa [two_mul] using Nat.add_le_add (Finset.card_image_le (f := a) (s := Finset.univ))
      (Finset.card_image_le (f := b) (s := Finset.univ))
  let f := (S.orderIsoOfFin rfl).symm
  let r (x : α) := if hx : x ∈ S then (f ⟨x, hx⟩).val else 0
  have hm (u : Fin n) (x : α) (hx : x ∈ [a u, b u]) : x ∈ S := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [S]
  have hlt (x : α) (hx : x ∈ S) : r x < 2 * n := by
    simpa only [r, dite_eq_left hx] using (f ⟨x, hx⟩).isLt.trans_le hc
  refine ⟨r, fun v => ⟨hlt _ (hm v _ (by simp)), hlt _ (hm v _ (by simp))⟩, ?_⟩
  intro u v x hx y hy
  simp only [r, dite_eq_left (hm u x hx), dite_eq_left (hm v y hy), ← Fin.le_def, f.le_iff_le]
  rfl

/-- Every line graph `G` on `Fin n` has pairs of distinct natural numbers below `2 * n` on its
vertices, distinct as unordered pairs for distinct vertices, two distinct vertices being adjacent
exactly when their pairs share an element. -/
theorem exists_pairs_of_isLineGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hg : MetaMathlibExt.SimpleGraph.IsLineGraph G) :
    ∃ p : Fin n → ℕ × ℕ, (∀ v, (p v).1 < 2 * n ∧ (p v).2 < 2 * n ∧ (p v).1 ≠ (p v).2) ∧
      ∀ u v, u ≠ v → s((p u).1, (p u).2) ≠ s((p v).1, (p v).2) ∧
        (G.Adj u v ↔ ∃ t, t ∈ s((p u).1, (p u).2) ∧ t ∈ s((p v).1, (p v).2)) := by
  obtain ⟨k, R, ⟨f⟩⟩ := hg
  let a (v : Fin n) := (f v).val.out.1
  let b (v : Fin n) := (f v).val.out.2
  have he (v : Fin n) : s(a v, b v) = (f v).val := Sym2.mk_fst_out_snd_out _
  obtain ⟨r, hb, hr⟩ := exists_rank a b
  have eq (u v : Fin n) (x y : Fin k) (hx : x ∈ [a u, b u]) (hy : y ∈ [a v, b v]) :
      r x = r y ↔ x = y := by
    rw [le_antisymm_iff, hr u v x hx y hy, hr v u y hy x hx, le_antisymm_iff]
  have ha (v : Fin n) : a v ∈ [a v, b v] := by simp
  have hd (v : Fin n) : b v ∈ [a v, b v] := by simp
  refine ⟨fun v => (r (a v), r (b v)), fun v => ⟨(hb v).1, (hb v).2, ?_⟩, ?_⟩
  · have h : R.Adj (a v) (b v) := (R.mem_edgeSet).mp (he v ▸ (f v).property)
    exact fun e => h.ne ((eq v v _ _ (ha v) (hd v)).mp e)
  intro u v huv
  have hn : s(a u, b u) ≠ s(a v, b v) := by
    rw [he, he]
    exact fun h => huv (f.injective (Subtype.ext h))
  rw [← f.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, and_iff_right (f.injective.ne huv),
    ← he, ← he, exists_mem_sym2_mk_iff]
  simp only [ne_eq, Sym2.eq_iff, exists_mem_sym2_mk_iff, eq u v _ _ (ha u) (ha v),
    eq u v _ _ (ha u) (hd v), eq u v _ _ (hd u) (ha v), eq u v _ _ (hd u) (hd v), iff_self,
    and_true]
  exact fun h => hn (Sym2.eq_iff.mpr h)

/-- For a list `E` whose endpoints `u e` and `v e` all lie below `n`, some set of at most
`2 * E.length` elements of `Fin n` contains both endpoints of every member of `E`. -/
theorem exists_endpoint_support {n : ℕ} {α : Type*} (E : List α) (u v : α → ℕ)
    (hb : ∀ e ∈ E, u e < n ∧ v e < n) :
    ∃ S : Finset (Fin n), S.card ≤ 2 * E.length ∧
      ∀ e ∈ E, (∃ i ∈ S, u e = i.val) ∧ ∃ j ∈ S, v e = j.val := by
  let U := (E.map u).toFinset ∪ (E.map v).toFinset
  let S := Finset.univ.filter fun i : Fin n => i.val ∈ U
  refine ⟨S, ?_, fun e he => ?_⟩
  · have h : S.card ≤ U.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ hx => (Finset.mem_filter.mp hx).2) Fin.val_injective.injOn
    refine h.trans ((Finset.card_union_le _ _).trans ?_)
    simpa [two_mul] using Nat.add_le_add (List.toFinset_card_le (E.map u))
      (List.toFinset_card_le (E.map v))
  · obtain ⟨hu, hv⟩ := hb e he
    refine ⟨⟨⟨u e, hu⟩, ?_, rfl⟩, ⟨v e, hv⟩, ?_, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_map_of_mem he))⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem he))⟩

/-- If both endpoints of every edge in `E` occur as first components of entries of `L`, then
some bound `m` and map `f : Fin n → α` make each vertex `v` either have `(v, f v)` in `L` with
`height (f v) ≤ m`, or lie on no edge of `E` and have `f v = fresh (m + 2 * v + 1)`. -/
theorem extend_line_labels {n : ℕ} {α : Type*} {E : List (ℕ × ℕ)} {L : List (ℕ × α)}
    (hc : ∀ e ∈ E, (∃ x ∈ L, e.1 = x.1) ∧ ∃ y ∈ L, e.2 = y.1)
    (height : α → ℕ) (fresh : ℕ → α) :
    ∃ (m : ℕ) (f : Fin n → α), ∀ v,
      ((v.val, f v) ∈ L ∧ height (f v) ≤ m) ∨
        ((∀ u : ℕ, (v.val, u) ∉ E ∧ (u, v.val) ∉ E) ∧ f v = fresh (m + 2 * v.val + 1)) := by
  classical
  let m := L.toFinset.sup fun x => height x.2
  let D (v : Fin n) := ∃ z, (v.val, z) ∈ L
  let f (v : Fin n) := if h : D v then h.choose else fresh (m + 2 * v.val + 1)
  refine ⟨m, f, fun v => ?_⟩
  by_cases h : D v
  · have hr : (v.val, f v) ∈ L := by simpa only [f, dite_eq_left h] using h.choose_spec
    exact Or.inl ⟨hr, Finset.le_sup (f := fun x => height x.2) (List.mem_toFinset.mpr hr)⟩
  · refine Or.inr ⟨fun u => ⟨fun he => ?_, fun he => ?_⟩, by simp [f, h]⟩
    · obtain ⟨x, hx, h₁⟩ := (hc _ he).1
      exact h ⟨x.2, by rw [show v.val = x.1 from h₁]; exact hx⟩
    · obtain ⟨x, hx, h₂⟩ := (hc _ he).2
      exact h ⟨x.2, by rw [show v.val = x.1 from h₂]; exact hx⟩

end MetaMathlibExt.LineGraphRoots
