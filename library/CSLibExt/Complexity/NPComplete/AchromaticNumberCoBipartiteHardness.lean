/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Set.Card

/-!
# SAT reduces to ACHROMATIC NUMBER for complements of bipartite graphs

The reduction composes the maps from SAT to CLIQUE and from CLIQUE to DENSEST k-SUBGRAPH
(`Cslib.Complexity.Karp.reduceClique` and
`Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest`) with a map to graphs
made of two cliques and some edges between them (`target`). Membership in `Cslib.Complexity.NP` is
proved in `CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP`.

Source for the NP-hardness result:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER, comment, p. 191
(not read; unverified);
M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on Applied
Mathematics 38 (1980), 364-372, doi:10.1137/0138030, Corollary 2 (not read; unverified).
The last map is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible densestKSubgraphDec)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

/-! ### The constructed graph -/

/-- Whether the pair `e` is an edge of the constructed graph, written with its smaller vertex
first. The vertices below `a` form a clique, and so do the vertices from `a` on. A vertex `u < p`
is joined to `a + t` when `u` is not in the pair at position `t` of `es`. -/
private def joined (p a : ℕ) (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < e.2) && (decide (e.2 < a) || !decide (e.1 < a) || decide (e.1 < p) &&
    es.zipIdx.any fun x => decide (e.2 = a + x.2) && !decide (e.1 = x.1.1) && !decide (e.1 = x.1.2))

/-- The edges of the constructed graph, whose cliques have `a` and `r` vertices. -/
private def edges (p a r : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (a + r) ×ˢ List.range (a + r)).filter (joined p a es)

/-- The instance constructed from the question whether some `k` of the vertices below `p` contain
`m` of the pairs in `es`. The first clique has the vertices below `p` and `|es| + p - (m + k)` more
vertices, without edges to the second clique. The second clique has a vertex for each pair and `p`
more vertices, without edges to the first clique. The bound on the number of colors is the size of
the first clique plus `m`. -/
private def target (p k m : ℕ) (es : List (ℕ × ℕ)) : AchromaticNumberInstance :=
  let r := es.length + p
  let a := p + (r - (m + k))
  (a + r, edges p a r es, a + m)

variable {n p k m a r u v : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_edges : (u, v) ∈ edges p a r es ↔ u < v ∧ v < a + r ∧ (v < a ∨ a ≤ u ∨
    u < p ∧ ∃ t e, es[t]? = some e ∧ v = a + t ∧ u ≠ e.1 ∧ u ≠ e.2) := by
  simp only [edges, joined, List.mem_filter, List.mem_product, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.any_eq_true, Prod.exists, List.mem_zipIdx_iff_getElem?]
  grind

private theorem mem_edges_of_side (hu : u < a + r) (hv : v < a + r) (hs : u < a ↔ v < a)
    (h : u ≠ v) : (u, v) ∈ edges p a r es ∨ (v, u) ∈ edges p a r es := by
  rcases lt_or_gt_of_ne h with h | h
  · exact .inl (mem_edges.mpr ⟨h, hv, .imp_right .inl (by omega)⟩)
  · exact .inr (mem_edges.mpr ⟨h, hu, .imp_right .inl (by omega)⟩)

private theorem isBipartite_compl : (edgeGraph (a + r) (edges p a r es))ᶜ.IsBipartite :=
  ⟨.mk (fun u => if u.val < a then 0 else 1) fun {u v} huv heq => huv.2 ⟨huv.1,
    mem_edges_of_side u.isLt v.isLt (by split_ifs at heq <;> omega) (Fin.val_ne_of_ne huv.1)⟩⟩

private theorem wellFormed_target (hp : 0 < p) (hm : m ≤ es.length) :
    WellFormed (target p k m es) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, isBipartite_compl,
    Nat.add_pos_left (Nat.add_pos_left hp _) _, Nat.add_le_add_left (by omega) _⟩
  rintro ⟨u, v⟩ h
  obtain ⟨huv, hv, -⟩ := mem_edges.mp h
  exact ⟨huv.trans hv, hv, huv.ne, fun h' => huv.not_gt (mem_edges.mp h').1⟩

/-! ### A coloring from a dense set of vertices -/

/-- The elements of a finite set can be numbered consecutively from any starting point. -/
private theorem exists_numbering (X : Finset ℕ) (b : ℕ) : ∃ f : ℕ → ℕ,
    (∀ j ∈ X, b ≤ f j ∧ f j < b + X.card) ∧ (∀ i ∈ X, ∀ j ∈ X, f i = f j → i = j) ∧
      ∀ x, b ≤ x → x < b + X.card → ∃ j ∈ X, f j = x := by
  obtain ⟨f, h⟩ := X.finite_toSet.exists_bijOn_of_encard_eq (β := ℕ)
    (t := Finset.Ico b (b + X.card)) (by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico,
        Nat.add_sub_cancel_left])
  exact ⟨f, fun j hj => Finset.mem_Ico.mp (h.mapsTo hj), fun i hi j hj hij => h.injOn hi hj hij,
    fun x hx hx' => h.surjOn (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hx, hx'⟩))⟩

/-- The colors `g j` of the vertices `a + j` of the second clique, when a vertex `v < a` has color
`v`: the pairs at the positions `T` get new colors, and every other vertex of the second clique
shares its color with a vertex in `S` or a vertex from `p` on. -/
private theorem exists_colors {S T : Finset ℕ} {l : ℕ} (hS : ∀ v ∈ S, v < p)
    (hT : ∀ t ∈ T, t < l) (ha : a = p + (l + p - (T.card + S.card))) :
    ∃ g : ℕ → ℕ, (∀ i < l + p, ∀ j < l + p, g i = g j → i = j) ∧ (∀ j < l + p, g j < a + T.card) ∧
      (∀ j < l, p ≤ g j) ∧ (∀ x, x ∈ S ∨ p ≤ x ∧ x < a → ∃ j < l + p, g j = x) ∧
      ∀ x, a ≤ x → x < a + T.card → ∃ t ∈ T, g t = x := by
  -- The vertex `l + v` shares the color of `v ∈ S`.
  let U := Finset.range (l + p) \ (T ∪ S.image (l + ·))
  have mem_U {j : ℕ} : j ∈ U ↔ j < l + p ∧ j ∉ T ∧ ∀ v ∈ S, l + v ≠ j := by simp [U]
  have hU : p + U.card = a := by
    have hd : Disjoint T (S.image (l + ·)) := Finset.disjoint_left.mpr (by grind)
    have hsub : T ∪ S.image (l + ·) ⊆ Finset.range (l + p) := by grind
    have h := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub]
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (add_right_injective l),
      Finset.card_range] at *
    omega
  clear_value U
  obtain ⟨f₁, h₁, i₁, s₁⟩ := exists_numbering T a
  obtain ⟨f₂, h₂, i₂, s₂⟩ := exists_numbering U p
  rw [hU] at h₂ s₂
  refine ⟨fun j => if j ∈ T then f₁ j else if j ∈ U then f₂ j else j - l, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · grind
  · rintro x (hx | hx)
    · exact ⟨l + x, by grind⟩
    · grind
  · grind

private theorem feasible_of_densest (hes : es.Nodup) (hnp : n ≤ p)
    (h : DensestKSubgraphFeasible (n, es, k, m)) :
    m ≤ es.length ∧ AchromaticNumberFeasible (target p k m es) := by
  obtain ⟨S, hS, hSk, E, hE, hEm, hin⟩ := h
  dsimp only at hS hSk hE hEm
  have hml : m ≤ es.length := hEm.trans hE.length_le
  have hkp : k ≤ p := by
    have h := Finset.card_le_card fun v hv => Finset.mem_range.mpr ((hS v hv).trans_le hnp)
    rwa [hSk, Finset.card_range] at h
  refine ⟨hml, ?_⟩
  simp only [target]
  set r := es.length + p with hr
  set a := p + (r - (m + k)) with ha
  -- The positions `T` of `m` pairs inside `S`.
  obtain ⟨T, hTE, hTm⟩ : ∃ T ⊆ E.toFinset.image es.idxOf, T.card = m := by
    have hinj : Set.InjOn es.idxOf E.toFinset := fun e he f _ h =>
      (List.idxOf_inj (hE.subset (List.mem_toFinset.mp he))).mp h
    apply Finset.exists_subset_card_eq
    rwa [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (hes.sublist hE)]
  have hT (t : ℕ) (ht : t ∈ T) : ∃ e, es[t]? = some e ∧ e.1 ∈ S ∧ e.2 ∈ S := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hTE ht)
    have he := List.mem_toFinset.mp he
    exact ⟨e, by simp [List.getElem?_idxOf, hE.subset he], hin e he⟩
  have hTl (t : ℕ) (ht : t ∈ T) : t < es.length := by
    obtain ⟨e, he, -⟩ := hT t ht
    exact (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨g, hinj, hlt, hge, hold, hnew⟩ := exists_colors (a := a)
    (fun v hv => (hS v hv).trans_le hnp) hTl (by omega)
  rw [hTm] at hlt hnew
  let c := (List.range (a + r)).map fun v => if v < a then v else g (v - a)
  have color {v : ℕ} (hv : v < a + r) : c.getD v 0 = if v < a then v else g (v - a) := by
    simp [c, hv]
  have left {v : ℕ} (hv : v < a) : c.getD v 0 = v := by
    rw [color (Nat.lt_add_right r hv), ite_eq_left hv]
  have right {j : ℕ} (hj : j < r) : c.getD (a + j) 0 = g j := by
    rw [color (Nat.add_lt_add_left hj a), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have meet {u v x y : ℕ} (hu : c.getD u 0 = x) (hv : c.getD v 0 = y)
      (h : (u, v) ∈ edges p a r es ∨ (v, u) ∈ edges p a r es) : ∃ e ∈ edges p a r es,
      c.getD e.1 0 = x ∧ c.getD e.2 0 = y ∨ c.getD e.1 0 = y ∧ c.getD e.2 0 = x :=
    h.elim (fun h => ⟨_, h, .inl ⟨hu, hv⟩⟩) fun h => ⟨_, h, .inr ⟨hv, hu⟩⟩
  refine ⟨a + m, le_rfl, c, by simp [c], fun v hv => ?_, fun x hx => ?_, fun e he => ?_,
    fun x hx y hy hne => ?_⟩
  · rw [color hv]
    split_ifs with h
    · exact Nat.lt_add_right m h
    · exact hlt _ (by omega)
  · by_cases h : x < a
    · exact ⟨x, Nat.lt_add_right r h, left h⟩
    · obtain ⟨t, ht, rfl⟩ := hnew x (not_lt.mp h) hx
      have htr : t < r := Nat.lt_add_right p (hTl t ht)
      exact ⟨a + t, Nat.add_lt_add_left htr a, right htr⟩
  · obtain ⟨u, v⟩ := e
    obtain ⟨huv, hv, h | h | ⟨hu, t, e, ht, rfl, -⟩⟩ := mem_edges.mp he
    · rw [left (huv.trans h), left h]
      exact huv.ne
    · rw [color (huv.trans hv), color hv, ite_eq_right h.not_gt,
        ite_eq_right (h.trans huv.le).not_gt]
      intro h'
      have := hinj _ (by omega) _ (by omega) h'
      omega
    · have htl := (List.getElem?_eq_some_iff.mp ht).1
      rw [left (hu.trans_le (Nat.le_add_right _ _)), right (Nat.lt_add_right p htl)]
      exact (hu.trans_le (hge t htl)).ne
  · wlog hxy : x < y generalizing x y
    · exact (this y hy x hx hne.symm (by omega)).imp fun e h => ⟨h.1, h.2.symm⟩
    by_cases hya : y < a
    · exact meet (left (hxy.trans hya)) (left hya)
        (mem_edges_of_side (by omega) (by omega) (by omega) hne)
    obtain ⟨t, ht, rfl⟩ := hnew y (not_lt.mp hya) hy
    have htr : t < r := Nat.lt_add_right p (hTl t ht)
    by_cases hj : ∃ j < r, g j = x
    · obtain ⟨j, hj, rfl⟩ := hj
      exact meet (right hj) (right htr) (mem_edges_of_side (by omega) (by omega) (by omega)
        fun h => hne (by rw [Nat.add_left_cancel h]))
    -- Now `x` is the color of a vertex outside `S`, and the pair at `t` lies inside `S`.
    have hxa : x < a := not_le.mp fun h => by
      obtain ⟨t', ht', h⟩ := hnew x h hx
      exact hj ⟨t', Nat.lt_add_right p (hTl t' ht'), h⟩
    have hxS : ¬(x ∈ S ∨ p ≤ x ∧ x < a) := fun h => hj (hold x h)
    obtain ⟨e, he, h₁, h₂⟩ := hT t ht
    exact meet (left hxa) (right htr) (.inl (mem_edges.mpr ⟨by omega, by omega,
      .inr (.inr ⟨by omega, t, e, he, rfl, fun h => hxS (.inl (h ▸ h₁)),
        fun h => hxS (.inl (h ▸ h₂))⟩)⟩))

/-! ### A dense set of vertices from a coloring -/

private theorem densest_of_feasible (hw : DensestKSubgraph.WellFormed (n, es, k, m)) (hnp : n ≤ p)
    (hkp : k < p) (hkn : k ≤ n) (h : AchromaticNumberFeasible (target p k m es)) :
    DensestKSubgraphFeasible (n, es, k, m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Finset.range k, fun v hv => (Finset.mem_range.mp hv).trans_le hkn, Finset.card_range k,
      [], List.nil_sublist _, le_rfl, by simp⟩
  obtain ⟨q, hq, l, -, -, hused, hprop, hmeet⟩ := h
  simp only [target] at hq hused hprop hmeet
  set r := es.length + p with hr
  set a := p + (r - (m + k)) with ha
  let c (v : ℕ) := l.getD v 0
  have inj {u v : ℕ} (hu : u < a + r) (hv : v < a + r) (hs : u < a ↔ v < a) (h : c u = c v) :
      u = v := by
    by_contra hne
    rcases mem_edges_of_side hu hv hs hne with he | he
    · exact hprop _ he h
    · exact hprop _ he h.symm
  -- The colors that do not occur in the first clique, and those that do not occur in the second.
  let A := Finset.range q \ (Finset.range a).image c
  let D := Finset.range q \ (Finset.Ico a (a + r)).image c
  have absent (s : Finset ℕ) : q ≤ (Finset.range q \ s.image c).card + s.card := by
    simpa using (Finset.card_le_card_sdiff_add_card (s := Finset.range q) (t := s.image c)).trans
      (Nat.add_le_add_left Finset.card_image_le _)
  have hA : m ≤ A.card := by
    have h : q ≤ A.card + _ := absent (Finset.range a)
    rw [Finset.card_range] at h
    omega
  have hD : p ≤ D.card + k := by
    have h : q ≤ D.card + _ := absent (Finset.Ico a (a + r))
    rw [Nat.card_Ico] at h
    omega
  -- A color of the first kind and one of the second kind meet on an edge between the cliques.
  have key {x y : ℕ} (hx : x ∈ A) (hy : y ∈ D) : ∃ u t e, u < p ∧ es[t]? = some e ∧
      c u = y ∧ c (a + t) = x ∧ u ≠ e.1 ∧ u ≠ e.2 := by
    simp only [A, D, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, Finset.mem_Ico,
      not_exists, not_and, and_imp] at hx hy
    obtain ⟨hxq, hxa⟩ := hx
    obtain ⟨hyq, hya⟩ := hy
    have left {v : ℕ} (hv : v < a + r) (h : c v = y) : v < a := not_le.mp fun h' => hya v h' hv h
    have right {v : ℕ} (h : c v = x) : a ≤ v := not_lt.mp fun h' => hxa v h' h
    obtain ⟨v, hv, hvx⟩ := hused x hxq
    obtain ⟨⟨u, w⟩, he, hc⟩ := hmeet x hxq y hyq fun h =>
      (left hv (hvx.trans h)).not_ge (right hvx)
    obtain ⟨huw, hw, he⟩ := mem_edges.mp he
    obtain ⟨hu, hwy⟩ | ⟨hu, hwx⟩ := hc
    · have := right hu
      have := left hw hwy
      omega
    · have := left (huw.trans hw) hu
      have := right hwx
      obtain ⟨hup, t, e, ht, rfl, h₁, h₂⟩ := (he.resolve_left (by omega)).resolve_left (by omega)
      exact ⟨u, t, e, hup, ht, hu, hwx, h₁, h₂⟩
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hm.trans_le hA)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  -- At most `k` of the vertices below `p` share their color with a vertex of the second clique.
  let S₀ := (Finset.range n).filter fun v => c v ∉ D
  have hS₀ : S₀.card ≤ k := by
    have h₁ : D.card ≤ ((Finset.range p).filter fun v => c v ∈ D).card := by
      refine Finset.card_le_card_of_surjOn c fun y hy => ?_
      obtain ⟨u, -, -, hu, -, hc, -⟩ := key hx₀ hy
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hc ▸ hy⟩), hc⟩
    have h₂ : S₀.card ≤ ((Finset.range p).filter fun v => c v ∉ D).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hnp))
    have h₃ := Finset.card_filter_add_card_filter_not (s := Finset.range p) (fun v => c v ∈ D)
    rw [Finset.card_range] at h₃
    omega
  obtain ⟨S, hsub, hSn, hSk⟩ := Finset.exists_subsuperset_card_eq
    (Finset.filter_subset _ _ : S₀ ⊆ Finset.range n) hS₀ (by simpa using hkn)
  refine ⟨S, fun v hv => Finset.mem_range.mp (hSn hv), hSk,
    es.filter fun e => e.1 ∈ S ∧ e.2 ∈ S, List.filter_sublist, ?_, by simp⟩
  -- The pairs whose vertices have a color in `A` lie inside `S`.
  rw [← List.toFinset_card_of_nodup (hw.1.filter _)]
  refine hA.trans (Finset.card_le_card_of_surjOn (fun e => c (a + es.idxOf e)) fun x hx => ?_)
  obtain ⟨-, t, e, -, ht, -, hc, -⟩ := key hx hy₀
  obtain ⟨htl, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  have hb := hw.2 _ (List.getElem_mem htl)
  have mem {v : ℕ} (hv : v = es[t].1 ∨ v = es[t].2) : v ∈ S := by
    have hvn : v < n := by rcases hv with rfl | rfl <;> [exact hb.1; exact hb.2.1]
    refine hsub (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvn, fun hvD => ?_⟩)
    obtain ⟨u, s, e, hu, hs, huc, hsc, h₁, h₂⟩ := key hx hvD
    obtain ⟨hsl, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    obtain rfl := inj (by omega) (by omega) (by omega) huc
    obtain rfl : s = t := Nat.add_left_cancel
      (inj (by omega) (by omega) (by omega) (hsc.trans hc.symm))
    exact hv.elim h₁ h₂
  refine ⟨es[t], ?_, ?_⟩
  · simp [mem]
  · simp only [hw.1.idxOf_getElem, hc]

/-! ### Polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natSub singleton listMap listFlatMap)

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem polyProduct {h : α → List β} {i : α → List γ} (hh : PolyRaw h) (hi : PolyRaw i) :
    PolyRaw fun a => h a ×ˢ i a :=
  listFlatMap (f := fun a b => (i a).map (Prod.mk b)) hh
    (listMap (f := fun (q : α × β) c => (q.2, c)) (fst.comp hi) (pair (fst.comp snd) snd))

private theorem polyFilter {h : α → List β} {f : α → β → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun q : α × β => f q.1 q.2) : PolyRaw fun a => (h a).filter (f a) := by
  refine (listFlatMap (f := fun a b => if f a b then [b] else []) hh
    (PolyRaw.ite hf (singleton snd) PolyRaw.nil)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons b l ih => cases hb : f a b <;> simp [hb, ih]

private theorem polyAny {h : α → List β} {f : α → β → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun q : α × β => f q.1 q.2) : PolyRaw fun a => (h a).any (f a) := by
  refine ((pair (PolyRaw.const 0) ((polyFilter hh hf).comp PolyRaw.length)).comp
    PolyRaw.natLt).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_pos_iff]

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (pair hf hg).comp PolyRaw.natLt

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (pair hf hg).comp PolyRaw.natEq

private theorem polyNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  PolyRaw.boolOp (fun b _ => !b) hf hf

end

private theorem polyJoined :
    PolyRaw fun q : (ℕ × ℕ × List (ℕ × ℕ)) × ℕ × ℕ => joined q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have hu : PolyRaw fun z : ((ℕ × ℕ × List (ℕ × ℕ)) × ℕ × ℕ) × (ℕ × ℕ) × ℕ => z.1.2.1 :=
    fst.comp snd_fst
  have hcross := polyAny ((fst.comp snd_snd).comp PolyRaw.zipIdx)
    (f := fun (q : (ℕ × ℕ × List (ℕ × ℕ)) × ℕ × ℕ) (x : (ℕ × ℕ) × ℕ) =>
      decide (q.2.2 = q.1.2.1 + x.2) && !decide (q.2.1 = x.1.1) && !decide (q.2.1 = x.1.2))
    (.boolOp and (.boolOp and
      (polyEq (fst.comp snd_snd) (natAdd (fst.comp (fst.comp snd_fst)) snd_snd))
      (polyNot (polyEq hu (snd_fst.comp fst)))) (polyNot (polyEq hu (snd_fst.comp snd))))
  exact .boolOp and (polyLt snd_fst snd_snd) (.boolOp or (.boolOp or
    (polyLt snd_snd (fst.comp snd_fst)) (polyNot (polyLt snd_fst (fst.comp snd_fst))))
    (.boolOp and (polyLt snd_fst (fst.comp fst)) hcross))

/-- The map on a DENSEST k-SUBGRAPH instance `(n, es, k, m)`, given together with a bit string.
The length of the string replaces the number `n`, which is written in binary, as the number of
vertices. When `n < k`, the result is a malformed instance. -/
private def ofDensest (z : List Bool × DensestKSubgraphInstance) : AchromaticNumberInstance :=
  if z.2.1 < z.2.2.2.1 then (0, [], 0) else target z.1.length z.2.2.2.1 z.2.2.2.2 z.2.2.1

private theorem polyOfDensest : PolyRaw ofDensest := by
  have hp : PolyRaw fun z : List Bool × DensestKSubgraphInstance => z.1.length :=
    fst.comp PolyRaw.length
  have he : PolyRaw fun z : List Bool × DensestKSubgraphInstance => z.2.2.1 := snd_snd.comp fst
  have hk : PolyRaw fun z : List Bool × DensestKSubgraphInstance => z.2.2.2.1 :=
    snd_snd.comp snd_fst
  have hm : PolyRaw fun z : List Bool × DensestKSubgraphInstance => z.2.2.2.2 :=
    snd_snd.comp snd_snd
  have hr := natAdd (he.comp PolyRaw.length) hp
  have ha := natAdd hp (natSub hr (natAdd hm hk))
  have hN := PolyRaw.range (natAdd ha hr) (Polynomial.C 3 * Polynomial.X) fun z => by
    obtain ⟨x, n, es, k, m⟩ := z
    have h₁ := PolyRaw.length_le_encode_list x
    have h₂ := PolyRaw.length_le_encode_list es
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hedges := polyFilter (f := fun (z : List Bool × DensestKSubgraphInstance) e =>
      joined z.1.length (z.1.length + (z.2.2.1.length + z.1.length - (z.2.2.2.2 + z.2.2.2.1)))
        z.2.2.1 e)
    (polyProduct hN hN) ((pair (fst.comp (pair hp (pair ha he))) snd).comp polyJoined)
  refine (PolyRaw.ite (polyLt snd_fst hk) (PolyRaw.const (0, [], 0))
    (pair (natAdd ha hr) (pair hedges (natAdd ha hm)))).congr fun z => ?_
  simp only [decide_eq_true_eq]
  rfl

/-! ### The reduction -/

open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect

private theorem ofDensest_correct {F : List Bool → List Bool}
    (hF : ∀ z, F (bitEncode z) = bitEncode (ofDensest z)) (k n : ℕ) (bs : List Bool)
    (hb : bs.length = (pairs n).length) : cliqueDec (encodeKG k n bs) =
      achromaticNumberCoBipartiteDec
        (F (delimit (bitEncode (encodeKG k n bs)) ++ cliqueToDensest (encodeKG k n bs))) := by
  have hd : cliqueToDensest (encodeKG k n bs) =
      bitEncode (n, edgesOfBits n bs, k, k.choose 2) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ite_true]
  have hl : (encodeKG k n bs).length = k + n + bs.length + 2 := by
    simp only [encodeKG, List.length_append, List.length_cons, List.length_replicate]
    omega
  have hw := wellFormed_edges n k bs
  rw [cliqueDec_eq_densestKSubgraphDec, hd, ← PolyRaw.encode_pair, hF, Bool.eq_iff_iff]
  simp only [densestKSubgraphDec, achromaticNumberCoBipartiteDec, bitDecode_bitEncode,
    decide_eq_true_eq, and_iff_right hw, ofDensest]
  split_ifs with hkn
  · refine ⟨fun ⟨S, hS, hSk, _⟩ => ?_, fun h => absurd h.1.2.2.1 (lt_irrefl 0)⟩
    have h := Finset.card_le_card fun v hv => Finset.mem_range.mpr (hS v hv)
    rw [hSk, Finset.card_range] at h
    exact absurd hkn h.not_gt
  · refine ⟨fun h => ?_, fun h => densest_of_feasible hw (by omega) (by omega) (by omega) h.2⟩
    obtain ⟨hm, hf⟩ := feasible_of_densest (p := (encodeKG k n bs).length) hw.1 (by omega) h
    exact ⟨wellFormed_target (by omega) hm, hf⟩

/-- **SAT reduces to ACHROMATIC NUMBER for complements of bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT5], comment; Yannakakis and
Gavril (1980), Corollary 2. -/
public theorem satDec_polyManyOneRed_achromaticNumberCoBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec achromaticNumberCoBipartiteDec := by
  obtain ⟨F, hF, hFe⟩ := polyOfDensest
  refine ⟨fun x => F (delimit (bitEncode (reduceClique x)) ++ cliqueToDensest (reduceClique x)),
    isPolyTime_reduceClique.comp ((FrameLoop.polyPack
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
      CliqueReduction.isPolyTime_cliqueToDensest).comp hF), fun x => ?_⟩
  obtain ⟨k, n, bs, hx, hb⟩ : ∃ k n bs, reduceClique x = encodeKG k n bs ∧
      bs.length = (pairs n).length := by
    unfold reduceClique
    cases Cslib.CookLevin.decodeCNF x with
    | none => exact ⟨1, 0, [], rfl, rfl⟩
    | some φ => exact ⟨_, _, _, rfl, List.length_map _⟩
  dsimp only
  rw [satDec_eq_cliqueDec_reduceClique, hx]
  exact ofDensest_correct hFe k n bs hb

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite
