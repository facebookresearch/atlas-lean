/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# HARMONIOUS COLORING OF TREES belongs to NP

`harmoniousColoringTrees_mem_NP` uses a table of distances and colors indexed by vertex.
Descending distances certify connectivity. With exactly one fewer listed edge than vertices,
connectivity forces the absence of duplicate edges and cycles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees

open HarmoniousColoring (HarmoniousColoringInstance Graph HarmoniousColoringFeasible)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod
  length_le_length_bitEncode)

section Helpers

private abbrev Inst := HarmoniousColoringInstance

-- A certificate is a table whose row `v` gives a depth and a color to the vertex `v`; an absent
-- row reads as `(0, 0)`. In the table that `complete` builds, depths are distances from vertex 0.
private abbrev Table := List (ℕ × ℕ)

private def depth (t : Table) (v : ℕ) : ℕ := (t.getD v (0, 0)).1

private def color (t : Table) (v : ℕ) : ℕ := (t.getD v (0, 0)).2

-- What the verifier checks: there is one fewer listed edge than vertices, and one row per vertex;
-- every color is below the bound, and every vertex other than 0 has a neighbor of smaller depth;
-- every listed edge joins two vertices of different colors, and no two different listed edges have
-- the same unordered pair of colors.
-- The loops run over the rows, not up to the vertex count, which the instance gives in binary.
private def Accept (i : Inst) (t : Table) : Prop :=
  i.2.1.length + 1 = i.1 ∧ t.length = i.1 ∧
    (∀ v ∈ List.range t.length, color t v < i.2.2 ∧ (v = 0 ∨ ∃ w ∈ List.range t.length,
      depth t w < depth t v ∧ ((v, w) ∈ i.2.1 ∨ (w, v) ∈ i.2.1))) ∧
    ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ color t e.1 ≠ color t e.2 ∧
      ∀ f ∈ i.2.1, e = f ∨ s(color t e.1, color t e.2) ≠ s(color t f.1, color t f.2)

-- The listed edges as unordered pairs.
private abbrev pairs (i : Inst) : List (Sym2 ℕ) := i.2.1.map fun e => s(e.1, e.2)

private theorem listed {i : Inst} {u v : Fin i.1} (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, s(e.1, e.2) = s(u.val, v.val) :=
  h.2.elim (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, Sym2.eq_swap⟩

private theorem card_edgeSet {i : Inst} (h : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) :
    Nat.card (Graph i).edgeSet = (pairs i).toFinset.card := by
  rw [← Set.ncard_coe_finset, Nat.card_coe_set_eq,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
  congr 1
  ext x
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v => exact listed he
  · rintro ⟨e, he, rfl⟩
    obtain ⟨hu, hv, hn⟩ := h e he
    exact ⟨s(⟨e.1, hu⟩, ⟨e.2, hv⟩), ⟨fun h => hn (congrArg Fin.val h), Or.inl he⟩, rfl⟩

private theorem sound {i : Inst} {t : Table} (h : Accept i t) :
    WellFormed i ∧ HarmoniousColoringFeasible i := by
  obtain ⟨hc, ht, hr, he⟩ := h
  simp only [ht, List.mem_range] at hr
  have hv : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := fun e hm =>
    ⟨(he e hm).1, (he e hm).2.1, fun h => (he e hm).2.2.1 (congrArg _ h)⟩
  let r : Fin i.1 := ⟨0, by omega⟩
  have reach (v : Fin i.1) : (Graph i).Reachable v r := by
    induction v using (measure fun x : Fin i.1 => depth t x).wf.induction with
    | h v ih =>
      rcases (hr v v.isLt).2 with hz | ⟨w, hw, lt, hm⟩
      · exact (Fin.ext hz : v = r) ▸ .rfl
      · have ha : (Graph i).Adj v ⟨w, hw⟩ := ⟨fun h => lt.ne (by rw [h]), hm⟩
        exact ha.reachable.trans (ih _ lt)
  have : Nonempty (Fin i.1) := ⟨r⟩
  have conn : (Graph i).Connected := ⟨fun u v => (reach u).trans (reach v).symm⟩
  have bound := conn.card_vert_le_card_edgeSet_add_one
  have card : (pairs i).toFinset.card = (pairs i).length := by
    have := List.toFinset_card_le (pairs i)
    rw [Nat.card_fin, card_edgeSet hv] at bound
    simp only [List.length_map] at this ⊢
    omega
  have nd : i.2.1.Nodup :=
    .of_map _ ((Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦pairs i⟧)).mp card)
  have rev : ∀ e ∈ i.2.1, (e.2, e.1) ∉ i.2.1 := fun e hm hs => (hv e hm).2.2 (congrArg Prod.fst
    (((he e hm).2.2.2 _ hs).resolve_right (not_not_intro Sym2.eq_swap)))
  have tree : (Graph i).IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨conn, by rw [card_edgeSet hv, card, List.length_map, hc, Nat.card_fin]⟩
  refine ⟨⟨⟨⟨nd, fun e hm => ⟨(hv e hm).1, (hv e hm).2.1, (hv e hm).2.2, rev e hm⟩⟩,
    Nat.zero_lt_of_lt (hr 0 r.isLt).1⟩, tree⟩,
    .mk (fun v => ⟨color t v, (hr v v.isLt).1⟩) fun ha hij => ?_, fun u v x y huv hxy heq => ?_⟩
  · rcases ha.2 with h | h
    · exact (he _ h).2.2.1 (congrArg Fin.val hij)
    · exact (he _ h).2.2.1 (congrArg Fin.val hij.symm)
  · obtain ⟨e, hm, h₁⟩ := listed huv
    obtain ⟨f, hf, h₂⟩ := listed hxy
    obtain rfl := ((he e hm).2.2.2 f hf).resolve_right (not_not_intro
      (((congrArg (Sym2.map (color t)) h₁).trans (congrArg (Sym2.map Fin.val) heq)).trans
        (congrArg (Sym2.map (color t)) h₂).symm))
    exact Sym2.map.injective Fin.val_injective (h₁.symm.trans h₂)

private theorem complete {i : Inst} (hw : WellFormed i) (hf : HarmoniousColoringFeasible i) :
    ∃ t, Accept i t ∧ ∀ p ∈ t, p.1 < i.1 ∧ p.2 < i.2.2 := by
  obtain ⟨col, hh⟩ := hf
  obtain ⟨⟨⟨nd, hv⟩, -⟩, tree⟩ := hw
  have hc : i.2.1.length + 1 = i.1 := by
    have := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
    rwa [card_edgeSet fun e he => ⟨(hv e he).1, (hv e he).2.1, (hv e he).2.2.1⟩, Nat.card_fin,
      List.toFinset_card_of_nodup (nd.map_on fun e he f hf h => ?_), List.length_map] at this
    rcases Sym2.eq_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩
    · exact Prod.ext p q
    · exact absurd ((Prod.ext q p : (e.2, e.1) = f) ▸ hf) (hv e he).2.2.2
  let r : Fin i.1 := ⟨0, by omega⟩
  let t : Table := List.ofFn fun v => ((Graph i).dist r v, (col v).val)
  have ht : t.length = i.1 := List.length_ofFn
  have hd (v : Fin i.1) : depth t v = (Graph i).dist r v := by
    simp [depth, t, List.getD_eq_getElem?_getD]
  have hcol (v : Fin i.1) : color t v = col v := by
    simp [color, t, List.getD_eq_getElem?_getD]
  refine ⟨t, ⟨hc, ht, fun v hm => ?_, fun e he => ?_⟩, fun p hp => ?_⟩
  · rw [ht, List.mem_range] at hm
    lift v to Fin i.1 using hm
    refine ⟨by rw [hcol]; exact (col v).isLt, or_iff_not_imp_left.mpr fun hz => ?_⟩
    obtain ⟨w, ha, h⟩ := SimpleGraph.exists_parent tree.connected (s := r) (v := v)
      fun h => hz (congrArg Fin.val h)
    exact ⟨w, List.mem_range.mpr (w.isLt.trans_eq ht.symm), by rw [hd, hd]; omega, ha.2⟩
  · have adj (f) (hf : f ∈ i.2.1) : ∃ u v : Fin i.1, f = (u.val, v.val) ∧ (Graph i).Adj u v :=
      ⟨⟨f.1, (hv f hf).1⟩, ⟨f.2, (hv f hf).2.1⟩, rfl,
        fun h => (hv f hf).2.2.1 (congrArg Fin.val h), Or.inl hf⟩
    have rev := (hv e he).2.2.2
    obtain ⟨u, v, rfl, ha⟩ := adj e he
    refine ⟨u.isLt, v.isLt, ?_, fun f hf => or_iff_not_imp_right.mpr fun eq => ?_⟩
    · rw [hcol, hcol]
      exact fun h => col.valid ha (Fin.ext h)
    · obtain ⟨x, y, rfl, hb⟩ := adj f hf
      simp only [hcol, ne_eq, not_not] at eq
      rcases Sym2.eq_iff.mp (hh u v x y ha hb (Sym2.map.injective Fin.val_injective eq)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hf rev
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨p, hp, eq⟩ := tree.connected.exists_path_of_dist r v
    exact ⟨by simpa [eq] using hp.length_lt, (col v).isLt⟩

open Classical in
private theorem polyRaw_accept : PolyRaw fun z : Inst × Table => decide (Accept z.1 z.2) := by
  simp only [Accept, depth, color, Sym2.eq_iff, ne_eq, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

end Helpers

/-- **HARMONIOUS COLORING OF TREES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem harmoniousColoringTrees_mem_NP :
    harmoniousColoringTreesDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine mem_NP_of_polyRaw (α := Inst) (β := Table) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ HarmoniousColoringFeasible i) (fun x => ?_) polyRaw_accept
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := Inst) x <;> simp [harmoniousColoringTreesDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨t, h, hb⟩ := complete hw hf
    refine ⟨t, decide_eq_true h, ?_⟩
    have hl := length_le_length_bitEncode i.2.1
    have hi := length_bitEncode_prod i
    rw [length_bitEncode_prod i.2] at hi
    simp only [BinaryNatEncoding.length_bitEncode] at hi
    refine (length_bitEncode_list_le (m := (bitEncode i).length) fun p hp => ?_).trans ?_
    · have h₁ := Nat.size_le_size (hb p hp).1.le
      have h₂ := Nat.size_le_size (hb p hp).2.le
      rw [length_bitEncode_prod p]
      simp only [BinaryNatEncoding.length_bitEncode]
      omega
    · have ht : t.length ≤ (bitEncode i).length := by have := h.1; have := h.2.1; omega
      simpa using Nat.mul_le_mul_right (2 * (bitEncode i).length + 1) ht

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees
