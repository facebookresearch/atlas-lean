/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BipartiteContractionDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BIPARTITE CONTRACTION belongs to NP

The binary vertex count can be exponentially larger than the input. The certificate records
only edge endpoints. Each row gives a vertex, a depth and a label (root vertex, color). Rows
for one vertex must agree on the label. Each non-root must occur in a budget list of length
at most `K` and have a neighbor with the same label at smaller depth. Thus the label classes
are connected, with unlisted vertices left as singletons. Across an edge, the labels must be
equal or have different colors.

A GRAPH COLORING certificate with `n` colors checks well-formedness. The other tests use
`FrameLoop` to scan the raw fields without assuming canonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteContraction

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)
private abbrev Cert := Edges × List Row × List ℕ

private def sameLabel (a b : Row) : Bool :=
  decide (a.2.2.1 = b.2.2.1) && decide (a.2.2.2 = b.2.2.2)

private def consistent (a b : Row) : Bool := !decide (a.1 = b.1) || sameLabel a b

private def joins (a b : Row) (e : ℕ × ℕ) : Bool :=
  (decide (a.1 = e.1) && decide (b.1 = e.2)) || (decide (a.1 = e.2) && decide (b.1 = e.1))

private def parent (E : Edges) (a b : Row) : Bool :=
  sameLabel a b && decide (b.2.1 < a.2.1) && E.any (joins a b)

private def rowOk (E : Edges) (R : List Row) (L : List ℕ) (a : Row) : Bool :=
  decide (a.2.2.2 < 2) && R.all (consistent a) &&
    (decide (a.1 = a.2.2.1) || (L.any (fun v => decide (a.1 = v)) && R.any (parent E a)))

private def covers (e : ℕ × ℕ) (a b : Row) : Bool :=
  decide (a.1 = e.1) && decide (b.1 = e.2) &&
    (sameLabel a b || !decide (a.2.2.2 = b.2.2.2))

private def check (i : BipartiteContractionInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 && decide (c.2.2.length ≤ i.2.2) &&
    c.2.1.all (rowOk i.2.1 c.2.1 c.2.2) &&
    i.2.1.all fun e => c.2.1.any fun a => c.2.1.any (covers e a)

private theorem sameLabel_iff (a b : Row) : sameLabel a b = true ↔ a.2.2 = b.2.2 := by
  simp only [sameLabel, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]

/-! ### From a certificate to a contraction -/

private theorem sound {n K : ℕ} {E C : Edges} {R : List Row} {L : List ℕ}
    (h : check (n, E, K) (C, R, L) = true) :
    WellFormed (n, E, K) ∧ BipartiteContractionFeasible (n, E, K) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    covers, rowOk, consistent, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    sameLabel_iff] at h
  obtain ⟨⟨⟨hc, hL⟩, hR⟩, hE⟩ := h
  have hw : WellFormed (n, E, K) := (GraphColoring.Verification.sound hc).1
  -- A vertex without a row gets its own label.
  let lab (v : ℕ) : ℕ × ℕ :=
    if h : ∃ a ∈ R, a.1 = v then h.choose.2.2 else (v, 0)
  have hlab (a : Row) (ha : a ∈ R) : lab a.1 = a.2.2 := by
    have hex : ∃ b ∈ R, b.1 = a.1 := ⟨a, ha, rfl⟩
    simp only [lab, hex, ↓reduceDIte]
    have he := (hR a ha).1.2 _ hex.choose_spec.1
    exact (he.resolve_left (not_not.mpr hex.choose_spec.2.symm)).symm
  have hcase (v : ℕ) : lab v = (v, 0) ∨ ∃ a ∈ R, a.1 = v := by
    by_cases hv : ∃ a ∈ R, a.1 = v
    · exact Or.inr hv
    · exact Or.inl (by simp only [lab, hv, ↓reduceDIte])
  have hcolor (v : ℕ) : (lab v).2 < 2 := by
    rcases hcase v with hv | ⟨a, ha, rfl⟩
    · simp [hv]
    · rw [hlab a ha]
      exact (hR a ha).1.1
  let g := fun v : Fin n => lab v.val
  let S := Finset.univ.image g
  let equiv := Fintype.equivFin S
  let f (v : Fin n) := equiv ⟨g v, Finset.mem_image_of_mem g (Finset.mem_univ v)⟩
  have hf (u v : Fin n) : f u = f v ↔ lab u.val = lab v.val := by
    simp only [f, equiv.injective.eq_iff, Subtype.mk.injEq, g]
  have hsurj (x : Fin (Fintype.card S)) : ∃ v, f v = x := by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (equiv.symm x).property
    exact ⟨v, equiv.eq_symm_apply.mp (Subtype.ext hv)⟩
  refine ⟨hw, Fintype.card S, f, ?_, ?_, ?_⟩
  · intro x
    let T := {v : Fin n | f v = x}
    let H := (Graph (n, E, K)).induce T
    obtain ⟨v, hv⟩ := hsurj x
    let root := (lab v.val).1
    have hroot (u : T) : (lab u.val.val).1 = root :=
      congrArg Prod.fst ((hf _ _).mp (u.property.trans hv.symm))
    -- Follow a descending chain of rows, always in this fiber, to its root.
    have reach (a : Row) (ha : a ∈ R) (u : T) (hu : a.1 = u.val.val) :
        ∃ z : T, z.val.val = root ∧ H.Reachable u z := by
      induction hd : a.2.1 using Nat.strong_induction_on generalizing a u with
      | _ d ih =>
        rcases (hR a ha).2 with hr | ⟨-, b, hb, hp⟩
        · refine ⟨u, ?_, .refl _⟩
          rw [← hroot u, ← hu, hlab a ha]
          exact hr
        simp only [parent, Bool.and_eq_true, sameLabel_iff, decide_eq_true_eq, List.any_eq_true,
          joins, Bool.or_eq_true] at hp
        obtain ⟨⟨heq, hlt⟩, e, he, hends⟩ := hp
        obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
        have hb' : b.1 < n := by rcases hends with ⟨_, hb'⟩ | ⟨_, hb'⟩ <;> rwa [hb']
        let w : Fin n := ⟨b.1, hb'⟩
        have hw' : f w = f u.val := (hf _ _).mpr (by
          change lab b.1 = lab u.val.val
          rw [← hu, hlab a ha, hlab b hb, heq])
        let t : T := ⟨w, hw'.trans u.property⟩
        have hadj : H.Adj u t := by
          change u.val ≠ w ∧ ((u.val.val, b.1) ∈ E ∨ (b.1, u.val.val) ∈ E)
          rw [Ne, Fin.ext_iff]
          change u.val.val ≠ b.1 ∧ _
          rw [← hu]
          rcases hends with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rw [h₃, h₄]
          · exact ⟨hne, Or.inl he⟩
          · exact ⟨hne.symm, Or.inr he⟩
        obtain ⟨z, hz, path⟩ := ih _ (hlt.trans_le hd.le) b hb t rfl rfl
        exact ⟨z, hz, hadj.reachable.trans path⟩
    have allReach (u : T) : ∃ z : T, z.val.val = root ∧ H.Reachable u z := by
      rcases hcase u.val.val with he | ⟨a, ha, hu⟩
      · exact ⟨u, by rw [← hroot u, he], .refl _⟩
      · exact reach a ha u hu
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u w => ?_, ⟨⟨v, hv⟩⟩⟩
    obtain ⟨z, hz, p⟩ := allReach u
    obtain ⟨z', hz', q⟩ := allReach w
    have : z = z' := Subtype.ext (Fin.ext (hz.trans hz'.symm))
    subst z'
    exact p.trans q.symm
  · -- Every vertex is the root of a label or is accounted for in the budget list.
    have hsub : Finset.range n ⊆ S.image Prod.fst ∪ L.toFinset := by
      intro v hv
      have hm : lab v ∈ S := Finset.mem_image.mpr
        ⟨⟨v, Finset.mem_range.mp hv⟩, Finset.mem_univ _, rfl⟩
      apply Finset.mem_union.mpr
      rcases hcase v with he | ⟨a, ha, rfl⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨_, hm, by rw [he]⟩)
      rcases (hR a ha).2 with he | ⟨⟨w, hw', he⟩, -⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨_, hm, by rw [hlab a ha, he.symm]⟩)
      · exact Or.inr (List.mem_toFinset.mpr (he.symm ▸ hw'))
    rw [Fintype.card_coe, ← Finset.card_range n] -- rewrite the vertex count
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le ((List.toFinset_card_le _).trans hL)))
  · have hedge (u v : Fin n) (he : (u.val, v.val) ∈ E) (hne : f u ≠ f v) :
        (g u).2 ≠ (g v).2 := by
      obtain ⟨a, ha, b, hb, ⟨hu, hv⟩, hdiff⟩ := hE _ he
      change a.1 = u.val at hu
      change b.1 = v.val at hv
      have hne' := mt (hf u v).mpr hne
      rw [← hu, ← hv, hlab a ha, hlab b hb] at hne'
      change (lab u.val).2 ≠ (lab v.val).2
      rw [← hu, ← hv, hlab a ha, hlab b hb]
      exact hdiff.resolve_left hne'
    have bound (x : Fin (Fintype.card S)) : (equiv.symm x).val.2 < 2 := by
      obtain ⟨v, rfl⟩ := hsurj x
      simp only [f, Equiv.symm_apply_apply]
      exact hcolor v.val
    refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨(equiv.symm x).val.2, bound x⟩) ?_⟩
    intro x y hxy
    obtain ⟨hne, u, v, hadj, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hxy
    rw [Ne, Fin.ext_iff]
    simp only [f, Equiv.symm_apply_apply]
    rcases hadj.2 with he | he
    · exact hedge u v he hne
    · exact (hedge v u he hne.symm).symm

/-! ### Building a sparse certificate -/

private theorem buildRows {n K : ℕ} {E C : Edges} (hw : WellFormed (n, E, K))
    (hc : GraphColoring.Verification.ok n n E C = true)
    (hf : BipartiteContractionFeasible (n, E, K)) :
    ∃ (R : List Row) (L : List ℕ), check (n, E, K) (C, R, L) = true ∧
      R.length ≤ 2 * E.length ∧ L.length ≤ 2 * E.length ∧ (∀ v ∈ L, v < n) ∧
      ∀ a ∈ R, a.1 < n ∧ a.2.1 < n ∧ a.2.2.1 < n ∧ a.2.2.2 < 2 := by
  classical
  obtain ⟨m, f, hconn, hK, ⟨col⟩⟩ := hf
  let G := Graph (n, E, K)
  let T (x : Fin m) := {v : Fin n | f v = x}
  let H (x : Fin m) := G.induce (T x)
  let r (x : Fin m) : T x := Classical.choice (hconn x).nonempty
  let d (v : Fin n) := (H (f v)).dist (r (f v)) ⟨v, rfl⟩
  have hd (x : Fin m) (v : T x) : d v.val = (H x).dist (r x) v := by
    obtain ⟨v, hv⟩ := v
    change f v = x at hv
    subst x
    rfl
  have step (v : Fin n) (hv : v ≠ (r (f v)).val) :
      ∃ w, G.Adj v w ∧ f w = f v ∧ d w < d v := by
    have hne : (⟨v, rfl⟩ : T (f v)) ≠ r (f v) := fun h => hv (congrArg Subtype.val h)
    obtain ⟨w, ha, he⟩ := SimpleGraph.exists_parent (hconn (f v)) hne
    refine ⟨w.val, ha, w.property, ?_⟩
    rw [hd (f v) w]
    exact Nat.lt_of_succ_le he.le
  -- Only endpoints are listed, even if there are exponentially many isolated vertices.
  let ends : List (Fin n) := E.attach.flatMap fun e =>
    [⟨e.val.1, (hw.2 e.val e.property).1⟩, ⟨e.val.2, (hw.2 e.val e.property).2.1⟩]
  have hlen : ends.length = 2 * E.length := by
    simp [ends, List.length_flatMap, Nat.mul_comm]
  have listed (u v : Fin n) (h : (u.val, v.val) ∈ E) : u ∈ ends ∧ v ∈ ends := by
    constructor
    · exact List.mem_flatMap.mpr ⟨⟨_, h⟩, List.mem_attach _ _, List.mem_cons_self⟩
    · exact List.mem_flatMap.mpr ⟨⟨_, h⟩, List.mem_attach _ _, List.mem_cons_of_mem _
        List.mem_cons_self⟩
  have both (u v : Fin n) (h : G.Adj u v) : u ∈ ends ∧ v ∈ ends := by
    rcases h.2 with he | he
    · exact listed u v he
    · exact (listed v u he).symm
  let roots := Finset.univ.image fun x => (r x).val
  let D := Finset.univ \ roots
  have hsize : roots.card = m := by
    have hinj : Function.Injective (fun x => (r x).val) := by
      intro x y he
      exact (r x).property.symm.trans ((congrArg f he).trans (r y).property)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hD : D.card ≤ K := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ roots)
    rw [hsize, Finset.card_univ, Fintype.card_fin] at this
    change n ≤ m + K at hK
    change (Finset.univ \ roots).card ≤ K
    omega
  have hsub : D ⊆ ends.toFinset := by
    intro v hv
    have hne : v ≠ (r (f v)).val := fun h => (Finset.mem_sdiff.mp hv).2
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
    obtain ⟨w, ha, -⟩ := step v hne
    exact List.mem_toFinset.mpr (both v w ha).1
  let L := D.toList.map Fin.val
  let label (x : Fin m) := ((r x).val.val, (col x).val)
  let row (v : Fin n) : Row := (v.val, d v, label (f v))
  let R := ends.map row
  have hl : L.length = D.card := by simp [L]
  refine ⟨R, L, ?_, by simp [R, hlen], ?_, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      covers, rowOk, consistent, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      sameLabel_iff]
    refine ⟨⟨⟨hc, hl ▸ hD⟩, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
      refine ⟨⟨(col (f v)).isLt, ?_⟩, ?_⟩
      · intro b hb
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
        by_cases he : v = w
        · subst w; exact Or.inr rfl
        · exact Or.inl (fun h => he (Fin.ext h))
      by_cases he : v = (r (f v)).val
      · exact Or.inl (congrArg Fin.val he)
      obtain ⟨w, ha, hwv, hlt⟩ := step v he
      have hv : v ∈ D := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
        have hx' : f v = x := (congrArg f hx.symm).trans (r x).property
        exact he (by rw [hx']; exact hx.symm)
      refine Or.inr ⟨⟨v.val, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, rfl⟩,
        row w, List.mem_map.mpr ⟨w, (both v w ha).2, rfl⟩, ?_⟩
      simp only [parent, Bool.and_eq_true, sameLabel_iff, decide_eq_true_eq, List.any_eq_true,
        joins, Bool.or_eq_true]
      refine ⟨⟨congrArg label hwv.symm, hlt⟩, ?_⟩
      rcases ha.2 with he | he
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨a, b⟩ he
      obtain ⟨ha, hb, hne, -⟩ := hw.2 _ he
      let u : Fin n := ⟨a, ha⟩
      let v : Fin n := ⟨b, hb⟩
      obtain ⟨hu, hv⟩ := listed u v he
      refine ⟨row u, List.mem_map.mpr ⟨_, hu, rfl⟩, row v, List.mem_map.mpr ⟨_, hv, rfl⟩,
        ⟨rfl, rfl⟩, ?_⟩
      by_cases h : f u = f v
      · exact Or.inl (congrArg label h)
      have ha : G.Adj u v := ⟨fun he => hne (congrArg Fin.val he), Or.inl he⟩
      exact Or.inr fun he => col.valid (SimpleGraph.map_adj_apply' ha h) (Fin.ext he)
  · rw [hl, ← hlen]
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  · intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.isLt
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    refine ⟨v.isLt, ?_, (r (f v)).val.isLt, (col (f v)).isLt⟩
    obtain ⟨p, hp, he⟩ := (hconn (f v)).exists_path_of_dist (r (f v)) ⟨v, rfl⟩
    have hb : Fintype.card (T (f v)) ≤ n := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := (· ∈ T (f v))))
    exact he.ge.trans_lt (hp.length_lt.trans_le hb)

private theorem complete {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : BipartiteContractionFeasible (n, E, K)) :
    ∃ c : Cert, check (n, E, K) c = true ∧ (bitEncode c).length ≤ 150 * (x.length + 1) ^ 2 := by
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hc, hlen, hcb⟩ := GraphColoring.Verification.complete (K := n) hw hcol
  obtain ⟨R, L, h, hR, hL, hl, hr⟩ := buildRows hw hc hf
  refine ⟨(C, R, L), h, ?_⟩
  have hE := decoded_middle_list_length_le hx
  -- Even on noncanonical inputs it is the bit size, not the value, of `n` that matters.
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at h
    simp only [List.length_append, length_delimit]
    omega
  have hb (v : ℕ) (hv : v < n) : v.size ≤ x.length + 1 := (Nat.size_le_size hv.le).trans hn
  have h₁ := GraphColoring.Verification.witness_length_le C (2 * E.length) hcb
  rw [hlen] at h₁
  have h₂ : (bitEncode R).length ≤ R.length * (2 * (6 * (x.length + 1) + 5) + 1) := by
    refine MaximumLeafSpanningTree.length_encode_list_le R fun a ha => ?_
    obtain ⟨hv, hd, hroot, hc⟩ := hr a ha
    have hs := hb _ hv
    have ht := hb _ hd
    have hu := hb _ hroot
    have hw : a.2.2.2.size ≤ 2 := Nat.size_le.mpr (by omega)
    change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++
      (delimit (bitEncode a.2.2.1) ++ bitEncode a.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have h₃ := list_nat_encode_length_le L (x.length + 1) fun v hv => hb _ (hl v hv)
  change (delimit (bitEncode C) ++ (delimit (bitEncode R) ++ bitEncode L)).length ≤ _
  simp only [List.length_append, length_delimit]
  have b₁ : E.length * (6 * (2 * E.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
  have b₂ : R.length * (2 * (6 * (x.length + 1) + 5) + 1) ≤ 46 * (x.length + 1) ^ 2 := by
    have : R.length ≤ 2 * x.length := by omega
    nlinarith
  have b₃ : L.length * (2 * (x.length + 1) + 1) ≤ 6 * (x.length + 1) ^ 2 := by
    have : L.length ≤ 2 * x.length := by omega
    nlinarith
  linarith [Nat.one_le_pow 2 (x.length + 1) (by omega)]

/-! ### Scans of raw frames -/

private abbrev Bits := List Bool

private def readRow (s : Bits) : Row :=
  (decodeNat (firstFrame s), decodeNat (firstFrame (afterFrame s)),
    decodeNat (firstFrame (afterFrame (afterFrame s))),
    decodeNat (afterFrame (afterFrame (afterFrame s))))

private def readEdge (e : Bits) : ℕ × ℕ := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def edgeLink (p e : Bits) : Bool :=
  joins (readRow (firstFrame p)) (readRow (afterFrame p)) (readEdge e)

-- The context is the edge list followed by the child's row.
private def rawParent (p b : Bits) : Bool :=
  sameLabel (readRow (afterFrame p)) (readRow b) &&
    decide ((readRow b).2.1 < (readRow (afterFrame p)).2.1) &&
    anyF edgeLink (delimit (afterFrame p) ++ b) (firstFrame p)

-- The context is the edge list followed by the row list and the budget list.
private def rawRow (p a : Bits) : Bool :=
  decide ((readRow a).2.2.2 < 2) &&
    allF (fun b c => consistent (readRow b) (readRow c)) a (firstFrame (afterFrame p)) &&
    (decide ((readRow a).1 = (readRow a).2.2.1) ||
      (anyF (fun b v => decide ((readRow b).1 = decodeNat v)) a (afterFrame (afterFrame p)) &&
        anyF rawParent (delimit (firstFrame p) ++ a) (firstFrame (afterFrame p))))

private def rawCover (p b : Bits) : Bool :=
  covers (readEdge (firstFrame p)) (readRow (afterFrame p)) (readRow b)

private def firstEnd (p a : Bits) : Bool :=
  anyF rawCover (delimit (firstFrame p) ++ a) (afterFrame p)

private def edgeOk (R e : Bits) : Bool := anyF firstEnd (delimit e ++ R) R

private def fields (N E K C R L : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C && !frameLt K L &&
    allF rawRow (delimit E ++ (delimit R ++ L)) R && allF edgeOk R E

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := BipartiteContractionInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem readRow_eq {s : Bits} {a : Row} (h : bitDecode s = some a) : readRow s = a := by
  obtain ⟨hv, h₁⟩ := decode_pair_fields h
  obtain ⟨hd, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hr, hc⟩ := decode_pair_fields h₂
  exact Prod.ext (Option.some.inj hv) (Prod.ext (Option.some.inj hd)
    (Prod.ext (Option.some.inj hr) (Option.some.inj hc)))

private theorem readEdge_eq {s : Bits} {e : ℕ × ℕ} (h : bitDecode s = some e) : readEdge s = e :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem rawRow_eq {E R L a : Bits} {es : Edges} {rs : List Row} {ls : List ℕ} {r : Row}
    (he : bitDecode E = some es) (hr : bitDecode R = some rs) (hl : bitDecode L = some ls)
    (ha : bitDecode a = some r) :
    rawRow (delimit E ++ (delimit R ++ L)) a = rowOk es rs ls r := by
  have hp : anyF rawParent (delimit E ++ a) R = rs.any (parent es r) := by
    refine anyF_decode hr fun b s hb => ?_
    simp only [rawParent, firstFrame_delimit, afterFrame_delimit, readRow_eq ha, readRow_eq hb,
      parent]
    congr 1
    refine anyF_decode he fun e z hz => ?_
    simp only [edgeLink, firstFrame_delimit, afterFrame_delimit, readRow_eq ha, readRow_eq hb,
      readEdge_eq hz]
  simp only [rawRow, firstFrame_delimit, afterFrame_delimit, readRow_eq ha, rowOk, hp]
  rw [allF_decode hr (Q := consistent r) fun b s hb => by rw [readRow_eq ha, readRow_eq hb],
    anyF_decode hl (Q := fun v => decide (r.1 = v)) fun v t ht => by
      rw [readRow_eq ha, Option.some.inj ht]]

private theorem verify_eq {x w : Bits} {i : BipartiteContractionInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, rs, ls⟩ := c
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hx'
  obtain ⟨hc, hw'⟩ := decode_pair_fields hw
  obtain ⟨hr, hl⟩ := decode_pair_fields hw'
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, check,
    MaximumLeafSpanningTree.gcCheck_eq hn he hc, frameLt_decode hl, Option.some.inj hk]
  have hle : (!decide (k < ls.length)) = decide (ls.length ≤ k) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq]
  rw [hle, allF_decode hr fun a r ha => rawRow_eq he hr hl ha]
  congr 1
  refine allF_decode he fun e z hz => ?_
  refine anyF_decode hr fun a r ha => ?_
  simp only [firstEnd, firstFrame_delimit, afterFrame_delimit]
  refine anyF_decode hr fun b s hb => ?_
  simp only [rawCover, firstFrame_delimit, afterFrame_delimit, readEdge_eq hz, readRow_eq ha,
    readRow_eq hb]

/-! ### Polynomial running time on all bit strings -/

private theorem polyFields {N E K C R L : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hc : IsPolyTime C) (hr : IsPolyTime R) (hl : IsPolyTime L) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (R s) (L s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have root := (A.comp A).comp F
  have color := (A.comp A).comp A
  have same {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun t => sameLabel (readRow (a t)) (readRow (b t)) :=
    combine Bool.and (polyNatEq (ha.comp root) (hb.comp root))
      (polyNatEq (ha.comp color) (hb.comp color))
  have agree : IsPolyTime fun s => consistent (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatEq (F.comp F) (A.comp F))) (same F A)
  have link : IsPolyTime fun s => edgeLink (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq ((F.comp F).comp F) (A.comp F))
        (polyNatEq ((F.comp A).comp F) (A.comp A)))
      (combine Bool.and (polyNatEq ((F.comp F).comp F) (A.comp A))
        (polyNatEq ((F.comp A).comp F) (A.comp F)))
  have par : IsPolyTime fun s => rawParent (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (same (F.comp A) A)
      (polyNatLt ((A.comp A).comp F) (((F.comp A).comp A).comp F)))
      (polyAnyF link (polyPack (F.comp A) A) (F.comp F))
  have budget : IsPolyTime fun s =>
      decide ((readRow (firstFrame s)).1 = decodeNat (afterFrame s)) := polyNatEq (F.comp F) A
  have small : IsPolyTime fun s => decide ((readRow (afterFrame s)).2.2.2 < 2) :=
    polyNatLt (A.comp color)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false, true])
  have row : IsPolyTime fun s => rawRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and small (polyAllF agree A ((F.comp A).comp F)))
      (combine Bool.or (polyNatEq (A.comp F) (A.comp root))
        (combine Bool.and (polyAnyF budget A ((F.comp A).comp A))
          (polyAnyF par (polyPack (F.comp F) A) ((F.comp A).comp F))))
  have cover : IsPolyTime fun s => rawCover (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq ((F.comp A).comp F) ((F.comp F).comp F))
      (polyNatEq (A.comp F) ((F.comp F).comp A)))
      (combine Bool.or (same (F.comp A) A)
        (polyNotB (polyNatEq ((F.comp A).comp color) (A.comp color))))
  have first : IsPolyTime fun s => firstEnd (firstFrame s) (afterFrame s) :=
    polyAnyF cover (polyPack (F.comp F) A) (F.comp A)
  have edge : IsPolyTime fun s => edgeOk (firstFrame s) (afterFrame s) :=
    polyAnyF first (polyPack A F) F
  have gc := (StreamScan.polyPair (polyPack hn (polyPack he hn)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst (N s) (E s)) (C s) := by
    simpa only [Function.comp_def, MaximumLeafSpanningTree.gcInst, List.append_assoc] using gc
  exact combine Bool.and (combine Bool.and (combine Bool.and hgc (polyNotB (polyFrameLt hk hl)))
    (polyAllF row (polyPack he (polyPack hr hl)) hr)) (polyAllF edge hr he)

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have es := polyDecodable_list (polyDecodable_prod nat nat)
  have rows : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nat nat)))
  have inst : PolyDecodable BipartiteContractionInstance :=
    polyDecodable_prod nat (polyDecodable_prod es nat)
  have cert : PolyDecodable Cert :=
    polyDecodable_prod es (polyDecodable_prod rows (polyDecodable_list nat))
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have run := polyFields (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame)
    ((x.comp polyAfterFrame).comp polyAfterFrame) (w.comp polyFirstFrame)
    ((w.comp polyAfterFrame).comp polyFirstFrame) ((w.comp polyAfterFrame).comp polyAfterFrame)
  have h := combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) run
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨s, t⟩ => ?_
  have pair : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **BIPARTITE CONTRACTION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem bipartiteContraction_mem_NP :
    bipartiteContractionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 150 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BipartiteContractionInstance) x with
  | none => simp [bipartiteContractionDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [bipartiteContractionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hb, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_eq hx hw] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.BipartiteContraction
