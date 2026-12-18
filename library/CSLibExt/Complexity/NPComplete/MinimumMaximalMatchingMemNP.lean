/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MINIMUM MAXIMAL MATCHING belongs to NP

A certificate for an instance `(n, E, K)` is a list `D` of pairs. The check `check i D` asks that
`D` has at most `K` entries, that every entry of `D` is an entry of `E`, that two entries of `D`
that meet (an entry of one equals an entry of the other) are equal, and that every entry of `E`
meets some entry of `D`. Well-formedness of the instance is checked without the certificate:
`0 < K ≤ |E|` directly, and the conditions on the edge list (no repeated entry, and `u, v < n`,
`u ≠ v` and `(v, u) ∉ E` for every entry `(u, v)`) by the GRAPH COLORING check
`GraphColoring.Verification.gcCheck` of the instance `(n, E, n)` with the edge list `E` itself as
the certificate, which colors each endpoint by its own number.

* `check_sound`, `exists_check`: on a well-formed instance, a passing certificate gives a maximal
  matching with at most `K` edges (the edges joining the two entries of each pair of `D`), and a
  maximal matching with at most `K` edges gives a passing certificate that is a sublist of `E`
  (the entries of `E` whose endpoints the matching joins). On an encoding `x` of a well-formed
  instance, every sublist of `E` has an encoding of at most `9 (|x| + 1)²` bits
  (`length_bitEncode_le`).
* `gcCheck_reduce`, `boundRaw_eq`: on a decoded instance `(n, E, K)`, the GRAPH COLORING check of
  `(n, E, n)` with the certificate `E` passes exactly when the edge list satisfies the conditions
  above, and the raw bound check passes exactly when `0 < K ≤ |E|`.
* `verify`: the checks on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  the raw check to `check`.
* `minimumMaximalMatching_mem_NP`: MINIMUM MAXIMAL MATCHING belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair unframeBits polyBlocks
  unframeBits_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- Two pairs meet: an entry of one equals an entry of the other. -/
private def meets (d e : ℕ × ℕ) : Bool :=
  decide (d.1 = e.1) || decide (d.1 = e.2) || decide (d.2 = e.1) || decide (d.2 = e.2)

/-- The check of a list `D` of pairs against a decoded instance `(n, E, K)`: `D` has at most `K`
entries, each entry of `D` is an entry of `E`, two entries of `D` that meet are equal, and each
entry of `E` meets some entry of `D`. -/
private def check (i : MinimumMaximalMatchingInstance) (D : List (ℕ × ℕ)) : Bool :=
  !decide (i.2.2 < D.length) &&
    D.all (fun d => i.2.1.any fun e => decide (e.1 = d.1) && decide (e.2 = d.2)) &&
    D.all (fun d => D.all fun d' =>
      !meets d d' || (decide (d'.1 = d.1) && decide (d'.2 = d.2))) &&
    i.2.1.all fun e => D.any fun d => meets e d

/-- The subgraph of the graph of `i` in which distinct vertices `u` and `v` are adjacent when
`(u, v)` or `(v, u)` is an entry of `D`, and whose vertices are those with a neighbour in it. Every
entry of `D` is an entry of the edge list (`hD`), so its edges are edges of the graph. -/
private def subgraphOf (i : MinimumMaximalMatchingInstance) (D : List (ℕ × ℕ))
    (hD : ∀ d ∈ D, d ∈ i.2.1) : (Graph i).Subgraph where
  verts := {v | ∃ w, (Cslib.Complexity.Karp.edgeGraph i.1 D).Adj v w}
  Adj := (Cslib.Complexity.Karp.edgeGraph i.1 D).Adj
  adj_sub {u v} h := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h ⊢
    exact ⟨h.1, h.2.imp (hD _) (hD _)⟩
  edge_vert {_ v} h := ⟨v, h⟩
  symm := (Cslib.Complexity.Karp.edgeGraph i.1 D).symm

private theorem subgraphOf_adj {i : MinimumMaximalMatchingInstance} {D : List (ℕ × ℕ)}
    {hD : ∀ d ∈ D, d ∈ i.2.1} {u v : Fin i.1} :
    (subgraphOf i D hD).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ D ∨ (v.val, u.val) ∈ D) := by
  simp only [subgraphOf, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- The subgraph of the pairs of `D` has at most as many edges as `D` has entries. -/
private theorem ncard_edgeSet_subgraphOf_le {i : MinimumMaximalMatchingInstance}
    {D : List (ℕ × ℕ)} {hD : ∀ d ∈ D, d ∈ i.2.1} :
    (subgraphOf i D hD).edgeSet.ncard ≤ D.length := by
  classical
  let f : Sym2 (Fin i.1) → Sym2 ℕ := Sym2.map Fin.val
  have himg : f '' (subgraphOf i D hD).edgeSet ⊆ ↑(D.map fun d => s(d.1, d.2)).toFinset := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.Subgraph.mem_edgeSet, subgraphOf_adj] at he
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases he.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  calc (subgraphOf i D hD).edgeSet.ncard = (f '' (subgraphOf i D hD).edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)).symm
    _ ≤ (↑(D.map fun d => s(d.1, d.2)).toFinset : Set (Sym2 ℕ)).ncard := Set.ncard_le_ncard himg
    _ = (D.map fun d => s(d.1, d.2)).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (D.map fun d => s(d.1, d.2)).length := List.toFinset_card_le _
    _ = D.length := List.length_map _

/-- In a list of pairs in which two entries that meet are equal, a number `a` paired with `b` and
with `c`, in either order, has `c = b`. -/
private theorem partner_eq {D : List (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ d' ∈ D, meets d d' = true → d' = d) {a b c : ℕ}
    (hab : (a, b) ∈ D ∨ (b, a) ∈ D) (hac : (a, c) ∈ D ∨ (c, a) ∈ D) : c = b := by
  rcases hab with h₁ | h₁ <;> rcases hac with h₂ | h₂ <;>
    have := hD _ h₁ _ h₂ (by simp [meets]) <;> simp only [Prod.mk.injEq] at this <;> omega

/-- A vertex that is an entry of a pair of `D` has a neighbour in the subgraph of the pairs of `D`,
when the instance is well formed. -/
private theorem exists_adj_subgraphOf {i : MinimumMaximalMatchingInstance} {D : List (ℕ × ℕ)}
    {hD : ∀ d ∈ D, d ∈ i.2.1} (hw : WellFormed i) {d : ℕ × ℕ} (hd : d ∈ D) {x : Fin i.1}
    (hx : x.val = d.1 ∨ x.val = d.2) : ∃ y, (subgraphOf i D hD).Adj x y := by
  obtain ⟨h₁, h₂, hne, -⟩ := hw.1.2 d (hD d hd)
  rcases hx with hx | hx
  · refine ⟨⟨d.2, h₂⟩, subgraphOf_adj.2 ⟨fun h => hne ?_, Or.inl ?_⟩⟩
    · rw [← hx, h]
    · rwa [hx]
  · refine ⟨⟨d.1, h₁⟩, subgraphOf_adj.2 ⟨fun h => hne ?_, Or.inr ?_⟩⟩
    · rw [← hx, h]
    · rwa [hx]

/-- **Soundness.** On a well-formed instance, a passing certificate `D` makes the instance
feasible: the subgraph of the pairs of `D` is a maximal matching with at most `K` edges. -/
private theorem check_sound {i : MinimumMaximalMatchingInstance} {D : List (ℕ × ℕ)}
    (hw : WellFormed i) (h : check i D = true) : MinimumMaximalMatchingFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hmem⟩, hmatch⟩, hdom⟩ := h
  have hsub : ∀ d ∈ D, d ∈ i.2.1 := fun d hd => by
    obtain ⟨e, he, h₁, h₂⟩ := hmem d hd
    rwa [← Prod.ext h₁ h₂]
  have hmatch' : ∀ d ∈ D, ∀ d' ∈ D, meets d d' = true → d' = d := by
    intro d hd d' hd' hm
    rcases hmatch d hd d' hd' with h | h
    · rw [h] at hm
      exact absurd hm Bool.false_ne_true
    · exact Prod.ext h.1 h.2
  refine ⟨subgraphOf i D hsub, ?_, ncard_edgeSet_subgraphOf_le.trans hlen, ?_⟩
  · rintro v ⟨w, hvw⟩
    change (subgraphOf i D hsub).Adj v w at hvw
    refine ⟨w, hvw, fun w' hvw' => ?_⟩
    exact Fin.ext (partner_eq hmatch' (subgraphOf_adj.1 hvw).2 (subgraphOf_adj.1 hvw').2)
  · intro u v huv _
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
    obtain ⟨e, he, hue⟩ : ∃ e ∈ i.2.1, (e.1 = u.val ∧ e.2 = v.val) ∨ (e.1 = v.val ∧ e.2 = u.val) :=
      huv.2.elim (fun h => ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩) (fun h => ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩)
    obtain ⟨d, hd, hm⟩ := hdom e he
    simp only [meets, Bool.or_eq_true, decide_eq_true_eq] at hm
    have huv' : (u.val = d.1 ∨ u.val = d.2) ∨ (v.val = d.1 ∨ v.val = d.2) := by omega
    rcases huv' with h | h
    · obtain ⟨y, hy⟩ := exists_adj_subgraphOf hw hd h
      exact ⟨y, Or.inl hy⟩
    · obtain ⟨y, hy⟩ := exists_adj_subgraphOf hw hd h
      exact ⟨y, Or.inr hy⟩

/-- **Completeness.** On a well-formed instance, a maximal matching with at most `K` edges gives
a passing certificate that is a sublist of the edge list: the entries of `E` whose endpoints the
matching joins. -/
private theorem exists_check {i : MinimumMaximalMatchingInstance} (hw : WellFormed i)
    (hf : MinimumMaximalMatchingFeasible i) :
    ∃ D : List (ℕ × ℕ), D.Sublist i.2.1 ∧ check i D = true := by
  classical
  obtain ⟨M, hM, hcard, hmax⟩ := hf
  obtain ⟨⟨hnd, hwf⟩, -, -⟩ := hw
  let P : ℕ × ℕ → Prop := fun e => ∃ h : e.1 < i.1 ∧ e.2 < i.1, M.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩
  let D := i.2.1.filter fun e => decide (P e)
  have memD : ∀ {e}, e ∈ D ↔ e ∈ i.2.1 ∧ P e := by
    intro e
    simp [D]
  -- Each edge of the matching is an entry of `D`, in one of its two orientations.
  have hcover : ∀ u v : Fin i.1, M.Adj u v → (u.val, v.val) ∈ D ∨ (v.val, u.val) ∈ D := by
    intro u v huv
    have hG := M.adj_sub huv
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hG
    rcases hG.2 with h | h
    · exact Or.inl (memD.2 ⟨h, ⟨u.isLt, v.isLt⟩, huv⟩)
    · exact Or.inr (memD.2 ⟨h, ⟨v.isLt, u.isLt⟩, huv.symm⟩)
  -- A vertex has at most one partner in the matching.
  have huniq : ∀ (a b c : ℕ) (ha : a < i.1) (hb : b < i.1) (hc : c < i.1),
      M.Adj ⟨a, ha⟩ ⟨b, hb⟩ → M.Adj ⟨a, ha⟩ ⟨c, hc⟩ → b = c :=
    fun _ _ _ _ _ _ h₁ h₂ => congrArg Fin.val (hM.eq_of_adj_left h₁ h₂)
  refine ⟨D, List.filter_sublist, ?_⟩
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, fun d hd => ⟨d, (memD.1 hd).1, rfl, rfl⟩⟩, ?_⟩, ?_⟩
  · -- `D` has at most `K` entries: distinct entries of `D` are distinct edges of the matching.
    let f : Sym2 (Fin i.1) → Sym2 ℕ := Sym2.map Fin.val
    let g : ℕ × ℕ → Sym2 ℕ := fun d => s(d.1, d.2)
    have hg : ∀ d ∈ D, ∀ d' ∈ D, g d = g d' → d = d' := by
      rintro ⟨a, b⟩ hd ⟨a', b'⟩ hd' h
      simp only [g, Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (memD.1 hd).1 (hwf _ (memD.1 hd').1).2.2.2
    have himg : (↑(D.map g).toFinset : Set (Sym2 ℕ)) ⊆ f '' M.edgeSet := by
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨⟨a, b⟩, hd, rfl⟩ := hz
      obtain ⟨-, ⟨ha, hb⟩, hab⟩ := memD.1 hd
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.Subgraph.mem_edgeSet.2 hab, rfl⟩
    calc D.length = (D.map g).length := (List.length_map _).symm
      _ = (D.map g).toFinset.card :=
        (List.toFinset_card_of_nodup ((hnd.filter _).map_on hg)).symm
      _ = (↑(D.map g).toFinset : Set (Sym2 ℕ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (f '' M.edgeSet).ncard := Set.ncard_le_ncard himg
      _ = M.edgeSet.ncard :=
        Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)
      _ ≤ i.2.2 := hcard
  · -- Two entries of `D` that meet are equal: the matching gives each vertex at most one partner,
    -- and the edge list holds no edge in both orientations.
    rintro ⟨a, b⟩ hd ⟨a', b'⟩ hd'
    obtain ⟨he, ⟨ha, hb⟩, hab⟩ := memD.1 hd
    obtain ⟨he', ⟨ha', hb'⟩, hab'⟩ := memD.1 hd'
    by_cases hm : meets (a, b) (a', b') = true
    · right
      simp only [meets, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with ((h | h) | h) | h
      · subst h
        exact ⟨rfl, (huniq _ _ _ ha hb hb' hab hab').symm⟩
      · subst h
        obtain rfl := huniq _ _ _ ha hb ha' hab hab'.symm
        exact absurd he' (hwf _ he).2.2.2
      · subst h
        obtain rfl := huniq _ _ _ hb ha hb' hab.symm hab'
        exact absurd he' (hwf _ he).2.2.2
      · subst h
        exact ⟨(huniq _ _ _ hb ha ha' hab.symm hab'.symm).symm, rfl⟩
    · left
      simpa using hm
  · -- Each entry of `E` meets an entry of `D`, by maximality of the matching.
    rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hne, -⟩ := hwf _ he
    have hG : (Graph i).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    by_cases hab : M.Adj ⟨a, ha⟩ ⟨b, hb⟩
    · exact ⟨(a, b), memD.2 ⟨he, ⟨ha, hb⟩, hab⟩, by simp [meets]⟩
    · obtain ⟨w, hw | hw⟩ := hmax _ _ hG hab
      · rcases hcover _ _ hw with h | h
        · exact ⟨_, h, by simp [meets]⟩
        · exact ⟨_, h, by simp [meets]⟩
      · rcases hcover _ _ hw with h | h
        · exact ⟨_, h, by simp [meets]⟩
        · exact ⟨_, h, by simp [meets]⟩

/-! ### The check on raw bit strings -/

/-- A pair `x` equal to the pair `c`, read on `delimit c ++ x`. -/
private def pairEqRaw (c x : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame x) = decodeNat (afterFrame c))

/-- A pair `c` meeting the pair `x`, read on `delimit c ++ x`. -/
private def meetsRaw (c x : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (firstFrame x)) ||
    decide (decodeNat (firstFrame c) = decodeNat (afterFrame x)) ||
    decide (decodeNat (afterFrame c) = decodeNat (firstFrame x)) ||
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame x))

/-- A pair `d` equal to some frame of `E`, read on `delimit E ++ d`. -/
private def memRaw (E d : List Bool) : Bool :=
  anyF pairEqRaw d E

/-- Two pairs `c` and `x` that are equal when they meet, read on `delimit c ++ x`. -/
private def sameRaw (c x : List Bool) : Bool :=
  !meetsRaw c x || pairEqRaw c x

/-- A pair `e` that meets some frame of `D`, read on `delimit D ++ e`. -/
private def domRaw (D e : List Bool) : Bool :=
  anyF meetsRaw e D

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !frameLt (afterFrame (afterFrame x)) w && allF memRaw (firstFrame (afterFrame x)) w &&
    allF (fun D d => allF sameRaw d D) w w && allF domRaw w (firstFrame (afterFrame x))

/-- The bound of a raw instance `(n, E, K)`: `K` is positive and at most the number of frames
of `E`. -/
private def boundRaw (x : List Bool) : Bool :=
  !(afterFrame (afterFrame x)).isEmpty &&
    (frameLt (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) ||
      frameCountEq (afterFrame (afterFrame x)) (firstFrame (afterFrame x)))

private theorem fields_of_decode {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

private theorem pairEqRaw_eq {c x : List Bool} {a b : ℕ × ℕ} (hc : bitDecode c = some a)
    (hx : bitDecode x = some b) :
    pairEqRaw c x = (decide (b.1 = a.1) && decide (b.2 = a.2)) := by
  obtain ⟨hc₁, hc₂⟩ := fields_of_decode hc
  obtain ⟨hx₁, hx₂⟩ := fields_of_decode hx
  simp only [pairEqRaw, hc₁, hc₂, hx₁, hx₂]

private theorem meetsRaw_eq {c x : List Bool} {a b : ℕ × ℕ} (hc : bitDecode c = some a)
    (hx : bitDecode x = some b) : meetsRaw c x = meets a b := by
  obtain ⟨hc₁, hc₂⟩ := fields_of_decode hc
  obtain ⟨hx₁, hx₂⟩ := fields_of_decode hx
  simp only [meetsRaw, meets, hc₁, hc₂, hx₁, hx₂]

private theorem memRaw_eq {Ew d : List Bool} {E : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hd : bitDecode d = some a) :
    memRaw Ew d = E.any fun e => decide (e.1 = a.1) && decide (e.2 = a.2) :=
  anyF_decode hE fun _ _ he => pairEqRaw_eq hd he

private theorem sameRaw_eq {c x : List Bool} {a b : ℕ × ℕ} (hc : bitDecode c = some a)
    (hx : bitDecode x = some b) :
    sameRaw c x = (!meets a b || (decide (b.1 = a.1) && decide (b.2 = a.2))) := by
  simp only [sameRaw, meetsRaw_eq hc hx, pairEqRaw_eq hc hx]

private theorem domRaw_eq {Dw e : List Bool} {D : List (ℕ × ℕ)} {b : ℕ × ℕ}
    (hD : bitDecode Dw = some D) (he : bitDecode e = some b) :
    domRaw Dw e = D.any fun a => meets b a :=
  anyF_decode hD fun _ _ hd => meetsRaw_eq he hd

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumMaximalMatchingInstance}
    {D : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some D) :
    checkRaw x w = check i D := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨-, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [checkRaw, check]
  rw [frameLt_decode hw, eK, allF_decode hw (fun d a hd => memRaw_eq hE hd),
    allF_decode hw (fun d a hd => by
      rw [allF_decode hw (fun d' b hd' => sameRaw_eq hd hd')]),
    allF_decode hE (fun e b he => domRaw_eq hw he)]

/-- On a decoded instance `(n, E, K)`, the raw bound check is `0 < K ≤ |E|`. -/
private theorem boundRaw_eq {x : List Bool} {i : MinimumMaximalMatchingInstance}
    (hx : bitDecode x = some i) : boundRaw x = decide (0 < i.2.2 ∧ i.2.2 ≤ i.2.1.length) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨-, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hemp : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [← eK, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, decodeNat_eq_zero_iff]
  simp only [boundRaw, hemp, frameLt_decode hE, frameCountEq_decode hE, eK]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
    decide_eq_true_eq]
  omega

/-! ### Well-formedness through the GRAPH COLORING check -/

-- Glue to the GRAPH COLORING check: the instance `(n, E, n)`, read on a raw instance `(n, E, K)`,
-- with the edge list `E` itself as the certificate. Membership proofs of other graph problems on
-- instances `(n, E, K)` can check the edge list the same way; the glue is kept private so that
-- such copies can later be folded into one shared lemma.

/-- The GRAPH COLORING instance `(n, E, n)`, read on a raw instance `(n, E, K)`. -/
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- An edge list on `n` vertices with no repeated entry, whose entries `(u, v)` have `u, v < n`,
`u ≠ v` and `(v, u)` absent, passes the GRAPH COLORING check with `n` colors when each endpoint
takes its own number as its color. -/
private theorem ok_self {n K : ℕ} {E : List (ℕ × ℕ)} (hw : GraphColoring.WellFormed (n, E, K)) :
    GraphColoring.Verification.ok n n E E = true := by
  obtain ⟨hnd, hwf⟩ := hw
  have hr : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  simp only [GraphColoring.Verification.ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.all_eq_true]
  refine ⟨⟨⟨trivial, em _⟩, fun r hr' => ?_⟩, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃, -⟩ := hwf e he
    exact (GraphColoring.Verification.single_iff n n _).2 ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hwf e' he').2.2.2 ?_, id, id, id, id⟩
    rwa [show (e'.2, e'.1) = e from Prod.ext h.1.symm h.2.symm]

/-- On a decoded instance `(n, E, K)`, the GRAPH COLORING check of `(n, E, n)` with the
certificate `E` passes exactly when `(n, E, n)` is a well-formed GRAPH COLORING instance. -/
private theorem gcCheck_reduce {x : List Bool} {i : MinimumMaximalMatchingInstance}
    (hx : bitDecode x = some i) :
    GraphColoring.Verification.gcCheck (reduce x) (firstFrame (afterFrame x)) = true ↔
      GraphColoring.WellFormed (i.1, i.2.1, i.1) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hEK
  have hr : bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (n, E, n) := by
    simp [reduce, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, hn, hE]
  simp only [GraphColoring.Verification.gcCheck, hr, hE]
  exact ⟨fun h => (GraphColoring.Verification.sound h).1, ok_self⟩

/-! ### The verifier -/

/-- **The verifier.** The instance and the certificate decode, the instance is well formed, and
the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumMaximalMatchingInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome &&
    GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame (afterFrame q.1)) &&
    boundRaw q.1 && checkRaw q.1 q.2

private theorem verify_of_decode {x w : List Bool} {i : MinimumMaximalMatchingInstance}
    {D : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some D) :
    verify (x, w) = true ↔ WellFormed i ∧ check i D = true := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    gcCheck_reduce hx, boundRaw_eq hx, checkRaw_eq hx hw, decide_eq_true_eq]
  exact Iff.rfl

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hMeets : IsPolyTime fun s => meetsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hF) (hA.comp hA)))
      (polyNatEq (hF.comp hA) (hA.comp hF))) (polyNatEq (hF.comp hA) (hA.comp hA))
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hPair hA hF
  have hSame : IsPolyTime fun s => sameRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB hMeets) hPair
  have hRow : IsPolyTime fun s => allF sameRaw (afterFrame s) (firstFrame s) :=
    polyAllF hSame hA hF
  have hDom : IsPolyTime fun s => domRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hMeets hA hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (polyFrameLt hK hW))
    (polyAllF hMem hE hW)) (polyAllF (P := fun D d => allF sameRaw d D) hRow hW hW))
    (polyAllF hDom hW hE)

private theorem polyBoundRaw {X : List Bool → List Bool} (hX : IsPolyTime X) :
    IsPolyTime fun s => boundRaw (X s) := by
  have hE := (hX.comp polyAfterFrame).comp polyFirstFrame
  have hK := (hX.comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.and (polyNotB (hK.comp polyIsEmpty))
    (combine Bool.or (polyFrameLt hK hE) (polyFrameCountEq hK hE))

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumMaximalMatchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hgc := (polyPair (hX.comp polyReduce) ((hX.comp polyAfterFrame).comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hinst _ hX) (hcert _ hW)) hgc) (polyBoundRaw hX)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, a sublist of the
edge list has an encoding of at most `9 (|x| + 1)²` bits. -/
private theorem length_bitEncode_le {x : List Bool} {i : MinimumMaximalMatchingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {D : List (ℕ × ℕ)}
    (hsub : D.Sublist i.2.1) : (bitEncode D).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, -⟩ := decode_pair_fields hx
  have hsize : n.size ≤ x.length + 1 := by
    have en : decodeNat (firstFrame x) = n := Option.some.inj hn
    have h₁ : n.size ≤ (firstFrame x).length + 1 := by
      rw [← en, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _
    have h₂ := length_frames x
    omega
  have hD : D.length ≤ x.length :=
    hsub.length_le.trans (Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx)
  have hb : ∀ t ∈ D.map fun p => 4 * p.1.size + 2 * p.2.size + 3, t ≤ 6 * (x.length + 1) + 3 := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    have h₁ : d.1 < n := (hw.1.2 d (hsub.subset hd)).1
    have h₂ : d.2 < n := (hw.1.2 d (hsub.subset hd)).2.1
    have := Nat.size_le_size h₁.le
    have := Nat.size_le_size h₂.le
    omega
  have hs := List.sum_le_length_nsmul _ _ hb
  rw [List.length_map, smul_eq_mul] at hs
  rw [GraphColoring.Verification.encoded_pairs_length]
  nlinarith

/-- **MINIMUM MAXIMAL MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumMaximalMatching_mem_NP :
    minimumMaximalMatchingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumMaximalMatchingInstance) x with
  | none =>
    simp [minimumMaximalMatchingDec, hx, verify]
  | some i =>
    simp only [minimumMaximalMatchingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨D, hsub, hc⟩ := exists_check hw hf
      refine ⟨bitEncode D, ?_, ?_⟩
      · simpa using length_bitEncode_le hx hw hsub
      · exact (verify_of_decode hx (bitDecode_bitEncode D)).2 ⟨hw, hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verify, hw] at hv
      | some D =>
        obtain ⟨hwf, hc⟩ := (verify_of_decode hx hw).1 hv
        exact ⟨hwf, check_sound hwf hc⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching
