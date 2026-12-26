/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedPointFreeAutomorphismDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.GroupTheory.Perm.Fin

/-!
# FIXED-POINT-FREE AUTOMORPHISM belongs to NP

A certificate for an instance `(n, E)` is a list `c` of pairs of vertices. The check `check i c`
asks that

* the edge list `E` has no repeated entry, and each edge of `E` has endpoints below `n` and its
  reverse is not in `E`;
* `c` has no repeated entry; each pair `(v, w)` of `c` has `v ≠ w` and `v` an endpoint of an edge
  of `E`; and two pairs of `c` have equal first entries exactly when they have equal second
  entries;
* for each edge `(u, v)` of `E` some edge `(u', v')` of `E` has `(u, u'), (v, v') ∈ c` or
  `(u, v'), (v, u') ∈ c`;
* `n ≠ |c| + 1`.

* `check_sound`, `check_complete`: an instance passes the check with some certificate exactly when
  it is well formed and has a fixed-point-free automorphism; for such an automorphism `f`, the
  certificate of the pairs `(v, f v)` at the endpoints `v` of edges passes, and it has at most
  `18 (|x| + 1)²` bits on an encoding `x` of the instance (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings, read with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`); `checkRaw_eq` relates it to
  `check`. Its two tests for repeated entries are `BanksWinner.nodupRaw false`
  (`BanksWinner.nodupRaw_pair`, `BanksWinner.polyNodupRaw`), and it compares pairs with
  `BanksWinner.arcEqRaw`.
* `fixedPointFreeAutomorphism_mem_NP`: FIXED-POINT-FREE AUTOMORPHISM belongs to NP.

Reused and adapted code, all from modules of this library (each helper also names its source):

* used as they are: `BanksWinner.arcEqRaw`, `BanksWinner.nodupRaw`, `BanksWinner.nodupRaw_pair`
  and `BanksWinner.polyNodupRaw` of `BanksWinnerMemNP.lean`;
  `ConjunctiveBooleanQuery.length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP.lean` and
  `MinimumEquivalentDigraph.size_decodeNat_le` of `MinimumEquivalentDigraphMemNP.lean` (in
  `length_certificateOf_le`); `MaximumLeafSpanningTree.frameCountEq_cons_nil` of
  `MaximumLeafSpanningTreeMemNP.lean` (in `checkRaw_eq`);
* the verifier layer (`verify`, `polyVerify` and the polynomial-time step for `arcEqRaw` in
  `polyCheckRaw`), the membership test `anyF arcEqRaw (delimit a ++ b) w` and its reading
  `anyF_arcEqRaw_eq`, the way the raw check is read on decoded values (`checkRaw_eq`) and shown
  polynomial-time (`polyCheckRaw`), the pair-consistency test in `pairOkRaw` (the private
  `consistentRaw`) and the proof of `fixedPointFreeAutomorphism_mem_NP` follow
  `ConjunctiveBooleanQueryMemNP.lean`;
* the endpoint test in `pairOkRaw` is the private `touchesRaw` of
  `MaximumLeafSpanningTreeMemNP.lean`;
* the edge clause in `edgeOk` follows the private `arcOk` of `BanksWinnerMemNP.lean`, and the two
  range tests of `edgeRaw` are those of the private `arcOkRaw` of
  `MinimumEquivalentDigraphMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyBlocks unframeBits unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers adapted from other modules -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, with the raw check `R`
-- as a parameter: the instance and the certificate decode, and `R` accepts them.
private def verify (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := FixedPointFreeAutomorphismInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome && R q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`: the verifier is
-- polynomial-time when the raw check is, on polynomial-time arguments.
private theorem polyVerify {R : List Bool → List Bool → Bool}
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) : IsPolyTime (verify R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable FixedPointFreeAutomorphismInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hR hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The check on decoded instances -/

-- An edge `e` has no listed reverse and endpoints below `n`, and the certificate `c` maps its
-- endpoints to the endpoints of a listed edge. For a listed edge, the first three tests give the
-- edge clause of `WellFormed`, which the private `arcOk` of `BanksWinnerMemNP.lean` restates with
-- one more test, for distinct endpoints: a listed edge from a vertex to itself is its own reverse.
private def edgeOk (n : ℕ) (E c : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  !E.contains (e.2, e.1) && decide (e.1 < n) && decide (e.2 < n) &&
    E.any fun e' => c.contains (e.1, e'.1) && c.contains (e.2, e'.2) ||
      c.contains (e.1, e'.2) && c.contains (e.2, e'.1)

-- A pair `p` of the certificate `c` moves its vertex, its vertex lies on an edge, and `p` and
-- each pair `q` of `c` have equal vertices exactly when they have equal images.
private def pairOk (E c : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  !decide (p.1 = p.2) && E.any (fun e => decide (e.1 = p.1) || decide (e.2 = p.1)) &&
    c.all fun q => decide (p.1 = q.1) == decide (p.2 = q.2)

-- The check of a certificate against a decoded instance.
private def check (i : FixedPointFreeAutomorphismInstance) (c : List (ℕ × ℕ)) : Bool :=
  decide i.2.Nodup && decide c.Nodup && i.2.all (edgeOk i.1 i.2 c) && c.all (pairOk i.2 c) &&
    !decide (c.length + 1 = i.1)

-- A finite type with other than one element has a permutation that moves every element.
private theorem exists_perm_ne_self (α : Type) [Fintype α] (h : Fintype.card α ≠ 1) :
    ∃ τ : Equiv.Perm α, ∀ x, τ x ≠ x := by
  classical
  let e := Fintype.equivFin α
  refine ⟨(e.trans (finRotate _)).trans e.symm, fun x hx => ?_⟩
  have h2 : 2 ≤ Fintype.card α := by
    have := Fintype.card_pos_iff.2 ⟨x⟩
    omega
  have hmem : e x ∈ (finRotate (Fintype.card α)).supportFinset := by
    rw [support_finRotate_of_le h2]
    exact Finset.mem_univ _
  rw [Equiv.Perm.mem_supportFinset_iff] at hmem
  apply hmem
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq] at hx
  exact hx

-- The vertices of `Fin n` listed in a duplicate-free list of numbers below `n` are as many as the
-- list has entries.
private theorem card_mem_eq {n : ℕ} {D : List ℕ} (hD : D.Nodup) (hlt : ∀ d ∈ D, d < n) :
    Fintype.card {v : Fin n // (v : ℕ) ∈ D} = D.length := by
  classical
  rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup hD]
  refine Finset.card_bij (fun v _ => (v : ℕ)) (fun v hv => ?_) (fun a _ b _ h => Fin.ext h)
    (fun d hd => ?_)
  · simpa using hv
  · exact ⟨⟨d, hlt d (by simpa using hd)⟩, by simpa using hd, rfl⟩

-- **Soundness, on the conditions of the check.** A certificate meeting the conditions of the check
-- gives a fixed-point-free automorphism.
private theorem feasible_of {n : ℕ} {E c : List (ℕ × ℕ)} (hwf : WellFormed (n, E))
    (hc : c.Nodup)
    (hpair : ∀ p ∈ c, p.1 ≠ p.2 ∧ (∃ e ∈ E, e.1 = p.1 ∨ e.2 = p.1) ∧
      ∀ q ∈ c, (p.1 = q.1 ↔ p.2 = q.2))
    (hmaps : ∀ e ∈ E, ∃ e' ∈ E, (e.1, e'.1) ∈ c ∧ (e.2, e'.2) ∈ c ∨
      (e.1, e'.2) ∈ c ∧ (e.2, e'.1) ∈ c)
    (hcount : c.length + 1 ≠ n) :
    FixedPointFreeAutomorphismFeasible (n, E) := by
  classical
  -- The endpoints of an edge are the first entries of pairs of `c`.
  have hdom : ∀ e ∈ E, (∃ b, (e.1, b) ∈ c) ∧ ∃ b, (e.2, b) ∈ c := by
    intro e he
    obtain ⟨e', -, h | h⟩ := hmaps e he
    · exact ⟨⟨_, h.1⟩, _, h.2⟩
    · exact ⟨⟨_, h.1⟩, _, h.2⟩
  -- The second entry of a pair of `c` is an endpoint of an edge.
  have himg : ∀ p ∈ c, ∃ e ∈ E, e.1 = p.2 ∨ e.2 = p.2 := by
    intro p hp
    obtain ⟨-, ⟨e, he, hv⟩, hq⟩ := hpair p hp
    obtain ⟨e', he', h | h⟩ := hmaps e he
    · rcases hv with hv | hv
      · exact ⟨e', he', Or.inl ((hq _ h.1).1 hv.symm).symm⟩
      · exact ⟨e', he', Or.inr ((hq _ h.2).1 hv.symm).symm⟩
    · rcases hv with hv | hv
      · exact ⟨e', he', Or.inr ((hq _ h.1).1 hv.symm).symm⟩
      · exact ⟨e', he', Or.inl ((hq _ h.2).1 hv.symm).symm⟩
  have hlt : ∀ e ∈ E, ∀ v, (e.1 = v ∨ e.2 = v) → v < n := by
    rintro e he v (rfl | rfl)
    · exact (hwf.2 e he).1
    · exact (hwf.2 e he).2.1
  have hlt₁ : ∀ p ∈ c, p.1 < n := fun p hp => by
    obtain ⟨e, he, hv⟩ := (hpair p hp).2.1
    exact hlt e he _ hv
  have hlt₂ : ∀ p ∈ c, p.2 < n := fun p hp => by
    obtain ⟨e, he, hv⟩ := himg p hp
    exact hlt e he _ hv
  -- `c` is the graph of a map `g`.
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ p ∈ c, g p.1 = p.2 := by
    refine ⟨fun v => if h : ∃ b, (v, b) ∈ c then Classical.choose h else v, fun p hp => ?_⟩
    have h : ∃ b, (p.1, b) ∈ c := ⟨p.2, hp⟩
    change (if h : ∃ b, (p.1, b) ∈ c then Classical.choose h else p.1) = p.2
    rw [dite_eq_left h]
    exact (((hpair p hp).2.2 _ (Classical.choose_spec h)).1 rfl).symm
  -- The vertices that are first entries of pairs of `c`: those on an edge.
  let D : Fin n → Prop := fun v => (v : ℕ) ∈ c.map Prod.fst
  have hD : ∀ v : Fin n, D v ↔ ∃ b, ((v : ℕ), b) ∈ c := fun v => by
    simp only [D, List.mem_map]
    constructor
    · rintro ⟨p, hp, hv⟩
      exact ⟨p.2, hv ▸ hp⟩
    · rintro ⟨b, hb⟩
      exact ⟨_, hb, rfl⟩
  have hgD : ∀ v : Fin n, D v → g v < n ∧ ∃ b, (g v, b) ∈ c := fun v hv => by
    obtain ⟨b, hb⟩ := (hD v).1 hv
    have hgb : g v = b := hg _ hb
    obtain ⟨e, he, he'⟩ := himg _ hb
    simp only at he'
    refine ⟨hgb ▸ hlt₂ _ hb, ?_⟩
    rw [hgb]
    rcases he' with he' | he'
    · exact he' ▸ (hdom e he).1
    · exact he' ▸ (hdom e he).2
  -- The isolated vertices have a permutation without fixed points.
  have hcard : Fintype.card {v : Fin n // ¬D v} ≠ 1 := by
    have hnd : (c.map Prod.fst).Nodup := hc.map_on fun p hp q hq h =>
      Prod.ext h (((hpair p hp).2.2 q hq).1 h)
    have h₁ : Fintype.card {v : Fin n // D v} = c.length := by
      rw [← List.length_map Prod.fst]
      exact card_mem_eq hnd (fun d hd => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
        exact hlt₁ p hp)
    have h₂ := Fintype.card_subtype_le D
    rw [Fintype.card_subtype_compl, Fintype.card_fin, h₁]
    rw [h₁, Fintype.card_fin] at h₂
    omega
  obtain ⟨τ, hτ⟩ := exists_perm_ne_self _ hcard
  -- The permutation: `g` on the vertices on edges, `τ` on the isolated vertices.
  let σ₀ : Fin n → Fin n := fun v =>
    if h : D v then ⟨g v, (hgD v h).1⟩ else (τ ⟨v, h⟩ : Fin n)
  have hσ₀ : Function.Injective σ₀ := by
    intro u v huv
    by_cases hu : D u <;> by_cases hv : D v
    · simp only [σ₀, hu, hv, ↓reduceDIte, Fin.mk.injEq] at huv
      obtain ⟨b, hb⟩ := (hD u).1 hu
      obtain ⟨b', hb'⟩ := (hD v).1 hv
      have := ((hpair _ hb).2.2 _ hb').2
      rw [← hg _ hb, ← hg _ hb'] at this
      exact Fin.ext (this huv)
    · simp only [σ₀, hu, hv, ↓reduceDIte] at huv
      exact absurd ((hD _).2 (huv ▸ (hgD u hu).2)) (τ ⟨v, hv⟩).2
    · simp only [σ₀, hu, hv, ↓reduceDIte] at huv
      exact absurd ((hD _).2 (huv.symm ▸ (hgD v hv).2)) (τ ⟨u, hu⟩).2
    · simp only [σ₀, hu, hv, ↓reduceDIte] at huv
      exact congrArg Subtype.val (τ.injective (Subtype.ext huv))
  let σ := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.1 hσ₀)
  have hσ : ∀ v : Fin n, D v → (σ v : ℕ) = g v := fun v hv => by
    simp only [σ, Equiv.ofBijective_apply, σ₀, hv, ↓reduceDIte]
  -- Edges go to edges.
  have hedge : ∀ e ∈ E, ∀ u v : Fin n, (u : ℕ) = e.1 → (v : ℕ) = e.2 →
      (Graph (n, E)).Adj (σ u) (σ v) := by
    intro e he u v hu hv
    have hDu : D u := (hD u).2 (hu ▸ (hdom e he).1)
    have hDv : D v := (hD v).2 (hv ▸ (hdom e he).2)
    have hne : σ u ≠ σ v := fun h => (hwf.2 e he).2.2.1 (hu ▸ hv ▸ congrArg Fin.val
      (σ.injective h))
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, ?_⟩
    change ((σ u : ℕ), (σ v : ℕ)) ∈ E ∨ ((σ v : ℕ), (σ u : ℕ)) ∈ E
    rw [hσ u hDu, hσ v hDv]
    obtain ⟨e', he', h | h⟩ := hmaps e he
    · left
      rw [hu, hv, hg _ h.1, hg _ h.2]
      exact he'
    · right
      rw [hu, hv, hg _ h.1, hg _ h.2]
      exact he'
  have hfwd : ∀ u v, (Graph (n, E)).Adj u v → (Graph (n, E)).Adj (σ u) (σ v) := by
    intro u v h
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h' | h'
    · exact hedge _ h' u v rfl rfl
    · exact (hedge _ h' v u rfl rfl).symm
  -- Being a bijection of a finite graph, `σ` maps non-edges to non-edges.
  have hbwd : ∀ u v, (Graph (n, E)).Adj (σ u) (σ v) → (Graph (n, E)).Adj u v := by
    intro u v h
    have hmapsTo : Set.MapsTo (Sym2.map σ) (Graph (n, E)).edgeSet (Graph (n, E)).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b => exact hfwd a b he
    have hbij := ((Set.toFinite _).injOn_iff_bijOn_of_mapsTo hmapsTo).1
      (Sym2.map.injective σ.injective).injOn
    obtain ⟨e, he, hee⟩ := hbij.surjOn (show s(σ u, σ v) ∈ (Graph (n, E)).edgeSet from h)
    have : e = s(u, v) := Sym2.map.injective σ.injective (by rw [hee, Sym2.map_mk])
    rw [this] at he
    exact he
  refine ⟨⟨σ, fun {u v} => ⟨hbwd u v, hfwd u v⟩⟩, fun v => ?_⟩
  change σ v ≠ v
  by_cases hv : D v
  · intro h
    obtain ⟨b, hb⟩ := (hD v).1 hv
    have := (hpair _ hb).1
    rw [← hg _ hb, ← hσ v hv, h] at this
    exact this rfl
  · intro h
    apply hτ ⟨v, hv⟩
    apply Subtype.ext
    simpa only [σ, Equiv.ofBijective_apply, σ₀, hv, ↓reduceDIte] using h

-- **Soundness.** A passing certificate gives a well-formed instance with a fixed-point-free
-- automorphism.
private theorem check_sound {i : FixedPointFreeAutomorphismInstance} {c : List (ℕ × ℕ)}
    (h : check i c = true) : WellFormed i ∧ FixedPointFreeAutomorphismFeasible i := by
  obtain ⟨n, E⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hE, hc⟩, hedge⟩, hpair⟩, hcount⟩ := h
  have hedge' : ∀ e ∈ E, ((e.2, e.1) ∉ E ∧ e.1 < n ∧ e.2 < n) ∧
      ∃ e' ∈ E, (e.1, e'.1) ∈ c ∧ (e.2, e'.2) ∈ c ∨ (e.1, e'.2) ∈ c ∧ (e.2, e'.1) ∈ c :=
    fun e he => by simpa [edgeOk, and_assoc] using hedge e he
  -- A listed edge from a vertex to itself would be its own reverse.
  have hwf : WellFormed (n, E) := ⟨hE, fun e he => by
    obtain ⟨⟨hrev, h₁, h₂⟩, -⟩ := hedge' e he
    refine ⟨h₁, h₂, fun h => hrev ?_, hrev⟩
    rwa [show (e.2, e.1) = e from Prod.ext h.symm h]⟩
  refine ⟨hwf, feasible_of hwf hc (fun p hp => ?_) (fun e he => (hedge' e he).2) hcount⟩
  have := hpair p hp
  simp only [pairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    decide_eq_decide] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

-- The certificate of an automorphism `f`: the pairs `(v, f v)` at the endpoints `v` of edges.
private def certificateOf (i : FixedPointFreeAutomorphismInstance) (f : Graph i ≃g Graph i) :
    List (ℕ × ℕ) :=
  (i.2.flatMap fun e => [e.1, e.2]).dedup.map fun v =>
    (v, if h : v < i.1 then (f ⟨v, h⟩ : ℕ) else v)

-- **Completeness.** A well-formed instance with a fixed-point-free automorphism `f` passes the
-- certificate of `f`.
private theorem check_complete {i : FixedPointFreeAutomorphismInstance} (hw : WellFormed i)
    (f : Graph i ≃g Graph i) (hf : ∀ v, f v ≠ v) : check i (certificateOf i f) = true := by
  classical
  obtain ⟨n, E⟩ := i
  -- The endpoints of the edges.
  set L := (E.flatMap fun e => [e.1, e.2]).dedup
  have hmemL : ∀ v, v ∈ L ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := fun v => by
    simp only [L, List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨e, he, h | h⟩
      · exact ⟨e, he, Or.inl h.symm⟩
      · exact ⟨e, he, Or.inr h.symm⟩
    · rintro ⟨e, he, h | h⟩
      · exact ⟨e, he, Or.inl h.symm⟩
      · exact ⟨e, he, Or.inr h.symm⟩
  have hLlt : ∀ v ∈ L, v < n := fun v hv => by
    obtain ⟨e, he, h | h⟩ := (hmemL v).1 hv
    · exact h ▸ (hw.2 e he).1
    · exact h ▸ (hw.2 e he).2.1
  let g : ℕ → ℕ := fun v => if h : v < n then (f ⟨v, h⟩ : ℕ) else v
  have hg : ∀ v (h : v < n), g v = f ⟨v, h⟩ := fun v h => by simp only [g, h, ↓reduceDIte]
  have hcert : certificateOf (n, E) f = L.map fun v => (v, g v) := rfl
  have hgL : ∀ v ∈ L, (v, g v) ∈ certificateOf (n, E) f := fun v hv => by
    rw [hcert]
    exact List.mem_map_of_mem hv
  have hadj : ∀ e ∈ E, ∀ (h₁ : e.1 < n) (h₂ : e.2 < n),
      (Graph (n, E)).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := by
    intro e he h₁ h₂
    exact (SimpleGraph.fromRel_adj _ _ _).2
      ⟨fun h => (hw.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  -- A vertex with a neighbour is an endpoint of an edge.
  have hend : ∀ a b : Fin n, (Graph (n, E)).Adj a b → (a : ℕ) ∈ L := by
    intro a b h
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h' | h'
    · exact (hmemL _).2 ⟨_, h', Or.inl rfl⟩
    · exact (hmemL _).2 ⟨_, h', Or.inr rfl⟩
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true]
  refine ⟨⟨⟨⟨hw.1, ?_⟩, fun e he => ?_⟩, fun p hp => ?_⟩, ?_⟩
  · rw [hcert]
    exact (List.nodup_dedup _).map fun a b h => (Prod.ext_iff.1 h).1
  · -- The edge is well formed, and `f` maps it to an edge.
    have h₁ := (hw.2 e he).1
    have h₂ := (hw.2 e he).2.1
    have hfa := (SimpleGraph.fromRel_adj _ _ _).1 (f.map_adj_iff.2 (hadj e he h₁ h₂))
    have he₁ : e.1 ∈ L := (hmemL _).2 ⟨e, he, Or.inl rfl⟩
    have he₂ : e.2 ∈ L := (hmemL _).2 ⟨e, he, Or.inr rfl⟩
    have hmap : ∃ e' ∈ E, (e.1, e'.1) ∈ certificateOf (n, E) f ∧
        (e.2, e'.2) ∈ certificateOf (n, E) f ∨ (e.1, e'.2) ∈ certificateOf (n, E) f ∧
        (e.2, e'.1) ∈ certificateOf (n, E) f := by
      rcases hfa.2 with h | h
      · refine ⟨_, h, Or.inl ⟨?_, ?_⟩⟩
        · rw [← hg _ h₁]
          exact hgL _ he₁
        · rw [← hg _ h₂]
          exact hgL _ he₂
      · refine ⟨_, h, Or.inr ⟨?_, ?_⟩⟩
        · rw [← hg _ h₁]
          exact hgL _ he₁
        · rw [← hg _ h₂]
          exact hgL _ he₂
    have := hw.2 e he
    simpa [edgeOk, and_assoc, this.1, this.2.1, this.2.2.2] using hmap
  · rw [hcert, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    have hvn := hLlt v hv
    simp only [pairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
      decide_eq_decide]
    refine ⟨⟨fun h => hf ⟨v, hvn⟩ (Fin.ext ((hg v hvn).symm.trans h.symm)), (hmemL v).1 hv⟩,
      fun q hq => ?_⟩
    rw [hcert, List.mem_map] at hq
    obtain ⟨w, hw', rfl⟩ := hq
    refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
    rw [hg v hvn, hg w (hLlt w hw')] at h
    exact congrArg Fin.val (f.injective (Fin.ext h))
  · rw [hcert, List.length_map]
    intro hcount
    -- Exactly one vertex is isolated, and `f` fixes it.
    let D : Fin n → Prop := fun v => (v : ℕ) ∈ L
    have h₁ : Fintype.card {v : Fin n // D v} = L.length := card_mem_eq (List.nodup_dedup _) hLlt
    have h₂ : Fintype.card {v : Fin n // ¬D v} = 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, h₁]
      omega
    obtain ⟨⟨w, hwD⟩, hw₁⟩ := Fintype.card_eq_one_iff.1 h₂
    have hfw : ¬D (f w) := by
      intro hD
      obtain ⟨e, he, h⟩ := (hmemL _).1 hD
      have h₁ := (hw.2 e he).1
      have h₂ := (hw.2 e he).2.1
      have hA : ∃ y, (Graph (n, E)).Adj (f w) y := by
        rcases h with h | h
        · refine ⟨⟨e.2, h₂⟩, ?_⟩
          have := hadj e he h₁ h₂
          rwa [show (⟨e.1, h₁⟩ : Fin n) = f w from Fin.ext h] at this
        · refine ⟨⟨e.1, h₁⟩, ?_⟩
          have := (hadj e he h₁ h₂).symm
          rwa [show (⟨e.2, h₂⟩ : Fin n) = f w from Fin.ext h] at this
      obtain ⟨y, hy⟩ := hA
      have : (Graph (n, E)).Adj w (f.symm y) := by
        rw [← f.map_adj_iff, f.apply_symm_apply]
        exact hy
      exact hwD (hend _ _ this)
    exact hf w (congrArg Subtype.val (hw₁ ⟨f w, hfw⟩))

-- **The certificate is short.** The certificate of an automorphism of a well-formed instance is
-- at most `18 (|x| + 1)²` bits long on an encoding `x`. It uses
-- `ConjunctiveBooleanQuery.length_encode_pairs_le` and
-- `MinimumEquivalentDigraph.size_decodeNat_le`.
private theorem length_certificateOf_le {x : List Bool} {i : FixedPointFreeAutomorphismInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (f : Graph i ≃g Graph i) :
    (bitEncode (certificateOf i f)).length ≤ 18 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E⟩ := i
  obtain ⟨Np, Ep, rfl, hNp, hEp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hsize : ∀ p ∈ certificateOf (n, E) f, p.1.size ≤ n.size ∧ p.2.size ≤ n.size := by
    intro p hp
    simp only [certificateOf, List.mem_map, List.mem_dedup, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    obtain ⟨v, ⟨e, he, hv⟩, rfl⟩ := hp
    have hvn : v < n := by
      rcases hv with rfl | rfl
      · exact (hw.2 e he).1
      · exact (hw.2 e he).2.1
    refine ⟨Nat.size_le_size hvn.le, ?_⟩
    simp only [hvn, ↓reduceDIte]
    exact Nat.size_le_size (f ⟨v, hvn⟩).2.le
  -- Each entry takes at most `6 s + 3` bits, where `s` is the length of `n` in binary.
  have henc := ConjunctiveBooleanQuery.length_encode_pairs_le _ n.size n.size hsize
  have hlen : (certificateOf (n, E) f).length ≤ 2 * E.length := by
    simp only [certificateOf, List.length_map]
    refine (List.dedup_sublist _).length_le.trans ?_
    simp [List.length_flatMap, mul_comm]
  have hE : E.length ≤ Ep.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hs : n.size ≤ Np.length + 1 := by
    rw [← Option.some.inj hNp]
    exact MinimumEquivalentDigraph.size_decodeNat_le Np
  have h₁ : (certificateOf (n, E) f).length * (4 * n.size + 2 * n.size + 3) ≤
      (2 * Ep.length) * (6 * (Np.length + 1) + 3) := Nat.mul_le_mul (by omega) (by omega)
  simp only [List.length_append, length_delimit]
  nlinarith [h₁, henc]

/-! ### The check on raw bit strings -/

-- A pair `p` of a certificate `w`, read on `delimit w ++ E`: its entries differ, its first entry is
-- an endpoint of an edge of `E`, and each pair of `w` has the same first entry as `p` exactly when
-- it has the same second entry. The endpoint test is the private `touchesRaw` of
-- `MaximumLeafSpanningTreeMemNP.lean`, and the last test adapts the private `consistentRaw` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
private def pairOkRaw (c p : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p)) &&
    anyF (fun p e => decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) ||
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame p))) p (afterFrame c) &&
    allF (fun p q => decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ==
      decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) p (firstFrame c)

-- A certificate `w` maps the endpoints of an edge `e` to the endpoints of the edge `e'`, read on
-- `delimit (delimit e ++ w) ++ e'`. Each test `anyF BanksWinner.arcEqRaw (delimit a ++ b) w`, that
-- the pair `(a, b)` is listed in `w`, is the membership test of the private `termTakesRaw` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
private def imageRaw (c e' : List Bool) : Bool :=
  anyF BanksWinner.arcEqRaw (delimit (firstFrame (firstFrame c)) ++ firstFrame e') (afterFrame c) &&
      anyF BanksWinner.arcEqRaw (delimit (afterFrame (firstFrame c)) ++ afterFrame e')
        (afterFrame c) ||
    anyF BanksWinner.arcEqRaw (delimit (firstFrame (firstFrame c)) ++ afterFrame e')
        (afterFrame c) &&
      anyF BanksWinner.arcEqRaw (delimit (afterFrame (firstFrame c)) ++ firstFrame e')
        (afterFrame c)

-- An edge `e`, read on `delimit N ++ (delimit w ++ E)`: its reverse is not listed in `E`, its
-- endpoints are below `N`, and the certificate `w` maps its endpoints to the endpoints of an edge
-- of `E`. The reverse test is the membership test of the private `termTakesRaw` of
-- `ConjunctiveBooleanQueryMemNP.lean`, and the two range tests are those of the private `arcOkRaw`
-- of `MinimumEquivalentDigraphMemNP.lean`.
private def edgeRaw (c e : List Bool) : Bool :=
  !anyF BanksWinner.arcEqRaw (delimit (afterFrame e) ++ firstFrame e) (afterFrame (afterFrame c)) &&
    decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
    anyF imageRaw (delimit e ++ firstFrame (afterFrame c)) (afterFrame (afterFrame c))

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  BanksWinner.nodupRaw false (afterFrame x) && BanksWinner.nodupRaw false w &&
    allF edgeRaw (delimit (firstFrame x) ++ (delimit w ++ afterFrame x)) (afterFrame x) &&
    allF pairOkRaw (delimit w ++ afterFrame x) w &&
    !frameCountEq (firstFrame x) (delimit [] ++ w)

/-! ### The raw check reads the decoded instance -/

-- The membership test reads membership in the decoded list. Adapted from the private
-- `termTakesRaw_eq` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem anyF_arcEqRaw_eq {a b w : List Bool} {u v : ℕ} {c : List (ℕ × ℕ)}
    (ha : bitDecode (α := ℕ) a = some u) (hb : bitDecode (α := ℕ) b = some v)
    (hw : bitDecode w = some c) :
    anyF BanksWinner.arcEqRaw (delimit a ++ b) w = c.contains (u, v) := by
  -- On an entry that decodes to `q`, the test compares `q` with `(u, v)`.
  have hQ : ∀ p (q : ℕ × ℕ), bitDecode p = some q →
      BanksWinner.arcEqRaw (delimit a ++ b) p = (decide (q.1 = u) && decide (q.2 = v)) := by
    rintro p ⟨q₁, q₂⟩ hq
    obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
    simp only [BanksWinner.arcEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hq₁,
      Option.some.inj hq₂, Option.some.inj ha, Option.some.inj hb]
  rw [anyF_decode hw hQ, Bool.eq_iff_iff]
  simp [List.any_eq_true]

private theorem pairOkRaw_eq {w Er p : List Bool} {E c : List (ℕ × ℕ)} {pd : ℕ × ℕ}
    (hw : bitDecode w = some c) (hE : bitDecode Er = some E) (hp : bitDecode p = some pd) :
    pairOkRaw (delimit w ++ Er) p = pairOk E c pd := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  rw [pairOkRaw, firstFrame_delimit, afterFrame_delimit,
    anyF_decode hE (Q := fun e => decide (e.1 = pd.1) || decide (e.2 = pd.1)) fun e ed he => by
      obtain ⟨he₁, he₂⟩ := decode_pair_fields he
      rw [Option.some.inj hp₁, Option.some.inj he₁, Option.some.inj he₂],
    allF_decode hw (Q := fun q => decide (pd.1 = q.1) == decide (pd.2 = q.2)) fun q qd hq => by
      obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
      rw [Option.some.inj hp₁, Option.some.inj hp₂, Option.some.inj hq₁, Option.some.inj hq₂],
    Option.some.inj hp₁, Option.some.inj hp₂]
  rfl

private theorem edgeRaw_eq {N w Er e : List Bool} {n : ℕ} {E c : List (ℕ × ℕ)} {ed : ℕ × ℕ}
    (hN : bitDecode (α := ℕ) N = some n) (hw : bitDecode w = some c)
    (hE : bitDecode Er = some E) (he : bitDecode e = some ed) :
    edgeRaw (delimit N ++ (delimit w ++ Er)) e = edgeOk n E c ed := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_arcEqRaw_eq he₂ he₁ hE, Option.some.inj hN, Option.some.inj he₁, Option.some.inj he₂,
    anyF_decode hE (Q := fun e' => c.contains (ed.1, e'.1) && c.contains (ed.2, e'.2) ||
      c.contains (ed.1, e'.2) && c.contains (ed.2, e'.1))]
  · rfl
  · intro e' ed' he'
    obtain ⟨he'₁, he'₂⟩ := decode_pair_fields he'
    rw [imageRaw, firstFrame_delimit, afterFrame_delimit, anyF_arcEqRaw_eq he₁ he'₁ hw,
      anyF_arcEqRaw_eq he₂ he'₂ hw, anyF_arcEqRaw_eq he₁ he'₂ hw, anyF_arcEqRaw_eq he₂ he'₁ hw]

-- On a decoded instance and certificate, the raw check is the check. Adapted from the private
-- `checkRaw_eq` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem checkRaw_eq {x w : List Bool} {i : FixedPointFreeAutomorphismInstance}
    {c : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  rw [checkRaw, check, BanksWinner.nodupRaw_pair hE, BanksWinner.nodupRaw_pair hw,
    allF_decode hE (fun e ed he => edgeRaw_eq hN hw hE he),
    allF_decode hw (fun p pd hp => pairOkRaw_eq hw hE hp),
    MaximumLeafSpanningTree.frameCountEq_cons_nil hw, Option.some.inj hN]

/-! ### The raw check is polynomial-time -/

-- The raw check is polynomial-time on polynomial-time arguments. Adapted from the private
-- `polyCheckRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- The step `hPair` of the private `polyCheckRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
  have hPair : IsPolyTime fun s => BanksWinner.arcEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hMem : ∀ {a b w : List Bool → List Bool}, IsPolyTime a → IsPolyTime b → IsPolyTime w →
      IsPolyTime fun s => anyF BanksWinner.arcEqRaw (delimit (a s) ++ b s) (w s) := fun ha hb hw =>
    polyAnyF hPair (polyPack ha hb) hw
  have hPairOk : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
      (polyAnyF (combine Bool.or (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hF))) hA (hF.comp hA)))
      (polyAllF (combine (· == ·) (polyNatEq (hF.comp hF) (hA.comp hF))
        (polyNatEq (hF.comp hA) (hA.comp hA))) hA (hF.comp hF))
  have hImage : IsPolyTime fun s => imageRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (hMem ((hF.comp hF).comp hF) (hA.comp hF) (hF.comp hA))
        (hMem ((hF.comp hF).comp hA) (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (hMem ((hF.comp hF).comp hF) (hA.comp hA) (hF.comp hA))
        (hMem ((hF.comp hF).comp hA) (hA.comp hF) (hF.comp hA)))
  have hEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (hMem (hA.comp hA) (hA.comp hF) ((hF.comp hA).comp hA)))
      (polyNatLt (hA.comp hF) (hF.comp hF))) (polyNatLt (hA.comp hA) (hF.comp hF)))
      (polyAnyF hImage (polyPack hA ((hF.comp hA).comp hF)) ((hF.comp hA).comp hA))
  have hN := hX.comp hF
  have hE := hX.comp hA
  have c₁ := BanksWinner.polyNodupRaw false hE
  have c₂ := BanksWinner.polyNodupRaw false hW
  have c₃ := polyAllF hEdge (polyPack hN (polyPack hW hE)) hE
  have c₄ := polyAllF hPairOk (polyPack hW hE) hW
  have c₅ := polyNotB (polyFrameCountEq hN (polyPack (polyConst []) hW))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and c₁ c₂) c₃) c₄) c₅

/-! ### FIXED-POINT-FREE AUTOMORPHISM belongs to NP -/

-- The proof follows that of `conjunctiveBooleanQuery_mem_NP` in
-- `ConjunctiveBooleanQueryMemNP.lean`.
/-- **FIXED-POINT-FREE AUTOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem fixedPointFreeAutomorphism_mem_NP :
    fixedPointFreeAutomorphismDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 18 * (Polynomial.X + 1) ^ 2, verify checkRaw, polyVerify polyCheckRaw,
    fun x => ?_⟩
  cases hx : bitDecode (α := FixedPointFreeAutomorphismInstance) x with
  | none => simp [fixedPointFreeAutomorphismDec, hx, verify]
  | some i =>
    simp only [fixedPointFreeAutomorphismDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, hf⟩
      refine ⟨bitEncode (certificateOf i f), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw f
      · rw [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode _)]
        simpa using check_complete hw f hf
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify, hx, hw, checkRaw_eq hx hw] at hv
        exact check_sound (by simpa using hv)

end MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism
