/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedPointFreeAutomorphismDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.GroupTheory.Perm.Fin

/-!
# FIXED-POINT-FREE AUTOMORPHISM belongs to NP

For an instance `i = (n, E)`, the certificate `c` is a list of pairs of natural numbers.
The check `check i c` asks that

* the edge list `E` has no repeated entry, and each edge of `E` has endpoints below `n` and its
  reverse is not in `E`;
* `c` has no repeated entry; each pair `(v, w)` of `c` has `v ≠ w` and `v` an endpoint of an edge
  of `E`; and two pairs of `c` have equal first entries exactly when they have equal second
  entries;
* for each edge `(u, v)` of `E` some edge `(u', v')` of `E` has `(u, u'), (v, v') ∈ c` or
  `(u, v'), (v, u') ∈ c`;
* `n ≠ |c| + 1`.

By `check_sound` and `check_complete`, some certificate passes exactly when the instance is
well formed and has a fixed-point-free automorphism. Given such an instance and automorphism `f`,
`certificateOf` lists the pairs `(v, f v)` for the distinct endpoints `v` of edges. This list
passes and its encoding has at most `6 m²` bits, where `m` is the length of the canonical instance
encoding (`length_certificateOf_le`).

`fixedPointFreeAutomorphism_mem_NP` applies `mem_NP_of_polyRaw` to `check`. The `PolyRaw` rules
for list operations and comparisons give polynomial time on canonical encodings; the shared
verifier handles decoding and canonicalization of the instance and certificate.

The edge clause in `edgeOk` follows `arcOk` of `BanksWinnerMemNP.lean`.
The earlier bit-string proof, replaced by `mem_NP_of_polyRaw` and the `PolyRaw` length bounds,
used and adapted the following code from this library:

* `BanksWinner.arcEqRaw`, `BanksWinner.nodupRaw`, `BanksWinner.nodupRaw_pair`
  and `BanksWinner.polyNodupRaw` of `BanksWinnerMemNP.lean`;
  `ConjunctiveBooleanQuery.length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP.lean` and
  `MinimumEquivalentDigraph.size_decodeNat_le` of `MinimumEquivalentDigraphMemNP.lean`;
  `MaximumLeafSpanningTree.frameCountEq_cons_nil` of `MaximumLeafSpanningTreeMemNP.lean`;
* the verifier, membership and pair-consistency tests, decoding and polynomial-time proofs
  and NP argument followed `ConjunctiveBooleanQueryMemNP.lean` (its `verify`, `polyVerify`,
  `termTakesRaw`, `termTakesRaw_eq`, `consistentRaw`, `checkRaw_eq`, `polyCheckRaw` and
  `conjunctiveBooleanQuery_mem_NP`);
* the endpoint test followed the private `touchesRaw` of `MaximumLeafSpanningTreeMemNP.lean`;
  the two range tests followed `arcOkRaw` of `MinimumEquivalentDigraphMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

-- An edge `e` has no listed reverse and endpoints below `n`, and the certificate `c` maps its
-- endpoints to the endpoints of a listed edge. For a listed edge, the first three tests give the
-- edge clause of `WellFormed`, which `arcOk` of `BanksWinnerMemNP.lean` restates with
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
  have hmem : e x ∈ (finRotate (Fintype.card α)).support := by
    rw [support_finRotate_of_le h2]
    exact Finset.mem_univ _
  rw [Equiv.Perm.mem_support] at hmem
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

-- For a well-formed instance and an automorphism, `certificateOf` uses at most two pairs
-- per edge, and each coordinate fits in the binary width of the vertex count.
private theorem length_certificateOf_le {i : FixedPointFreeAutomorphismInstance}
    (hw : WellFormed i) (f : Graph i ≃g Graph i) :
    (bitEncode (certificateOf i f)).length ≤ 6 * (bitEncode i).length ^ 2 := by
  obtain ⟨n, E⟩ := i
  have hsize : ∀ p ∈ certificateOf (n, E) f, (bitEncode p).length ≤ 3 * n.size + 1 := by
    intro p hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    simp only [certificateOf, List.mem_map, List.mem_dedup, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    obtain ⟨v, ⟨e, he, hv⟩, rfl⟩ := hp
    have hvn : v < n := by
      rcases hv with rfl | rfl
      · exact (hw.2 e he).1
      · exact (hw.2 e he).2.1
    simp only [hvn, ↓reduceDIte]
    have hvs := Nat.size_le_size hvn.le
    have hfs : (f ⟨v, hvn⟩ : ℕ).size ≤ n.size := Nat.size_le_size (f ⟨v, hvn⟩).2.le
    omega
  have hlen : (certificateOf (n, E) f).length ≤ 2 * E.length := by
    simp only [certificateOf, List.length_map]
    refine (List.dedup_sublist _).length_le.trans ?_
    simp [List.length_flatMap, mul_comm]
  let m := (bitEncode (n, E)).length
  have hm : m = 2 * n.size + 1 + (bitEncode E).length := by
    simp only [m, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have hE := PolyRaw.length_le_encode_list E
  -- At most `2 m` pairs, each taking at most `3 m` bits including its delimiter.
  refine (PolyRaw.length_encode_list_le _ _ hsize).trans ?_
  calc
    _ ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    _ = 6 * m ^ 2 := by ring

/-! ### FIXED-POINT-FREE AUTOMORPHISM belongs to NP -/

/-- **FIXED-POINT-FREE AUTOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem fixedPointFreeAutomorphism_mem_NP :
    fixedPointFreeAutomorphismDec ∈ Cslib.Complexity.NP := by
  have hcanon := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hdecode := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat hcanon)
    (polyDecodable_prod polyDecodable_nat hdecode) hcanon hdecode
    (P := fun i => WellFormed i ∧ FixedPointFreeAutomorphismFeasible i) ?_
    (V := fun z => check z.1 z.2) ?_ (fun _ _ => check_sound) (Polynomial.C 6 * Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := FixedPointFreeAutomorphismInstance) x <;>
      simp [fixedPointFreeAutomorphismDec, hx]
  · unfold check edgeOk pairOk
    simp only [← List.dedup_eq_self, List.contains_eq_mem, Bool.beq_eq_decide_eq]
    fun_prop
  · rintro i ⟨hw, f, hf⟩
    refine ⟨certificateOf i f, check_complete hw f hf, ?_⟩
    simpa using length_certificateOf_le hw f

end MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism
