/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparabilitySubgraphDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# COMPARABILITY SUBGRAPH belongs to NP

A certificate for an instance `(n, E, K)` is a list `D` of directed pairs: each pair is a listed
edge as it is or reversed, no pair occurs twice, the pairs are closed under composition (when
`(a, b)` and `(b, c)` are in `D`, so is `(a, c)`), and `D` has at least `K` pairs.

On a simple edge list such a list gives a transitive orientation of exactly the edges it orients.
No pair of `D` is a loop, since no listed edge is one, so `D` never holds a pair together with its
reverse: composing the two would give a loop. Each pair of `D` thus orients its own listed edge,
and distinct pairs orient distinct edges, so at least `K` listed edges are oriented. They form a
sublist of the edge list, and the pairs of `D`, read as a relation on the vertices, are a strict
partial order whose comparable pairs are exactly those edges. Conversely, the edges of a sublist
spanning a comparability graph, each directed from the smaller endpoint to the larger one in the
strict partial order, form such a list.

The verifier checks the instance (distinct edges with distinct endpoints below `n`, no edge listed
in both directions, `0 < K`) and the certificate on the raw bit strings, with the loops over frames
of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Vertices are only compared, never enumerated,
so the binary vertex count does not lengthen the certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Certificates on decoded instances -/

-- Each pair of `D` is a listed edge, as it is or reversed.
private def Oriented (E D : List (ℕ × ℕ)) : Prop :=
  ∀ o ∈ D, o ∈ E ∨ (o.2, o.1) ∈ E

-- The pairs of `D` are closed under composition.
private def CompClosed (D : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, p.2 = q.1 → (p.1, q.2) ∈ D

-- No pair oriented along a loopless edge list is a loop.
private theorem not_loop {n : ℕ} {E D : List (ℕ × ℕ)}
    (harc : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hor : Oriented E D) (a : ℕ) :
    (a, a) ∉ D := fun h => by
  rcases hor _ h with h' | h' <;> exact (harc _ h').2.2 rfl

-- A closed list of such pairs never holds a pair together with its reverse: composing the two
-- would give a loop.
private theorem not_reverse {n : ℕ} {E D : List (ℕ × ℕ)}
    (harc : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hor : Oriented E D) (hcl : CompClosed D)
    {a b : ℕ} (h : (a, b) ∈ D) : (b, a) ∉ D :=
  fun h' => not_loop harc hor a (hcl _ h _ h' rfl)

-- Soundness: a certificate on a simple edge list gives a well-formed feasible instance. The
-- chosen sublist holds the listed edges that some pair of `D` orients; each pair orients one of
-- them, and distinct pairs orient distinct edges, so there are at least `K` of them.
private theorem feasible_of_certificate {n k : ℕ} {E D : List (ℕ × ℕ)} (hE : E.Nodup)
    (harc : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hrev : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (hk0 : 0 < k) (hD : D.Nodup) (hor : Oriented E D) (hcl : CompClosed D) (hk : k ≤ D.length) :
    WellFormed (n, E, k) ∧ ComparabilitySubgraphFeasible (n, E, k) := by
  classical
  have hloop := not_loop harc hor
  set E' := E.filter fun e => decide (e ∈ D ∨ (e.2, e.1) ∈ D) with hE'
  -- The listed edge that a pair orients.
  let g : ℕ × ℕ → ℕ × ℕ := fun o => if o ∈ E then o else (o.2, o.1)
  have hg₁ (o : ℕ × ℕ) (h : o ∈ E) : g o = o := ite_eq_left h
  have hg₂ (o : ℕ × ℕ) (h : o ∉ E) : g o = (o.2, o.1) := ite_eq_right h
  have hgE : ∀ o ∈ D, g o ∈ E' := by
    rintro ⟨a, b⟩ ho
    rw [hE', List.mem_filter, decide_eq_true_iff]
    by_cases h : (a, b) ∈ E
    · rw [hg₁ _ h]
      exact ⟨h, Or.inl ho⟩
    · rw [hg₂ _ h]
      exact ⟨(hor _ ho).resolve_left h, Or.inr ho⟩
  have hginj : ∀ o₁ ∈ D, ∀ o₂ ∈ D, g o₁ = g o₂ → o₁ = o₂ := by
    rintro ⟨a, b⟩ h₁ ⟨c, d⟩ h₂ h
    by_cases ha : (a, b) ∈ E <;> by_cases hc : (c, d) ∈ E
    · rwa [hg₁ _ ha, hg₁ _ hc] at h
    · simp only [hg₁ _ ha, hg₂ _ hc, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd h₂ (not_reverse harc hor hcl h₁)
    · simp only [hg₂ _ ha, hg₁ _ hc, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd h₂ (not_reverse harc hor hcl h₁)
    · simp only [hg₂ _ ha, hg₂ _ hc, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have hlen : D.length ≤ E'.length := by
    have hsub : D.map g ⊆ E' := fun y hy => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
      exact hgE o ho
    simpa using (List.subperm_of_subset (hD.map_on hginj) hsub).length_le
  have hk' : k ≤ E'.length := hk.trans hlen
  refine ⟨⟨⟨hE, fun e he => ⟨(harc e he).1, (harc e he).2.1, (harc e he).2.2, hrev e he⟩⟩, hk0,
    hk'.trans List.filter_sublist.length_le⟩, E', List.filter_sublist, hk', ?_⟩
  refine ⟨fun u v => ((u : ℕ), (v : ℕ)) ∈ D,
    { irrefl := fun u h => hloop _ h, trans := fun u v w h₁ h₂ => hcl _ h₁ _ h₂ rfl },
    fun u v => ?_⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hE', List.mem_filter,
    decide_eq_true_iff]
  constructor
  · rintro ⟨-, ⟨-, h | h⟩ | ⟨-, h | h⟩⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h
  · intro h
    refine ⟨fun huv => ?_, ?_⟩
    · subst huv
      rcases h with h | h <;> exact hloop _ h
    · rcases h with h | h
      · rcases hor _ h with h' | h'
        · exact Or.inl ⟨h', Or.inl h⟩
        · exact Or.inr ⟨h', Or.inr h⟩
      · rcases hor _ h with h' | h'
        · exact Or.inr ⟨h', Or.inl h⟩
        · exact Or.inl ⟨h', Or.inr h⟩

-- Completeness: on a well-formed feasible instance, the chosen sublist, each edge directed from
-- the smaller endpoint to the larger one in the strict partial order, is a certificate. It has at
-- most `|E|` pairs, with endpoints below `n`.
private theorem certificate_of_feasible {n k : ℕ} {E : List (ℕ × ℕ)}
    (hwf : WellFormed (n, E, k)) (hf : ComparabilitySubgraphFeasible (n, E, k)) :
    ∃ D : List (ℕ × ℕ), D.Nodup ∧ Oriented E D ∧ CompClosed D ∧ k ≤ D.length ∧
      D.length ≤ E.length ∧ ∀ o ∈ D, o.1 < n ∧ o.2 < n := by
  classical
  obtain ⟨⟨hE, hes⟩, -, -⟩ := hwf
  obtain ⟨E', hsub, hk, r, hr, hadj⟩ := hf
  -- `R a b`: `r` relates the vertices with values `a` and `b`.
  let R : ℕ → ℕ → Prop := fun a b => ∃ u v : Fin n, (u : ℕ) = a ∧ (v : ℕ) = b ∧ r u v
  -- A chosen edge, directed along `r`: kept when `r` relates its endpoints in order, else swapped.
  let f : ℕ × ℕ → ℕ × ℕ := fun e => if R e.1 e.2 then e else e.swap
  have hkeep {e : ℕ × ℕ} (he : R e.1 e.2) : f e = e := ite_eq_left he
  have hflip {e : ℕ × ℕ} (he : ¬R e.1 e.2) : f e = e.swap := ite_eq_right he
  have hes' : ∀ e ∈ E', e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E :=
    fun e he => hes e (hsub.subset he)
  have hasymm {a b : ℕ} (hab : R a b) : ¬R b a := by
    obtain ⟨u, v, rfl, rfl, huv⟩ := hab
    rintro ⟨v', u', hv, hu, hvu⟩
    obtain rfl : v' = v := Fin.ext hv
    obtain rfl : u' = u := Fin.ext hu
    exact hr.irrefl _ (hr.trans _ _ _ huv hvu)
  -- The endpoints of each chosen edge are comparable, so the directed edge is related by `r`.
  have hdir : ∀ e ∈ E', R (f e).1 (f e).2 := by
    intro e he
    obtain ⟨h₁, h₂, hne, -⟩ := hes' e he
    have hA : (Cslib.Complexity.Karp.edgeGraph n E').Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := by
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq]
      exact ⟨hne, Or.inl he⟩
    by_cases h : R e.1 e.2
    · rw [hkeep h]
      exact h
    · rw [hflip h]
      rcases (hadj _ _).mp hA with h' | h'
      · exact absurd ⟨_, _, rfl, rfl, h'⟩ h
      · exact ⟨_, _, rfl, rfl, h'⟩
  -- Two vertices related by `r` form a chosen edge, directed along `r`.
  have hmem {a b : ℕ} (hab : R a b) : (a, b) ∈ E'.map f := by
    obtain ⟨u, v, rfl, rfl, huv⟩ := hab
    have hA := (hadj u v).mpr (Or.inl huv)
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hA
    rcases hA.2 with hm | hm
    · exact List.mem_map.2 ⟨_, hm, hkeep ⟨u, v, rfl, rfl, huv⟩⟩
    · exact List.mem_map.2 ⟨_, hm, hflip (hasymm ⟨u, v, rfl, rfl, huv⟩)⟩
  refine ⟨E'.map f, ?_, ?_, ?_, by simpa using hk, by simpa using hsub.length_le, ?_⟩
  · refine (hsub.nodup hE).map_on ?_
    rintro ⟨a, b⟩ h₁ ⟨c, d⟩ h₂ h
    have hr₁ := (hes' _ h₁).2.2.2
    have hr₂ := (hes' _ h₂).2.2.2
    by_cases ha : R a b <;> by_cases hc : R c d
    · rwa [hkeep (e := (a, b)) ha, hkeep (e := (c, d)) hc] at h
    · simp only [hkeep (e := (a, b)) ha, hflip (e := (c, d)) hc,
        Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd (hsub.subset h₁) hr₂
    · simp only [hflip (e := (a, b)) ha, hkeep (e := (c, d)) hc,
        Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd (hsub.subset h₂) hr₁
    · simp only [hflip (e := (a, b)) ha, hflip (e := (c, d)) hc,
        Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  · intro o ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    by_cases h : R e.1 e.2
    · rw [hkeep h]
      exact Or.inl (hsub.subset he)
    · rw [hflip h]
      exact Or.inr (hsub.subset he)
  · intro p hp q hq hpq
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hq
    obtain ⟨u, v, hu, hv, h₁⟩ := hdir e₁ he₁
    obtain ⟨v', w, hv', hw, h₂⟩ := hdir e₂ he₂
    obtain rfl : v' = v := Fin.ext (hv'.trans (hpq.symm.trans hv.symm))
    rw [← hu, ← hw]
    exact hmem ⟨u, w, rfl, rfl, hr.trans _ _ _ h₁ h₂⟩
  · intro o ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    obtain ⟨h₁, h₂, -⟩ := hes' e he
    by_cases h : R e.1 e.2
    · rw [hkeep h]
      exact ⟨h₁, h₂⟩
    · rw [hflip h]
      exact ⟨h₂, h₁⟩

/-! ### The check on raw bit strings -/

-- The raw pair `e`, read on `delimit k ++ e`, is the raw pair `k` reversed, as decoded naturals.
private def swapRaw (k e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (afterFrame k)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame k))

-- An edge `e`, read on `delimit E ++ e`, whose reverse is not listed in `E`.
private def noReverseRaw (E e : List Bool) : Bool :=
  !anyF swapRaw e E

-- A pair `o`, read on `delimit E ++ o`, listed in `E` as it is (the reverse of its reverse) or
-- reversed.
private def orientedRaw (E o : List Bool) : Bool :=
  anyF swapRaw (delimit (afterFrame o) ++ firstFrame o) E || anyF swapRaw o E

-- Read on `delimit (delimit p ++ D) ++ q`: if `q` starts where `p` ends, then `(p.1, q.2)`, the
-- reverse of `(q.2, p.1)`, is listed in `D`.
private def composeRaw (c q : List Bool) : Bool :=
  !decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (firstFrame q)) ||
    anyF swapRaw (delimit (afterFrame q) ++ firstFrame (firstFrame c)) (afterFrame c)

-- Read on `delimit D ++ p`: every pair of `D` composes with `p`.
private def rowRaw (D p : List Bool) : Bool :=
  allF composeRaw (delimit p ++ D) D

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  BanksWinner.nodupRaw false (firstFrame (afterFrame x)) &&
    allF MinimumEquivalentDigraph.arcOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF noReverseRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    BanksWinner.nodupRaw false w &&
    allF orientedRaw (firstFrame (afterFrame x)) w &&
    allF rowRaw w w &&
    frameLt (afterFrame (afterFrame x)) (delimit [] ++ w)

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ComparabilitySubgraphInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- The two binary fields of a raw pair.
private theorem nat_fields {e : List Bool} {a b : ℕ} (h : bitDecode e = some (a, b)) :
    decodeNat (firstFrame e) = a ∧ decodeNat (afterFrame e) = b :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem any_pair (L : List (ℕ × ℕ)) (a b : ℕ) :
    (L.any fun f => decide (f.1 = a) && decide (f.2 = b)) = decide ((a, b) ∈ L) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨c, d⟩, h, hcd⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcd
    rwa [← hcd.1, ← hcd.2]
  · intro h
    exact ⟨(a, b), h, by simp⟩

-- Scanning a raw list of pairs for the reverse of `k`.
private theorem anyF_swapRaw {E : List Bool} {L : List (ℕ × ℕ)} (hE : bitDecode E = some L)
    (k : List Bool) :
    anyF swapRaw k E = decide ((decodeNat (afterFrame k), decodeNat (firstFrame k)) ∈ L) := by
  rw [anyF_decode hE (Q := fun f => decide (f.1 = decodeNat (afterFrame k)) &&
    decide (f.2 = decodeNat (firstFrame k))), any_pair]
  rintro e ⟨a, b⟩ he
  simp only [swapRaw, (nat_fields he).1, (nat_fields he).2]

private theorem allF_arcOkRaw {E : List Bool} {L : List (ℕ × ℕ)} (hE : bitDecode E = some L)
    (N : List Bool) :
    allF MinimumEquivalentDigraph.arcOkRaw N E =
      L.all (MinimumEquivalentDigraph.arcOk (decodeNat N)) :=
  allF_decode hE fun _ _ he => MinimumEquivalentDigraph.arcOkRaw_eq N he

private theorem allF_noReverseRaw {E : List Bool} {L : List (ℕ × ℕ)}
    (hE : bitDecode E = some L) :
    allF noReverseRaw E E = L.all fun e => !decide ((e.2, e.1) ∈ L) := by
  apply allF_decode hE
  rintro e ⟨a, b⟩ he
  rw [noReverseRaw, anyF_swapRaw hE, (nat_fields he).1, (nat_fields he).2]

private theorem allF_orientedRaw {E w : List Bool} {L D : List (ℕ × ℕ)}
    (hE : bitDecode E = some L) (hw : bitDecode w = some D) :
    allF orientedRaw E w = D.all fun o => decide ((o.1, o.2) ∈ L) || decide ((o.2, o.1) ∈ L) := by
  apply allF_decode hw
  rintro o ⟨a, b⟩ ho
  rw [orientedRaw, anyF_swapRaw hE, anyF_swapRaw hE, firstFrame_delimit, afterFrame_delimit,
    (nat_fields ho).1, (nat_fields ho).2]

private theorem allF_rowRaw {w : List Bool} {D : List (ℕ × ℕ)} (hw : bitDecode w = some D) :
    allF rowRaw w w =
      D.all fun p => D.all fun q => !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ D) := by
  apply allF_decode hw
  rintro p ⟨a, b⟩ hp
  apply allF_decode hw
  rintro q ⟨c, d⟩ hq
  rw [composeRaw, firstFrame_delimit, afterFrame_delimit, anyF_swapRaw hw, firstFrame_delimit,
    afterFrame_delimit, (nat_fields hp).1, (nat_fields hp).2, (nat_fields hq).1,
    (nat_fields hq).2]

-- With one more frame in front, the binary index `j` is below the frame count exactly when
-- `j ≤ |D|`.
private theorem frameLt_cons {w : List Bool} {D : List (ℕ × ℕ)} (hw : bitDecode w = some D)
    (j : List Bool) : frameLt j (delimit [] ++ w) = decide (decodeNat j < D.length + 1) := by
  obtain ⟨ps, rfl, hps⟩ := MinimumEquivalentDigraph.list_frames hw
  have h : delimit [] ++ (ps.map delimit).flatten = (([] :: ps).map delimit).flatten := rfl
  simp only [h, frameLt, undelimitBlocks_flatten_delimit, List.length_cons, hps.length_eq]

private theorem verify_iff {x w : List Bool} {n k : ℕ} {E D : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k)) (hw : bitDecode w = some D) :
    verify (x, w) = true ↔ E.Nodup ∧ (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
      (∀ e ∈ E, (e.2, e.1) ∉ E) ∧ 0 < k ∧ D.Nodup ∧ Oriented E D ∧ CompClosed D ∧
        k < D.length + 1 := by
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hr
  have hn : decodeNat (firstFrame x) = n := Option.some.inj hN
  have hk : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hK
  have h0 : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).mpr rfl
  simp only [verify, checkRaw, hx, hw, Option.isSome_some, Bool.true_and,
    BanksWinner.nodupRaw_pair hE, BanksWinner.nodupRaw_pair hw, allF_arcOkRaw hE,
    allF_noReverseRaw hE, allF_orientedRaw hE hw, allF_rowRaw hw, frameLt_cons hw, hn, hk, h0,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, MinimumEquivalentDigraph.arcOk,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, Oriented, CompClosed,
    Prod.mk.eta, and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, fun p hp q hq hpq => (h₇ p hp q hq).resolve_left
      (not_not.mpr hpq), h₈⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, fun p hp q hq => ?_, h₈⟩
    · by_cases hpq : p.2 = q.1
      · exact Or.inr (h₇ p hp q hq hpq)
      · exact Or.inl hpq

/-! ### The verifier is polynomial-time -/

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hSwap : IsPolyTime fun s => swapRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF))
  have hNoRev : IsPolyTime fun s => noReverseRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyAnyF hSwap hA hF)
  have hOr : IsPolyTime fun s => orientedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hSwap (polyPack ((hA.comp hA)) (hA.comp hF)) hF)
      (polyAnyF hSwap hA hF)
  have hComp : IsPolyTime fun s => composeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((hF.comp hF).comp hA) (hA.comp hF)))
      (polyAnyF hSwap (polyPack (hA.comp hA) ((hF.comp hF).comp hF)) (hF.comp hA))
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hComp (polyPack hA hF) hF
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable ComparabilitySubgraphInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat)
  have hc := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (BanksWinner.polyNodupRaw false hE) (polyAllF MinimumEquivalentDigraph.polyArcOkRaw hN hE))
      (polyAllF hNoRev hE hE)) (polyNatLt (polyConst []) hK))
      (BanksWinner.polyNodupRaw false hW)) (polyAllF hOr hE hW)) (polyAllF hRow hW hW))
    (polyFrameLt hK (polyPack (polyConst []) hW))
  have h := combine Bool.and (combine Bool.and (hi _ hX) (polyDecodable_list hp _ hW)) hc
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, checkRaw]

/-! ### The certificate is short -/

-- At most `|E|` pairs with endpoints below `n` take at most `|x| (6 |x| + 3)` bits.
private theorem length_certificate_le {x : List Bool} {n k : ℕ} {E D : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k)) (hl : D.length ≤ E.length)
    (hb : ∀ o ∈ D, o.1 < n ∧ o.2 < n) :
    (bitEncode D).length ≤ x.length * (6 * x.length + 3) := by
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hEp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have hn : decodeNat Np = n := Option.some.inj hNp
  have hS : n.size ≤ Np.length + 1 := hn ▸ MinimumEquivalentDigraph.size_decodeNat_le Np
  have hL : E.length ≤ Ep.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hB : ∀ o ∈ D, (bitEncode o).length ≤ 3 * n.size + 1 := by
    intro o ho
    have h₁ := Nat.size_le_size (hb o ho).1.le
    have h₂ := Nat.size_le_size (hb o ho).2.le
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have h := MinimumEquivalentDigraph.length_encode_list_le D _ hB
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + Kp.length)
  have h₃ : D.length * (2 * (3 * n.size + 1) + 1) ≤ X * (6 * X + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **COMPARABILITY SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem comparabilitySubgraph_mem_NP :
    comparabilitySubgraphDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (6 * Polynomial.X + 3), verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X]
  cases hx : bitDecode (α := ComparabilitySubgraphInstance) x with
  | none => simp [comparabilitySubgraphDec, verify, hx]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [comparabilitySubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨D, hD, hor, hcl, hk, hl, hb⟩ := certificate_of_feasible hwf hf
      obtain ⟨⟨hE, hes⟩, hk0, -⟩ := hwf
      refine ⟨bitEncode D, length_certificate_le hx hl hb, ?_⟩
      rw [verify_iff hx (bitDecode_bitEncode D)]
      exact ⟨hE, fun e he => ⟨(hes e he).1, (hes e he).2.1, (hes e he).2.2.1⟩,
        fun e he => (hes e he).2.2.2, hk0, hD, hor, hcl, Nat.lt_succ_of_le hk⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verify, hw] at hv
      | some D =>
        obtain ⟨hE, harc, hrev, hk0, hD, hor, hcl, hk⟩ := (verify_iff hx hw).mp hv
        exact feasible_of_certificate hE harc hrev hk0 hD hor hcl (Nat.le_of_lt_succ hk)

end MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph
