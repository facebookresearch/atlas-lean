/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Complexity.NPComplete.GraphHomomorphismIdentificationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP

The vertex counts `n₁` and `n₂` of an instance `(n₁, E₁, n₂, E₂)` are written in binary, so a
certificate of polynomial length cannot list an image for every vertex of `G`. Only the endpoints
of the edges need one: a map `f` makes `H` the quotient of `G` exactly when the two endpoints of
each edge of `G` go to the two endpoints of an edge of `H`, every edge of `H` arises in this way,
and every isolated vertex of `H` is the image of an isolated vertex of `G`. A
certificate `(C, S, L, N, d, s)` gives the pairs `(f u, f v)` for the edges `(u, v)` of `E₁` in
order (the sparse certificate of GRAPH COLORING), a star `S` of edges `(y, n₂)` on `N` vertices
whose leaves `y` are endpoints of `H`, a list `L` of vertices of `G`, and numbers `d` and `s`. The
check `check` asks that

* the GRAPH COLORING check `GraphColoring.Verification.ok` passes on `(n₁, E₁, n₂)` with the
  colors `C` (so `G` is well formed, the colors are below `n₂`, the endpoints of each edge get
  different colors and equal endpoints get equal colors), on `(n₂, E₂, n₂)` with each vertex
  colored by itself (so `H` is well formed), and on `(N, S, 2)` with the colors `0` and `1` on
  each edge (so the edges of the star are distinct);
* the pairs of `C` and the edges of `H` are the same unordered pairs;
* `L` contains every endpoint of an edge of `G`, and every edge of `S` joins an endpoint of an
  edge of `H` to `n₂`;
* `d + |S| = n₂` and `d + s + |L| = n₁`.

When the check passes, the leaves of the star are distinct endpoints of `H`, so `H` has at most
`d` isolated vertices, and `G` has at least `d + s` of them.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and a map
  (the colors on the endpoints of `G`, and isolated vertices of `G` covering the isolated
  vertices of `H`), and a well-formed instance with such a map passes a certificate built from
  the map, which has at most `64 (|x| + 1)²` bits on an encoding `x` (`length_witness_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the GRAPH COLORING verifier
  `GraphColoring.Verification.gcCheck` and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` on normalized numbers; `checkRaw_eq` relates it to
  `check`, and `polyCheckRaw` shows that it is polynomial-time.
* `graphHomomorphismIdentification_mem_NP`: GRAPH HOMOMORPHISM (identification of nonadjacent
  vertices) belongs to NP.

The split into a decoded check, a raw check read on the encodings and the transfer of polynomial
time to encoded pairs follows `ConjunctiveBooleanQueryMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring.Verification (ok gcCheck recs single_iff pairOk_iff allPairs_iff colorOf
  colorOf_rec colorOf_lt map_recs mem_es recs_map isPolyTime_gcCheck)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (marks marks_frames polyBlocks polyPair
  polyAppend unframeBits unframeBits_encode)
open Cslib.Complexity.Karp.SSVerify (ssCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- A certificate `(C, S, L, N, d, s)`: the colors `C` of the endpoints of the edges of `G`, one
pair per edge in the order of the edge list; the edges `S` of a star joining vertices of `H` to
the vertex `n₂`, on `N` vertices; a list `L` of vertices of `G`; a count `d` and a slack `s`. -/
private abbrev Witness := List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ × ℕ × ℕ × ℕ

/-- The check of a certificate `(C, S, L, N, d, s)` against an instance `(n₁, E₁, n₂, E₂)`: the
GRAPH COLORING check passes on `(n₁, E₁, n₂)` with the colors `C`, on `(n₂, E₂, n₂)` with each
vertex colored by itself, and on the star `(N, S, 2)` with the colors `0` and `1` on each edge; the
color pairs of `C` and the edges of `H` are the same unordered pairs; `L` contains the endpoints of
`G`; the star joins endpoints of `H` to `n₂`; and `d + |S| = n₂` and `d + s + |L| = n₁`. -/
private def check : GraphHomomorphismIdentificationInstance → Witness → Bool
  | (n₁, E₁, n₂, E₂), (C, S, L, N, d, s) =>
    ok n₁ n₂ E₁ C && ok n₂ n₂ E₂ E₂ && ok N 2 S (S.map fun _ => (0, 1)) &&
      C.all (fun p => E₂.any fun e => decide (s(p.1, p.2) = s(e.1, e.2))) &&
      E₂.all (fun e => C.any fun p => decide (s(e.1, e.2) = s(p.1, p.2))) &&
      E₁.all (fun e => L.any (fun v => decide (v = e.1)) && L.any (fun v => decide (v = e.2))) &&
      S.all (fun r => decide (r.2 = n₂) &&
        E₂.any fun e => decide (e.1 = r.1) || decide (e.2 = r.1)) &&
      decide (d + S.length = n₂) && decide (d + s + L.length = n₁)

/-! ### Copied helpers -/

-- Adapted from the public `GraphColoring.Verification.map_recs`, for the color pairs.
/-- The color pairs of the records of an edge list and an equally long list `C` of color pairs
are `C`. -/
public theorem recs_colors {E C : List (ℕ × ℕ)} (h : E.length = C.length) :
    (recs E C).map (fun r => (r.2.2.1, r.2.2.2)) = C := by
  induction E generalizing C with
  | nil => cases C with
    | nil => rfl
    | cons c C => simp at h
  | cons e E ih =>
    cases C with
    | nil => simp at h
    | cons c C =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simpa [recs, List.zipWith_cons_cons] using ih h

-- Adapted from the proof of the public `GraphColoring.Verification.complete`, for a given coloring.
/-- The GRAPH COLORING check passes on a well-formed instance `(n, E, K)` with `n = 0` or `K ≠ 0`
and the colors `(g u, g v)` of each edge `(u, v)` of `E`, when `g` gives the two endpoints of each
edge different colors below `K`. -/
public theorem ok_map {n K : ℕ} {E : List (ℕ × ℕ)} (hw : GraphColoring.WellFormed (n, E, K))
    (hnK : n = 0 ∨ K ≠ 0) (g : ℕ → ℕ)
    (hg : ∀ e ∈ E, g e.1 < K ∧ g e.2 < K ∧ g e.1 ≠ g e.2) :
    ok n K E (E.map fun e => (g e.1, g e.2)) = true := by
  obtain ⟨hnd, hE⟩ := hw
  dsimp only at hnd hE
  have hr := recs_map E fun e => (g e.1, g e.2)
  simp only [ok, hr, List.length_map, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_map]
  refine ⟨⟨hnK, ?_⟩, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨h₁, h₂, hne, -⟩ := hE e he
    obtain ⟨g₁, g₂, gne⟩ := hg e he
    exact (single_iff n K _).2 ⟨h₁, h₂, g₁, g₂, hne, gne⟩
  · rw [allPairs_iff, List.pairwise_map]
    refine hnd.imp_of_mem fun {e f} he hf hef => ?_
    -- Two different edges are neither equal nor reversed, and equal endpoints get equal colors.
    have hrev : ¬(e.1 = f.2 ∧ e.2 = f.1) := fun h =>
      (hE e he).2.2.2 (by rwa [show (e.2, e.1) = f from Prod.ext h.2 h.1])
    exact (pairOk_iff _ _).2 ⟨fun h => hef (Prod.ext h.1 h.2), hrev, congrArg g, congrArg g,
      congrArg g, congrArg g⟩

/-! ### Soundness and completeness -/

/-- A natural number `v` is an entry of the list of the entries `u, w` of the pairs `(u, w)` of a
list `E` exactly when `v` is an entry of some pair of `E`. -/
private theorem mem_ends {E : List (ℕ × ℕ)} {v : ℕ} :
    v ∈ E.flatMap (fun e => [e.1, e.2]) ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := by
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact exists_congr fun e => and_congr_right fun _ => or_congr eq_comm eq_comm

/-- A finite set `T` of naturals no larger than a finite set `S` is covered by the values on `S` of
a map whose values lie in `T` or equal `0`. -/
private theorem exists_cover {S T : Finset ℕ} (h : T.card ≤ S.card) :
    ∃ φ : ℕ → ℕ, (∀ y ∈ T, ∃ x ∈ S, φ x = y) ∧ ∀ x, φ x ∈ T ∨ φ x = 0 := by
  classical
  obtain ⟨U, hUS, hU⟩ := Finset.exists_subset_card_eq h
  let e : U ≃ T := Fintype.equivOfCardEq (by simp [hU])
  refine ⟨fun x => if hx : x ∈ U then (e ⟨x, hx⟩ : ℕ) else 0, fun y hy => ?_, fun x => ?_⟩
  · refine ⟨e.symm ⟨y, hy⟩, hUS (e.symm ⟨y, hy⟩).2, ?_⟩
    simp
  · by_cases hx : x ∈ U
    · exact Or.inl (by simp [hx])
    · exact Or.inr (by simp [hx])

/-- **Soundness.** A passing certificate gives a well-formed instance in which `H` arises from `G`
by identifying nonadjacent vertices. -/
private theorem check_sound {i : GraphHomomorphismIdentificationInstance} {c : Witness}
    (h : check i c = true) : WellFormed i ∧ GraphHomomorphismIdentificationFeasible i := by
  classical
  obtain ⟨n₁, E₁, n₂, E₂⟩ := i
  obtain ⟨C, S, L, N, d, s⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hG, hH⟩, hS⟩, himg⟩, hcov⟩, hL⟩, hR⟩, hd⟩, hs⟩ := h
  obtain ⟨⟨hnd₁, hE₁⟩, -⟩ := GraphColoring.Verification.sound hG
  obtain ⟨⟨hnd₂, hE₂⟩, -⟩ := GraphColoring.Verification.sound hH
  obtain ⟨⟨hndS, -⟩, -⟩ := GraphColoring.Verification.sound hS
  dsimp only at hnd₁ hE₁ hnd₂ hE₂ hndS
  refine ⟨⟨hnd₁, hE₁, hnd₂, hE₂⟩, ?_⟩
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.all_eq_true] at hG
  obtain ⟨⟨⟨hlen, hnK⟩, hsing⟩, hpairs⟩ := hG
  set g := colorOf (recs E₁ C) with hg
  -- Each edge of `G` has its two colors, which differ, at its position in `C`, and each pair of
  -- `C` is the pair of colors of an edge of `G`.
  have hedge : ∀ e ∈ E₁, (g e.1, g e.2) ∈ C ∧ g e.1 ≠ g e.2 := by
    intro e he
    obtain ⟨r, hr, h₁, h₂⟩ := mem_es hlen he
    obtain ⟨c₁, c₂⟩ := colorOf_rec hsing hpairs hr
    rw [← hg] at c₁ c₂
    have hc : (r.2.2.1, r.2.2.2) ∈ C := by
      rw [← recs_colors hlen]
      exact List.mem_map_of_mem hr
    rw [← h₁, ← h₂, c₁, c₂]
    exact ⟨hc, ((single_iff n₁ n₂ r).1 (hsing r hr)).2.2.2.2.2⟩
  have hcol : ∀ p ∈ C, ∃ e ∈ E₁, g e.1 = p.1 ∧ g e.2 = p.2 := by
    intro p hp
    rw [← recs_colors hlen] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨c₁, c₂⟩ := colorOf_rec hsing hpairs hr
    rw [← hg] at c₁ c₂
    refine ⟨(r.1, r.2.1), ?_, c₁, c₂⟩
    rw [← map_recs E₁ C hlen]
    exact List.mem_map_of_mem hr
  rcases Nat.eq_zero_or_pos n₂ with h0 | hpos
  · -- With no vertices in `H`, there are none in `G` either.
    have h1 : n₁ = 0 := hnK.resolve_right (by simp [h0])
    subst h0 h1
    exact ⟨id, Function.surjective_id, fun x => x.elim0, by ext x; exact x.elim0⟩
  -- The endpoints of the edges of `G` and of `H`.
  let A₁ : Finset ℕ := (E₁.flatMap fun e => [e.1, e.2]).toFinset
  let A₂ : Finset ℕ := (E₂.flatMap fun e => [e.1, e.2]).toFinset
  have hA₁ : ∀ v, v ∈ A₁ ↔ ∃ e ∈ E₁, e.1 = v ∨ e.2 = v := fun _ =>
    List.mem_toFinset.trans mem_ends
  have hA₂ : ∀ v, v ∈ A₂ ↔ ∃ e ∈ E₂, e.1 = v ∨ e.2 = v := fun _ =>
    List.mem_toFinset.trans mem_ends
  have hA₁n : A₁ ⊆ Finset.range n₁ := by
    intro v hv
    obtain ⟨e, he, rfl | rfl⟩ := (hA₁ v).1 hv
    · exact Finset.mem_range.2 (hE₁ e he).1
    · exact Finset.mem_range.2 (hE₁ e he).2.1
  have hA₂n : A₂ ⊆ Finset.range n₂ := by
    intro v hv
    obtain ⟨e, he, rfl | rfl⟩ := (hA₂ v).1 hv
    · exact Finset.mem_range.2 (hE₂ e he).1
    · exact Finset.mem_range.2 (hE₂ e he).2.1
  -- The star lists `|S|` distinct endpoints of `H`, and `L` lists every endpoint of `G`.
  have hS₁ : (S.map Prod.fst).Nodup :=
    hndS.map_on fun r hr r' hr' h => Prod.ext h ((hR r hr).1.trans (hR r' hr').1.symm)
  have hcard₂ : S.length ≤ A₂.card := by
    have hsub : (S.map Prod.fst).toFinset ⊆ A₂ := by
      intro v hv
      rw [List.mem_toFinset, List.mem_map] at hv
      obtain ⟨r, hr, rfl⟩ := hv
      obtain ⟨e, he, h'⟩ := (hR r hr).2
      exact (hA₂ _).2 ⟨e, he, by simpa using h'⟩
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hS₁, List.length_map] at this
  have hcard₁ : A₁.card ≤ L.length := by
    have hsub : A₁ ⊆ L.toFinset := by
      intro v hv
      obtain ⟨e, he, rfl | rfl⟩ := (hA₁ v).1 hv
      · obtain ⟨u, hu, rfl⟩ := (hL e he).1
        exact List.mem_toFinset.2 hu
      · obtain ⟨u, hu, rfl⟩ := (hL e he).2
        exact List.mem_toFinset.2 hu
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le L)
  -- So `H` has no more isolated vertices than `G`.
  have hiso : (Finset.range n₂ \ A₂).card ≤ (Finset.range n₁ \ A₁).card := by
    rw [Finset.card_sdiff_of_subset hA₂n, Finset.card_sdiff_of_subset hA₁n, Finset.card_range,
      Finset.card_range]
    have := Finset.card_le_card hA₁n
    rw [Finset.card_range] at this
    omega
  obtain ⟨φ, hφ, hφ0⟩ := exists_cover hiso
  have hgl : ∀ v, g v < n₂ := colorOf_lt hsing hpos
  have hφl : ∀ v, φ v < n₂ := fun v => (hφ0 v).elim
    (fun h => Finset.mem_range.1 (Finset.mem_sdiff.1 h).1) (fun h => h ▸ hpos)
  -- The map: the colors on the endpoints of `G`, and a covering of the isolated vertices of `H` by
  -- isolated vertices of `G`.
  let F : Fin n₁ → Fin n₂ := fun v => if v.val ∈ A₁ then ⟨g v, hgl v⟩ else ⟨φ v, hφl v⟩
  have hF₁ : ∀ v : Fin n₁, v.val ∈ A₁ → (F v).val = g v := fun v hv => by simp [F, hv]
  have hF₂ : ∀ v : Fin n₁, v.val ∉ A₁ → (F v).val = φ v := fun v hv => by simp [F, hv]
  have hend₁ : ∀ e ∈ E₁, e.1 ∈ A₁ ∧ e.2 ∈ A₁ := fun e he =>
    ⟨(hA₁ _).2 ⟨e, he, Or.inl rfl⟩, (hA₁ _).2 ⟨e, he, Or.inr rfl⟩⟩
  have hadjG : ∀ u v : Fin n₁, (GraphG (n₁, E₁, n₂, E₂)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E₁ ∨ ((v : ℕ), (u : ℕ)) ∈ E₁) := fun u v => Iff.rfl
  have hadjH : ∀ x y : Fin n₂, (GraphH (n₁, E₁, n₂, E₂)).Adj x y ↔
      x ≠ y ∧ (((x : ℕ), (y : ℕ)) ∈ E₂ ∨ ((y : ℕ), (x : ℕ)) ∈ E₂) := fun x y => Iff.rfl
  -- An edge of `G` goes to a pair of `C`, whose two colors differ.
  have hFedge : ∀ u v : Fin n₁, ((u : ℕ), (v : ℕ)) ∈ E₁ →
      ((F u : ℕ), (F v : ℕ)) ∈ C ∧ F u ≠ F v := by
    intro u v he
    have hu := hF₁ u (hend₁ _ he).1
    have hv := hF₁ v (hend₁ _ he).2
    obtain ⟨hc, hne⟩ := hedge _ he
    refine ⟨by rw [hu, hv]; exact hc, fun h => hne ?_⟩
    have := congrArg Fin.val h
    rw [hu, hv] at this
    exact this
  refine ⟨F, ?_, ?_, ?_⟩
  · -- Surjectivity: endpoints of `H` are colors of endpoints of `G`, and the isolated vertices of
    -- `H` are covered by isolated vertices of `G`.
    intro y
    by_cases hy : y.val ∈ A₂
    · obtain ⟨e, he, hye⟩ := (hA₂ _).1 hy
      obtain ⟨p, hp, hpe⟩ := hcov e he
      obtain ⟨e', he', g₁, g₂⟩ := hcol p hp
      have hu : e'.1 < n₁ := (hE₁ e' he').1
      have hv : e'.2 < n₁ := (hE₁ e' he').2.1
      have Fu : (F ⟨e'.1, hu⟩ : ℕ) = p.1 := (hF₁ ⟨e'.1, hu⟩ (hend₁ e' he').1).trans g₁
      have Fv : (F ⟨e'.2, hv⟩ : ℕ) = p.2 := (hF₁ ⟨e'.2, hv⟩ (hend₁ e' he').2).trans g₂
      simp only [Sym2.eq_iff] at hpe
      rcases hye with hye | hye <;> rcases hpe with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨_, Fin.ext (Fu.trans (h₁.symm.trans hye))⟩
      · exact ⟨_, Fin.ext (Fv.trans (h₁.symm.trans hye))⟩
      · exact ⟨_, Fin.ext (Fv.trans (h₂.symm.trans hye))⟩
      · exact ⟨_, Fin.ext (Fu.trans (h₂.symm.trans hye))⟩
    · have hyI : y.val ∈ Finset.range n₂ \ A₂ := Finset.mem_sdiff.2 ⟨Finset.mem_range.2 y.2, hy⟩
      obtain ⟨x, hx, hxy⟩ := hφ _ hyI
      obtain ⟨hxn, hxA⟩ := Finset.mem_sdiff.1 hx
      refine ⟨⟨x, Finset.mem_range.1 hxn⟩, Fin.ext ?_⟩
      rw [hF₂ _ hxA]
      exact hxy
  · -- The fibers are independent: the endpoints of an edge of `G` get different colors.
    intro x u hu v hv _ hadj
    rw [hadjG] at hadj
    have hu' : F u = x := hu
    have hv' : F v = x := hv
    rcases hadj.2 with he | he
    · exact (hFedge u v he).2 (hu'.trans hv'.symm)
    · exact (hFedge v u he).2 (hv'.trans hu'.symm)
  · -- The quotient is `H`: edges of `G` go to edges of `H`, and every edge of `H` comes from one.
    ext x y
    rw [SimpleGraph.map_adj', hadjH]
    constructor
    · rintro ⟨hxy, u, v, huv, rfl, rfl⟩
      refine ⟨hxy, ?_⟩
      rw [hadjG] at huv
      rcases huv.2 with he | he
      · obtain ⟨e₂, he₂, hs⟩ := himg _ (hFedge u v he).1
        simp only [Sym2.eq_iff] at hs
        rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · left
          rw [h₁, h₂]
          exact he₂
        · right
          rw [h₁, h₂]
          exact he₂
      · obtain ⟨e₂, he₂, hs⟩ := himg _ (hFedge v u he).1
        simp only [Sym2.eq_iff] at hs
        rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · right
          rw [h₁, h₂]
          exact he₂
        · left
          rw [h₁, h₂]
          exact he₂
    · rintro ⟨hxy, he⟩
      refine ⟨hxy, ?_⟩
      -- The pair `(a, b)` of `H` matches the colors of an edge `(u, v)` of `G`, in some order.
      have key : ∀ a b : Fin n₂, ((a : ℕ), (b : ℕ)) ∈ E₂ →
          ∃ u v : Fin n₁, (GraphG (n₁, E₁, n₂, E₂)).Adj u v ∧ F u = a ∧ F v = b := by
        intro a b hab
        obtain ⟨p, hp, hpe⟩ := hcov _ hab
        obtain ⟨e', he', g₁, g₂⟩ := hcol p hp
        have hu : e'.1 < n₁ := (hE₁ e' he').1
        have hv : e'.2 < n₁ := (hE₁ e' he').2.1
        have hne : e'.1 ≠ e'.2 := (hE₁ e' he').2.2.1
        have Fu : (F ⟨e'.1, hu⟩ : ℕ) = p.1 := (hF₁ ⟨e'.1, hu⟩ (hend₁ e' he').1).trans g₁
        have Fv : (F ⟨e'.2, hv⟩ : ℕ) = p.2 := (hF₁ ⟨e'.2, hv⟩ (hend₁ e' he').2).trans g₂
        have hadj : (GraphG (n₁, E₁, n₂, E₂)).Adj ⟨e'.1, hu⟩ ⟨e'.2, hv⟩ :=
          (hadjG _ _).2 ⟨fun h => hne (congrArg Fin.val h), Or.inl he'⟩
        simp only [Sym2.eq_iff] at hpe
        rcases hpe with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨_, _, hadj, Fin.ext (Fu.trans h₁.symm), Fin.ext (Fv.trans h₂.symm)⟩
        · exact ⟨_, _, hadj.symm, Fin.ext (Fv.trans h₁.symm), Fin.ext (Fu.trans h₂.symm)⟩
      rcases he with he | he
      · exact key x y he
      · obtain ⟨u, v, huv, hu, hv⟩ := key y x he
        exact ⟨v, u, huv.symm, hv, hu⟩

/-- **Completeness.** A well-formed instance in which `H` arises from `G` by identifying
nonadjacent vertices passes a certificate `(C, S, L, N, d, s)` with `|C| = |E₁|`, colors below
`n₂`, at most `2 |E₂|` star edges whose leaves are below `n₂` and whose center is `n₂`, at most
`2 |E₁|` listed vertices, all below `n₁`, `N = n₂ + 1`, `d ≤ n₂` and `s ≤ n₁`. -/
private theorem check_complete {i : GraphHomomorphismIdentificationInstance} (hw : WellFormed i)
    (hf : GraphHomomorphismIdentificationFeasible i) :
    ∃ c : Witness, check i c = true ∧ c.1.length = i.2.1.length ∧
      (∀ p ∈ c.1, p.1 < i.2.2.1 ∧ p.2 < i.2.2.1) ∧ c.2.1.length ≤ 2 * i.2.2.2.length ∧
      (∀ r ∈ c.2.1, r.1 < i.2.2.1 ∧ r.2 = i.2.2.1) ∧ c.2.2.1.length ≤ 2 * i.2.1.length ∧
      (∀ v ∈ c.2.2.1, v < i.1) ∧ c.2.2.2.1 = i.2.2.1 + 1 ∧ c.2.2.2.2.1 ≤ i.2.2.1 ∧
      c.2.2.2.2.2 ≤ i.1 := by
  classical
  obtain ⟨n₁, E₁, n₂, E₂⟩ := i
  obtain ⟨hnd₁, hE₁, hnd₂, hE₂⟩ := hw
  obtain ⟨f, hsurj, hind, hmap⟩ := hf
  dsimp only at hnd₁ hE₁ hnd₂ hE₂ f hsurj hind hmap ⊢
  have hadjG : ∀ u v : Fin n₁, (GraphG (n₁, E₁, n₂, E₂)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E₁ ∨ ((v : ℕ), (u : ℕ)) ∈ E₁) := fun u v => Iff.rfl
  have hadjH : ∀ x y : Fin n₂, (GraphH (n₁, E₁, n₂, E₂)).Adj x y ↔
      x ≠ y ∧ (((x : ℕ), (y : ℕ)) ∈ E₂ ∨ ((y : ℕ), (x : ℕ)) ∈ E₂) := fun x y => Iff.rfl
  -- Adjacent vertices of `G` have adjacent images, and every edge of `H` is such an image.
  have hne : ∀ u v : Fin n₁, (GraphG (n₁, E₁, n₂, E₂)).Adj u v → f u ≠ f v :=
    fun u v h he => hind (f u) (rfl : f u = f u) (he.symm : f v = f u) h.ne h
  have himg : ∀ u v : Fin n₁, (GraphG (n₁, E₁, n₂, E₂)).Adj u v →
      (GraphH (n₁, E₁, n₂, E₂)).Adj (f u) (f v) := fun u v h => by
    rw [← hmap]
    exact SimpleGraph.map_adj_apply' h (hne u v h)
  have hpre : ∀ x y : Fin n₂, (GraphH (n₁, E₁, n₂, E₂)).Adj x y →
      ∃ u v, (GraphG (n₁, E₁, n₂, E₂)).Adj u v ∧ f u = x ∧ f v = y := fun x y h => by
    rw [← hmap] at h
    exact h.2
  have hedge : ∀ e ∈ E₁, ∃ u v : Fin n₁, e = ((u : ℕ), (v : ℕ)) ∧
      (GraphG (n₁, E₁, n₂, E₂)).Adj u v := fun e he =>
    ⟨⟨e.1, (hE₁ e he).1⟩, ⟨e.2, (hE₁ e he).2.1⟩, rfl,
      (hadjG _ _).2 ⟨fun h => (hE₁ e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩⟩
  -- The certificate.
  let f' : ℕ → ℕ := fun v => if h : v < n₁ then (f ⟨v, h⟩ : ℕ) else 0
  have hf' : ∀ v : Fin n₁, f' v = f v := fun v => by simp [f', v.2]
  let C : List (ℕ × ℕ) := E₁.map fun e => (f' e.1, f' e.2)
  let P₂ : List ℕ := (E₂.flatMap fun e => [e.1, e.2]).dedup
  let S : List (ℕ × ℕ) := P₂.map fun y => (y, n₂)
  let L : List ℕ := (E₁.flatMap fun e => [e.1, e.2]).dedup
  have hP₂ : ∀ y, y ∈ P₂ ↔ ∃ e ∈ E₂, e.1 = y ∨ e.2 = y := fun _ =>
    List.mem_dedup.trans mem_ends
  have hL : ∀ v, v ∈ L ↔ ∃ e ∈ E₁, e.1 = v ∨ e.2 = v := fun _ =>
    List.mem_dedup.trans mem_ends
  have hP₂n : ∀ y ∈ P₂, y < n₂ := fun y hy => by
    obtain ⟨e, he, rfl | rfl⟩ := (hP₂ y).1 hy
    · exact (hE₂ e he).1
    · exact (hE₂ e he).2.1
  have hLn : ∀ v ∈ L, v < n₁ := fun v hv => by
    obtain ⟨e, he, rfl | rfl⟩ := (hL v).1 hv
    · exact (hE₁ e he).1
    · exact (hE₁ e he).2.1
  have hlenP : P₂.length ≤ n₂ := by
    have h := Finset.card_le_card (s := P₂.toFinset) (t := Finset.range n₂)
      fun y hy => Finset.mem_range.2 (hP₂n y (List.mem_toFinset.1 hy))
    rwa [List.toFinset_card_of_nodup (List.nodup_dedup _), Finset.card_range] at h
  -- `H` has no more isolated vertices than `G`: an isolated vertex of `H` has only isolated
  -- preimages.
  have hiso : n₂ - P₂.length ≤ n₁ - L.length := by
    have hsub : Finset.range n₂ \ P₂.toFinset ⊆ (Finset.range n₁ \ L.toFinset).image f' := by
      intro y hy
      obtain ⟨hyn, hyP⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨x, hx⟩ := hsurj ⟨y, Finset.mem_range.1 hyn⟩
      refine Finset.mem_image.2 ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 x.2, fun hxL => ?_⟩,
        by rw [hf' x, hx]⟩
      apply hyP
      obtain ⟨e, he, hxe⟩ := (hL _).1 (List.mem_toFinset.1 hxL)
      obtain ⟨u, v, rfl, huv⟩ := hedge e he
      have hend : ∀ a b : Fin n₂, (GraphH (n₁, E₁, n₂, E₂)).Adj a b → (a : ℕ) ∈ P₂.toFinset :=
        fun a b hab => by
          rw [List.mem_toFinset, hP₂]
          rcases ((hadjH a b).1 hab).2 with h | h
          · exact ⟨_, h, Or.inl rfl⟩
          · exact ⟨_, h, Or.inr rfl⟩
      have hy : y = (f x : ℕ) := by rw [hx]
      rcases hxe with hxe | hxe
      · rw [hy, show x = u from Fin.ext hxe.symm]
        exact hend _ _ (himg u v huv)
      · rw [hy, show x = v from Fin.ext hxe.symm]
        exact hend _ _ (himg u v huv).symm
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hPs : P₂.toFinset ⊆ Finset.range n₂ :=
      fun y hy => Finset.mem_range.2 (hP₂n y (List.mem_toFinset.1 hy))
    have hLs : L.toFinset ⊆ Finset.range n₁ :=
      fun v hv => Finset.mem_range.2 (hLn v (List.mem_toFinset.1 hv))
    rwa [Finset.card_sdiff_of_subset hPs, Finset.card_sdiff_of_subset hLs, Finset.card_range,
      Finset.card_range, List.toFinset_card_of_nodup (List.nodup_dedup _),
      List.toFinset_card_of_nodup (List.nodup_dedup _)] at h
  have hLle : L.length ≤ n₁ := by
    have h := Finset.card_le_card (s := L.toFinset) (t := Finset.range n₁)
      fun v hv => Finset.mem_range.2 (hLn v (List.mem_toFinset.1 hv))
    rwa [List.toFinset_card_of_nodup (List.nodup_dedup _), Finset.card_range] at h
  have hSlen : S.length = P₂.length := List.length_map _
  refine ⟨(C, S, L, n₂ + 1, n₂ - S.length, n₁ - L.length - (n₂ - S.length)), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by omega⟩, by omega⟩
    · -- `G` with the colors of `f`.
      refine ok_map ⟨hnd₁, hE₁⟩ ?_ f' fun e he => ?_
      · rcases Nat.eq_zero_or_pos n₁ with h | h
        · exact Or.inl h
        · exact Or.inr (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (f ⟨0, h⟩).2))
      · obtain ⟨u, v, rfl, huv⟩ := hedge e he
        rw [hf' u, hf' v]
        exact ⟨(f u).2, (f v).2, fun h => hne u v huv (Fin.ext h)⟩
    · -- `H` with each vertex colored by itself.
      have h := ok_map ⟨hnd₂, hE₂⟩ (em (n₂ = 0)) id fun e he =>
        ⟨(hE₂ e he).1, (hE₂ e he).2.1, (hE₂ e he).2.2.1⟩
      simpa using h
    · -- The star, with colors `0` on its leaves and `1` on its center.
      have hS : GraphColoring.WellFormed (n₂ + 1, S, 2) := by
        refine ⟨(List.nodup_dedup _).map fun a b h => (Prod.mk.inj h).1, fun r hr => ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
        have hyn := hP₂n y hy
        refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun h => ?_⟩
        obtain ⟨y', hy', h'⟩ := List.mem_map.1 h
        have h₁ := (Prod.mk.inj h').1
        have h₂ := hP₂n y' hy'
        omega
      have h := ok_map hS (Or.inr two_ne_zero) (fun v => if v = n₂ then 1 else 0) fun r hr => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
        have hyn := hP₂n y hy
        simp [Nat.ne_of_lt hyn]
      convert h using 2
      refine List.map_congr_left fun r hr => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      simp [Nat.ne_of_lt (hP₂n y hy)]
    · -- The color pairs are edges of `H`.
      intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      obtain ⟨u, v, rfl, huv⟩ := hedge e he
      rw [hf' u, hf' v]
      rcases ((hadjH _ _).1 (himg u v huv)).2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
    · -- Every edge of `H` is a color pair.
      intro e he
      obtain ⟨u, v, huv, hu, hv⟩ := hpre ⟨e.1, (hE₂ e he).1⟩ ⟨e.2, (hE₂ e he).2.1⟩
        ((hadjH _ _).2 ⟨fun h => (hE₂ e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩)
      rcases ((hadjG u v).1 huv).2 with h | h
      · refine ⟨_, List.mem_map_of_mem h, ?_⟩
        simp only [hf' u, hf' v, hu, hv]
      · refine ⟨_, List.mem_map_of_mem h, ?_⟩
        simp only [hf' u, hf' v, hu, hv]
        exact Sym2.eq_swap
    · -- `L` lists the endpoints of `G`.
      intro e he
      exact ⟨⟨e.1, (hL _).2 ⟨e, he, Or.inl rfl⟩, rfl⟩, ⟨e.2, (hL _).2 ⟨e, he, Or.inr rfl⟩, rfl⟩⟩
    · -- The star joins endpoints of `H` to `n₂`.
      intro r hr
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      obtain ⟨e, he, h⟩ := (hP₂ y).1 hy
      exact ⟨rfl, e, he, by simpa using h⟩
  · refine ⟨List.length_map _, ?_, ?_, ?_, ?_, ?_, rfl, by dsimp only; omega,
      by dsimp only; omega⟩
    · intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      obtain ⟨u, v, rfl, -⟩ := hedge e he
      rw [hf' u, hf' v]
      exact ⟨(f u).2, (f v).2⟩
    · rw [hSlen]
      refine (List.dedup_sublist _).length_le.trans ?_
      simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
    · intro r hr
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      exact ⟨hP₂n y hy, rfl⟩
    · refine (List.dedup_sublist _).length_le.trans ?_
      simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
    · exact hLn

/-! ### The check on raw bit strings -/

/-- Compare two unordered pairs of natural numbers. For each bit string, read its first frame
and the remaining bits with `decodeNat`; this comparison does not check decodability. -/
public def sameEdgeRaw (a b : List Bool) : Bool :=
  decide (s(decodeNat (firstFrame a), decodeNat (afterFrame a)) =
    s(decodeNat (firstFrame b), decodeNat (afterFrame b)))

/-- The check on a raw instance `x = δ(n₁) δ(E₁) δ(n₂) E₂` and a raw certificate
`w = δ(C) δ(S) δ(L) δ(N) δ(d) s`, where `δ` frames a bit string: both decode, and the parts of
`check` pass, read on the raw fields. The star is colored by `marks`, and the two sums are
SUBSET-SUM checks on the normalized numbers, with one `1` per entry of `S` or `L` and every number
selected. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := GraphHomomorphismIdentificationInstance) x).isSome &&
    (bitDecode (α := Witness) w).isSome &&
    gcCheck (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
      firstFrame (afterFrame (afterFrame x)))) (firstFrame w) &&
    gcCheck (delimit (firstFrame (afterFrame (afterFrame x))) ++
      (delimit (afterFrame (afterFrame (afterFrame x))) ++
        firstFrame (afterFrame (afterFrame x)))) (afterFrame (afterFrame (afterFrame x))) &&
    gcCheck (delimit (firstFrame (afterFrame (afterFrame (afterFrame w)))) ++
      (delimit (firstFrame (afterFrame w)) ++ [false, true]))
      (marks (delimit [false, true]) (firstFrame (afterFrame w))) &&
    allF (fun E p => anyF sameEdgeRaw p E) (afterFrame (afterFrame (afterFrame x)))
      (firstFrame w) &&
    allF (fun C e => anyF sameEdgeRaw e C) (firstFrame w)
      (afterFrame (afterFrame (afterFrame x))) &&
    allF (fun L e => anyF (fun u v => decide (decodeNat v = decodeNat u)) (firstFrame e) L &&
        anyF (fun u v => decide (decodeNat v = decodeNat u)) (afterFrame e) L)
      (firstFrame (afterFrame (afterFrame w))) (firstFrame (afterFrame x)) &&
    allF (fun c r => decide (decodeNat (afterFrame r) = decodeNat (firstFrame c)) &&
        anyF (fun u e => decide (decodeNat (firstFrame e) = decodeNat u) ||
          decide (decodeNat (afterFrame e) = decodeNat u)) (firstFrame r) (afterFrame c))
      (delimit (firstFrame (afterFrame (afterFrame x))) ++ afterFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame w)) &&
    ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat
        (firstFrame (afterFrame (afterFrame x)))) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat
        (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))) ++
        marks (delimit [true]) (firstFrame (afterFrame w))))
      ([true] ++ marks [true] (firstFrame (afterFrame w))) &&
    ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame x)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat
        (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))) ++
        (delimit (Cslib.Complexity.FramedCNF.normalizeNat
          (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))) ++
          marks (delimit [true]) (firstFrame (afterFrame (afterFrame w))))))
      ([true, true] ++ marks [true] (firstFrame (afterFrame (afterFrame w))))

/-! ### The raw check reads the decoded instance -/

/-- The SUBSET-SUM check on the target `t` and the numbers `as`, followed by `k` numbers `1`
emitted by `marks` on a raw string `x`, with every number selected, tests `Σ as + k = t`. -/
private theorem ssCheck_ones {x : List Bool} {k : ℕ}
    (hx : ∀ m, marks m x = (List.replicate k m).flatten) (t : ℕ) (as : List ℕ) :
    ssCheck (delimit (encodeNat t) ++
        ((as.map fun a => delimit (encodeNat a)).flatten ++ marks (delimit [true]) x))
      (List.replicate as.length true ++ marks [true] x) = decide (as.sum + k = t) := by
  have he : delimit (encodeNat t) ++
      ((as.map fun a => delimit (encodeNat a)).flatten ++ marks (delimit [true]) x) =
      Cslib.Complexity.Karp.encodeSS (as ++ List.replicate k 1) t := by
    rw [hx, Cslib.Complexity.Karp.encodeSS, List.flatMap_append, List.flatMap_replicate]
    rfl
  have hm : List.replicate as.length true ++ marks [true] x =
      List.replicate (as ++ List.replicate k 1).length true := by
    rw [hx, List.flatten_replicate_singleton, List.replicate_append_replicate,
      List.length_append, List.length_replicate]
  rw [he, hm, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl]
  simp

/-- On decoded pairs, the raw comparison of pairs is the comparison of unordered pairs. -/
public theorem sameEdgeRaw_eq {a b : List Bool} {p e : ℕ × ℕ} (ha : bitDecode a = some p)
    (hb : bitDecode b = some e) : sameEdgeRaw a b = decide (s(p.1, p.2) = s(e.1, e.2)) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [sameEdgeRaw, Option.some.inj ha₁, Option.some.inj ha₂, Option.some.inj hb₁,
    Option.some.inj hb₂]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : GraphHomomorphismIdentificationInstance}
    {c : Witness} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n₁, E₁, n₂, E₂⟩ := i
  obtain ⟨C, S, L, N, d, s⟩ := c
  obtain ⟨hn₁, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE₁, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hn₂, hE₂⟩ := decode_pair_fields hx₂
  obtain ⟨hC, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hS, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hL, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hN, hw₄⟩ := decode_pair_fields hw₃
  obtain ⟨hd, hs⟩ := decode_pair_fields hw₄
  -- A framed field followed by a second field decodes as the pair of their decodings.
  have dec : ∀ {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {p r : List Bool} {a : α}
      {b : β}, bitDecode p = some a → bitDecode r = some b →
        bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := fun hp hr => by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hp, hr]
  -- `marks` emits one copy of its word per entry of a raw list that decodes. The unfolding of the
  -- list decoding follows the private `blocks_of_decode` of `FrameLoop.lean`.
  have hmarks : ∀ {α : Type} [BitstringEncoding α] {y : List Bool} {l : List α},
      bitDecode y = some l → ∀ m, marks m y = (List.replicate l.length m).flatten := by
    intro α _ y l h m
    cases hb : undelimitBlocks y with
    | none =>
      change (undelimitBlocks y).bind (List.mapM bitDecode) = some l at h
      rw [hb] at h
      cases h
    | some bs =>
      change (undelimitBlocks y).bind (List.mapM bitDecode) = some l at h
      rw [hb] at h
      rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, marks_frames,
        Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ h]
  have hG : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame (afterFrame x)))) =
      some (n₁, E₁, n₂) :=
    dec hn₁ (dec hE₁ hn₂)
  have hH : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame (afterFrame (afterFrame x))) ++
        (delimit (afterFrame (afterFrame (afterFrame x))) ++
          firstFrame (afterFrame (afterFrame x)))) = some (n₂, E₂, n₂) :=
    dec hn₂ (dec hE₂ hn₂)
  have hT : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame (afterFrame (afterFrame (afterFrame w)))) ++
        (delimit (firstFrame (afterFrame w)) ++ [false, true])) = some (N, S, 2) :=
    dec hN (dec hS rfl)
  have hTc : bitDecode (α := List (ℕ × ℕ))
      (marks (delimit [false, true]) (firstFrame (afterFrame w))) =
      some (S.map fun _ => (0, 1)) := by
    rw [hmarks hS, List.map_const',
      ← bitDecode_bitEncode (List.replicate S.length ((0 : ℕ), (1 : ℕ)))]
    congr 1
    change _ = (((List.replicate S.length ((0 : ℕ), (1 : ℕ))).map bitEncode).map delimit).flatten
    simp only [List.map_replicate]
    rfl
  have en₁ : decodeNat (firstFrame x) = n₁ := Option.some.inj hn₁
  have en₂ : decodeNat (firstFrame (afterFrame (afterFrame x))) = n₂ := Option.some.inj hn₂
  have ed : decodeNat (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) = d :=
    Option.some.inj hd
  have es : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) = s :=
    Option.some.inj hs
  have h₁ := ssCheck_ones (hmarks hS) n₂ [d]
  have h₂ := ssCheck_ones (hmarks hL) n₁ [d, s]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_cons, List.length_nil, List.replicate, List.sum_cons, List.sum_nil,
    Nat.add_zero, List.append_assoc] at h₁ h₂
  -- The comparisons of pairs, of vertices with listed vertices, and of star edges with edges.
  have himg : allF (fun E p => anyF sameEdgeRaw p E) (afterFrame (afterFrame (afterFrame x)))
      (firstFrame w) = C.all fun p => E₂.any fun e => decide (s(p.1, p.2) = s(e.1, e.2)) :=
    allF_decode hC fun _ _ hb => anyF_decode hE₂ fun _ _ hb' => sameEdgeRaw_eq hb hb'
  have hcov : allF (fun C e => anyF sameEdgeRaw e C) (firstFrame w)
      (afterFrame (afterFrame (afterFrame x))) =
      E₂.all fun e => C.any fun p => decide (s(e.1, e.2) = s(p.1, p.2)) :=
    allF_decode hE₂ fun _ _ hb => anyF_decode hC fun _ _ hb' => sameEdgeRaw_eq hb hb'
  have hmem : ∀ {u : List Bool} {k : ℕ}, bitDecode (α := ℕ) u = some k →
      anyF (fun u v => decide (decodeNat v = decodeNat u)) u
        (firstFrame (afterFrame (afterFrame w))) = L.any fun v => decide (v = k) := by
    intro u k hu
    exact anyF_decode (Q := fun v => decide (v = k)) hL fun _ _ hv => by
      rw [Option.some.inj hv, Option.some.inj hu]
  have hLc : allF (fun L e =>
        anyF (fun u v => decide (decodeNat v = decodeNat u)) (firstFrame e) L &&
          anyF (fun u v => decide (decodeNat v = decodeNat u)) (afterFrame e) L)
      (firstFrame (afterFrame (afterFrame w))) (firstFrame (afterFrame x)) =
      E₁.all fun e => (L.any fun v => decide (v = e.1)) && L.any fun v => decide (v = e.2) :=
    allF_decode hE₁ fun _ ⟨_, _⟩ hb => by
      obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
      dsimp only
      rw [hmem hb₁, hmem hb₂]
  have hend : ∀ {u : List Bool} {k : ℕ}, bitDecode (α := ℕ) u = some k →
      anyF (fun u e => decide (decodeNat (firstFrame e) = decodeNat u) ||
          decide (decodeNat (afterFrame e) = decodeNat u)) u
        (afterFrame (afterFrame (afterFrame x))) =
        E₂.any fun e => decide (e.1 = k) || decide (e.2 = k) := by
    intro u k hu
    exact anyF_decode (Q := fun e => decide (e.1 = k) || decide (e.2 = k)) hE₂
      fun _ ⟨_, _⟩ he => by
        obtain ⟨he₁, he₂⟩ := decode_pair_fields he
        rw [Option.some.inj he₁, Option.some.inj he₂, Option.some.inj hu]
  have hSc : allF (fun c r => decide (decodeNat (afterFrame r) = decodeNat (firstFrame c)) &&
        anyF (fun u e => decide (decodeNat (firstFrame e) = decodeNat u) ||
          decide (decodeNat (afterFrame e) = decodeNat u)) (firstFrame r) (afterFrame c))
      (delimit (firstFrame (afterFrame (afterFrame x))) ++ afterFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame w)) =
      S.all fun r => decide (r.2 = n₂) &&
        E₂.any fun e => decide (e.1 = r.1) || decide (e.2 = r.1) :=
    allF_decode hS fun _ ⟨_, _⟩ hb => by
      obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
      dsimp only
      rw [firstFrame_delimit, afterFrame_delimit, hend hb₁, Option.some.inj hb₂, en₂]
  simp only [checkRaw, check, hx, hw, Option.isSome_some, Bool.true_and, gcCheck, hG, hH, hT,
    hTc, hC, hE₂, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, en₁, en₂, ed, es]
  rw [himg, hcov, hLc, hSc, h₁, h₂]
  rfl

/-! ### The raw check is polynomial-time -/

/-- Comparing the unordered pairs read from the first frame and the remaining bits of a
bit string by `sameEdgeRaw` takes polynomial time. -/
public theorem polySameEdgeRaw : IsPolyTime fun s => sameEdgeRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  convert combine Bool.or
    (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA)))
    (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hA))
      (polyNatEq (hF.comp hA) (hA.comp hF))) using 2 with s
  simp only [sameEdgeRaw, Sym2.eq_iff, Bool.decide_or, Bool.decide_and, Function.comp_apply]

/-- The raw check of polynomial-time functions `X` and `W` of the input is polynomial-time. -/
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hM : ∀ m : List Bool, IsPolyTime (marks m) := fun _ => polyBlocks _ _ _
  have hgc : ∀ {P Q : List Bool → List Bool}, IsPolyTime P → IsPolyTime Q →
      IsPolyTime fun s => gcCheck (P s) (Q s) :=
    fun hP hQ => (polyPair hP hQ).comp isPolyTime_gcCheck
  have hss : ∀ {P Q : List Bool → List Bool}, IsPolyTime P → IsPolyTime Q →
      IsPolyTime fun s => ssCheck (P s) (Q s) :=
    fun hP hQ => (polyPair hP hQ).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hpp : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable GraphHomomorphismIdentificationInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpp)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list hpp)))
  have hcert : PolyDecodable Witness :=
    polyDecodable_prod (polyDecodable_list hpp) (polyDecodable_prod (polyDecodable_list hpp)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
        polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  -- The fields of the instance and of the certificate.
  have x₁ := hX.comp hF
  have xE₁ := (hX.comp hA).comp hF
  have x₂ := ((hX.comp hA).comp hA).comp hF
  have xE₂ := ((hX.comp hA).comp hA).comp hA
  have wC := hW.comp hF
  have wS := (hW.comp hA).comp hF
  have wL := ((hW.comp hA).comp hA).comp hF
  have wN := (((hW.comp hA).comp hA).comp hA).comp hF
  have wd := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hF
  have ws := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hA
  -- The predicates read on frames.
  have hSE := polySameEdgeRaw
  have hEq : IsPolyTime fun s => decide (decodeNat (afterFrame s) = decodeNat (firstFrame s)) :=
    polyNatEq hA hF
  have hEnd : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) =
      decodeNat (firstFrame s)) || decide (decodeNat (afterFrame (afterFrame s)) =
        decodeNat (firstFrame s)) :=
    combine Bool.or (polyNatEq (hA.comp hF) hF) (polyNatEq (hA.comp hA) hF)
  have c₁ := hinst _ hX
  have c₂ := hcert _ hW
  have c₃ := hgc (polyPack x₁ (polyPack xE₁ x₂)) wC
  have c₄ := hgc (polyPack x₂ (polyPack xE₂ x₂)) xE₂
  have c₅ := hgc (polyPack wN (polyPack wS (polyConst [false, true])))
    (wS.comp (hM (delimit [false, true])))
  have c₆ := polyAllF (P := fun E p => anyF sameEdgeRaw p E) (polyAnyF hSE hA hF) xE₂ wC
  have c₇ := polyAllF (P := fun C e => anyF sameEdgeRaw e C) (polyAnyF hSE hA hF) wC xE₂
  have c₈ := polyAllF (P := fun L e =>
      anyF (fun u v => decide (decodeNat v = decodeNat u)) (firstFrame e) L &&
        anyF (fun u v => decide (decodeNat v = decodeNat u)) (afterFrame e) L)
    (combine Bool.and (polyAnyF hEq (hA.comp hF) hF) (polyAnyF hEq (hA.comp hA) hF)) wL xE₁
  have c₉ := polyAllF (P := fun c r =>
      decide (decodeNat (afterFrame r) = decodeNat (firstFrame c)) &&
        anyF (fun u e => decide (decodeNat (firstFrame e) = decodeNat u) ||
          decide (decodeNat (afterFrame e) = decodeNat u)) (firstFrame r) (afterFrame c))
    (combine Bool.and (polyNatEq (hA.comp hA) (hF.comp hF))
      (polyAnyF hEnd (hA.comp hF) (hF.comp hA)))
    (polyPack x₂ xE₂) wS
  have c₁₀ := hss
    (polyPack (x₂.comp hN) (polyPack (wd.comp hN) (wS.comp (hM (delimit [true])))))
    (polyAppend (polyConst [true]) (wS.comp (hM [true])))
  have c₁₁ := hss (polyPack (x₁.comp hN) (polyPack (wd.comp hN) (polyPack (ws.comp hN)
    (wL.comp (hM (delimit [true]))))))
    (polyAppend (polyConst [true, true]) (wL.comp (hM [true])))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and c₁ c₂)
      c₃) c₄) c₅) c₆) c₇) c₈) c₉) c₁₀) c₁₁

/-! ### The certificate is short -/

/-- **The certificate is short.** A certificate with the bounds of `check_complete` for an instance
decoded from `x` has an encoding of at most `64 (|x| + 1)²` bits. -/
private theorem length_witness_le {x : List Bool} {i : GraphHomomorphismIdentificationInstance}
    (hx : bitDecode x = some i) {c : Witness}
    (hc : c.1.length = i.2.1.length ∧ (∀ p ∈ c.1, p.1 < i.2.2.1 ∧ p.2 < i.2.2.1) ∧
      c.2.1.length ≤ 2 * i.2.2.2.length ∧ (∀ r ∈ c.2.1, r.1 < i.2.2.1 ∧ r.2 = i.2.2.1) ∧
      c.2.2.1.length ≤ 2 * i.2.1.length ∧ (∀ v ∈ c.2.2.1, v < i.1) ∧
      c.2.2.2.1 = i.2.2.1 + 1 ∧ c.2.2.2.2.1 ≤ i.2.2.1 ∧ c.2.2.2.2.2 ≤ i.1) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 2 := by
  obtain ⟨n₁, E₁, n₂, E₂⟩ := i
  obtain ⟨C, S, L, N, d, s⟩ := c
  obtain ⟨hC, hCv, hS, hSv, hL, hLv, rfl, hd, hs⟩ := hc
  dsimp only at hC hCv hS hSv hL hLv hd hs ⊢
  obtain ⟨p₁, r₁, rfl, hp₁, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨p₂, r₂, rfl, hp₂, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨p₃, p₄, rfl, hp₃, hp₄⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  -- Sizes of the numbers and lengths of the edge lists, against their raw fields. The size bound
  -- repeats the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
  have hsize : ∀ {p : List Bool} {n : ℕ}, bitDecode (α := ℕ) p = some n → n.size ≤ p.length + 1 :=
    fun {p n} hp => by
      rw [← Option.some.inj hp, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  have h₁ := hsize hp₁
  have h₂ := hsize hp₃
  have hE₁ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp₂
  have hE₂ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp₄
  -- The encodings of the fields of the certificate.
  have eC : (bitEncode C).length ≤ C.length * (6 * n₂.size + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    have h := List.sum_le_length_nsmul (C.map fun q => 4 * q.1.size + 2 * q.2.size + 3)
      (6 * n₂.size + 3) fun y hy => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        have := Nat.size_le_size (hCv q hq).1.le
        have := Nat.size_le_size (hCv q hq).2.le
        omega
    rwa [List.length_map, smul_eq_mul] at h
  have eS : (bitEncode S).length ≤ S.length * (6 * n₂.size + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    have h := List.sum_le_length_nsmul (S.map fun q => 4 * q.1.size + 2 * q.2.size + 3)
      (6 * n₂.size + 3) fun y hy => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        have := Nat.size_le_size (hSv q hq).1.le
        rw [(hSv q hq).2]
        omega
    rwa [List.length_map, smul_eq_mul] at h
  have eL : (bitEncode L).length ≤ L.length * (2 * n₁.size + 1) :=
    Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le L _ fun v hv =>
      Nat.size_le_size (hLv v hv).le
  have eN : (n₂ + 1).size ≤ n₂.size + 1 := by
    refine Nat.size_le.2 ?_
    have := Nat.lt_size_self n₂
    rw [pow_succ]
    omega
  have ed : d.size ≤ n₂.size := Nat.size_le_size hd
  have es : s.size ≤ n₁.size := Nat.size_le_size hs
  have hlen : (bitEncode (C, S, L, n₂ + 1, d, s)).length = 2 * (bitEncode C).length + 1 +
      (2 * (bitEncode S).length + 1 + (2 * (bitEncode L).length + 1 +
        (2 * (n₂ + 1).size + 1 + (2 * d.size + 1 + s.size)))) := by
    change (delimit (bitEncode C) ++ (delimit (bitEncode S) ++ (delimit (bitEncode L) ++
      (delimit (bitEncode (n₂ + 1)) ++ (delimit (bitEncode d) ++ bitEncode s))))).length = _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  rw [hlen]
  simp only [List.length_append, length_delimit] at h₁ h₂ hE₁ hE₂ ⊢
  set X := 2 * p₁.length + 1 + (2 * p₂.length + 1 + (2 * p₃.length + 1 + p₄.length)) with hX
  have hX₁ : n₁.size ≤ X := by omega
  have hX₂ : n₂.size ≤ X := by omega
  have hC' : C.length ≤ X := by omega
  have hS' : S.length ≤ 2 * X := by omega
  have hL' : L.length ≤ 2 * X := by omega
  have k₁ : C.length * (6 * n₂.size + 3) ≤ X * (6 * X + 3) :=
    Nat.mul_le_mul hC' (by omega)
  have k₂ : S.length * (6 * n₂.size + 3) ≤ 2 * X * (6 * X + 3) :=
    Nat.mul_le_mul hS' (by omega)
  have k₃ : L.length * (2 * n₁.size + 1) ≤ 2 * X * (2 * X + 1) :=
    Nat.mul_le_mul hL' (by omega)
  nlinarith

/-- **GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem graphHomomorphismIdentification_mem_NP :
    graphHomomorphismIdentificationDec ∈ Cslib.Complexity.NP := by
  classical
  -- The raw check, as a test on encoded pairs `(x, w)`, is polynomial-time. The transfer through
  -- `unframeBits` is adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hpoly : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 :=
    polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => by
      obtain ⟨x, w⟩ := q
      have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
      simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
        unframeBits_encode]
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, hpoly,
    fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => ?_⟩⟩
  · cases hd : bitDecode (α := GraphHomomorphismIdentificationInstance) x with
    | none => simp [graphHomomorphismIdentificationDec, hd] at hx
    | some i =>
      simp only [graphHomomorphismIdentificationDec, hd, decide_eq_true_eq] at hx
      obtain ⟨c, hc, hb⟩ := check_complete hx.1 hx.2
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_witness_le hd hb
      · change checkRaw x (bitEncode c) = true
        rw [checkRaw_eq hd (bitDecode_bitEncode c)]
        exact hc
  · change checkRaw x w = true at hw
    cases hd : bitDecode (α := GraphHomomorphismIdentificationInstance) x with
    | none => simp [checkRaw, hd] at hw
    | some i =>
      cases hc : bitDecode (α := Witness) w with
      | none => simp [checkRaw, hc] at hw
      | some c =>
        rw [checkRaw_eq hd hc] at hw
        simpa [graphHomomorphismIdentificationDec, hd] using check_sound hw

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification
