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
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP

The vertex counts `n₁` and `n₂` of an instance `(n₁, E₁, n₂, E₂)` are written in binary, so a
certificate of polynomial length cannot list an image for every vertex of `G`. Only the endpoints
of the edges need one: a map `f` makes `H` the quotient of `G` exactly when the two endpoints of
each edge of `G` go to the two endpoints of an edge of `H`, every edge of `H` arises in this way,
and every isolated vertex of `H` is the image of an isolated vertex of `G`. A certificate is a
list of numbers, read as the images of the endpoints of the edges of `E₁` in order. A vertex that
occurs several times gets the entry at its first occurrence, and a missing entry counts as `0`. The
check `Check` asks that

* the instance is well formed, and `n₁ = 0` or `n₂ ≠ 0`;
* the images of the two endpoints of each edge of `E₁` are the two endpoints of an edge of `E₂`;
* each edge of `E₂` arises in this way from an edge of `E₁`;
* `n₂` plus the number of distinct endpoints of `E₁` is at most `n₁` plus the number of distinct
  endpoints of `E₂`.

When the instance is well formed, the last condition says that `H` has no more isolated vertices
than `G`.

* `check_sound`, `check_complete`: an instance that passes the check with some list is well formed
  and has a map as above (the listed images on the endpoints of `G`, and isolated vertices of `G`
  covering the isolated vertices of `H`), and a well-formed instance with such a map passes the
  check with the list of the images of the endpoints of `G`.
* `polyCheck`: the check is a raw polynomial-time map (`PolyRaw`) of the decoded instance and
  certificate.
* `graphHomomorphismIdentification_mem_NP`: GRAPH HOMOMORPHISM (identification of nonadjacent
  vertices) belongs to NP, by `mem_NP_of_polyRaw`. For an instance whose encoding has `N` bits, the
  proof bounds the encoding of the list that `check_complete` gives by `N ^ 2` bits.
* `recs_colors`, `ok_map`, `sameEdgeRaw`, `sameEdgeRaw_eq`, `polySameEdgeRaw`: facts on the GRAPH
  COLORING check and on encoded pairs that `AchromaticNumberCographsMemNP.lean` uses.

The split into a check on decoded values, with its soundness and completeness, and a proof that it
is polynomial-time follows `ConjunctiveBooleanQueryMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring.Verification (ok recs single_iff pairOk_iff allPairs_iff recs_map)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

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

/-! ### Comparing encoded pairs -/

/-- Compare two unordered pairs of natural numbers. For each bit string, read its first frame
and the remaining bits with `decodeNat`; this comparison does not check decodability. -/
public def sameEdgeRaw (a b : List Bool) : Bool :=
  decide (s(decodeNat (firstFrame a), decodeNat (afterFrame a)) =
    s(decodeNat (firstFrame b), decodeNat (afterFrame b)))

/-- On decoded pairs, the raw comparison of pairs is the comparison of unordered pairs. -/
public theorem sameEdgeRaw_eq {a b : List Bool} {p e : ℕ × ℕ} (ha : bitDecode a = some p)
    (hb : bitDecode b = some e) : sameEdgeRaw a b = decide (s(p.1, p.2) = s(e.1, e.2)) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [sameEdgeRaw, Option.some.inj ha₁, Option.some.inj ha₂, Option.some.inj hb₁,
    Option.some.inj hb₂]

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

/-! ### The check on decoded instances -/

/-- The endpoints of the pairs of a list `E`, in order, with repetitions. -/
private def ends (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

/-- The image of the vertex `v` that the list `c` gives for the edge list `E`: the entry of `c` at
the first position of `v` among the endpoints of `E`, or `0` when there is none. -/
private def image (E : List (ℕ × ℕ)) (c : List ℕ) (v : ℕ) : ℕ := c.getD ((ends E).idxOf v) 0

/-- The list `E` contains `a` and `b` as a pair, in one of the two orders. -/
private def Joins (E : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

/-- The check of a list `c` against an instance `(n₁, E₁, n₂, E₂)`: the instance is well formed;
`n₁ = 0` or `n₂ ≠ 0`; `E₂` contains the images of the endpoints of every pair of `E₁` as a pair, in
one of the two orders; every pair of `E₂` consists of the images of the endpoints of a pair of
`E₁`, in one of the two orders; and `n₂` plus the number of distinct endpoints of `E₁` is at most
`n₁` plus the number of distinct endpoints of `E₂`. -/
private def Check (i : GraphHomomorphismIdentificationInstance) (c : List ℕ) : Prop :=
  WellFormed i ∧ (i.1 = 0 ∨ i.2.2.1 ≠ 0) ∧
    (∀ e ∈ i.2.1, Joins i.2.2.2 (image i.2.1 c e.1) (image i.2.1 c e.2)) ∧
    (∀ e ∈ i.2.2.2, ∃ a ∈ i.2.1, (image i.2.1 c a.1, image i.2.1 c a.2) = e ∨
      (image i.2.1 c a.2, image i.2.1 c a.1) = e) ∧
    i.2.2.1 + (ends i.2.1).dedup.length ≤ i.1 + (ends i.2.2.2).dedup.length

private instance instDecidableCheck (i : GraphHomomorphismIdentificationInstance) (c : List ℕ) :
    Decidable (Check i c) := by
  unfold Check WellFormed Joins
  infer_instance

/-! ### Soundness and completeness -/

/-- A natural number `v` is an endpoint of the list `E` exactly when `v` is an entry of some pair
of `E`. -/
private theorem mem_ends {E : List (ℕ × ℕ)} {v : ℕ} :
    v ∈ ends E ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := by
  simp [ends, eq_comm]

/-- If the entries of the pairs of `E` are below `n`, a number `v` below `n` is an endpoint of `E`
exactly when `E` contains `v` and some `w` below `n` as a pair, in one of the two orders. -/
private theorem mem_ends_iff {n : ℕ} {E : List (ℕ × ℕ)} (h : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    {v : Fin n} : v.1 ∈ ends E ↔ ∃ w : Fin n, Joins E v w := by
  rw [mem_ends]
  constructor
  · rintro ⟨e, he, hv | hv⟩
    exacts [⟨⟨e.2, (h e he).2⟩, .inl (hv ▸ he)⟩, ⟨⟨e.1, (h e he).1⟩, .inr (hv ▸ he)⟩]
  · rintro ⟨w, h | h⟩
    exacts [⟨_, h, .inl rfl⟩, ⟨_, h, .inr rfl⟩]

/-- If no pair of `E` has equal entries, the graph on `Fin n` with edge list `E` joins `u` and `v`
exactly when `E` contains them as a pair, in one of the two orders. -/
private theorem adj_iff {n : ℕ} {E : List (ℕ × ℕ)} (h : ∀ e ∈ E, e.1 ≠ e.2) {u v : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔ Joins E u v :=
  and_iff_right_of_imp fun h' he => h'.elim (h _ · (congrArg Fin.val he))
    (h _ · (congrArg Fin.val he).symm)

/-- If the entries of the pairs of `E` are below `n`, the numbers below `n` that are not endpoints
of `E`, together with the distinct endpoints of `E`, number `n`. -/
private theorem card_isolated {n : ℕ} {E : List (ℕ × ℕ)} (h : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    Fintype.card {v : Fin n // v.1 ∉ ends E} + (ends E).dedup.length = n := by
  have hlt : ∀ v ∈ (ends E).toFinset, v < n := fun v hv => by
    obtain ⟨e, he, rfl | rfl⟩ := mem_ends.1 (List.mem_toFinset.1 hv)
    exacts [(h e he).1, (h e he).2]
  have hc : Fintype.card {v : Fin n // v.1 ∈ ends E} = (ends E).dedup.length := by
    rw [← List.card_toFinset, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun v => ⟨v.1, List.mem_toFinset.2 v.2⟩,
      fun v => ⟨⟨v.1, hlt _ v.2⟩, List.mem_toFinset.1 v.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_subtype_compl, ← hc, Nat.sub_add_cancel (Fintype.card_subtype_le _),
    Fintype.card_fin]

/-- **Soundness.** An instance that passes the check with some list is well formed, and `H` arises
from `G` by identifying nonadjacent vertices. -/
private theorem check_sound {i : GraphHomomorphismIdentificationInstance} {c : List ℕ}
    (h : Check i c) : WellFormed i ∧ GraphHomomorphismIdentificationFeasible i := by
  obtain ⟨n₁, E₁, n₂, E₂⟩ := i
  obtain ⟨hw, hn, himg, hcov, hcard⟩ := h
  refine ⟨hw, ?_⟩
  obtain ⟨-, hE₁, -, hE₂⟩ := hw
  dsimp only at hn himg hcov hcard hE₁ hE₂
  have hlt₁ : ∀ e ∈ E₁, e.1 < n₁ ∧ e.2 < n₁ := fun e he => ⟨(hE₁ e he).1, (hE₁ e he).2.1⟩
  have hlt₂ : ∀ e ∈ E₂, e.1 < n₂ ∧ e.2 < n₂ := fun e he => ⟨(hE₂ e he).1, (hE₂ e he).2.1⟩
  have hG {u v : Fin n₁} : (GraphG (n₁, E₁, n₂, E₂)).Adj u v ↔ Joins E₁ u v :=
    adj_iff fun e he => (hE₁ e he).2.2.1
  have hH {x y : Fin n₂} : (GraphH (n₁, E₁, n₂, E₂)).Adj x y ↔ Joins E₂ x y :=
    adj_iff fun e he => (hE₂ e he).2.2.1
  -- The isolated vertices of `H` are matched with isolated vertices of `G`.
  obtain ⟨ψ⟩ : Nonempty ({y : Fin n₂ // y.1 ∉ ends E₂} ↪ {v : Fin n₁ // v.1 ∉ ends E₁}) :=
    Function.Embedding.nonempty_of_card_le (by
      have := card_isolated hlt₁
      have := card_isolated hlt₂
      omega)
  -- The map: the inverse of `ψ` on the matched vertices, and the images given by `c` elsewhere.
  let F : Fin n₁ → Fin n₂ := Function.extend (fun y => (ψ y).1) Subtype.val fun v =>
    ⟨image E₁ c v % n₂, Nat.mod_lt _ (by have := v.2; omega)⟩
  have hF : ∀ v : Fin n₁, v.1 ∈ ends E₁ → image E₁ c v < n₂ → (F v).1 = image E₁ c v :=
    fun v hv hlt => by
      have : ¬∃ y, (ψ y).1 = v := fun ⟨y, hy⟩ => (ψ y).2 (hy ▸ hv)
      simp only [F, Function.extend_apply' _ _ _ this, Nat.mod_eq_of_lt hlt]
  have hFE : ∀ u v : Fin n₁, (u.1, v.1) ∈ E₁ → (F u).1 = image E₁ c u ∧ (F v).1 = image E₁ c v :=
    fun u v he => by
      have h := (himg _ he).elim (hlt₂ _) fun h => (hlt₂ _ h).symm
      exact ⟨hF u (mem_ends.2 ⟨_, he, .inl rfl⟩) h.1, hF v (mem_ends.2 ⟨_, he, .inr rfl⟩) h.2⟩
  -- Edges of `G` go to edges of `H`, and every edge of `H` comes from one.
  have hom : ∀ u v, (GraphG (n₁, E₁, n₂, E₂)).Adj u v →
      (GraphH (n₁, E₁, n₂, E₂)).Adj (F u) (F v) := by
    have key : ∀ u v : Fin n₁, (u.1, v.1) ∈ E₁ → (GraphH (n₁, E₁, n₂, E₂)).Adj (F u) (F v) :=
      fun u v he => hH.2 (by rw [(hFE u v he).1, (hFE u v he).2]; exact himg _ he)
    exact fun u v h => (hG.1 h).elim (key u v) fun h => (key v u h).symm
  have cov : ∀ x y, (GraphH (n₁, E₁, n₂, E₂)).Adj x y →
      ∃ u v, (GraphG (n₁, E₁, n₂, E₂)).Adj u v ∧ F u = x ∧ F v = y := by
    have key : ∀ x y : Fin n₂, (x.1, y.1) ∈ E₂ →
        ∃ u v, (GraphG (n₁, E₁, n₂, E₂)).Adj u v ∧ F u = x ∧ F v = y := fun x y he => by
      obtain ⟨a, ha, hxy⟩ := hcov _ he
      let u : Fin n₁ := ⟨a.1, (hlt₁ a ha).1⟩
      let v : Fin n₁ := ⟨a.2, (hlt₁ a ha).2⟩
      have hF' := hFE u v ha
      have hadj := hG.2 (show Joins E₁ u v from .inl ha)
      rcases hxy with h | h <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      · exact ⟨u, v, hadj, Fin.ext (hF'.1.trans h₁), Fin.ext (hF'.2.trans h₂)⟩
      · exact ⟨v, u, hadj.symm, Fin.ext (hF'.2.trans h₁), Fin.ext (hF'.1.trans h₂)⟩
    exact fun x y h => (hH.1 h).elim (key x y) fun h =>
      let ⟨u, v, huv, hu, hv⟩ := key y x h; ⟨v, u, huv.symm, hv, hu⟩
  refine ⟨F, fun y => ?_, fun x u hu v hv _ h => (hom u v h).ne (hu.trans hv.symm), ?_⟩
  · by_cases hy : y.1 ∈ ends E₂
    · obtain ⟨z, hz⟩ := (mem_ends_iff hlt₂).1 hy
      obtain ⟨u, -, -, hu, -⟩ := cov y z (hH.2 hz)
      exact ⟨u, hu⟩
    · exact ⟨ψ ⟨y, hy⟩, (Subtype.val_injective.comp ψ.injective).extend_apply _ _ ⟨y, hy⟩⟩
  · ext x y
    rw [SimpleGraph.map_adj']
    refine ⟨?_, fun h => ⟨h.ne, cov x y h⟩⟩
    rintro ⟨-, u, v, huv, rfl, rfl⟩
    exact hom u v huv

/-- **Completeness.** A well-formed instance in which `H` arises from `G` by identifying
nonadjacent vertices passes the check with a list that has two entries for each pair of the edge
list of `G`, all below the number of vertices of `H`. -/
private theorem check_complete {i : GraphHomomorphismIdentificationInstance} (hw : WellFormed i)
    (hf : GraphHomomorphismIdentificationFeasible i) :
    ∃ c, Check i c ∧ c.length = 2 * i.2.1.length ∧ ∀ v ∈ c, v < i.2.2.1 := by
  obtain ⟨n₁, E₁, n₂, E₂⟩ := i
  obtain ⟨f, hsurj, hind, hmap⟩ := hf
  obtain ⟨-, hE₁, -, hE₂⟩ := id hw
  dsimp only at hE₁ hE₂ f hsurj hind hmap ⊢
  have hlt₁ : ∀ e ∈ E₁, e.1 < n₁ ∧ e.2 < n₁ := fun e he => ⟨(hE₁ e he).1, (hE₁ e he).2.1⟩
  have hlt₂ : ∀ e ∈ E₂, e.1 < n₂ ∧ e.2 < n₂ := fun e he => ⟨(hE₂ e he).1, (hE₂ e he).2.1⟩
  have hG {u v : Fin n₁} : (GraphG (n₁, E₁, n₂, E₂)).Adj u v ↔ Joins E₁ u v :=
    adj_iff fun e he => (hE₁ e he).2.2.1
  have hH {x y : Fin n₂} : (GraphH (n₁, E₁, n₂, E₂)).Adj x y ↔ Joins E₂ x y :=
    adj_iff fun e he => (hE₂ e he).2.2.1
  have himg : ∀ u v : Fin n₁, Joins E₁ u v → Joins E₂ (f u) (f v) := fun u v h => by
    have h := hG.2 h
    rw [← hH, ← hmap]
    exact SimpleGraph.map_adj_apply' h fun he => hind (f u) rfl he.symm h.ne h
  -- The list of the images of the endpoints of the edges of `G`, in order.
  let f' : ℕ → ℕ := fun v => if h : v < n₁ then f ⟨v, h⟩ else 0
  have hf' : ∀ v : Fin n₁, f' v = f v := fun v => by simp [f']
  have hc : ∀ u v : Fin n₁, (u.1, v.1) ∈ E₁ → image E₁ ((ends E₁).map f') u = f u ∧
      image E₁ ((ends E₁).map f') v = f v := by
    have key : ∀ v : Fin n₁, v.1 ∈ ends E₁ → image E₁ ((ends E₁).map f') v = f v := fun v hv => by
      simp [image, List.getD_eq_getElem?_getD, List.getElem?_idxOf hv, hf']
    exact fun u v h => ⟨key u (mem_ends.2 ⟨_, h, .inl rfl⟩), key v (mem_ends.2 ⟨_, h, .inr rfl⟩)⟩
  refine ⟨(ends E₁).map f', ⟨hw, ?_, fun e he => ?_, fun e he => ?_, ?_⟩, ?_, fun v hv => ?_⟩
  · exact (Nat.eq_zero_or_pos n₁).imp_right fun h => Nat.ne_zero_of_lt (f ⟨0, h⟩).2
  · obtain ⟨h₁, h₂⟩ := hc ⟨e.1, (hlt₁ e he).1⟩ ⟨e.2, (hlt₁ e he).2⟩ he
    exact h₁ ▸ h₂ ▸ himg _ _ (.inl he)
  · have h : (GraphH (n₁, E₁, n₂, E₂)).Adj ⟨e.1, (hlt₂ e he).1⟩ ⟨e.2, (hlt₂ e he).2⟩ :=
      hH.2 (.inl he)
    rw [← hmap] at h
    obtain ⟨-, u, v, huv, hu, hv⟩ := h
    rcases hG.1 huv with h | h
    · exact ⟨_, h, .inl (Prod.ext ((hc u v h).1.trans (congrArg Fin.val hu))
        ((hc u v h).2.trans (congrArg Fin.val hv)))⟩
    · exact ⟨_, h, .inr (Prod.ext ((hc v u h).2.trans (congrArg Fin.val hu))
        ((hc v u h).1.trans (congrArg Fin.val hv)))⟩
  · -- An isolated vertex of `H` has only isolated preimages.
    have h₁ := card_isolated hlt₁
    have h₂ := card_isolated hlt₂
    have h := Fintype.card_le_of_injective (α := {y : Fin n₂ // y.1 ∉ ends E₂})
      (β := {v : Fin n₁ // v.1 ∉ ends E₁}) (fun y => ⟨Function.surjInv hsurj y.1, fun h => y.2 <| by
        obtain ⟨w, hw⟩ := (mem_ends_iff hlt₁).1 h
        exact (mem_ends_iff hlt₂).2 ⟨f w, Function.surjInv_eq hsurj y.1 ▸ himg _ _ hw⟩⟩)
      fun y z h => Subtype.ext (Function.injective_surjInv hsurj (congrArg Subtype.val h))
    dsimp only
    omega
  · simp [ends, List.length_flatMap, Nat.mul_comm]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    obtain ⟨e, he, rfl | rfl⟩ := mem_ends.1 ha
    exacts [hf' ⟨e.1, (hlt₁ e he).1⟩ ▸ (f _).2, hf' ⟨e.2, (hlt₁ e he).2⟩ ▸ (f _).2]

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
/-- The test of the check, on pairs of an instance and a list, is raw polynomial-time. -/
private theorem polyCheck : PolyRaw fun q : GraphHomomorphismIdentificationInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, Joins, image, ends, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **GRAPH HOMOMORPHISM (identification of nonadjacent vertices) belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem graphHomomorphismIdentification_mem_NP :
    graphHomomorphismIdentificationDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := GraphHomomorphismIdentificationInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod cn ce)))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod dn de)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ GraphHomomorphismIdentificationFeasible i) (fun x => ?_)
    polyCheck (fun _ _ h => check_sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := GraphHomomorphismIdentificationInstance) x <;>
      simp [graphHomomorphismIdentificationDec, h]
  · obtain ⟨c, hc, hlen, hlt⟩ := check_complete h.1 h.2
    refine ⟨c, decide_eq_true hc, ?_⟩
    obtain ⟨n₁, E₁, n₂, E₂⟩ := i
    have hE := PolyRaw.length_le_encode_list E₁
    have hb := list_nat_encode_length_le c n₂.size fun v hv => Nat.size_le_size (hlt v hv).le
    dsimp only at hlen
    rw [Polynomial.eval_pow, Polynomial.eval_X, pow_two]
    refine hb.trans (Nat.mul_le_mul ?_ ?_) <;>
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode] <;> omega

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification
