/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# UNION OF CONJUNCTIVE QUERIES CONTAINMENT belongs to NP

A union `U₁` of conjunctive queries is contained in a union `U₂` exactly when every query `Q` of
`U₁` receives a homomorphism from some query `Q'` of `U₂`: a map of variables that sends the head
of `Q'` onto the head of `Q` and every body atom of `Q'` to a body atom of `Q`
(`unionContained_iff_hom`, from `unionContained_iff_uContained`,
`WithConstants.ucontained_iff`, `WithConstants.contained_ofCQ_iff` and `contained_iff_hom`).

A certificate lists, for each query `Q` of `U₁` in order, an index `j` into `U₂` and a list `H` of
pairs `(v, w)`. The check `check i T` asks that the instance is well formed (`wfCheck_iff`) and
that each item `(j, H)` names a query `Q'` of `U₂`, gives each variable at most one image, and
maps the head of `Q'` onto the head of `Q` and every body atom of `Q'` to a body atom of `Q` along
`H`. Variables are only compared, never enumerated.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose first
  union is contained in the second, and a well-formed yes-instance passes the certificate that
  lists, for each query of `U₁`, a query of `U₂` with a homomorphism and the image of every
  variable occurrence of that query; it has at most `12 (|x| + 1)³` bits on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `unionOfConjunctiveQueriesContainment_mem_NP`: UNION OF CONJUNCTIVE QUERIES CONTAINMENT belongs
  to NP.

## Implementation notes

The development follows the private one of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. `pairEqRaw`, `consistentRaw`,
`decodeNat_eq_of_decode`, `size_decodeNat_le` and `verify_of_decode_none_right` are copied from the
private declarations of the same names there. `verify` and its other decoding lemmas,
`polyCheckRaw` (whose `hPair` and `hCons` steps are copied), `polyVerify`, `mem_zip_map_self`,
`length_bitEncode_list_le` (from `length_encode_pairs_le`), `consistent` and its raw reading (from
`certificateOk`), `listed` and `listedRaw` (from the variable case of `termTakes` and
`termTakesRaw`), `mapsOnto` (from `argsTake`) and the proof of
`unionOfConjunctiveQueriesContainment_mem_NP` (from that of `conjunctiveBooleanQuery_mem_NP`) are
adapted from the declarations of the same role there.

`decodeNat_eq_of_decode`, `size_decodeNat_le`, `sum_size_le_of_decode`,
`length_bitEncode_list_le`, `mem_zip_map_self` and the reading of a consistent list of pairs
(`listed`, `consistent`, `valueOf`, `valueOf_eq`, `map_valueOf` and the raw `pairEqRaw`,
`listedRaw`, `consistentRaw` and `consistentRowRaw`) are glue that sibling membership proofs need
as well; it is kept private here so that maintainers can fold the copies into one shared lemma
later.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Databases.ConjunctiveQueries
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Containment by homomorphisms -/

/-- A union `U₁` is contained in a union `U₂` exactly when every query of `U₁` receives a
homomorphism from some query of `U₂`. -/
private theorem unionContained_iff_hom (U₁ U₂ : List CQ) :
    UnionContained U₁ U₂ ↔ ∀ Q ∈ U₁, ∃ Q' ∈ U₂, ∃ h, Hom Q' Q h := by
  rw [unionContained_iff_uContained, WithConstants.ucontained_iff, List.forall_mem_map]
  refine forall₂_congr fun Q _ => ⟨?_, ?_⟩
  · rintro ⟨_, hq', hc⟩
    obtain ⟨Q', hQ', rfl⟩ := List.mem_map.1 hq'
    exact ⟨Q', hQ', (contained_iff_hom Q Q').1 ((WithConstants.contained_ofCQ_iff Q Q').1 hc)⟩
  · rintro ⟨Q', hQ', hh⟩
    exact ⟨_, List.mem_map_of_mem hQ',
      (WithConstants.contained_ofCQ_iff Q Q').2 ((contained_iff_hom Q Q').2 hh)⟩

/-! ### The check on decoded instances -/

/-- A query of an instance: its head tuple and its body atoms `(relation, argument tuple)`. -/
private abbrev Disjunct := List ℕ × List (ℕ × List ℕ)

/-- The certificate: for each query of `U₁`, in order, an index `j` into `U₂` and a list of pairs
`(v, w)`, each sending the variable `v` of the `j`-th query of `U₂` to `w`. -/
private abbrev Certificate := List (ℕ × List (ℕ × ℕ))

-- Adapted from the variable case of the private `termTakes` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- The pair `(v, u)` is listed in `H`. -/
private def listed (H : List (ℕ × ℕ)) (v u : ℕ) : Bool :=
  H.any fun p => decide (p.1 = v) && decide (p.2 = u)

-- Adapted from the private `certificateOk` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- `H` gives each variable at most one image. -/
private def consistent (H : List (ℕ × ℕ)) : Bool :=
  H.all fun p => H.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

-- Adapted from the private `argsTake` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- `H` maps the tuple `vs` onto the tuple `us`, position by position. -/
private def mapsOnto (H : List (ℕ × ℕ)) (vs us : List ℕ) : Bool :=
  decide (vs.length = us.length) && (vs.zip us).all fun p => listed H p.1 p.2

/-- `H` maps the atom `b` to the atom `a`. -/
private def atomMaps (H : List (ℕ × ℕ)) (b a : ℕ × List ℕ) : Bool :=
  decide (a.1 = b.1) && mapsOnto H b.2 a.2

/-- A certificate item `t = (j, H)` for a query `q` of `U₁`: `j` indexes a query `q'` of `U₂`,
`H` gives each variable at most one image, and `H` maps the head of `q'` onto the head of `q`
and every body atom of `q'` to a body atom of `q`. -/
private def itemOk (u₂ : List Disjunct) (q : Disjunct) (t : ℕ × List (ℕ × ℕ)) : Bool :=
  decide (t.1 < u₂.length) && consistent t.2 && mapsOnto t.2 (u₂.getD t.1 ([], [])).1 q.1 &&
    (u₂.getD t.1 ([], [])).2.all fun b => q.2.any fun a => atomMaps t.2 b a

/-- Every query of `us` has a head of the length of the head of `q₀`. -/
private def headsLike (q₀ : Disjunct) (us : List Disjunct) : Bool :=
  us.all fun q => decide (q.1.length = q₀.1.length)

/-- The atom `a` and every atom of the queries of `us` with the same relation name have the same
arity. -/
private def arityWith (a : ℕ × List ℕ) (us : List Disjunct) : Bool :=
  us.all fun q => q.2.all fun b => !decide (a.1 = b.1) || decide (a.2.length = b.2.length)

/-- Every head variable of `q` occurs in an atom of `q`. -/
private def rangeOk (q : Disjunct) : Bool :=
  q.1.all fun v => q.2.any fun a => a.2.any fun e => decide (v = e)

/-- The well-formedness part of the check: some query `q₀` of `U₁` has a head whose length every
head shares, `U₂` has a query, atoms with the same relation name have the same arity, and every
head variable occurs in an atom of its query. -/
private def wfCheck (i : UnionOfConjunctiveQueriesContainmentInstance) : Bool :=
  i.1.any (fun q₀ => headsLike q₀ i.1 && headsLike q₀ i.2) && i.2.any (fun _ => true) &&
    i.1.all (fun q => q.2.all fun a => arityWith a i.1 && arityWith a i.2) &&
    i.2.all (fun q => q.2.all fun a => arityWith a i.1 && arityWith a i.2) &&
    i.1.all rangeOk && i.2.all rangeOk

/-- The certificate part of the check: one item per query of `U₁`. -/
private def certCheck (i : UnionOfConjunctiveQueriesContainmentInstance) (T : Certificate) :
    Bool :=
  decide (i.1.length = T.length) && (i.1.zip T).all fun p => itemOk i.2 p.1 p.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : UnionOfConjunctiveQueriesContainmentInstance) (T : Certificate) : Bool :=
  wfCheck i && certCheck i T

/-- The well-formedness part of the check is `WellFormed`. -/
private theorem wfCheck_iff (i : UnionOfConjunctiveQueriesContainmentInstance) :
    wfCheck i = true ↔ WellFormed i := by
  obtain ⟨u₁, u₂⟩ := i
  simp only [wfCheck, headsLike, arityWith, rangeOk, WellFormed, union₁, union₂, ← List.map_append,
    List.forall_mem_map, toCQ, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.mem_append, ne_eq, List.map_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨q₀, hq₀, h₁, h₂⟩, q₂, hq₂, -⟩, ha₁⟩, ha₂⟩, hr₁⟩, hr₂⟩
    refine ⟨List.ne_nil_of_mem hq₀, List.ne_nil_of_mem hq₂, ?_, ?_, ?_⟩
    · intro q hq q' hq'
      have e : ∀ r, r ∈ u₁ ∨ r ∈ u₂ → r.1.length = q₀.1.length := by
        rintro r (hr | hr)
        · exact h₁ r hr
        · exact h₂ r hr
      rw [e q hq, e q' hq']
    · intro q hq q' hq' a ha b hb hab
      have ha' : ∀ b ∈ q'.2, ¬a.1 = b.1 ∨ a.2.length = b.2.length := by
        rcases hq with hq | hq <;> rcases hq' with hq' | hq'
        · exact ((ha₁ q hq a ha).1 q' hq')
        · exact ((ha₁ q hq a ha).2 q' hq')
        · exact ((ha₂ q hq a ha).1 q' hq')
        · exact ((ha₂ q hq a ha).2 q' hq')
      rcases ha' b hb with h | h
      · exact absurd hab h
      · exact h
    · intro q hq v hv
      obtain ⟨a, ha, e, he, rfl⟩ : ∃ a ∈ q.2, ∃ e ∈ a.2, v = e := by
        rcases hq with hq | hq
        · exact hr₁ q hq v hv
        · exact hr₂ q hq v hv
      exact ⟨a, ha, he⟩
  · rintro ⟨h₁, h₂, hh, ha, hr⟩
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil u₁ h₁
    obtain ⟨q₂, hq₂⟩ := List.exists_mem_of_ne_nil u₂ h₂
    refine ⟨⟨⟨⟨⟨⟨q₀, hq₀, fun q hq => hh q (Or.inl hq) q₀ (Or.inl hq₀),
      fun q hq => hh q (Or.inr hq) q₀ (Or.inl hq₀)⟩, q₂, hq₂, trivial⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro q hq a hb
      refine ⟨fun q' hq' b hb' => ?_, fun q' hq' b hb' => ?_⟩ <;>
        · by_cases hab : a.1 = b.1
          · exact Or.inr (ha q (Or.inl hq) q' (by simp [hq']) a hb b hb' hab)
          · exact Or.inl hab
    · intro q hq a hb
      refine ⟨fun q' hq' b hb' => ?_, fun q' hq' b hb' => ?_⟩ <;>
        · by_cases hab : a.1 = b.1
          · exact Or.inr (ha q (Or.inr hq) q' (by simp [hq']) a hb b hb' hab)
          · exact Or.inl hab
    · intro q hq v hv
      obtain ⟨a, ha, hva⟩ := hr q (Or.inl hq) v hv
      exact ⟨a, ha, v, hva, rfl⟩
    · intro q hq v hv
      obtain ⟨a, ha, hva⟩ := hr q (Or.inr hq) v hv
      exact ⟨a, ha, v, hva, rfl⟩

/-- The image that `H` gives the variable `v`: the second entry of the first pair of `H` whose
first entry is `v`, and `0` when there is none. -/
private def valueOf (H : List (ℕ × ℕ)) (v : ℕ) : ℕ := (H.lookup v).getD 0

private theorem valueOf_eq {H : List (ℕ × ℕ)} (hc : consistent H = true) {v u : ℕ}
    (hl : listed H v u = true) : valueOf H v = u := by
  simp only [listed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨p, hp, rfl, rfl⟩ := hl
  simp only [consistent, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hc
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (List.lookup_isSome_iff.2 ⟨p, hp, by simp⟩ : (H.lookup p.1).isSome = true)
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hb
  have hm : (p.1, b) ∈ H := by
    rw [e]
    simp
  simp only [valueOf, hb, Option.getD_some]
  rcases hc (p.1, b) hm p hp with h | h
  · exact absurd rfl h
  · exact h

/-- A consistent `H` that maps `vs` onto `us` sends each entry of `vs` to the entry of `us` at the
same position. -/
private theorem map_valueOf {H : List (ℕ × ℕ)} (hc : consistent H = true) {vs us : List ℕ}
    (h : mapsOnto H vs us = true) : vs.map (valueOf H) = us := by
  simp only [mapsOnto, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h₂ : List.Forall₂ (fun v u => valueOf H v = u) vs us :=
    List.forall₂_iff_zip.2 ⟨h.1, fun hp => valueOf_eq hc (h.2 _ hp)⟩
  have h₃ := (List.forall₂_map_left_iff (R := fun x y : ℕ => x = y) (f := valueOf H)).2 h₂
  rwa [List.forall₂_eq_eq_eq] at h₃

/-- **Soundness of an item.** A passing item for `q` names a query of `U₂` with a homomorphism
to `q`. -/
private theorem itemOk_sound {u₂ : List Disjunct} {q : Disjunct} {t : ℕ × List (ℕ × ℕ)}
    (h : itemOk u₂ q t = true) : ∃ q' ∈ u₂, ∃ g, Hom (toCQ q') (toCQ q) g := by
  simp only [itemOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    at h
  obtain ⟨⟨⟨hj, hc⟩, hhead⟩, hbody⟩ := h
  refine ⟨u₂.getD t.1 ([], []), ?_, valueOf t.2, map_valueOf hc hhead, fun b hb => ?_⟩
  · rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  · obtain ⟨a, ha, hab⟩ := hbody b hb
    simp only [atomMaps, Bool.and_eq_true, decide_eq_true_eq] at hab
    have e : (b.1, b.2.map (valueOf t.2)) = a := by
      rw [map_valueOf hc hab.2, ← hab.1]
    rw [e]
    exact ha

/-- **Soundness of the certificate part.** A passing certificate gives each query of `U₁` a
query of `U₂` with a homomorphism to it. -/
private theorem certCheck_sound {i : UnionOfConjunctiveQueriesContainmentInstance}
    {T : Certificate} (h : certCheck i T = true) :
    ∀ q ∈ i.1, ∃ q' ∈ i.2, ∃ g, Hom (toCQ q') (toCQ q) g := by
  simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  have hkT : k < T.length := h.1 ▸ hk
  have hmem : (i.1[k], T[k]) ∈ i.1.zip T := by
    have := List.getElem_mem (l := i.1.zip T) (n := k) (by simp [hk, hkT])
    simpa [List.getElem_zip] using this
  exact itemOk_sound (h.2 _ hmem)

-- Adapted from the private `mem_zip_map_self` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- An entry `p` of `l.zip (l.map f)` is `(a, f a)` for an entry `a` of `l`. -/
private theorem mem_zip_map_self {α β : Type} {f : α → β} {l : List α} {p : α × β}
    (hp : p ∈ l.zip (l.map f)) : p.1 ∈ l ∧ p.2 = f p.1 := by
  have hF : List.Forall₂ (fun a b => b = f a) l (l.map f) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl)
  exact ⟨(List.of_mem_zip hp).1, (List.forall₂_iff_zip.1 hF).2 hp⟩

/-- The variable occurrences of a query: its head, then the arguments of its atoms. -/
private def occ (q : Disjunct) : List ℕ := q.1 ++ q.2.flatMap Prod.snd

/-- The pairs `(v, g v)` for the variable occurrences `v` of `q'`. -/
private def pairsOf (q' : Disjunct) (g : ℕ → ℕ) : List (ℕ × ℕ) :=
  (occ q').map fun v => (v, g v)

private theorem consistent_pairsOf (q' : Disjunct) (g : ℕ → ℕ) :
    consistent (pairsOf q' g) = true := by
  simp only [consistent, pairsOf, List.all_eq_true, List.mem_map, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩
  by_cases h : v = w
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simpa using h)

private theorem listed_pairsOf {q' : Disjunct} {g : ℕ → ℕ} {v : ℕ} (hv : v ∈ occ q') :
    listed (pairsOf q' g) v (g v) = true := by
  simp only [listed, pairsOf, List.any_eq_true, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨(v, g v), ⟨v, hv, rfl⟩, rfl, rfl⟩

private theorem mapsOnto_map {H : List (ℕ × ℕ)} {g : ℕ → ℕ} {vs : List ℕ}
    (h : ∀ v ∈ vs, listed H v (g v) = true) : mapsOnto H vs (vs.map g) = true := by
  simp only [mapsOnto, List.length_map, decide_true, Bool.true_and, List.all_eq_true]
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := mem_zip_map_self hp
  rw [hp₂]
  exact h _ hp₁

/-- **Completeness of an item.** A homomorphism `g` from the `j`-th query of `U₂` to `q` gives a
passing item. -/
private theorem itemOk_of_hom {u₂ : List Disjunct} {q : Disjunct} {j : ℕ} (hj : j < u₂.length)
    {g : ℕ → ℕ} (hg : Hom (toCQ (u₂.getD j ([], []))) (toCQ q) g) :
    itemOk u₂ q (j, pairsOf (u₂.getD j ([], [])) g) = true := by
  obtain ⟨hhead, hbody⟩ := hg
  simp only [toCQ] at hhead hbody
  simp only [itemOk, hj, decide_true, Bool.true_and, consistent_pairsOf, List.all_eq_true,
    List.any_eq_true, Bool.and_eq_true]
  refine ⟨?_, fun b hb => ⟨(b.1, b.2.map g), hbody b hb, ?_⟩⟩
  · rw [← hhead]
    exact mapsOnto_map fun v hv => listed_pairsOf (List.mem_append_left _ hv)
  · simp only [atomMaps, decide_true, Bool.true_and]
    exact mapsOnto_map fun v hv =>
      listed_pairsOf (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, hv⟩))

open Classical in
/-- The certificate item of a query `q` of `U₁`: the index of a query of `U₂` with a homomorphism
`g` to `q`, and the pairs `(v, g v)` for the variable occurrences `v` of that query; `(0, [])`
when there is none. -/
private noncomputable def itemOf (u₂ : List Disjunct) (q : Disjunct) : ℕ × List (ℕ × ℕ) :=
  if h : ∃ j g, j < u₂.length ∧ Hom (toCQ (u₂.getD j ([], []))) (toCQ q) g then
    (h.choose, pairsOf (u₂.getD h.choose ([], [])) h.choose_spec.choose)
  else (0, [])

/-- The certificate of an instance: the items of the queries of `U₁`. -/
private noncomputable def certificateOf (i : UnionOfConjunctiveQueriesContainmentInstance) :
    Certificate :=
  i.1.map (itemOf i.2)

private theorem itemOk_itemOf {u₂ : List Disjunct} {q : Disjunct}
    (h : ∃ j g, j < u₂.length ∧ Hom (toCQ (u₂.getD j ([], []))) (toCQ q) g) :
    itemOk u₂ q (itemOf u₂ q) = true := by
  simp only [itemOf, h, ↓reduceDIte]
  exact itemOk_of_hom h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2

/-- **Completeness of the certificate part.** -/
private theorem certCheck_complete {i : UnionOfConjunctiveQueriesContainmentInstance}
    (h : ∀ q ∈ i.1, ∃ q' ∈ i.2, ∃ g, Hom (toCQ q') (toCQ q) g) :
    certCheck i (certificateOf i) = true := by
  simp only [certCheck, certificateOf, List.length_map, decide_true, Bool.true_and,
    List.all_eq_true]
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := mem_zip_map_self hp
  rw [hp₂]
  obtain ⟨q', hq', g, hg⟩ := h _ hp₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq'
  exact itemOk_itemOf ⟨j, g, hj, by rwa [List.getD_eq_getElem _ _ hj]⟩

/-- **Soundness.** A passing certificate gives a well-formed instance whose first union is
contained in the second. -/
private theorem check_sound {i : UnionOfConjunctiveQueriesContainmentInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ UnionOfConjunctiveQueriesContainmentFeasible i := by
  simp only [check, Bool.and_eq_true] at h
  refine ⟨(wfCheck_iff i).1 h.1, (unionContained_iff_hom _ _).2 fun Q hQ => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hQ
  obtain ⟨q', hq', g, hg⟩ := certCheck_sound h.2 q hq
  exact ⟨toCQ q', List.mem_map_of_mem hq', g, hg⟩

/-- **Completeness.** A well-formed instance whose first union is contained in the second passes
the certificate `certificateOf i`. -/
private theorem check_complete {i : UnionOfConjunctiveQueriesContainmentInstance}
    (hw : WellFormed i) (hf : UnionOfConjunctiveQueriesContainmentFeasible i) :
    check i (certificateOf i) = true := by
  simp only [check, Bool.and_eq_true]
  refine ⟨(wfCheck_iff i).2 hw, certCheck_complete fun q hq => ?_⟩
  obtain ⟨Q', hQ', g, hg⟩ :=
    (unionContained_iff_hom _ _).1 hf (toCQ q) (List.mem_map_of_mem hq)
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hQ'
  exact ⟨q', hq', g, hg⟩

/-! ### The check on raw bit strings -/

/-- The lockstep predicate that always holds. -/
private def always (_ _ _ : List Bool) : Bool := true

/-- The predicate on one frame that always holds. -/
private def anyFrame (_ _ : List Bool) : Bool := true

/-- The head of the query `q` has as many entries as the tuple `H`, read on `delimit H ++ q`. -/
private def headLenRaw (H q : List Bool) : Bool :=
  all2 always [] (firstFrame q) H

/-- Every query of both unions of the instance `x` has a head of the length of the head of the
query `q₀`, read on `delimit x ++ q₀`. -/
private def headsLikeRaw (x q₀ : List Bool) : Bool :=
  allF headLenRaw (firstFrame q₀) (firstFrame x) && allF headLenRaw (firstFrame q₀) (afterFrame x)

/-- Atoms `a` and `b` with the same relation name have the same arity, read on
`delimit a ++ b`. -/
private def arityRaw (a b : List Bool) : Bool :=
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    all2 always [] (afterFrame a) (afterFrame b)

/-- The atom `a` against every atom of the query `q`, read on `delimit a ++ q`. -/
private def arityQueryRaw (a q : List Bool) : Bool :=
  allF arityRaw a (afterFrame q)

/-- The atom `a` against every atom of every query of the instance `x`, read on
`delimit x ++ a`. -/
private def arityAllRaw (x a : List Bool) : Bool :=
  allF arityQueryRaw a (firstFrame x) && allF arityQueryRaw a (afterFrame x)

/-- Every atom of the query `q` against the instance `x`, read on `delimit x ++ q`. -/
private def arityOfRaw (x q : List Bool) : Bool :=
  allF arityAllRaw x (afterFrame q)

/-- Two binary naturals are equal, read on `delimit v ++ e`. -/
private def natEqRaw (v e : List Bool) : Bool :=
  decide (decodeNat v = decodeNat e)

/-- The variable `v` occurs in the atom `a`, read on `delimit v ++ a`. -/
private def occursRaw (v a : List Bool) : Bool :=
  anyF natEqRaw v (afterFrame a)

/-- The variable `v` occurs in some atom of the body `B`, read on `delimit B ++ v`. -/
private def rangeVarRaw (B v : List Bool) : Bool :=
  anyF occursRaw v B

/-- Every head variable of the query `q` occurs in its body, read on `delimit c ++ q`. -/
private def rangeRaw (_ q : List Bool) : Bool :=
  allF rangeVarRaw (afterFrame q) (firstFrame q)

-- Copied from the private `pairEqRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- A certificate pair `p` equal to the pair `k`, read on `delimit k ++ p`. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

-- Adapted from the variable case of the private `termTakesRaw` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
/-- The pair `(v, u)` is listed in `H`, read on `delimit H ++ delimit v ++ u`. -/
private def listedRaw (H v u : List Bool) : Bool :=
  anyF pairEqRaw (delimit v ++ u) H

-- Copied from the private `consistentRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- Two certificate pairs `p` and `q` that agree when their variables agree, read on
`delimit p ++ q`. -/
private def consistentRaw (p q : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

-- Adapted from the consistency loop of the private `checkRaw` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
/-- The pair `p` against every pair of `H`, read on `delimit H ++ p`. -/
private def consistentRowRaw (H p : List Bool) : Bool :=
  allF consistentRaw p H

/-- The atom `b`, sent along `H`, is the atom `a`, read on `delimit (delimit H ++ b) ++ a`. -/
private def atomMapsRaw (c a : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame (afterFrame c))) &&
    all2 listedRaw (firstFrame c) (afterFrame (afterFrame c)) (afterFrame a)

/-- The atom `b`, sent along `H`, is an atom of the body `A`, read on
`delimit (delimit H ++ A) ++ b`. -/
private def bodyAtomRaw (c b : List Bool) : Bool :=
  anyF atomMapsRaw (delimit (firstFrame c) ++ b) (afterFrame c)

/-- A certificate item `t` for the query `q` of `U₁`, read on `delimit U₂ ++ delimit q ++ t`. -/
private def itemRaw (U q t : List Bool) : Bool :=
  frameLt (firstFrame t) U && allF consistentRowRaw (afterFrame t) (afterFrame t) &&
    all2 listedRaw (afterFrame t) (firstFrame (frameAt (firstFrame t) U)) (firstFrame q) &&
    allF bodyAtomRaw (delimit (afterFrame t) ++ afterFrame q)
      (afterFrame (frameAt (firstFrame t) U))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  anyF headsLikeRaw x (firstFrame x) && anyF anyFrame [] (afterFrame x) &&
    allF arityOfRaw x (firstFrame x) && allF arityOfRaw x (afterFrame x) &&
    allF rangeRaw [] (firstFrame x) && allF rangeRaw [] (afterFrame x) &&
    all2 itemRaw (afterFrame x) (firstFrame x) w

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := UnionOfConjunctiveQueriesContainmentInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- Copied from the private `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem headLenRaw_eq {H q : List Bool} {h₀ : List ℕ} {d : Disjunct}
    (hH : bitDecode H = some h₀) (hq : bitDecode q = some d) :
    headLenRaw H q = decide (d.1.length = h₀.length) := by
  obtain ⟨dh, db⟩ := d
  obtain ⟨hd, -⟩ := decode_pair_fields hq
  simp [headLenRaw, all2_decode (P := always) (c := []) (Q := fun _ _ => true) hd hH
    fun _ _ _ _ _ _ => rfl]

private theorem headsLikeRaw_eq {x q₀ : List Bool} {u₁ u₂ : List Disjunct} {d₀ : Disjunct}
    (hx : bitDecode x = some (u₁, u₂)) (hq₀ : bitDecode q₀ = some d₀) :
    headsLikeRaw x q₀ = (headsLike d₀ u₁ && headsLike d₀ u₂) := by
  obtain ⟨dh, db⟩ := d₀
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
  obtain ⟨hh, -⟩ := decode_pair_fields hq₀
  simp only [headsLikeRaw, headsLike]
  rw [allF_decode h₁ fun _ _ hq => headLenRaw_eq hh hq,
    allF_decode h₂ fun _ _ hq => headLenRaw_eq hh hq]

private theorem arityRaw_eq {a b : List Bool} {e f : ℕ × List ℕ} (ha : bitDecode a = some e)
    (hb : bitDecode b = some f) :
    arityRaw a b = (!decide (e.1 = f.1) || decide (e.2.length = f.2.length)) := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  have h : ((e₂.zip f₂).all fun _ => true) = true := List.all_eq_true.2 fun _ _ => rfl
  simp only [arityRaw, decodeNat_eq_of_decode ha₁, decodeNat_eq_of_decode hb₁,
    all2_decode (P := always) (c := []) (Q := fun _ _ => true) ha₂ hb₂
      fun _ _ _ _ _ _ => rfl, h, Bool.and_true]

private theorem arityQueryRaw_eq {a q : List Bool} {e : ℕ × List ℕ} {d : Disjunct}
    (ha : bitDecode a = some e) (hq : bitDecode q = some d) :
    arityQueryRaw a q =
      d.2.all fun b => !decide (e.1 = b.1) || decide (e.2.length = b.2.length) := by
  obtain ⟨dh, db⟩ := d
  obtain ⟨-, hB⟩ := decode_pair_fields hq
  exact allF_decode hB fun _ _ hb => arityRaw_eq ha hb

private theorem arityAllRaw_eq {x a : List Bool} {u₁ u₂ : List Disjunct} {e : ℕ × List ℕ}
    (hx : bitDecode x = some (u₁, u₂)) (ha : bitDecode a = some e) :
    arityAllRaw x a = (arityWith e u₁ && arityWith e u₂) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
  simp only [arityAllRaw, arityWith]
  rw [allF_decode h₁ fun _ _ hq => arityQueryRaw_eq ha hq,
    allF_decode h₂ fun _ _ hq => arityQueryRaw_eq ha hq]

private theorem arityOfRaw_eq {x q : List Bool} {u₁ u₂ : List Disjunct} {d : Disjunct}
    (hx : bitDecode x = some (u₁, u₂)) (hq : bitDecode q = some d) :
    arityOfRaw x q = d.2.all fun a => arityWith a u₁ && arityWith a u₂ := by
  obtain ⟨dh, db⟩ := d
  obtain ⟨-, hB⟩ := decode_pair_fields hq
  exact allF_decode hB fun _ _ ha => arityAllRaw_eq hx ha

private theorem occursRaw_eq {v a : List Bool} {n : ℕ} {e : ℕ × List ℕ}
    (hv : bitDecode v = some n) (ha : bitDecode a = some e) :
    occursRaw v a = e.2.any fun m => decide (n = m) := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨-, hA⟩ := decode_pair_fields ha
  exact anyF_decode hA fun _ _ hm => by
    simp only [natEqRaw, decodeNat_eq_of_decode hv, decodeNat_eq_of_decode hm]

private theorem rangeVarRaw_eq {B v : List Bool} {bs : List (ℕ × List ℕ)} {n : ℕ}
    (hB : bitDecode B = some bs) (hv : bitDecode v = some n) :
    rangeVarRaw B v = bs.any fun a => a.2.any fun m => decide (n = m) :=
  anyF_decode hB fun _ _ ha => occursRaw_eq hv ha

private theorem rangeRaw_eq (c : List Bool) {q : List Bool} {d : Disjunct}
    (hq : bitDecode q = some d) : rangeRaw c q = rangeOk d := by
  obtain ⟨dh, db⟩ := d
  obtain ⟨hH, hB⟩ := decode_pair_fields hq
  exact allF_decode hH fun _ _ hv => rangeVarRaw_eq hB hv

private theorem listedRaw_eq {Hw v u : List Bool} {H : List (ℕ × ℕ)} {n m : ℕ}
    (hH : bitDecode Hw = some H) (hv : bitDecode v = some n) (hu : bitDecode u = some m) :
    listedRaw Hw v u = listed H n m := by
  refine anyF_decode hH fun _ r hp => ?_
  obtain ⟨r₁, r₂⟩ := r
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hp₁,
    decodeNat_eq_of_decode hp₂, decodeNat_eq_of_decode hv, decodeNat_eq_of_decode hu]

private theorem consistentRowRaw_eq {Hw p : List Bool} {H : List (ℕ × ℕ)} {r : ℕ × ℕ}
    (hH : bitDecode Hw = some H) (hp : bitDecode p = some r) :
    consistentRowRaw Hw p = H.all fun s => !decide (r.1 = s.1) || decide (r.2 = s.2) := by
  obtain ⟨r₁, r₂⟩ := r
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  refine allF_decode hH fun _ s hq => ?_
  obtain ⟨s₁, s₂⟩ := s
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [consistentRaw, decodeNat_eq_of_decode hp₁, decodeNat_eq_of_decode hp₂,
    decodeNat_eq_of_decode hq₁, decodeNat_eq_of_decode hq₂]

private theorem atomMapsRaw_eq {Hw b a : List Bool} {H : List (ℕ × ℕ)} {f e : ℕ × List ℕ}
    (hH : bitDecode Hw = some H) (hb : bitDecode b = some f) (ha : bitDecode a = some e) :
    atomMapsRaw (delimit Hw ++ b) a = atomMaps H f e := by
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  simp only [atomMapsRaw, atomMaps, mapsOnto, firstFrame_delimit, afterFrame_delimit,
    decodeNat_eq_of_decode hb₁, decodeNat_eq_of_decode ha₁]
  rw [all2_decode hb₂ ha₂ fun _ _ _ _ hv hu => listedRaw_eq hH hv hu]

private theorem bodyAtomRaw_eq {Hw A b : List Bool} {H : List (ℕ × ℕ)}
    {bs : List (ℕ × List ℕ)} {f : ℕ × List ℕ} (hH : bitDecode Hw = some H)
    (hA : bitDecode A = some bs) (hb : bitDecode b = some f) :
    bodyAtomRaw (delimit Hw ++ A) b = bs.any fun e => atomMaps H f e := by
  simp only [bodyAtomRaw, firstFrame_delimit, afterFrame_delimit]
  exact anyF_decode hA fun _ _ ha => atomMapsRaw_eq hH hb ha

private theorem itemRaw_eq {U q t : List Bool} {u₂ : List Disjunct} {d : Disjunct}
    {c : ℕ × List (ℕ × ℕ)} (hU : bitDecode U = some u₂) (hq : bitDecode q = some d)
    (ht : bitDecode t = some c) : itemRaw U q t = itemOk u₂ d c := by
  obtain ⟨dh, db⟩ := d
  obtain ⟨j, H⟩ := c
  obtain ⟨hh, hB⟩ := decode_pair_fields hq
  obtain ⟨hj, hH⟩ := decode_pair_fields ht
  have ej := decodeNat_eq_of_decode hj
  subst ej
  simp only [itemRaw, itemOk, frameLt_decode hU]
  by_cases hlt : decodeNat (firstFrame t) < u₂.length
  · have hr := frameAt_decode hU hlt
    rw [List.getD_eq_getElem _ _ hlt]
    generalize u₂[decodeNat (firstFrame t)] = d' at hr ⊢
    obtain ⟨dh', db'⟩ := d'
    obtain ⟨hh', hB'⟩ := decode_pair_fields hr
    rw [allF_decode hH fun _ _ hp => consistentRowRaw_eq hH hp,
      all2_decode hh' hh fun _ _ _ _ hv hu => listedRaw_eq hH hv hu,
      allF_decode hB' fun _ _ hb => bodyAtomRaw_eq hH hB hb]
    simp only [consistent, mapsOnto]
  · simp [hlt]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : UnionOfConjunctiveQueriesContainmentInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨u₁, u₂⟩ := i
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
  simp only [checkRaw, check, wfCheck, certCheck]
  rw [anyF_decode h₁ fun _ _ hq => headsLikeRaw_eq hx hq,
    anyF_decode (Q := fun _ => true) h₂ fun _ _ _ => rfl,
    allF_decode h₁ fun _ _ hq => arityOfRaw_eq hx hq,
    allF_decode h₂ fun _ _ hq => arityOfRaw_eq hx hq,
    allF_decode h₁ fun _ _ hq => rangeRaw_eq [] hq,
    allF_decode h₂ fun _ _ hq => rangeRaw_eq [] hq,
    all2_decode h₁ hw fun _ _ _ _ hq ht => itemRaw_eq h₂ hq ht]

-- Adapted, with `verify_of_decode_none_left` below, from the private lemmas of the same names in
-- `ConjunctiveBooleanQueryMemNP.lean`; `verify_of_decode_none_right` is copied from there.
private theorem verify_of_decode {x w : List Bool}
    {i : UnionOfConjunctiveQueriesContainmentInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := UnionOfConjunctiveQueriesContainmentInstance) x = none)
    (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- Adapted from the private `polyCheckRaw` of `ConjunctiveBooleanQueryMemNP.lean`, whose `hPair` and
-- `hCons` steps are copied.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hT : IsPolyTime fun _ : List Bool => true :=
    polyHead (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  have hNil : IsPolyTime fun _ : List Bool => ([] : List Bool) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hAlways : IsPolyTime fun s => always (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := hT
  have hHeadLen : IsPolyTime fun s => headLenRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hAlways hNil (hA.comp hF) hF
  have hHeads : IsPolyTime fun s => headsLikeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAllF hHeadLen (hA.comp hF) (hF.comp hF))
      (polyAllF hHeadLen (hA.comp hF) (hF.comp hA))
  have hAny : IsPolyTime fun s => anyFrame (firstFrame s) (afterFrame s) := hT
  have hArity : IsPolyTime fun s => arityRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (polyAll2 hAlways hNil (hF.comp hA) (hA.comp hA))
  have hArityQ : IsPolyTime fun s => arityQueryRaw (firstFrame s) (afterFrame s) :=
    polyAllF hArity hF (hA.comp hA)
  have hArityAll : IsPolyTime fun s => arityAllRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAllF hArityQ hA (hF.comp hF)) (polyAllF hArityQ hA (hF.comp hA))
  have hArityOf : IsPolyTime fun s => arityOfRaw (firstFrame s) (afterFrame s) :=
    polyAllF hArityAll hF (hA.comp hA)
  have hNatEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hF hA
  have hOccurs : IsPolyTime fun s => occursRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hNatEq hF (hA.comp hA)
  have hRangeVar : IsPolyTime fun s => rangeVarRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hOccurs hA hF
  have hRange : IsPolyTime fun s => rangeRaw (firstFrame s) (afterFrame s) :=
    polyAllF hRangeVar (hA.comp hA) (hA.comp hF)
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hListed : IsPolyTime fun s => listedRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF hPair (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hCons : IsPolyTime fun s => consistentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (polyNatEq (hF.comp hA) (hA.comp hA))
  have hRow : IsPolyTime fun s => consistentRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hCons hA hF
  have hAtomMaps : IsPolyTime fun s => atomMapsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) ((hF.comp hA).comp hF))
      (polyAll2 hListed (hF.comp hF) ((hF.comp hA).comp hA) (hA.comp hA))
  have hBodyAtom : IsPolyTime fun s => bodyAtomRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hAtomMaps (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hU := hF
  have hQ := hA.comp hF
  have hTt := hA.comp hA
  have hJ := hTt.comp hF
  have hHs := hTt.comp hA
  have hQ' := polyFrameAt hJ hU
  have hItem : IsPolyTime fun s => itemRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt hJ hU)
      (polyAllF hRow hHs hHs)) (polyAll2 hListed hHs (hQ'.comp hF) (hQ.comp hF)))
      (polyAllF hBodyAtom (polyPack hHs (hQ.comp hA)) (hQ'.comp hA))
  have hU₁ := hX.comp hF
  have hU₂ := hX.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAnyF hHeads hX hU₁) (polyAnyF hAny hNil hU₂))
    (polyAllF hArityOf hX hU₁)) (polyAllF hArityOf hX hU₂)) (polyAllF hRange hNil hU₁))
    (polyAllF hRange hNil hU₂)) (polyAll2 hItem hU₂ hU₁ hW)

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier is polynomial-time.** -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hd : PolyDecodable Disjunct :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_nat)))
  have hinst : PolyDecodable UnionOfConjunctiveQueriesContainmentInstance :=
    polyDecodable_prod (polyDecodable_list hd) (polyDecodable_list hd)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- Copied from the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- On a decoded list of binary naturals, the sizes less one sum to at most the length of the
encoding. -/
private theorem sum_size_le_of_decode {L : List Bool} {ns : List ℕ}
    (h : bitDecode L = some ns) : (ns.map fun v => v.size - 1).sum ≤ L.length :=
  sum_le_of_decode _ (fun b v hb => by
    have := size_decodeNat_le b
    rw [decodeNat_eq_of_decode hb] at this
    omega) h

/-- The sizes less one of the variable occurrences of a query, summed. -/
private def sizeSum (q : Disjunct) : ℕ := ((occ q).map fun v => v.size - 1).sum

private theorem sizeSum_le_of_decode {b : List Bool} {q : Disjunct} (h : bitDecode b = some q) :
    sizeSum q ≤ b.length := by
  obtain ⟨hd, B⟩ := q
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have h₁ := sum_size_le_of_decode hp
  have e : ∀ B : List (ℕ × List ℕ), ((B.flatMap Prod.snd).map fun v => v.size - 1).sum =
      (B.map fun a => (a.2.map fun v => v.size - 1).sum).sum := by
    intro B
    induction B with
    | nil => rfl
    | cons a B ih => simp [List.flatMap_cons, ih]
  have h₂ : ((B.flatMap Prod.snd).map fun v => v.size - 1).sum ≤ r.length := by
    rw [e B]
    refine sum_le_of_decode (fun a : ℕ × List ℕ => (a.2.map fun v => v.size - 1).sum)
      (fun ab a hab => ?_) hr
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨-, ha₂⟩ := decode_pair_fields hab
    exact (sum_size_le_of_decode ha₂).trans (length_afterFrame_le ab)
  simp only [sizeSum, occ, List.map_append, List.sum_append, List.length_append, length_delimit]
  omega

private theorem occ_length_le_of_decode {b : List Bool} {q : Disjunct}
    (h : bitDecode b = some q) : (occ q).length ≤ b.length := by
  obtain ⟨hd, B⟩ := q
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have h₁ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp
  have h₂ : (B.flatMap Prod.snd).length ≤ r.length := by
    rw [List.length_flatMap]
    refine sum_le_of_decode (fun a : ℕ × List ℕ => a.2.length) (fun ab a hab => ?_) hr
    obtain ⟨a₁, a₂⟩ := a
    exact Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hab
  simp only [occ, List.length_append, length_delimit]
  omega

/-- On an encoding `x` of an instance, both unions have at most `|x|` queries, every variable
occurrence has at most `|x| + 1` bits, and every query of `U₂` has at most `|x|` variable
occurrences. -/
private theorem instance_bounds {x : List Bool}
    {i : UnionOfConjunctiveQueriesContainmentInstance} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.length ≤ x.length ∧
      (∀ q ∈ i.1 ++ i.2, ∀ v ∈ occ q, v.size ≤ x.length + 1) ∧
      ∀ q ∈ i.2, (occ q).length ≤ x.length := by
  obtain ⟨u₁, u₂⟩ := i
  obtain ⟨U₁, U₂, rfl, h₁, h₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hs₁ := sum_le_of_decode sizeSum (fun _ _ hb => sizeSum_le_of_decode hb) h₁
  have hs₂ := sum_le_of_decode sizeSum (fun _ _ hb => sizeSum_le_of_decode hb) h₂
  have hc₂ := sum_le_of_decode (fun q => (occ q).length)
    (fun _ _ hb => occ_length_le_of_decode hb) h₂
  have hl₁ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h₁
  have hl₂ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h₂
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, fun q hq v hv => ?_, fun q hq => ?_⟩
  · have hv' : v.size - 1 ≤ sizeSum q :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun v => v.size - 1) hv)
    rcases List.mem_append.1 hq with hq | hq
    · have := List.le_sum_of_mem (List.mem_map_of_mem (f := sizeSum) hq)
      omega
    · have := List.le_sum_of_mem (List.mem_map_of_mem (f := sizeSum) hq)
      omega
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => (occ q).length) hq)
    omega

/-- A homomorphism sends the variable occurrences of `q'` to variable occurrences of `q`. -/
private theorem mem_occ_of_hom {q' q : Disjunct} {g : ℕ → ℕ} (hg : Hom (toCQ q') (toCQ q) g)
    {v : ℕ} (hv : v ∈ occ q') : g v ∈ occ q := by
  obtain ⟨hhead, hbody⟩ := hg
  simp only [toCQ] at hhead hbody
  rcases List.mem_append.1 hv with hv | hv
  · exact List.mem_append_left _ (hhead ▸ List.mem_map_of_mem hv)
  · obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.1 hv
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hbody b hb, List.mem_map_of_mem hvb⟩)

-- Adapted from the private `length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- A list whose entries have encodings of at most `B` bits has an encoding of at most
`|T| (2 B + 1)` bits. -/
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (T : List α) (B : ℕ)
    (h : ∀ a ∈ T, (bitEncode a).length ≤ B) : (bitEncode T).length ≤ T.length * (2 * B + 1) := by
  induction T with
  | nil => exact Nat.zero_le _
  | cons a T ih =>
    have ha := h a (by simp)
    have hT := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** On an encoding `x` of an instance `i`, the certificate
`certificateOf i` has at most `12 (|x| + 1)³` bits. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : UnionOfConjunctiveQueriesContainmentInstance} (hx : bitDecode x = some i) :
    (bitEncode (certificateOf i)).length ≤ 12 * (x.length + 1) ^ 3 := by
  obtain ⟨hl₁, hl₂, hsize, hcount⟩ := instance_bounds hx
  have hitem : ∀ q ∈ i.1,
      (bitEncode (itemOf i.2 q)).length ≤ 6 * x.length * x.length + 11 * x.length + 1 := by
    intro q hq
    have key : ∀ j g, j < i.2.length → Hom (toCQ (i.2.getD j ([], []))) (toCQ q) g →
        (bitEncode (j, pairsOf (i.2.getD j ([], [])) g)).length ≤
          6 * x.length * x.length + 11 * x.length + 1 := by
      intro j g hj hg
      have hq' : i.2.getD j ([], []) ∈ i.2 := by
        rw [List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj
      have hpair : ∀ p ∈ pairsOf (i.2.getD j ([], [])) g,
          (bitEncode p).length ≤ 3 * x.length + 4 := by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        have h₁ := hsize _ (List.mem_append_right _ hq') v hv
        have h₂ := hsize q (List.mem_append_left _ hq) (g v) (mem_occ_of_hom hg hv)
        dsimp only
        omega
      have hH := length_bitEncode_list_le _ _ hpair
      have hHl : (pairsOf (i.2.getD j ([], [])) g).length ≤ x.length := by
        simpa [pairsOf] using hcount _ hq'
      have hjs : j.size ≤ x.length := (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
      have hHn := Nat.mul_le_mul_right (2 * (3 * x.length + 4) + 1) hHl
      change (delimit (bitEncode j) ++ bitEncode (pairsOf (i.2.getD j ([], [])) g)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      nlinarith
    by_cases h : ∃ j g, j < i.2.length ∧ Hom (toCQ (i.2.getD j ([], []))) (toCQ q) g
    · simp only [itemOf, h, ↓reduceDIte]
      exact key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
    · simp only [itemOf, h, ↓reduceDIte]
      change (delimit (bitEncode 0) ++ bitEncode ([] : List (ℕ × ℕ))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      change 2 * 0 + 1 + 0 ≤ _
      omega
  have hT := length_bitEncode_list_le (certificateOf i) _ fun t ht => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    exact hitem q hq
  have hlen : (certificateOf i).length = i.1.length := List.length_map _
  rw [hlen] at hT
  have hTn := Nat.mul_le_mul_right
    (2 * (6 * x.length * x.length + 11 * x.length + 1) + 1) hl₁
  have hp : x.length * (2 * (6 * x.length * x.length + 11 * x.length + 1) + 1) ≤
      12 * (x.length + 1) ^ 3 := by
    nlinarith [Nat.zero_le (x.length * x.length)]
  exact hT.trans (hTn.trans hp)

-- The proof is adapted from that of `conjunctiveBooleanQuery_mem_NP` in
-- `ConjunctiveBooleanQueryMemNP.lean`.
/-- **UNION OF CONJUNCTIVE QUERIES CONTAINMENT belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unionOfConjunctiveQueriesContainment_mem_NP :
    unionOfConjunctiveQueriesContainmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnionOfConjunctiveQueriesContainmentInstance) x with
  | none =>
    simp [unionOfConjunctiveQueriesContainmentDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [unionOfConjunctiveQueriesContainmentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      refine ⟨bitEncode (certificateOf i), ?_, ?_⟩
      · simpa using length_certificateOf_le hx
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hf
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment
