/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.Internal.VariableMapCertificates
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.QMA.EnergyTest.PolyTimeKit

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
* `checkPoly`: some polynomial-time test on bit strings decides the check on every bit string that
  decodes to an instance and a certificate, canonical or not.
* `unionOfConjunctiveQueriesContainment_mem_NP`: UNION OF CONJUNCTIVE QUERIES CONTAINMENT belongs
  to NP.

The development follows that of `CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentMemNP`,
whose certificate is a single list of pairs `(v, w)`. The tests on such a list are those of
`CSLibExt.Complexity.NPComplete.Internal.VariableMapCertificates`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment

open MetaMathlibExt BitstringEncoding
open Cslib.Databases.ConjunctiveQueries
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests
open Internal.VariableMapCertificates
open MinimumEquivalentDigraph (size_decodeNat_le)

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

/-- A certificate item `t = (j, H)` for a query `q` of `U₁`: `j` indexes a query `q'` of `U₂`,
`H` gives each variable at most one image, and `H` maps the head of `q'` onto the head of `q`
and every body atom of `q'` to a body atom of `q`. -/
private def itemOk (u₂ : List Disjunct) (q : Disjunct) (t : ℕ × List (ℕ × ℕ)) : Bool :=
  decide (t.1 < u₂.length) && certificateOk t.2 && tupleMapsTo t.2 (u₂.getD t.1 ([], [])).1 q.1 &&
    (u₂.getD t.1 ([], [])).2.all fun b => q.2.any fun a => atomMapsTo t.2 b a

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

private theorem valueOf_eq {H : List (ℕ × ℕ)} (hc : certificateOk H = true) {v u : ℕ}
    (hl : (v, u) ∈ H) : valueOf H v = u := by
  simp only [certificateOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hc
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (List.lookup_isSome_iff.2 ⟨(v, u), hl, by simp⟩ : (H.lookup v).isSome = true)
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hb
  have hm : (v, b) ∈ H := by
    rw [e]
    simp
  simp only [valueOf, hb, Option.getD_some]
  rcases hc (v, b) hm (v, u) hl with h | h
  · exact absurd rfl h
  · exact h

/-- If `H` gives each variable at most one image and maps `vs` onto `us`, then `valueOf H` sends
each entry of `vs` to the entry of `us` at the same position. -/
private theorem map_valueOf {H : List (ℕ × ℕ)} (hc : certificateOk H = true) {vs us : List ℕ}
    (h : tupleMapsTo H vs us = true) : vs.map (valueOf H) = us := by
  simp only [tupleMapsTo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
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
    simp only [atomMapsTo, Bool.and_eq_true, decide_eq_true_eq] at hab
    have e : (b.1, b.2.map (valueOf t.2)) = a := by
      rw [map_valueOf hc hab.2, hab.1]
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

/-- The variable occurrences of a query: its head, then the arguments of its atoms. -/
private def occ (q : Disjunct) : List ℕ := q.1 ++ q.2.flatMap Prod.snd

/-- The pairs `(v, g v)` for the variable occurrences `v` of `q'`. -/
private def pairsOf (q' : Disjunct) (g : ℕ → ℕ) : List (ℕ × ℕ) :=
  (occ q').map fun v => (v, g v)

private theorem certificateOk_pairsOf (q' : Disjunct) (g : ℕ → ℕ) :
    certificateOk (pairsOf q' g) = true := by
  simp only [certificateOk, pairsOf, List.all_eq_true, List.mem_map, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩
  by_cases h : v = w
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simpa using h)

private theorem mem_pairsOf {q' : Disjunct} {g : ℕ → ℕ} {v : ℕ} (hv : v ∈ occ q') :
    (v, g v) ∈ pairsOf q' g :=
  List.mem_map_of_mem hv

private theorem tupleMapsTo_map {H : List (ℕ × ℕ)} {g : ℕ → ℕ} {vs : List ℕ}
    (h : ∀ v ∈ vs, (v, g v) ∈ H) : tupleMapsTo H vs (vs.map g) = true := by
  simp only [tupleMapsTo, List.length_map, decide_true, Bool.true_and, List.all_eq_true,
    List.contains_iff_mem]
  intro p hp
  rw [← List.map_prod_left_eq_zip] at hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
  exact h v hv

/-- **Completeness of an item.** A homomorphism `g` from the `j`-th query of `U₂` to `q` gives a
passing item. -/
private theorem itemOk_of_hom {u₂ : List Disjunct} {q : Disjunct} {j : ℕ} (hj : j < u₂.length)
    {g : ℕ → ℕ} (hg : Hom (toCQ (u₂.getD j ([], []))) (toCQ q) g) :
    itemOk u₂ q (j, pairsOf (u₂.getD j ([], [])) g) = true := by
  obtain ⟨hhead, hbody⟩ := hg
  simp only [toCQ] at hhead hbody
  simp only [itemOk, hj, decide_true, Bool.true_and, certificateOk_pairsOf, List.all_eq_true,
    List.any_eq_true, Bool.and_eq_true]
  refine ⟨?_, fun b hb => ⟨(b.1, b.2.map g), hbody b hb, ?_⟩⟩
  · rw [← hhead]
    exact tupleMapsTo_map fun v hv => mem_pairsOf (List.mem_append_left _ hv)
  · simp only [atomMapsTo, decide_true, Bool.true_and]
    exact tupleMapsTo_map fun v hv =>
      mem_pairsOf (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, hv⟩))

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
  rw [← List.map_prod_left_eq_zip] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨q', hq', g, hg⟩ := h q hq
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

/-! ### Polynomial time on decoded instances -/

attribute [local fun_prop] Cslib.Complexity.Classes.QMA.EnergyTest.PolyTime.zip

/-- **The check is polynomial-time.** -/
private theorem checkPoly :
    Checks (fun z : UnionOfConjunctiveQueriesContainmentInstance × Certificate =>
      check z.1 z.2 = true) := by
  have hp : PolyRaw (fun z : UnionOfConjunctiveQueriesContainmentInstance × Certificate =>
      check z.1 z.2) := by
    unfold check wfCheck headsLike arityWith rangeOk certCheck itemOk atomMapsTo tupleMapsTo
      certificateOk
    simp only [List.contains_eq_mem]
    fun_prop
  refine ⟨_, polyDecodeThen hp.isPolyTime false, ?_⟩
  intro s z hz
  simp [hz]

/-! ### The certificate is short -/

/-- On a decoded list of binary naturals, the sizes less one sum to at most the length of the
encoding. -/
private theorem sum_size_le_of_decode {L : List Bool} {ns : List ℕ}
    (h : bitDecode L = some ns) : (ns.map fun v => v.size - 1).sum ≤ L.length :=
  sum_le_of_decode _ (fun b _ hb => Nat.sub_le_iff_le_add.2
    (Option.some.inj hb ▸ size_decodeNat_le b)) h

/-- The sizes less one of the variable occurrences of a query, summed. -/
private def sizeSum (q : Disjunct) : ℕ := ((occ q).map fun v => v.size - 1).sum

private theorem sizeSum_le_of_decode {b : List Bool} {q : Disjunct} (h : bitDecode b = some q) :
    sizeSum q ≤ b.length := by
  obtain ⟨hd, B⟩ := q
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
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
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  have h₁ := decoded_list_length_le hp
  have h₂ : (B.flatMap Prod.snd).length ≤ r.length := by
    rw [List.length_flatMap]
    refine sum_le_of_decode (fun a : ℕ × List ℕ => a.2.length) (fun ab a hab => ?_) hr
    obtain ⟨a₁, a₂⟩ := a
    exact decoded_snd_list_length_le hab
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
  obtain ⟨U₁, U₂, rfl, h₁, h₂⟩ := decoded_pair_parts hx
  have hs₁ := sum_le_of_decode sizeSum (fun _ _ hb => sizeSum_le_of_decode hb) h₁
  have hs₂ := sum_le_of_decode sizeSum (fun _ _ hb => sizeSum_le_of_decode hb) h₂
  have hc₂ := sum_le_of_decode (fun q => (occ q).length)
    (fun _ _ hb => occ_length_le_of_decode hb) h₂
  have hl₁ := decoded_list_length_le h₁
  have hl₂ := decoded_list_length_le h₂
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
      have hH := length_bitEncode_list_le hpair
      have hHl : (pairsOf (i.2.getD j ([], [])) g).length ≤ x.length := by
        simpa [pairsOf] using hcount _ hq'
      have hjs : j.size ≤ x.length := (size_le_self j).trans (by omega)
      have hHn := Nat.mul_le_mul_right (2 * (3 * x.length + 4) + 1) hHl
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      nlinarith
    by_cases h : ∃ j g, j < i.2.length ∧ Hom (toCQ (i.2.getD j ([], []))) (toCQ q) g
    · simp only [itemOf, h, ↓reduceDIte]
      exact key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
    · simp only [itemOf, h, ↓reduceDIte, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      change 2 * 0 + 1 + 0 ≤ _
      omega
  have hT := length_bitEncode_list_le (l := certificateOf i) fun t ht => by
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

/-- **UNION OF CONJUNCTIVE QUERIES CONTAINMENT belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unionOfConjunctiveQueriesContainment_mem_NP :
    unionOfConjunctiveQueriesContainmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ UnionOfConjunctiveQueriesContainmentFeasible i)
    (check := fun i T => check i T = true)
    (fun _ hg => hg.comp (Decodable.isSome (α := UnionOfConjunctiveQueriesContainmentInstance)))
    (fun _ hg => hg.comp (Decodable.isSome (α := Certificate)))
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    checkPoly (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := UnionOfConjunctiveQueriesContainmentInstance) x <;>
      simp [unionOfConjunctiveQueriesContainmentDec, hx]
  · exact ⟨certificateOf i, check_complete hg.1 hg.2, by simpa using length_certificateOf_le hx⟩

end MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment
