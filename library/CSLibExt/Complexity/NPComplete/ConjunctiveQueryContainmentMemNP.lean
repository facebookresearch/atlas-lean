/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONJUNCTIVE QUERY CONTAINMENT belongs to NP

Source:
S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley (1995),
Section 6.2, Theorem 6.2.10(a), pp. 120-121 (containment of tableau queries is NP-complete,
also for single-relation typed tableau queries without constants; Bibliographic Notes, p. 135,
credit Theorem 6.2.10 to A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive
queries in relational data bases", Proceedings of the 9th Annual ACM Symposium on Theory of
Computing (STOC 1977), 77-90, doi:10.1145/800105.803397 (not read; unverified)).
-/
module

public import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# CONJUNCTIVE QUERY CONTAINMENT belongs to NP

By the Chandra-Merlin homomorphism theorem (`Cslib.Databases.ConjunctiveQueries.contained_iff_hom`),
`Q₁` is contained in `Q₂` exactly when there is a homomorphism `h : ℕ → ℕ` from `Q₂` to `Q₁`.

A certificate is a list `T` of pairs `(v, w)` recording the image `w = h v` for each variable
occurrence `v` in the body of `Q₂`. The check `check i T` verifies that the instance `i = (Q₁, Q₂)`
is well formed (consistent relation arities across both bodies, and every head variable of each
query occurring in its own body), that `T` assigns each variable at most one image, that `T` maps
the head tuple of `Q₂` onto the head tuple of `Q₁` (which also enforces equal head lengths), and
that `T` maps every body atom of `Q₂` onto some body atom of `Q₁` with the same relation name.
Variables and relation names are only compared, never enumerated, so the certificate stays short
even when variable numbers are large.

The pair-list certificate pattern (`Certificate`, `consistentRaw`, `pairEqRaw`, and
`length_encode_pairs_le`) is adapted from
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  homomorphism from `Q₂` to `Q₁`, and every well-formed feasible instance passes the certificate of
  a witnessing homomorphism, whose encoding has at most `9 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `conjunctiveQueryContainment_mem_NP`: CONJUNCTIVE QUERY CONTAINMENT belongs to NP.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley (1995),
Section 6.2, Theorem 6.2.10(a), pp. 120-121 (containment of tableau queries is NP-complete,
also for single-relation typed tableau queries without constants; Bibliographic Notes, p. 135,
credit Theorem 6.2.10 to A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive
queries in relational data bases", Proceedings of the 9th Annual ACM Symposium on Theory of
Computing (STOC 1977), 77-90, doi:10.1145/800105.803397 (not read; unverified)).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment

open Cslib.Databases.ConjunctiveQueries
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: pairs `(v, w)` recording the image `w` of variable `v` under a homomorphism
from `Q₂` to `Q₁`. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- Two atoms have equal argument lengths whenever they share a relation name. -/
private def atomCompat (a b : ℕ × List ℕ) : Bool :=
  !decide (a.1 = b.1) || decide (a.2.length = b.2.length)

/-- Every atom in `as` is arity-compatible with every atom in `bs`. -/
private def atomsCompat (as bs : List (ℕ × List ℕ)) : Bool :=
  as.all fun a => bs.all (atomCompat a)

/-- Every head variable in `h` occurs in the arguments of some atom in `b`. -/
private def headInBody (h : List ℕ) (b : List (ℕ × List ℕ)) : Bool :=
  h.all fun x => b.any fun a => a.2.any fun y => decide (x = y)

/-- The pair `(u, v)` is recorded in the certificate `T`. -/
private def mapsTo (T : Certificate) (u v : ℕ) : Bool :=
  T.any fun p => decide (p.1 = u) && decide (p.2 = v)

/-- The tuple `us` maps positionwise to `vs` under `T`. -/
private def tupleMapsTo (T : Certificate) (us vs : List ℕ) : Bool :=
  decide (us.length = vs.length) && (us.zip vs).all fun p => mapsTo T p.1 p.2

/-- The atom `a` maps to the atom `b` under `T`: same relation name and mapped argument tuple. -/
private def atomMapsTo (T : Certificate) (a b : ℕ × List ℕ) : Bool :=
  decide (a.1 = b.1) && tupleMapsTo T a.2 b.2

/-- Every body atom of `b₂` maps to some body atom of `b₁` under `T`. -/
private def bodyMapsTo (T : Certificate) (b₁ b₂ : List (ℕ × List ℕ)) : Bool :=
  b₂.all fun a => b₁.any (atomMapsTo T a)

/-- The certificate assigns each variable at most one image. -/
private def certificateOk (T : Certificate) : Bool :=
  T.all fun p => T.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ConjunctiveQueryContainmentInstance) (T : Certificate) : Bool :=
  atomsCompat i.1.2 i.1.2 && atomsCompat i.1.2 i.2.2 && atomsCompat i.2.2 i.2.2 &&
    headInBody i.1.1 i.1.2 && headInBody i.2.1 i.2.2 &&
    tupleMapsTo T i.2.1 i.1.1 && bodyMapsTo T i.1.2 i.2.2 &&
    certificateOk T

/-- **Soundness.** A passing certificate witnesses well-formedness and containment. -/
private theorem check_sound {i : ConjunctiveQueryContainmentInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ ConjunctiveQueryContainmentFeasible i := by
  classical
  obtain ⟨⟨h₁, b₁⟩, ⟨h₂, b₂⟩⟩ := i
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc₁₁, hc₁₂⟩, hc₂₂⟩, hr₁⟩, hr₂⟩, hhead⟩, hbody⟩, hT⟩ := h
  simp only [atomsCompat, atomCompat, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hc₁₁ hc₁₂ hc₂₂
  simp only [headInBody, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hr₁ hr₂
  simp only [certificateOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hT
  -- Map each variable appearing as a first coordinate in `T` to its unique image; others to `0`.
  let f : ℕ → ℕ := fun v => if hv : ∃ w, (v, w) ∈ T then Classical.choose hv else 0
  have hf : ∀ {v w}, (v, w) ∈ T → f v = w := by
    intro v w hvw
    have hv : ∃ w', (v, w') ∈ T := ⟨w, hvw⟩
    have hc := Classical.choose_spec hv
    simp only [f, hv, dite_true]
    rcases hT _ hc _ hvw with hne | heq
    · exact absurd rfl hne
    · exact heq
  have htuple : ∀ {us vs}, tupleMapsTo T us vs = true → us.map f = vs := by
    intro us vs ht
    simp only [tupleMapsTo, mapsTo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at ht
    apply List.ext_getElem (by simp [ht.1])
    intro k hk₁ hk₂
    rw [List.getElem_map]
    have hmem : (us[k]'(by simpa using hk₁), vs[k]'hk₂) ∈ us.zip vs := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp [ht.1, hk₂], by simp⟩
    obtain ⟨⟨u, w⟩, huw, rfl, rfl⟩ := ht.2 _ hmem
    exact hf huw
  have hhead_eq : h₂.map f = h₁ := htuple hhead
  have hlen : h₁.length = h₂.length := by rw [← hhead_eq, List.length_map]
  have hschema : ∀ a ∈ b₁ ++ b₂, ∀ b ∈ b₁ ++ b₂, a.1 = b.1 → a.2.length = b.2.length := by
    intro a ha b hb hrel
    simp only [List.mem_append] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rcases hc₁₁ a ha b hb with hne | heq
      · exact absurd hrel hne
      · exact heq
    · rcases hc₁₂ a ha b hb with hne | heq
      · exact absurd hrel hne
      · exact heq
    · rcases hc₁₂ b hb a ha with hne | heq
      · exact absurd hrel.symm hne
      · exact heq.symm
    · rcases hc₂₂ a ha b hb with hne | heq
      · exact absurd hrel hne
      · exact heq
  have hrr₁ : ∀ x ∈ h₁, ∃ a ∈ b₁, x ∈ a.2 := by
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := hr₁ x hx
    exact ⟨a, ha, hy⟩
  have hrr₂ : ∀ x ∈ h₂, ∃ a ∈ b₂, x ∈ a.2 := by
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := hr₂ x hx
    exact ⟨a, ha, hy⟩
  refine ⟨⟨hlen, hschema, hrr₁, hrr₂⟩, ?_⟩
  refine (contained_iff_hom (query₁ ((h₁, b₁), (h₂, b₂))) (query₂ ((h₁, b₁), (h₂, b₂)))).2 ?_
  refine ⟨f, hhead_eq, fun a ha => ?_⟩
  simp only [bodyMapsTo, atomMapsTo, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hbody
  obtain ⟨b, hb, hrel, hargs⟩ := hbody a ha
  have hmap : a.2.map f = b.2 := htuple hargs
  have heq : (a.1, a.2.map f) = b := Prod.ext hrel hmap
  simpa [query₁, heq] using hb

/-- The certificate of a homomorphism: `(v, h v)` for every variable occurrence `v` in `b₂`. -/
private def certificateOf (b₂ : List (ℕ × List ℕ)) (h : ℕ → ℕ) : Certificate :=
  b₂.flatMap fun a => a.2.map fun v => (v, h v)

private theorem mem_certificateOf {b₂ : List (ℕ × List ℕ)} {h : ℕ → ℕ} {p : ℕ × ℕ}
    (hp : p ∈ certificateOf b₂ h) : p.2 = h p.1 ∧ ∃ a ∈ b₂, p.1 ∈ a.2 := by
  simp only [certificateOf, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨a, ha, v, hv, rfl⟩ := hp
  exact ⟨rfl, a, ha, hv⟩

/-- **Completeness.** A well-formed instance with a homomorphism from `Q₂` to `Q₁` passes the
certificate built from that homomorphism. -/
private theorem check_complete {i : ConjunctiveQueryContainmentInstance} (hw : WellFormed i)
    {h : ℕ → ℕ} (hhom : Hom (query₂ i) (query₁ i) h) :
    check i (certificateOf (query₂ i).body h) = true := by
  obtain ⟨⟨h₁, b₁⟩, ⟨h₂, b₂⟩⟩ := i
  obtain ⟨-, hschema, hrr₁, hrr₂⟩ := hw
  obtain ⟨hhead, hbody⟩ := hhom
  dsimp only [query₁, query₂] at hschema hrr₁ hrr₂ hhead hbody ⊢
  have hatoms : ∀ as bs, (∀ a ∈ as, a ∈ b₁ ++ b₂) → (∀ b ∈ bs, b ∈ b₁ ++ b₂) →
      atomsCompat as bs = true := by
    intro as bs has hbs
    simp only [atomsCompat, atomCompat, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    intro a ha b hb
    by_cases hrel : a.1 = b.1
    · exact Or.inr (hschema a (has a ha) b (hbs b hb) hrel)
    · exact Or.inl hrel
  have hmem_cert : ∀ v, (∃ a ∈ b₂, v ∈ a.2) → (v, h v) ∈ certificateOf b₂ h := by
    rintro v ⟨a, ha, hv⟩
    simp only [certificateOf, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, v, hv, rfl⟩
  have htuple : ∀ us, (∀ v ∈ us, ∃ a ∈ b₂, v ∈ a.2) →
      tupleMapsTo (certificateOf b₂ h) us (us.map h) = true := by
    intro us hus
    simp only [tupleMapsTo, mapsTo, List.length_map, decide_true, Bool.true_and,
      List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    simp only [List.length_zip, List.length_map, min_self] at hk
    simp only [List.getElem_zip, List.getElem_map]
    exact ⟨(us[k], h us[k]), hmem_cert us[k] (hus us[k] (List.getElem_mem hk)), rfl, rfl⟩
  simp only [check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hatoms b₁ b₁ (fun _ ha => List.mem_append_left _ ha)
      (fun _ hb => List.mem_append_left _ hb)
  · exact hatoms b₁ b₂ (fun _ ha => List.mem_append_left _ ha)
      (fun _ hb => List.mem_append_right _ hb)
  · exact hatoms b₂ b₂ (fun _ ha => List.mem_append_right _ ha)
      (fun _ hb => List.mem_append_right _ hb)
  · simp only [headInBody, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hrr₁ x hx
    exact ⟨a, ha, x, hxa, rfl⟩
  · simp only [headInBody, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hrr₂ x hx
    exact ⟨a, ha, x, hxa, rfl⟩
  · rw [← hhead]
    exact htuple h₂ hrr₂
  · simp only [bodyMapsTo, atomMapsTo, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    intro a ha
    exact ⟨(a.1, a.2.map h), hbody a ha, rfl, htuple a.2 fun v hv => ⟨a, ha, hv⟩⟩
  · simp only [certificateOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    intro p hp q hq
    obtain ⟨hp₂, -⟩ := mem_certificateOf hp
    obtain ⟨hq₂, -⟩ := mem_certificateOf hq
    by_cases heq : p.1 = q.1
    · exact Or.inr (by rw [hp₂, hq₂, heq])
    · exact Or.inl heq

/-! ### The check on raw bit strings -/

/-- Two framed lists have equal numbers of frames. -/
private def sameLenRaw (xs ys : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] xs ys

/-- Two encoded atoms `a` and `b` have equal argument counts if their relation names agree. -/
private def atomCompatRaw (a b : List Bool) : Bool :=
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    sameLenRaw (afterFrame a) (afterFrame b)

/-- Every encoded atom in `as` is arity-compatible with every encoded atom in `bs`. -/
private def atomsCompatRaw (as bs : List Bool) : Bool :=
  allF (fun bs a => allF atomCompatRaw a bs) bs as

/-- The encoded variable `x` occurs in the argument list of the encoded atom `a`. -/
private def memArgsRaw (x a : List Bool) : Bool :=
  anyF (fun x y => decide (decodeNat x = decodeNat y)) x (afterFrame a)

/-- Every variable in the encoded head `h` occurs in some atom of the encoded body `b`. -/
private def headInBodyRaw (h b : List Bool) : Bool :=
  allF (fun b x => anyF memArgsRaw x b) b h

/-- A certificate pair `p` equals the pair `k`, read on `delimit k ++ p`. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

/-- The pair `(u, v)` occurs in the encoded certificate `T`. -/
private def mapsToRaw (T u v : List Bool) : Bool :=
  anyF pairEqRaw (delimit u ++ v) T

/-- The encoded tuple `us` maps positionwise to `vs` under `T`. -/
private def tupleMapsToRaw (T us vs : List Bool) : Bool :=
  all2 mapsToRaw T us vs

/-- The encoded atom `a` maps to `b` under `T`, read on `delimit (delimit T ++ a) ++ b`. -/
private def atomMapsToRaw (c b : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame b)) &&
    tupleMapsToRaw (firstFrame c) (afterFrame (afterFrame c)) (afterFrame b)

/-- Every atom of `b₂` maps to some atom of `b₁` under `T`, read on
`delimit (delimit T ++ b₁) ++ b₂`. -/
private def bodyMapsToRaw (c b₂ : List Bool) : Bool :=
  allF (fun c a => anyF atomMapsToRaw (delimit (firstFrame c) ++ a) (afterFrame c)) c b₂

/-- Two certificate pairs `p` and `q` agree when their variables agree, read on
`delimit p ++ q`. -/
private def consistentRaw (p q : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  let q₁ := firstFrame x
  let q₂ := afterFrame x
  let h₁ := firstFrame q₁
  let b₁ := afterFrame q₁
  let h₂ := firstFrame q₂
  let b₂ := afterFrame q₂
  atomsCompatRaw b₁ b₁ && atomsCompatRaw b₁ b₂ && atomsCompatRaw b₂ b₂ &&
    headInBodyRaw h₁ b₁ && headInBodyRaw h₂ b₂ &&
    tupleMapsToRaw w h₂ h₁ && bodyMapsToRaw (delimit w ++ b₁) b₂ &&
    allF (fun T p => allF consistentRaw p T) w w

/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ConjunctiveQueryContainmentInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem sameLenRaw_eq {xs ys : List Bool} {as bs : List ℕ}
    (hxs : bitDecode xs = some as) (hys : bitDecode ys = some bs) :
    sameLenRaw xs ys = decide (as.length = bs.length) := by
  simp only [sameLenRaw]
  rw [all2_decode hxs hys (fun _ _ _ _ _ _ => rfl)]
  simp

private theorem atomCompatRaw_eq {a b : List Bool} {x y : ℕ × List ℕ}
    (ha : bitDecode a = some x) (hb : bitDecode b = some y) :
    atomCompatRaw a b = atomCompat x y := by
  obtain ⟨r₁, xs₁⟩ := x
  obtain ⟨r₂, xs₂⟩ := y
  obtain ⟨hr₁, hxs₁⟩ := decode_pair_fields ha
  obtain ⟨hr₂, hxs₂⟩ := decode_pair_fields hb
  have er₁ : decodeNat (firstFrame a) = r₁ := Option.some.inj hr₁
  have er₂ : decodeNat (firstFrame b) = r₂ := Option.some.inj hr₂
  simp only [atomCompatRaw, atomCompat, er₁, er₂, sameLenRaw_eq hxs₁ hxs₂]

private theorem atomsCompatRaw_eq {A B : List Bool} {as bs : List (ℕ × List ℕ)}
    (hA : bitDecode A = some as) (hB : bitDecode B = some bs) :
    atomsCompatRaw A B = atomsCompat as bs := by
  simp only [atomsCompatRaw, atomsCompat]
  rw [allF_decode hA]
  intro a x ha
  exact allF_decode hB fun b y hb => atomCompatRaw_eq ha hb

private theorem headInBodyRaw_eq {H B : List Bool} {h : List ℕ} {b : List (ℕ × List ℕ)}
    (hH : bitDecode H = some h) (hB : bitDecode B = some b) :
    headInBodyRaw H B = headInBody h b := by
  simp only [headInBodyRaw, headInBody]
  rw [allF_decode hH]
  intro x v hx
  have ev : decodeNat x = v := Option.some.inj hx
  rw [anyF_decode hB]
  intro a atom ha
  obtain ⟨r, ys⟩ := atom
  obtain ⟨-, hys⟩ := decode_pair_fields ha
  simp only [memArgsRaw]
  rw [anyF_decode hys]
  intro y w hy
  have ew : decodeNat y = w := Option.some.inj hy
  simp only [ev, ew]

private theorem mapsToRaw_eq {Tw u v : List Bool} {T : Certificate} {x y : ℕ}
    (hT : bitDecode Tw = some T) (hu : bitDecode u = some x) (hv : bitDecode v = some y) :
    mapsToRaw Tw u v = mapsTo T x y := by
  have ex : decodeNat u = x := Option.some.inj hu
  have ey : decodeNat v = y := Option.some.inj hv
  simp only [mapsToRaw, mapsTo]
  rw [anyF_decode hT]
  intro p q hp
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  have eq₁ : decodeNat (firstFrame p) = q₁ := Option.some.inj hp₁
  have eq₂ : decodeNat (afterFrame p) = q₂ := Option.some.inj hp₂
  simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, eq₁, eq₂, ex, ey]

private theorem tupleMapsToRaw_eq {Tw U V : List Bool} {T : Certificate} {us vs : List ℕ}
    (hT : bitDecode Tw = some T) (hU : bitDecode U = some us) (hV : bitDecode V = some vs) :
    tupleMapsToRaw Tw U V = tupleMapsTo T us vs := by
  simp only [tupleMapsToRaw, tupleMapsTo]
  exact all2_decode hU hV fun _ _ _ _ hu hv => mapsToRaw_eq hT hu hv

private theorem atomMapsToRaw_eq {Tw a b : List Bool} {T : Certificate} {x y : ℕ × List ℕ}
    (hT : bitDecode Tw = some T) (ha : bitDecode a = some x) (hb : bitDecode b = some y) :
    atomMapsToRaw (delimit Tw ++ a) b = atomMapsTo T x y := by
  obtain ⟨r₁, xs₁⟩ := x
  obtain ⟨r₂, xs₂⟩ := y
  obtain ⟨hr₁, hxs₁⟩ := decode_pair_fields ha
  obtain ⟨hr₂, hxs₂⟩ := decode_pair_fields hb
  have er₁ : decodeNat (firstFrame a) = r₁ := Option.some.inj hr₁
  have er₂ : decodeNat (firstFrame b) = r₂ := Option.some.inj hr₂
  simp only [atomMapsToRaw, firstFrame_delimit, afterFrame_delimit, atomMapsTo, er₁, er₂,
    tupleMapsToRaw_eq hT hxs₁ hxs₂]

private theorem bodyMapsToRaw_eq {Tw B₁ B₂ : List Bool} {T : Certificate}
    {b₁ b₂ : List (ℕ × List ℕ)} (hT : bitDecode Tw = some T) (hB₁ : bitDecode B₁ = some b₁)
    (hB₂ : bitDecode B₂ = some b₂) :
    bodyMapsToRaw (delimit Tw ++ B₁) B₂ = bodyMapsTo T b₁ b₂ := by
  simp only [bodyMapsToRaw, bodyMapsTo]
  rw [allF_decode hB₂]
  intro a x ha
  simp only [firstFrame_delimit, afterFrame_delimit]
  exact anyF_decode hB₁ fun b y hb => atomMapsToRaw_eq hT ha hb

private theorem consistent_eq {p q : List Bool} {x y : ℕ × ℕ} (hp : bitDecode p = some x)
    (hq : bitDecode q = some y) :
    consistentRaw p q = (!decide (x.1 = y.1) || decide (x.2 = y.2)) := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  have ex₁ : decodeNat (firstFrame p) = x.1 := Option.some.inj hp₁
  have ex₂ : decodeNat (afterFrame p) = x.2 := Option.some.inj hp₂
  have ey₁ : decodeNat (firstFrame q) = y.1 := Option.some.inj hq₁
  have ey₂ : decodeNat (afterFrame q) = y.2 := Option.some.inj hq₂
  simp only [consistentRaw, ex₁, ex₂, ey₁, ey₂]

/-- On a decoded instance and certificate, the raw check equals the decoded check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ConjunctiveQueryContainmentInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨⟨h₁, b₁⟩, ⟨h₂, b₂⟩⟩ := i
  obtain ⟨hQ₁, hQ₂⟩ := decode_pair_fields hx
  obtain ⟨hH₁, hB₁⟩ := decode_pair_fields hQ₁
  obtain ⟨hH₂, hB₂⟩ := decode_pair_fields hQ₂
  simp only [checkRaw, check, certificateOk]
  rw [atomsCompatRaw_eq hB₁ hB₁, atomsCompatRaw_eq hB₁ hB₂, atomsCompatRaw_eq hB₂ hB₂,
    headInBodyRaw_eq hH₁ hB₁, headInBodyRaw_eq hH₂ hB₂,
    tupleMapsToRaw_eq hw hH₂ hH₁, bodyMapsToRaw_eq hw hB₁ hB₂,
    allF_decode hw (fun p y hp => by
      rw [allF_decode hw (fun q z hq => consistent_eq hp hq)])]

private theorem verify_of_decode {x w : List Bool} {i : ConjunctiveQueryContainmentInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ConjunctiveQueryContainmentInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hTrue : IsPolyTime (fun _ : List Bool => true) := polyHead (polyConst [true])
  have hAtomCompat : IsPolyTime fun s => atomCompatRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (polyAll2 (P := fun _ _ _ => true) hTrue (polyConst []) (hF.comp hA) (hA.comp hA))
  have hCompatRow : IsPolyTime fun s => allF atomCompatRaw (afterFrame s) (firstFrame s) :=
    polyAllF hAtomCompat hA hF
  have hAtomsCompat : ∀ {A B : List Bool → List Bool}, IsPolyTime A → IsPolyTime B →
      IsPolyTime fun s => atomsCompatRaw (A s) (B s) :=
    fun hAs hBs => polyAllF (P := fun bs a => allF atomCompatRaw a bs) hCompatRow hBs hAs
  have hMemArgs : IsPolyTime fun s => memArgsRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (polyNatEq hF hA) hF (hA.comp hA)
  have hInBody : IsPolyTime fun s => anyF memArgsRaw (afterFrame s) (firstFrame s) :=
    polyAnyF hMemArgs hA hF
  have hHeadInBody : ∀ {H B : List Bool → List Bool}, IsPolyTime H → IsPolyTime B →
      IsPolyTime fun s => headInBodyRaw (H s) (B s) :=
    fun hHs hBs => polyAllF (P := fun b x => anyF memArgsRaw x b) hInBody hBs hHs
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hMapsTo : IsPolyTime fun s => mapsToRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF hPair (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hAtomMapsTo : IsPolyTime fun s => atomMapsToRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq ((hF.comp hA).comp hF) (hA.comp hF))
      (polyAll2 hMapsTo (hF.comp hF) ((hF.comp hA).comp hA) (hA.comp hA))
  have hAtomSome : IsPolyTime fun s => anyF atomMapsToRaw
      (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    polyAnyF hAtomMapsTo (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hCons : IsPolyTime fun s => consistentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (polyNatEq (hF.comp hA) (hA.comp hA))
  have hConsRow : IsPolyTime fun s => allF consistentRaw (afterFrame s) (firstFrame s) :=
    polyAllF hCons hA hF
  have hQ₁ := hX.comp hF
  have hQ₂ := hX.comp hA
  have hH₁ := hQ₁.comp hF
  have hB₁ := hQ₁.comp hA
  have hH₂ := hQ₂.comp hF
  have hB₂ := hQ₂.comp hA
  have hc₁₁ := hAtomsCompat hB₁ hB₁
  have hc₁₂ := hAtomsCompat hB₁ hB₂
  have hc₂₂ := hAtomsCompat hB₂ hB₂
  have hr₁ := hHeadInBody hH₁ hB₁
  have hr₂ := hHeadInBody hH₂ hB₂
  have hhead := polyAll2 hMapsTo hW hH₂ hH₁
  have hbody := polyAllF
    (P := fun c a => anyF atomMapsToRaw (delimit (firstFrame c) ++ a) (afterFrame c))
    hAtomSome (polyPack hW hB₁) hB₂
  have hcons := polyAllF (P := fun T p => allF consistentRaw p T) hConsRow hW hW
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hc₁₁ hc₁₂) hc₂₂) hr₁) hr₂) hhead) hbody) hcons

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hq : PolyDecodable (List ℕ × List (ℕ × List ℕ)) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_nat)))
  have hinst : PolyDecodable ConjunctiveQueryContainmentInstance := polyDecodable_prod hq hq
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_certificateOf (b₂ : List (ℕ × List ℕ)) (h : ℕ → ℕ) :
    (certificateOf b₂ h).length = (b₂.map fun a => a.2.length).sum := by
  induction b₂ with
  | nil => rfl
  | cons a b₂ ih =>
    simp only [certificateOf, List.flatMap_cons, List.length_append, List.length_map,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem length_encode_pairs_le (T : Certificate) (a b : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode T).length ≤ T.length * (4 * a + 2 * b + 3) := by
  induction T with
  | nil =>
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  | cons p T ih =>
    have hp := h p (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem size_le_of_decode_body {B : List Bool} {b : List (ℕ × List ℕ)}
    (hB : bitDecode B = some b) {a : ℕ × List ℕ} (ha : a ∈ b) {v : ℕ} (hv : v ∈ a.2) :
    v.size ≤ B.length + 1 := by
  have hnat : ∀ (p : List Bool) (n : ℕ), bitDecode (α := ℕ) p = some n → n.size - 1 ≤ p.length := by
    intro p n hp
    have en : decodeNat p = n := Option.some.inj hp
    have hsz : n.size ≤ p.length + 1 := by
      rw [← en, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    omega
  have hsum : (b.map fun a => (a.2.map fun n => n.size - 1).sum).sum ≤ B.length := by
    refine sum_le_of_decode (fun a : ℕ × List ℕ => (a.2.map fun n => n.size - 1).sum) ?_ hB
    intro q atom hq
    obtain ⟨pr, pv, rfl, -, hpv⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hq
    have h1 := sum_le_of_decode (fun n : ℕ => n.size - 1) hnat hpv
    simp only [List.length_append, length_delimit]
    omega
  have h1 : v.size - 1 ≤ (a.2.map fun n => n.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hv)
  have h2 : (a.2.map fun n => n.size - 1).sum ≤
      (b.map fun a => (a.2.map fun n => n.size - 1).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ha)
  omega

/-- **The certificate is short.** The certificate of a homomorphism from `Q₂` to `Q₁` has at most
`9 (|x| + 1)²` bits on an encoding `x` of `(Q₁, Q₂)`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : ConjunctiveQueryContainmentInstance} (hx : bitDecode x = some i) {h : ℕ → ℕ}
    (hb : ∀ a ∈ (query₂ i).body, (a.1, a.2.map h) ∈ (query₁ i).body) :
    (bitEncode (certificateOf (query₂ i).body h)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨⟨h₁, b₁⟩, ⟨h₂, b₂⟩⟩ := i
  obtain ⟨Q₁p, Q₂p, rfl, hQ₁p, hQ₂p⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨H₁p, B₁p, rfl, -, hB₁p⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hQ₁p
  obtain ⟨H₂p, B₂p, rfl, -, hB₂p⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hQ₂p
  dsimp only [query₁, query₂] at hb ⊢
  have hcount : (certificateOf b₂ h).length ≤ B₂p.length := by
    rw [length_certificateOf]
    exact sum_le_of_decode (fun a : ℕ × List ℕ => a.2.length)
      (fun _ _ ha => Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le ha) hB₂p
  have hsize : ∀ p ∈ certificateOf b₂ h,
      p.1.size ≤ B₂p.length + 1 ∧ p.2.size ≤ B₁p.length + 1 := by
    intro p hp
    obtain ⟨hp₂, a, ha, hv⟩ := mem_certificateOf hp
    refine ⟨size_le_of_decode_body hB₂p ha hv, ?_⟩
    rw [hp₂]
    exact size_le_of_decode_body hB₁p (hb a ha) (List.mem_map_of_mem hv)
  have hl := length_encode_pairs_le _ _ _ hsize
  simp only [List.length_append, length_delimit]
  set X := 2 * (2 * H₁p.length + 1 + B₁p.length) + 1 + (2 * H₂p.length + 1 + B₂p.length)
  have hmul : (certificateOf b₂ h).length *
      (4 * (B₂p.length + 1) + 2 * (B₁p.length + 1) + 3) ≤
      (X + 1) * (9 * (X + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : (X + 1) * (9 * (X + 1)) = 9 * (X + 1) ^ 2 := by
    rw [sq, Nat.mul_left_comm]
  exact hl.trans (hsq ▸ hmul)

/-- **CONJUNCTIVE QUERY CONTAINMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem conjunctiveQueryContainment_mem_NP :
    conjunctiveQueryContainmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConjunctiveQueryContainmentInstance) x with
  | none =>
    simp [conjunctiveQueryContainmentDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [conjunctiveQueryContainmentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨h, hhom⟩ := (contained_iff_hom (query₁ i) (query₂ i)).1 hf
      refine ⟨bitEncode (certificateOf (query₂ i).body h), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hhom.2
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hhom
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment
