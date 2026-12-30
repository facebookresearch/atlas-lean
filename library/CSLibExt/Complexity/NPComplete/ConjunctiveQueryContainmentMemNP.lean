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
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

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

The pair-list certificate pattern is adapted from
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  homomorphism from `Q₂` to `Q₁`, and every well-formed feasible instance passes the certificate of
  a witnessing homomorphism, whose encoding has at most `9 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `checkPoly`: the list operations in `check` run in polynomial time on canonical encodings.
  `PolyTimeKit.polyDecodeThen` extends the check to all successful decodings, including
  noncanonical binary payloads.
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
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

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

/-! ### Polynomial time on decoded instances -/

@[local fun_prop]
private theorem polyTupleMapsTo {α : Type} [enc : BitstringEncoding α]
    {T : α → Certificate} {us vs : α → List ℕ} (ht : PolyRaw T) (hu : PolyRaw us)
    (hv : PolyRaw vs) : PolyRaw (fun x => tupleMapsTo (T x) (us x) (vs x)) := by
  unfold tupleMapsTo mapsTo
  apply PolyRaw.and_comp
  · fun_prop
  · apply PolyRaw.all_comp
    · exact (hu.pair hv).comp PolyRaw.zip
    · fun_prop

private theorem checkPoly : Checks (fun z : ConjunctiveQueryContainmentInstance × Certificate =>
    check z.1 z.2 = true) := by
  have hp : PolyRaw (fun z : ConjunctiveQueryContainmentInstance × Certificate =>
      check z.1 z.2) := by
    unfold check atomsCompat atomCompat headInBody bodyMapsTo atomMapsTo certificateOk
    fun_prop
  refine ⟨_, polyDecodeThen hp.isPolyTime false, ?_⟩
  intro s z hz
  simp [hz]

/-! ### The certificate is short -/

private theorem size_le_of_decode_body {B : List Bool} {b : List (ℕ × List ℕ)}
    (hB : bitDecode B = some b) {a : ℕ × List ℕ} (ha : a ∈ b) {v : ℕ} (hv : v ∈ a.2) :
    v.size ≤ B.length + 1 := by
  -- A noncanonical payload can be one bit shorter than the canonical encoding.
  let cost (n : ℕ) := n.size - 1
  have hsum : (b.map fun a => (a.2.map cost).sum).sum ≤ B.length := by
    refine sum_le_of_decode (fun a : ℕ × List ℕ => (a.2.map cost).sum) ?_ hB
    intro q atom hq
    obtain ⟨pr, pv, rfl, -, hpv⟩ := decoded_pair_parts hq
    rw [List.length_append]
    refine (sum_le_of_decode cost ?_ hpv).trans (Nat.le_add_left _ _)
    intro p n hp
    have en : decodeNat p = n := Option.some.inj hp
    apply Nat.sub_le_iff_le_add.mpr
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  have h1 : cost v ≤ (a.2.map cost).sum := List.le_sum_of_mem (List.mem_map_of_mem hv)
  have h2 : (a.2.map cost).sum ≤ (b.map fun a => (a.2.map cost).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ha)
  exact Nat.sub_le_iff_le_add.mp (h1.trans (h2.trans hsum))

/-- **The certificate is short.** The certificate of a homomorphism from `Q₂` to `Q₁` has at most
`9 (|x| + 1)²` bits on an encoding `x` of `(Q₁, Q₂)`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : ConjunctiveQueryContainmentInstance} (hx : bitDecode x = some i) {h : ℕ → ℕ}
    (hb : ∀ a ∈ (query₂ i).body, (a.1, a.2.map h) ∈ (query₁ i).body) :
    (bitEncode (certificateOf (query₂ i).body h)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨⟨h₁, b₁⟩, ⟨h₂, b₂⟩⟩ := i
  obtain ⟨Q₁p, Q₂p, hX, hQ₁p, hQ₂p⟩ := decoded_pair_parts hx
  obtain ⟨H₁p, B₁p, e₁, -, hB₁p⟩ := decoded_pair_parts hQ₁p
  obtain ⟨H₂p, B₂p, e₂, -, hB₂p⟩ := decoded_pair_parts hQ₂p
  have hlen : B₁p.length ≤ x.length ∧ B₂p.length ≤ x.length := by
    simp only [hX, e₁, e₂, List.length_append, length_delimit]
    omega
  dsimp only [query₁, query₂] at hb ⊢
  have hcount : (certificateOf b₂ h).length ≤ B₂p.length := by
    simp only [certificateOf, List.length_flatMap, List.length_map]
    exact sum_le_of_decode (fun a : ℕ × List ℕ => a.2.length)
      (fun _ _ ha => decoded_snd_list_length_le ha) hB₂p
  have hsize : ∀ p ∈ certificateOf b₂ h, (bitEncode p).length ≤ 3 * (x.length + 1) + 1 := by
    intro p hp
    obtain ⟨hp₂, a, ha, hv⟩ := mem_certificateOf hp
    have hv₁ := size_le_of_decode_body hB₁p (hb a ha) (List.mem_map_of_mem hv)
    have hv₂ := size_le_of_decode_body hB₂p ha hv
    rw [BinaryNatEncoding.bitEncode_pair_nat_length, hp₂]
    omega
  rw [sq, Nat.mul_left_comm]
  exact (length_bitEncode_list_le hsize).trans (Nat.mul_le_mul (by omega) (by omega))

/-- **CONJUNCTIVE QUERY CONTAINMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem conjunctiveQueryContainment_mem_NP :
    conjunctiveQueryContainmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ ConjunctiveQueryContainmentFeasible i)
    (check := fun i T => check i T = true)
    (fun _ hg => hg.comp (Decodable.isSome (α := ConjunctiveQueryContainmentInstance)))
    (fun _ hg => hg.comp (Decodable.isSome (α := Certificate)))
    (Polynomial.C 9 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checkPoly (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := ConjunctiveQueryContainmentInstance) x <;>
      simp [conjunctiveQueryContainmentDec, hx]
  · obtain ⟨h, hhom⟩ := (contained_iff_hom (query₁ i) (query₂ i)).1 hg.2
    exact ⟨certificateOf (query₂ i).body h, check_complete hg.1 hhom,
      by simpa using length_certificateOf_le_of_decode hx hhom.2⟩

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment
