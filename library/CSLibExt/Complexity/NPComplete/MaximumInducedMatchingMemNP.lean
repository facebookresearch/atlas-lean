/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM INDUCED MATCHING belongs to NP

Source:
L. J. Stockmeyer and V. V. Vazirani, "NP-completeness of some generalizations of the maximum
matching problem", Information Processing Letters 15 (1982), 14-19; K. Cameron, "Induced
matchings", Discrete Applied Mathematics 24 (1989), 97-102 (NP-completeness for bipartite
graphs, polynomial for chordal graphs).
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MAXIMUM INDUCED MATCHING belongs to NP

A certificate is a list `M` of edges, the matching. The check `check i M` asks that the instance
`(n, E, K)` is well formed, that `M` has no repeated entries and lists only edges of `E`, that
`K ≤ |M|`, and that no edge of `E` joins an endpoint of one edge of `M` to an endpoint of a
different edge of `M`. Applied to an edge of `M` itself, the last condition also says that two
different edges of `M` share no endpoint, so the check does not test that separately.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and an
  induced matching of at least `K` edges, the edges of `E` that `M` lists, in the order of `E`;
  and a well-formed instance with such a matching passes the certificate of the matching, which
  has at most `8 |x|` bits on an encoding `x` of the instance (`length_certificate_le`).
* `checkPoly`: the decoded tests compare endpoints and quantify over the edge lists.
  `MinimumEquivalentDigraph.exists_polyNodupPairs` checks for repetitions even when equal
  endpoints have different binary encodings.
* `maximumInducedMatching_mem_NP`: MAXIMUM INDUCED MATCHING belongs to NP.

The certificate type follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The check on decoded instances -/

/-- The certificate: the edges of an induced matching. -/
private abbrev Certificate := List (ℕ × ℕ)

-- The edge `e` joins an endpoint of `e₁` to an endpoint of `e₂`.
private def joins (e e₁ e₂ : ℕ × ℕ) : Bool :=
  (decide (e.1 = e₁.1) || decide (e.1 = e₁.2)) && (decide (e.2 = e₂.1) || decide (e.2 = e₂.2)) ||
    (decide (e.2 = e₁.1) || decide (e.2 = e₁.2)) && (decide (e.1 = e₂.1) || decide (e.1 = e₂.2))

/-- The check of a certificate against a decoded instance `(n, E, K)`: every edge of `E` has
endpoints below `n` that differ and does not occur reversed in `E`, neither `E` nor `M` has
repeated entries, every edge of `M` is an edge of `E`, `K ≤ |M|`, and no edge of `E` joins an
endpoint of one edge of `M` to an endpoint of a different edge of `M`. -/
private def check (i : MaximumInducedMatchingInstance) (M : Certificate) : Bool :=
  (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2.1)) &&
    decide i.2.1.Nodup && decide M.Nodup && (M.all fun e => decide (e ∈ i.2.1)) &&
    decide (i.2.2 ≤ M.length) &&
    i.2.1.all fun e => M.all fun e₁ => M.all fun e₂ => decide (e₁ = e₂) || !joins e e₁ e₂

private theorem joins_iff {e e₁ e₂ : ℕ × ℕ} : joins e e₁ e₂ = true ↔
    ((e.1 = e₁.1 ∨ e.1 = e₁.2) ∧ (e.2 = e₂.1 ∨ e.2 = e₂.2) ∨
      (e.2 = e₁.1 ∨ e.2 = e₁.2) ∧ (e.1 = e₂.1 ∨ e.1 = e₂.2)) := by
  simp [joins]

/-- **Soundness.** A passing certificate gives a well-formed instance with an induced matching of
at least `K` edges: the edges of `E` that `M` lists, in the order of `E`. -/
private theorem check_sound {i : MaximumInducedMatchingInstance} {M : Certificate}
    (h : check i M = true) : WellFormed i ∧ MaximumInducedMatchingFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hedge, hE⟩, hM⟩, hsub⟩, hK⟩, hind⟩ := h
  refine ⟨⟨hE, fun e he => ?_⟩, E.filter (fun f => decide (f ∈ M)), List.filter_sublist, ?_, ?_,
    ?_⟩
  · obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hedge e he
    exact ⟨h₁, h₂, h₃, h₄⟩
  · -- the filtered list has the elements of `M`, without repetitions, so its length is `|M|`
    have hperm : (E.filter fun f => decide (f ∈ M)).Perm M := by
      refine (List.perm_ext_iff_of_nodup (hE.sublist List.filter_sublist) hM).mpr fun a => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
    rw [hperm.length_eq]
    exact hK
  · -- the induced condition at the edge `e₁` itself: `e₁` meets `e₂` in no endpoint
    intro e₁ he₁ e₂ he₂ hne
    simp only [List.mem_filter, decide_eq_true_eq] at he₁ he₂
    rcases hind e₁ he₁.1 e₁ he₁.2 e₂ he₂.2 with h | h
    · exact absurd h hne
    · have hj : ¬ ((e₁.1 = e₁.1 ∨ e₁.1 = e₁.2) ∧ (e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) ∨
          (e₁.2 = e₁.1 ∨ e₁.2 = e₁.2) ∧ (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2)) := fun hj =>
        absurd (joins_iff.mpr hj) (by simp [h])
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> exact hj (by tauto)
  · intro e he e₁ he₁ e₂ he₂ hne
    simp only [List.mem_filter, decide_eq_true_eq] at he₁ he₂
    rcases hind e he e₁ he₁.2 e₂ he₂.2 with h | h
    · exact absurd h hne
    · exact fun hj => absurd (joins_iff.mpr hj) (by simp [h])

/-- **Completeness.** A well-formed instance with an induced matching of at least `K` edges passes
the certificate of the matching. -/
private theorem check_complete {i : MaximumInducedMatchingInstance} (hw : WellFormed i)
    {M : List (ℕ × ℕ)} (hsub : M.Sublist i.2.1) (hK : i.2.2 ≤ M.length)
    (hind : ∀ e ∈ i.2.1, ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      ¬ ((e.1 = e₁.1 ∨ e.1 = e₁.2) ∧ (e.2 = e₂.1 ∨ e.2 = e₂.2) ∨
        (e.2 = e₁.1 ∨ e.2 = e₁.2) ∧ (e.1 = e₂.1 ∨ e.1 = e₂.2))) :
    check i M = true := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hE, hedge⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨fun e he => ?_, hE⟩, hE.sublist hsub⟩, fun e he => hsub.subset he⟩, hK⟩,
    fun e he e₁ he₁ e₂ he₂ => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hedge e he
    exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  · by_cases hne : e₁ = e₂
    · exact Or.inl hne
    · right
      cases hj : joins e e₁ e₂
      · rfl
      · exact absurd (joins_iff.mp hj) (hind e he e₁ he₁ e₂ he₂ hne)

/-! ### Polynomial-time tests on decoded inputs -/

open DecodedInputTests

private theorem checkPoly :
    Checks (fun z : MaximumInducedMatchingInstance × Certificate => check z.1 z.2 = true) := by
  have h : Reads (fun z : MaximumInducedMatchingInstance × Certificate => z) := Reads.self
  have hn := h.fst.fst
  have hE := h.fst.snd.fst
  have hM := h.snd
  have nodup {f : MaximumInducedMatchingInstance × Certificate → Certificate} (hf : Reads f) :
      Checks (fun z => (f z).Nodup) := by
    obtain ⟨F, hF, hd⟩ := hf
    obtain ⟨P, hP, hp⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
    exact ⟨_, hF.comp hP, fun hx => hp _ _ (hd hx)⟩
  have induced {α : Type} [enc : BitstringEncoding α] {e a b : α → ℕ × ℕ}
      (he : Reads e) (ha : Reads a) (hb : Reads b) :
      Checks (fun z => a z = b z ∨ ¬ joins (e z) (a z) (b z) = true) := by
    have endpoint {v : α → ℕ} {f : α → ℕ × ℕ} (hv : Reads v) (hf : Reads f) :=
      (Checks.eq hv hf.fst).or (Checks.eq hv hf.snd)
    simp only [Prod.ext_iff, joins_iff]
    apply Checks.or ((Checks.eq ha.fst hb.fst).and (Checks.eq ha.snd hb.snd))
    exact (((endpoint he.fst ha).and (endpoint he.snd hb)).or
      ((endpoint he.snd ha).and (endpoint he.fst hb))).not
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq, and_assoc]
  apply Checks.and
  · apply Checks.all hE
    apply Checks.and (Checks.lt Reads.self.snd.fst hn.lift)
    apply Checks.and (Checks.lt Reads.self.snd.snd hn.lift)
    apply Checks.and (Checks.eq Reads.self.snd.fst Reads.self.snd.snd).not
    exact (Checks.edge hE.lift Reads.self.snd.snd Reads.self.snd.fst).not
  apply Checks.and (nodup hE)
  apply Checks.and (nodup hM)
  apply Checks.and
  · apply Checks.all hM
    exact Checks.edge hE.lift Reads.self.snd.fst Reads.self.snd.snd
  apply Checks.and (Decoded.Test.le h.fst.snd.snd (Decoded.Readable.len hM))
  apply Checks.all hE
  apply Checks.all hM.lift
  apply Checks.all hM.lift.lift
  exact induced Reads.self.fst.fst.snd Reads.self.fst.snd Reads.self.snd

/-! ### The certificate is short -/

-- A list of pairs is encoded in twice as many bits as its first components and once as many as
-- its second components.
private theorem length_encode_pairs (l : List (ℕ × ℕ)) :
    (bitEncode l).length =
      2 * (bitEncode (l.map Prod.fst)).length + (bitEncode (l.map Prod.snd)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, length_bitEncode_cons, length_bitEncode_prod]
    omega

/-- **The certificate is short.** An induced matching, a sublist of the edge list, is encoded in at
most `8 |x|` bits on an encoding `x` of the instance. -/
private theorem length_certificate_le {x : List Bool} {i : MaximumInducedMatchingInstance}
    (hx : bitDecode x = some i) {M : List (ℕ × ℕ)} (hsub : M.Sublist i.2.1) :
    (bitEncode M).length ≤ 8 * x.length := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  have hp := Cslib.Complexity.PolynomialEncoding.ListNatPair.projection_length_le hE
  have h₁ := length_frames (afterFrame x)
  have h₂ := length_afterFrame_le x
  have h₃ := length_bitEncode_sublist hsub
  rw [length_encode_pairs E] at h₃
  omega

/-- **MAXIMUM INDUCED MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumInducedMatching_mem_NP :
    maximumInducedMatchingDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MaximumInducedMatchingFeasible i)
    (check := fun i M => check i M = true)
    (fun _ h => h.comp Decodable.isSome) (fun _ h => h.comp Decodable.isSome)
    (Polynomial.C 8 * Polynomial.X) (fun x => ?_) checkPoly (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := MaximumInducedMatchingInstance) x <;>
      simp [maximumInducedMatchingDec, hx]
  · rintro x i hx ⟨hw, M, hsub, hK, -, hind⟩
    exact ⟨M, check_complete hw hsub hK hind, by simpa using length_certificate_le hx hsub⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

