/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Monopolar graph recognition belongs to NP

The bitstring decision problem `monopolarGraphRecognitionDec` admits a polynomial-time
verifier with certificates of quadratic bit length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ## Checking both directions of each edge -/

private def Linked (E : List (ℕ × ℕ)) (x y : ℕ) : Prop := (x, y) ∈ E ∨ (y, x) ∈ E

private def allArcs (P : List Bool → List Bool → List Bool → Bool) (c e : List Bool) : Bool :=
  allF (fun k b => P k (firstFrame b) (afterFrame b) && P k (afterFrame b) (firstFrame b)) c e

private theorem allArcs_iff {e c : List Bool} {E : List (ℕ × ℕ)} (he : bitDecode e = some E)
    {P : List Bool → List Bool → List Bool → Bool} (Q : ℕ → ℕ → Prop)
    (h : ∀ x y, P c x y = true ↔ Q (decodeNat x) (decodeNat y)) :
    allArcs P c e = true ↔ ∀ x y, Linked E x y → Q x y := by
  classical
  rw [allArcs, allF_decode he (Q := fun p => decide (Q p.1 p.2 ∧ Q p.2 p.1)) ?_]
  · simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro hs x y (hxy | hyx)
      · exact (hs _ hxy).1
      · exact (hs _ hyx).2
    · exact fun hs p hp => ⟨hs _ _ (.inl hp), hs _ _ (.inr hp)⟩
  · intro b p hb
    obtain ⟨hx, hy⟩ := decode_pair_fields hb
    rw [Bool.eq_iff_iff, Bool.and_eq_true, h, h, decide_eq_true_eq,
      (Option.some.inj hx : decodeNat (firstFrame b) = p.1),
      (Option.some.inj hy : decodeNat (afterFrame b) = p.2)]

private def listed (w x : List Bool) : Bool :=
  anyF (fun u v => decide (decodeNat u = decodeNat v)) x w

private theorem listed_iff {w : List Bool} {A : List ℕ} (hw : bitDecode w = some A)
    (x : List Bool) : listed w x = true ↔ decodeNat x ∈ A := by
  rw [listed, anyF_decode hw (Q := fun a => decide (decodeNat x = a)) fun b a hb => by
    rw [(Option.some.inj hb : decodeNat b = a)]]
  simp [List.any_eq_true]

private def hasArc (e x y : List Bool) : Bool :=
  !allArcs (fun p u v => !(decide (decodeNat (firstFrame p) = decodeNat u) &&
    decide (decodeNat (afterFrame p) = decodeNat v))) (delimit x ++ y) e

private theorem hasArc_iff {e : List Bool} {E : List (ℕ × ℕ)} (he : bitDecode e = some E)
    (x y : List Bool) : hasArc e x y = true ↔ Linked E (decodeNat x) (decodeNat y) := by
  rw [hasArc, Bool.not_eq_true', ← Bool.not_eq_true,
    allArcs_iff he (fun u v => ¬(decodeNat x = u ∧ decodeNat y = v)) (by
      intro u v
      simp only [firstFrame_delimit, afterFrame_delimit, Bool.not_eq_true', ← Bool.not_eq_true,
        Bool.and_eq_true, decide_eq_true_eq])]
  exact ⟨fun h => by_contra fun hn => h fun _ _ hl ⟨rfl, rfl⟩ => hn hl,
    fun h hn => hn _ _ h ⟨rfl, rfl⟩⟩

-- The context stores the first arc `(x, y)` and the pair `(E, A)`. A second arc `(t, z)`
-- continues the walk only if `t = y`. Then `z` must be listed, equal to `x` or adjacent to `x`.
private def closeWalk (c t z : List Bool) : Bool :=
  let p := firstFrame c
  let r := afterFrame c
  !decide (decodeNat t = decodeNat (afterFrame p)) || listed (afterFrame r) z ||
    decide (decodeNat (firstFrame p) = decodeNat z) || hasArc (firstFrame r) (firstFrame p) z

private def checkArc (r x y : List Bool) : Bool :=
  let a := listed (afterFrame r) x
  let b := listed (afterFrame r) y
  !(a && b) && (a || b || allArcs closeWalk (delimit (delimit x ++ y) ++ r) (firstFrame r))

private def Passes (E : List (ℕ × ℕ)) (A : List ℕ) : Prop :=
  ∀ x y, Linked E x y → ¬(x ∈ A ∧ y ∈ A) ∧
    (x ∈ A ∨ y ∈ A ∨ ∀ z, Linked E y z → z ∈ A ∨ x = z ∨ Linked E x z)

private theorem check_iff {e w : List Bool} {E : List (ℕ × ℕ)} {A : List ℕ}
    (he : bitDecode e = some E) (hw : bitDecode w = some A) :
    allArcs checkArc (delimit e ++ w) e = true ↔ Passes E A := by
  apply allArcs_iff he
  intro x y
  simp only [checkArc, firstFrame_delimit, afterFrame_delimit]
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.or_eq_true, listed_iff hw x, listed_iff hw y,
    allArcs_iff he (fun t z => t ≠ decodeNat y ∨ z ∈ A ∨ decodeNat x = z ∨ Linked E (decodeNat x) z)
      (by intro t z; simp only [closeWalk, firstFrame_delimit, afterFrame_delimit,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        listed_iff hw, hasArc_iff he, or_assoc, ne_eq])]
  rw [or_assoc]
  refine and_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  constructor
  · exact fun h z hz => (h _ _ hz).resolve_left (not_not.mpr rfl)
  · intro h t z hz
    by_cases ht : t = decodeNat y
    · exact .inr (h z (ht ▸ hz))
    · exact .inl ht

/-! ## Correctness of the partition check -/

private theorem cluster_of_two_steps {V : Type*} {G : SimpleGraph V}
    (h : ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w) :
    ClusterDeletion.IsClusterGraph G := by
  rintro u w hne ⟨p⟩
  induction p with
  | nil => exact (hne rfl).elim
  | @cons u v w huv _ ih =>
    by_cases hvw : v = w
    · exact hvw ▸ huv
    · exact h u v w huv (ih hvw) hne

private theorem feasible_of_passes {i : MonopolarGraphRecognitionInstance} {A : List ℕ}
    (h : Passes i.2 A) : MonopolarGraphRecognitionFeasible i := by
  let S : Set (Fin i.1) := {v | v.val ∈ A}
  refine ⟨S, ?_, cluster_of_two_steps ?_⟩
  · intro u hu v hv _ huv
    exact (h u v huv.2).1 ⟨hu, hv⟩
  · intro u v z huv hvz hne
    have hc := ((h u.val v.val huv.2).2.resolve_left u.property).resolve_left v.property
    have hz := (hc z.val hvz.2).resolve_left z.property
    have hn : u.val ≠ z.val := fun he => hne (Subtype.ext he)
    exact ⟨hn, hz.resolve_left (fun he => hn (Fin.ext he))⟩

private theorem passes_of_partition {i : MonopolarGraphRecognitionInstance} (hi : WellFormed i)
    {S : Set (Fin i.1)} (hs : (Graph i).IsIndepSet S)
    (hc : ClusterDeletion.IsClusterGraph ((Graph i).induce Sᶜ)) {A : List ℕ}
    (ha : ∀ u v, (Graph i).Adj u v → (u.val ∈ A ↔ u ∈ S)) : Passes i.2 A := by
  have liftEdge : ∀ x y, Linked i.2 x y →
      ∃ u v, (Graph i).Adj u v ∧ u.val = x ∧ v.val = y := by
    have f : ∀ x y, (x, y) ∈ i.2 → ∃ u v, (Graph i).Adj u v ∧ u.val = x ∧ v.val = y := by
      intro x y hxy
      obtain ⟨hx, hy, hne, -⟩ := hi.2 _ hxy
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨fun e => hne (congrArg Fin.val e), .inl hxy⟩, rfl, rfl⟩
    rintro x y (h | h)
    · exact f x y h
    · obtain ⟨v, u, hvu, hy, hx⟩ := f _ _ h
      exact ⟨u, v, hvu.symm, hx, hy⟩
  intro x y hxy
  obtain ⟨u, v, huv, rfl, rfl⟩ := liftEdge _ _ hxy
  rw [ha u v huv, ha v u huv.symm]
  refine ⟨fun h => hs h.1 h.2 huv.ne huv, ?_⟩
  apply or_iff_not_imp_left.mpr
  intro hu
  apply or_iff_not_imp_left.mpr
  intro hv z hyz
  obtain ⟨t, s, hts, ht, rfl⟩ := liftEdge _ _ hyz
  obtain rfl := Fin.ext ht
  rw [ha s t hts.symm]
  apply or_iff_not_imp_left.mpr
  intro hsz
  apply or_iff_not_imp_left.mpr
  intro hne
  let G := (Graph i).induce Sᶜ
  have h₁ : G.Adj ⟨u, hu⟩ ⟨t, hv⟩ := huv
  have h₂ : G.Adj ⟨t, hv⟩ ⟨s, hsz⟩ := hts
  exact (hc _ _ (fun h => hne (congrArg (fun a : ↥(Sᶜ) => a.val.val) h))
    (h₁.reachable.trans h₂.reachable)).2

/-! ## Verification on bit strings -/

open GraphColoring.Verification

-- Give each vertex its own index as its color. In particular the two colors for each edge
-- are exactly the two fields of that edge, so the verifier needs no extra certificate.
private def graphOK (x : List Bool) : Bool :=
  gcCheck (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) (afterFrame x)

private theorem graphOK_iff {x : List Bool} {i : MonopolarGraphRecognitionInstance}
    (hx : bitDecode x = some i) : graphOK x = true ↔ WellFormed i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hd : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [graphOK, gcCheck, hd, he]
  constructor
  · exact fun h => (sound h).1
  · rintro ⟨hnd, hE⟩
    have hr : recs E E = E.map fun p => (p.1, p.2, p) := by simpa using recs_map E id
    simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, true_and, Bool.or_eq_true, bne_iff_ne,
      List.all_eq_true, allPairs_iff, List.pairwise_map]
    refine ⟨⟨em _, ?_⟩, ?_⟩
    · intro r h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hu, hv, hn, -⟩ := hE p hp
      exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hn, hn⟩
    · refine hnd.imp_of_mem fun {p q} hp hq hpq => ?_
      rw [pairOk_iff]
      exact ⟨fun h => hpq (Prod.ext h.1 h.2), fun h => (hE q hq).2.2.2
        ((show p = (q.2, q.1) from Prod.ext h.1 h.2) ▸ hp), id, id, id, id⟩

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MonopolarGraphRecognitionInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && graphOK q.1 &&
    allArcs checkArc (delimit (afterFrame q.1) ++ q.2) (afterFrame q.1)

private theorem polyAllArcs {P : List Bool → List Bool → List Bool → Bool}
    (h : ∀ {c x y : List Bool → List Bool}, IsPolyTime c → IsPolyTime x → IsPolyTime y →
      IsPolyTime fun s => P (c s) (x s) (y s)) {c e : List Bool → List Bool}
    (hc : IsPolyTime c) (he : IsPolyTime e) : IsPolyTime fun s => allArcs P (c s) (e s) := by
  unfold allArcs
  apply polyAllF _ hc he
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (h polyFirstFrame hu hv) (h polyFirstFrame hv hu)

private theorem polyListed {w x : List Bool → List Bool} (hw : IsPolyTime w) (hx : IsPolyTime x) :
    IsPolyTime fun s => listed (w s) (x s) := by
  unfold listed
  apply polyAnyF _ hx hw
  exact polyNatEq polyFirstFrame polyAfterFrame

private theorem polyCloseWalk {c t z : List Bool → List Bool} (hc : IsPolyTime c)
    (ht : IsPolyTime t) (hz : IsPolyTime z) : IsPolyTime fun s => closeWalk (c s) (t s) (z s) := by
  have hp := hc.comp polyFirstFrame
  have hr := hc.comp polyAfterFrame
  have hx := hp.comp polyFirstFrame
  have hy := hp.comp polyAfterFrame
  refine combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyNatEq ht hy))
    (polyListed (hr.comp polyAfterFrame) hz)) (polyNatEq hx hz)) ?_
  unfold hasArc
  apply polyNotB
  apply polyAllArcs _ (polyPack hx hz) (hr.comp polyFirstFrame)
  intro _ _ _ hq hu hv
  exact polyNotB (combine Bool.and (polyNatEq (hq.comp polyFirstFrame) hu)
    (polyNatEq (hq.comp polyAfterFrame) hv))

private theorem polyCheckArc {r x y : List Bool → List Bool} (hr : IsPolyTime r)
    (hx : IsPolyTime x) (hy : IsPolyTime y) : IsPolyTime fun s => checkArc (r s) (x s) (y s) := by
  have ha := polyListed (hr.comp polyAfterFrame) hx
  have hb := polyListed (hr.comp polyAfterFrame) hy
  exact combine Bool.and (polyNotB (combine Bool.and ha hb)) (combine Bool.or
    (combine Bool.or ha hb) (polyAllArcs (P := closeWalk) polyCloseWalk
      (polyPack (polyPack hx hy) hr) (hr.comp polyFirstFrame)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := hx.comp polyAfterFrame
  have hg := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck
  have hi : PolyDecodable MonopolarGraphRecognitionInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have ha := polyDecodable_list polyDecodable_nat
  have hp := combine Bool.and (combine Bool.and (combine Bool.and (hi _ hx) (ha _ hw)) hg)
    (polyAllArcs (P := checkArc) polyCheckArc (polyPack he hw) he)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hp ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, graphOK]

/-! ## A certificate of quadratic bit length -/

private noncomputable def bound : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1)

private theorem short_certificate {x : List Bool} {i : MonopolarGraphRecognitionInstance}
    (hx : bitDecode x = some i) (hi : WellFormed i) (hf : MonopolarGraphRecognitionFeasible i) :
    ∃ A : List ℕ, (bitEncode A).length ≤ bound.eval x.length ∧ Passes i.2 A := by
  classical
  obtain ⟨S, hs, hc⟩ := hf
  let ends := i.2.map Prod.fst ++ i.2.map Prod.snd
  let A := ends.filter fun a => decide (∃ u ∈ S, u.val = a)
  have hmem (a : ℕ) : a ∈ A ↔ a ∈ ends ∧ ∃ u ∈ S, u.val = a := by simp [A]
  refine ⟨A, ?_, passes_of_partition hi hs hc ?_⟩
  · have hn : i.1.size ≤ x.length + 1 := by
      have h : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
      rw [← h, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      have := length_frames x
      omega
    have he : i.2.length ≤ x.length := decoded_snd_list_length_le hx
    have ha : A.length ≤ 2 * x.length := by
      apply List.length_filter_le _ _ |>.trans
      simp only [ends, List.length_append, List.length_map]
      omega
    simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one]
    refine (list_nat_encode_length_le A (x.length + 1) ?_).trans (Nat.mul_le_mul_right _ ha)
    intro a h
    obtain ⟨u, -, rfl⟩ := ((hmem a).mp h).2
    exact (Nat.size_le_size u.isLt.le).trans hn
  · intro u v huv
    rw [hmem]
    constructor
    · rintro ⟨-, t, ht, htu⟩
      exact (Fin.ext htu : t = u) ▸ ht
    · intro hu
      refine ⟨?_, u, hu, rfl⟩
      rcases huv.2 with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem h)
      · exact List.mem_append_right _ (List.mem_map_of_mem h)

/-- **MONOPOLAR GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem monopolarGraphRecognition_mem_NP :
    monopolarGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MonopolarGraphRecognitionInstance) x with
  | none => simp [monopolarGraphRecognitionDec, verify, hx]
  | some i =>
    have he := (decode_pair_fields hx).2
    simp only [monopolarGraphRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨A, hb, ha⟩ := short_certificate hx hi hf
      refine ⟨bitEncode A, hb, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
        Bool.and_eq_true, graphOK_iff hx, check_iff he (bitDecode_bitEncode A)]
      exact ⟨hi, ha⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
        graphOK_iff hx] at hv
      obtain ⟨⟨hw, hi⟩, h⟩ := hv
      obtain ⟨A, ha⟩ := Option.isSome_iff_exists.mp hw
      exact ⟨hi, feasible_of_passes ((check_iff he ha).mp h)⟩

end MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition
