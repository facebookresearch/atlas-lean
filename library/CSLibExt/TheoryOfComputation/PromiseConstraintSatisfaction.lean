/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Promise constraint satisfaction

The decision-to-search reduction checks a table without enumerating the domain, whose size
is given in binary. We also identify the instances for a pair of cliques with approximate
graph colouring, including graphs with no vertices.

The specification assumes well-formed templates throughout. Only the target's well-formedness
is needed for validation, and the diagonal identity holds for any Boolean decision function.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.PCSP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.CSP
open MetaMathlibExt.Complexity.NPComplete.GraphColoring

/-- For templates `A` and `B`, a bitstring `x` lies in the promise of `PCSP(A, B)` when the
`CSP(A)` decision problem accepts it (it encodes a well-formed structure over the signature of
`A` that maps homomorphically to `A`) or the `CSP(B)` decision problem rejects it (undecodable
and malformed bitstrings included, following the convention of `cspDec`). -/
def pcspPromise (A B : FinRelStruct) (x : List Bool) : Prop :=
  cspDec A x = true ∨ cspDec B x = false

/-- A decision problem `D` solves `PCSP(A, B)` when it accepts every bitstring that the
`CSP(A)` decision problem accepts and rejects every bitstring that the `CSP(B)` decision problem
rejects; other bitstrings may get either answer. -/
def pcspDecisionSolves (A B : FinRelStruct) (D : DecisionProblem) : Prop :=
  ∀ x, (cspDec A x = true → D x = true) ∧
    (cspDec B x = false → D x = false)

/-- A finite homomorphism table with default image zero. Isolated domain elements
need no table entry because the templates have nonempty domains. -/
def pcspWitness (X B : FinRelStruct) (w : List (ℕ × ℕ)) : Prop :=
  IsHom X B (fun v => (w.lookup v).getD 0)

/-- A total search procedure must return a homomorphism to `B` on every input
promised to have a homomorphism to `A`; its other outputs are unrestricted. -/
def pcspSearchSolves (A B : FinRelStruct)
    (S : List Bool → List (ℕ × ℕ)) : Prop :=
  ∀ (x : List Bool) (X : FinRelStruct), bitDecode x = some X →
    StructWellFormed X → X.1 = A.1 → HomExists X A →
      pcspWitness X B (S x)

open Classical in
/-- For a target `B`, the validator accepts a pair `(x, w)` exactly when `x` decodes to a
well-formed structure `X` over the signature of `B` and the table `w` witnesses a homomorphism
`X → B` (in the sense of `pcspWitness`); it rejects every other pair. -/
noncomputable def pcspValidate (B : FinRelStruct)
    (p : List Bool × List (ℕ × ℕ)) : Bool :=
  match bitDecode (α := FinRelStruct) p.1 with
  | some X => decide (StructWellFormed X ∧ X.1 = B.1 ∧ pcspWitness X B p.2)
  | none => false

/-- The decision procedure obtained by one search call followed by validation. -/
noncomputable def pcspDecisionFromSearch (B : FinRelStruct)
    (S : List Bool → List (ℕ × ℕ)) : DecisionProblem :=
  fun x => pcspValidate B (x, S x)

/-- The complete graph `K_k` as a relational template. -/
def cliqueTemplate (k : ℕ) : FinRelStruct :=
  graphTemplate k ((List.range k).flatMap fun u =>
    ((List.range k).filter fun v => u < v).map fun v => (u, v))

/-- Translate a graph instance to a relational structure, adding an isolated vertex
so the empty graph also has a nonempty relational domain. -/
def graphPcspInstance (i : GraphColoringInstance) : FinRelStruct :=
  graphTemplate (i.1 + 1) i.2.1

/-! ### Validation in polynomial time -/

section Validation

open Computability Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- The first frame holds the key. Drop a table entry only if its key differs: a later
-- occurrence must never override the first, even on unpromised inputs.
private def seek (s : Bits) : Bits :=
  if decide (decodeNat (firstFrame s) = decodeNat (firstFrame (firstFrame (afterFrame s)))) then s
  else delimit (firstFrame s) ++ afterFrame (afterFrame s)

private def readValue (s : Bits) : Bits := afterFrame (firstFrame (afterFrame s))

private def lookupBits (v w : Bits) : Bits :=
  let s := delimit v ++ w
  readValue (seek^[(bitEncode s).length + 1] s)

private theorem seek_correct (v : Bits) (w : List (ℕ × ℕ)) (k : ℕ) (hk : w.length ≤ k) :
    decodeNat (readValue (seek^[k] (delimit v ++ bitEncode w))) =
      (w.lookup (decodeNat v)).getD 0 := by
  induction w generalizing k with
  | nil =>
    have h : seek (delimit v ++ []) = delimit v ++ [] := by
      simp only [seek, firstFrame_delimit, afterFrame_delimit, afterFrame_nil, ite_self]
    change decodeNat (readValue (seek^[k] (delimit v ++ []))) = 0
    rw [Function.iterate_fixed h]
    simp only [readValue, afterFrame_delimit, firstFrame_nil, afterFrame_nil]
    rfl
  | cons p w ih =>
    obtain ⟨a, b⟩ := p
    let y := delimit (delimit (encodeNat a) ++ encodeNat b) ++ bitEncode w
    change decodeNat (readValue (seek^[k] (delimit v ++ y))) = _
    by_cases hv : decodeNat v = a
    · have h : seek (delimit v ++ y) = delimit v ++ y := by
        simp only [seek, y, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hv,
          decide_true, ite_true]
      rw [Function.iterate_fixed h]
      simp only [readValue, y, afterFrame_delimit, firstFrame_delimit, decode_encodeNat,
        List.lookup_cons, hv, beq_self_eq_true, Option.getD_some]
    · cases k with
      | zero => simp at hk
      | succ k =>
        have h : seek (delimit v ++ y) = delimit v ++ bitEncode w := by
          simp only [seek, y, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hv,
            decide_false, Bool.false_eq_true, ite_false]
        rw [Function.iterate_succ_apply, h, ih k (by simpa using hk)]
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hv]

private theorem lookupBits_eq (v : Bits) (w : List (ℕ × ℕ)) :
    decodeNat (lookupBits v (bitEncode w)) = (w.lookup (decodeNat v)).getD 0 := by
  apply seek_correct
  have := decoded_list_length_le (bitDecode_bitEncode w)
  rw [length_bitEncode_bits, List.length_append]
  omega

private theorem polyLookupBits {v w : Bits → Bits} (hv : IsPolyTime v) (hw : IsPolyTime w) :
    IsPolyTime fun s => lookupBits (v s) (w s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hs : IsPolyTime seek := polyIte (polyNatEq hf ((ha.comp hf).comp hf)) hid
    (polyPack hf (ha.comp ha))
  have hi := hs.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have := length_afterFrame_le (afterFrame s)
    unfold seek
    split
    · omega
    · rw [List.length_append, length_delimit]
      omega)
  exact ((polyPack hv hw).comp hi).comp ((ha.comp hf).comp ha)

-- All frame loops below compare decoded values, not the possibly noncanonical input bits.
private theorem nat_of_decode {p : Bits} {n : ℕ} (h : bitDecode p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem all_iff {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {P : Bits → Bits → Bool} {c x : Bits} {as : List α} (h : bitDecode x = some as)
    (Q : α → Prop) (hp : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h (fun b a hb =>
    Bool.eq_iff_iff.mpr (by simpa using hp b a hb))]
  simp [List.all_eq_true]

private theorem map_iff {P : Bits → Bits → Bits → Bool} {c x y : Bits} {as bs : List ℕ}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs) (f : ℕ → ℕ)
    (hp : ∀ a b, P c a b = decide (f (decodeNat a) = decodeNat b)) :
    all2 P c x y = true ↔ as.map f = bs := by
  rw [all2_decode (Q := fun a b => decide (f a = b)) hx hy (fun a b _ _ ha hb => by
    rw [hp, nat_of_decode ha, nat_of_decode hb])]
  clear hx hy
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      rw [List.map_cons, List.cons.injEq, ← ih]
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq]
      tauto

private def entryOK (m : ℕ) (nw p : Bits) : Bool :=
  !decide (decodeNat (firstFrame p) < decodeNat (firstFrame nw)) ||
    decide (decodeNat (lookupBits (firstFrame p) (afterFrame nw)) < decodeNat (encodeNat m))

private def matchesImage (wt u : Bits) : Bool :=
  all2 (fun w v a => decide (decodeNat (lookupBits v w) = decodeNat a))
    (firstFrame wt) (afterFrame wt) u

private def tupleOK (targets : List (List ℕ)) (nw t : Bits) : Bool :=
  allF (fun n v => decide (decodeNat v < decodeNat n)) (firstFrame nw) t &&
    anyF matchesImage (delimit (afterFrame nw) ++ t) (bitEncode targets)

-- A tuple has the required arity as soon as its image belongs to the corresponding
-- relation of the well-formed target. The number of relations to check is fixed by `B`.
private def validate (B : FinRelStruct) (x w : Bits) : Bool :=
  let n := firstFrame (afterFrame x)
  let rs := afterFrame (afterFrame x)
  (bitDecode (α := FinRelStruct) x).isSome &&
    all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] (firstFrame x) (bitEncode B.1) &&
    decide (decodeNat [] < decodeNat n) && frameCountEq (encodeNat B.1.length) rs &&
    allF (entryOK B.2.1) (delimit n ++ w) w &&
    (List.range B.1.length).all fun r =>
      allF (tupleOK (B.2.2.getD r [])) (delimit n ++ w) (frameAt (encodeNat r) rs)

-- It suffices to check keys that occur: every other vertex maps to zero.
private theorem entries_iff (n : Bits) (w : List (ℕ × ℕ)) {m : ℕ} (hm : 0 < m) :
    allF (entryOK m) (delimit n ++ bitEncode w) (bitEncode w) = true ↔
      ∀ v, v < decodeNat n → (w.lookup v).getD 0 < m := by
  rw [all_iff (bitDecode_bitEncode w) (fun p => p.1 < decodeNat n → (w.lookup p.1).getD 0 < m)
    (fun p _ hp => by
      have h := nat_of_decode (decode_pair_fields hp).1
      simp only [entryOK, firstFrame_delimit, afterFrame_delimit, lookupBits_eq, h,
        decode_encodeNat, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, imp_iff_not_or])]
  constructor
  · intro h v hv
    cases he : w.lookup v with
    | none => exact hm
    | some a =>
      obtain ⟨l, r, hl, -⟩ := List.lookup_eq_some_iff.mp he
      have := h (v, a) (by rw [hl]; simp) hv
      simpa [he] using this
  · exact fun h p _ => h p.1

private theorem tuple_iff (n : Bits) (w : List (ℕ × ℕ)) (targets : List (List ℕ))
    {t : Bits} {vs : List ℕ} (ht : bitDecode t = some vs) :
    tupleOK targets (delimit n ++ bitEncode w) t = true ↔
      (∀ v ∈ vs, v < decodeNat n) ∧ vs.map (fun v => (w.lookup v).getD 0) ∈ targets := by
  simp only [tupleOK, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true]
  rw [all_iff ht (fun v => v < decodeNat n) (fun _ _ hv => by simp [nat_of_decode hv])]
  have h (u : Bits) (us : List ℕ) (hu : bitDecode u = some us) :
      matchesImage (delimit (bitEncode w) ++ t) u =
        decide (vs.map (fun v => (w.lookup v).getD 0) = us) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, matchesImage, firstFrame_delimit, afterFrame_delimit]
    exact map_iff ht hu _ (fun a b => by rw [lookupBits_eq])
  rw [anyF_decode (bitDecode_bitEncode targets) h]
  simp [List.any_eq_true]

private theorem validate_eq {B : FinRelStruct} (hB : TemplateWellFormed B) (x : Bits)
    (w : List (ℕ × ℕ)) : validate B x (bitEncode w) = pcspValidate B (x, w) := by
  rw [Bool.eq_iff_iff, pcspValidate]
  cases hx : bitDecode (α := FinRelStruct) x with
  | none => simp [validate, hx]
  | some X =>
    obtain ⟨hs, hrest⟩ := decode_pair_fields hx
    obtain ⟨hn, hr⟩ := decode_pair_fields hrest
    simp only [validate, hx, Option.isSome_some, Bool.and_eq_true, true_and,
      frameCountEq_decode hr, decode_encodeNat, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, entries_iff _ _ hB.2.1, nat_of_decode hn]
    rw [map_iff hs (bitDecode_bitEncode B.1) id (fun _ _ => rfl), List.map_id]
    change (((X.1 = B.1 ∧ 0 < X.2.1) ∧ X.2.2.length = B.1.length) ∧ _) ∧ _ ↔ _
    have rows (hlen : X.2.2.length = B.1.length) (r : ℕ) (h : r < B.1.length) :
        allF (tupleOK (B.2.2.getD r [])) (delimit (firstFrame (afterFrame x)) ++ bitEncode w)
          (frameAt (encodeNat r) (afterFrame (afterFrame x))) = true ↔
        ∀ t ∈ X.2.2.getD r [], (∀ v ∈ t, v < X.2.1) ∧
          t.map (fun v => (w.lookup v).getD 0) ∈ B.2.2.getD r [] := by
      have hidx : decodeNat (encodeNat r) < X.2.2.length := by rwa [decode_encodeNat, hlen]
      have hd := frameAt_decode hr hidx
      rw [← List.getD_eq_getElem _ [] hidx, decode_encodeNat] at hd
      exact all_iff hd _ (fun _ _ ht => by rw [tuple_iff _ _ _ ht, nat_of_decode hn])
    constructor
    · rintro ⟨⟨⟨⟨hsig, hpos⟩, hlen⟩, hv⟩, ht⟩
      have hrel (r : ℕ) (h : r < X.1.length) :=
        (rows hlen r (hsig ▸ h)).mp (ht r (hsig ▸ h))
      refine ⟨⟨hsig.symm ▸ hB.1, hpos, hlen.trans (congrArg List.length hsig.symm), ?_⟩,
        hsig, hv, hsig, fun r h t hm => (hrel r h t hm).2⟩
      intro r h t hm
      obtain ⟨hb, hu⟩ := hrel r h t hm
      have hlen' := (hB.2.2.2 r (hsig ▸ h) _ hu).1
      exact ⟨by rw [hsig]; simpa using hlen', hb⟩
    · rintro ⟨hX, hsig, hv, -, ht⟩
      have hlen := hX.2.2.1.trans (congrArg List.length hsig)
      refine ⟨⟨⟨⟨hsig, hX.2.1⟩, hlen⟩, hv⟩, fun r h => (rows hlen r h).mpr ?_⟩
      rw [← hsig] at h
      exact fun t hm => ⟨(hX.2.2.2 r h t hm).2, ht r h t hm⟩

private theorem polyDecision {B : FinRelStruct} (hB : TemplateWellFormed B)
    {S : Bits → List (ℕ × ℕ)} (hS : IsPolyTime S) : IsPolyTime (pcspDecisionFromSearch B S) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hn := ha.comp hf
  have hrs := ha.comp ha
  have hw := hS.comp polyEncode
  have hnw := polyPack hn hw
  have hd : PolyDecodable FinRelStruct := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat))))
  have he : IsPolyTime fun s => entryOK B.2.1 (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatLt hn (hf.comp hf)))
      (polyNatLt (polyLookupBits hn (hf.comp ha)) (polyConst _))
  have hi : IsPolyTime fun s => matchesImage (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun w v a => decide (decodeNat (lookupBits v w) = decodeNat a))
      (polyNatEq (polyLookupBits hn hf) hrs) (hf.comp hf) (hf.comp ha) ha
  have ht (us : List (List ℕ)) : IsPolyTime fun s => tupleOK us (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAllF (P := fun n v => decide (decodeNat v < decodeNat n))
      (polyNatLt ha hf) (hf.comp hf) ha) (polyAnyF hi (polyPack (hf.comp ha) ha) (polyConst _))
  have hrows (rs : List ℕ) : IsPolyTime fun s => rs.all fun r =>
      allF (tupleOK (B.2.2.getD r [])) (delimit (firstFrame (afterFrame s)) ++ bitEncode (S s))
        (frameAt (encodeNat r) (afterFrame (afterFrame s))) := by
    induction rs with
    | nil => exact polyHead (polyConst [true])
    | cons r rs ih =>
      exact combine Bool.and (polyAllF (ht _) hnw (polyFrameAt (polyConst (encodeNat r)) hrs)) ih
  have hsig := polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
    (polyNatEq hn hrs) (polyConst []) hf (polyConst (bitEncode B.1))
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h : IsPolyTime fun s => validate B s (bitEncode (S s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (hd _ hid) hsig) (polyNatLt (polyConst []) hn))
      (polyFrameCountEq (polyConst _) hrs)) (polyAllF he hnw hw)) (hrows _)
  simp only [validate_eq hB] at h
  exact h

end Validation

/-! ### Homomorphism tables and the reduction of decision to search -/

private theorem accepts {X A : FinRelStruct} (hX : StructWellFormed X) (hs : X.1 = A.1) :
    cspDec A (bitEncode X) = true ↔ HomExists X A := by
  simp [cspDec, hX, hX.2.1, hs]

private theorem table {X A B : FinRelStruct} (hX : StructWellFormed X)
    (hXA : HomExists X A) (hAB : HomExists A B) : ∃ w, pcspWitness X B w := by
  obtain ⟨f, hf, h₁, ht⟩ := hXA
  obtain ⟨g, hg, h₂, hu⟩ := hAB
  let row := fun v => (v, g (f v))
  have lookup (v : ℕ) (vs : List ℕ) (hv : v ∈ vs) : (vs.map row).lookup v = some (g (f v)) := by
    induction vs with
    | nil => simp at hv
    | cons u vs ih =>
      by_cases h : v = u
      · simp [row, h]
      · simp [row, List.lookup_cons, beq_eq_false_iff_ne.mpr h,
          ih ((List.mem_cons.mp hv).resolve_left h)]
  let w := (List.range X.2.1).map row
  have hw (v : ℕ) (hv : v < X.2.1) : (w.lookup v).getD 0 = (g ∘ f) v := by
    rw [show w.lookup v = some (g (f v)) from lookup _ _ (List.mem_range.mpr hv)]
    rfl
  refine ⟨w, ?_, h₁.trans h₂, ?_⟩
  · intro v hv
    dsimp only
    rw [hw v hv]
    exact hg _ (hf v hv)
  intro r hr t hm
  rw [List.map_congr_left (fun v hv => hw v ((hX.2.2.2 r hr t hm).2 v hv)), ← List.map_map]
  exact hu r (h₁ ▸ hr) _ (ht r hr t hm)

private theorem fromSearch {A B : FinRelStruct} {S : List Bool → List (ℕ × ℕ)}
    (hs : A.1 = B.1) (hS : pcspSearchSolves A B S) :
    pcspDecisionSolves A B (pcspDecisionFromSearch B S) := by
  intro x
  cases hd : bitDecode (α := FinRelStruct) x with
  | none => simp [cspDec, pcspDecisionFromSearch, pcspValidate, hd]
  | some X =>
    simp only [cspDec, pcspDecisionFromSearch, pcspValidate, hd, decide_eq_true_eq,
      decide_eq_false_iff_not]
    refine ⟨fun ⟨hX, _, hsig, hXA⟩ => ⟨hX, hsig.trans hs, hS x X hd hX hsig hXA⟩, ?_⟩
    exact fun h ⟨hX, hsig, hw⟩ => h ⟨hX, hX.2.1, hsig, _, hw⟩

/-! ### Clique templates and graph colourings -/

private theorem graphTuple {n : ℕ} {E : List (ℕ × ℕ)} {t : List ℕ} :
    t ∈ (graphTemplate n E).2.2.getD 0 [] ↔
      ∃ e ∈ E, t = [e.1, e.2] ∨ t = [e.2, e.1] := by
  simp [graphTemplate, List.mem_flatMap]

private theorem cliqueTuple {k : ℕ} {t : List ℕ} :
    t ∈ (cliqueTemplate k).2.2.getD 0 [] ↔
      ∃ u v, u < k ∧ v < k ∧ u ≠ v ∧ t = [u, v] := by
  rw [cliqueTemplate, graphTuple]
  constructor
  · rintro ⟨e, he, ht⟩
    obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    obtain ⟨hv, huv⟩ := List.mem_filter.mp hv
    have h := ne_of_lt (of_decide_eq_true huv)
    rcases ht with h₁ | h₂
    · exact ⟨u, v, List.mem_range.mp hu, List.mem_range.mp hv, h, h₁⟩
    · exact ⟨v, u, List.mem_range.mp hv, List.mem_range.mp hu, h.symm, h₂⟩
  · rintro ⟨u, v, hu, hv, hne, rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(u, v), List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, List.mem_map.mpr
        ⟨v, List.mem_filter.mpr ⟨List.mem_range.mpr hv, decide_eq_true h⟩, rfl⟩⟩, Or.inl rfl⟩
    · exact ⟨(v, u), List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_map.mpr
        ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr hu, decide_eq_true h⟩, rfl⟩⟩, Or.inr rfl⟩

private theorem binaryWF {X : FinRelStruct} (hs : X.1 = [2]) (hn : 0 < X.2.1)
    (hl : X.2.2.length = 1)
    (ht : ∀ t ∈ X.2.2.getD 0 [], ∃ u v, u < X.2.1 ∧ v < X.2.1 ∧ t = [u, v]) :
    StructWellFormed X := by
  refine ⟨by simp [hs, SigWellFormed], hn, by simp [hs, hl], ?_⟩
  intro r hr t hm
  have : r = 0 := by simpa [hs] using hr
  subst r
  obtain ⟨u, v, hu, hv, rfl⟩ := ht t hm
  simp [hs, hu, hv]

private theorem cliqueWF {k : ℕ} (hk : 0 < k) : TemplateWellFormed (cliqueTemplate k) := by
  refine binaryWF rfl hk rfl ?_
  intro t ht
  obtain ⟨u, v, hu, hv, -, h⟩ := cliqueTuple.mp ht
  exact ⟨u, v, hu, hv, h⟩

private theorem instanceWF {i : GraphColoringInstance} (hi : WellFormed i) :
    StructWellFormed (graphPcspInstance i) := by
  refine binaryWF rfl (Nat.succ_pos _) rfl ?_
  intro t ht
  obtain ⟨e, he, h⟩ := graphTuple.mp ht
  obtain ⟨hu, hv, -⟩ := hi.2 _ he
  rcases h with h | h
  · exact ⟨_, _, Nat.lt_succ_of_lt hu, Nat.lt_succ_of_lt hv, h⟩
  · exact ⟨_, _, Nat.lt_succ_of_lt hv, Nat.lt_succ_of_lt hu, h⟩

private theorem cliqueHom {k c : ℕ} (h : k ≤ c) :
    HomExists (cliqueTemplate k) (cliqueTemplate c) := by
  refine ⟨id, fun _ hv => lt_of_lt_of_le hv h, rfl, ?_⟩
  intro r hr t ht
  have : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
  subst r
  obtain ⟨u, v, hu, hv, hne, rfl⟩ := cliqueTuple.mp ht
  exact cliqueTuple.mpr ⟨u, v, hu.trans_le h, hv.trans_le h, hne, rfl⟩

private theorem coloringOfHom {i : GraphColoringInstance} {k : ℕ} {f : ℕ → ℕ}
    (hf : IsHom (graphPcspInstance i) (cliqueTemplate k) f) :
    ∃ C : (Graph i).Coloring (Fin k), ∀ v : Fin i.1, (C v).val = f v.val := by
  have edge (u v : ℕ) (he : (u, v) ∈ i.2.1) : f u ≠ f v := by
    have hm : [u, v] ∈ (graphPcspInstance i).2.2.getD 0 [] :=
      graphTuple.mpr ⟨(u, v), he, Or.inl rfl⟩
    obtain ⟨a, b, _, _, hne, hab⟩ := cliqueTuple.mp (hf.2.2 0 Nat.zero_lt_one _ hm)
    change [f u, f v] = [a, b] at hab
    cases hab
    exact hne
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v.val, hf.1 _ (Nat.lt_succ_of_lt v.isLt)⟩) ?_,
    fun _ => rfl⟩
  intro u v huv heq
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) at huv
  rcases huv.2 with he | he
  · exact edge _ _ he (congrArg Fin.val heq)
  · exact edge _ _ he (congrArg Fin.val heq.symm)

private theorem homOfColoring {i : GraphColoringInstance} (hi : WellFormed i) {k : ℕ}
    (hk : 0 < k) (C : (Graph i).Coloring (Fin k)) :
    HomExists (graphPcspInstance i) (cliqueTemplate k) := by
  let f (v : ℕ) := if h : v < i.1 then (C ⟨v, h⟩).val else 0
  have hf (v : ℕ) : f v < k := by
    unfold f
    split
    · exact (C _).isLt
    · exact hk
  refine ⟨f, fun v _ => hf v, rfl, ?_⟩
  intro r hr t ht
  have : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
  subst r
  obtain ⟨e, he, ht⟩ := graphTuple.mp ht
  obtain ⟨hu, hv, hne, -⟩ := hi.2 e he
  have h : f e.1 ≠ f e.2 := by
    simp only [f, hu, hv, ↓reduceDIte]
    intro heq
    exact C.valid (v := ⟨e.1, hu⟩) (w := ⟨e.2, hv⟩)
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩ (Fin.ext heq)
  rcases ht with rfl | rfl
  · exact cliqueTuple.mpr ⟨_, _, hf _, hf _, h, rfl⟩
  · exact cliqueTuple.mpr ⟨_, _, hf _, hf _, h.symm, rfl⟩

private theorem graphDecision {i : GraphColoringInstance} (hi : WellFormed i) {k : ℕ}
    (hk : 0 < k) : cspDec (cliqueTemplate k) (bitEncode (graphPcspInstance i)) =
      graphColoringDec (bitEncode (i.1, i.2.1, k)) := by
  have hw : WellFormed (i.1, i.2.1, k) := hi
  rw [Bool.eq_iff_iff, accepts (A := cliqueTemplate k) (instanceWF hi) rfl]
  simp only [graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨C, -⟩ := coloringOfHom hf
    exact ⟨C⟩
  · rintro ⟨C⟩
    exact homOfColoring hi hk C

-- Keep the specification's named hypotheses under `∀` even when later types do not use them.
set_option linter.unusedVariables false in
/-- Promise constraint satisfaction for finite templates `A → B`: decision accepts
`X → A` and rejects `X ↛ B`, excluding `X → B` but `X ↛ A`; search produces
an actual `X → B` homomorphism when `X → A` is promised. Validating the output of
a total search procedure reduces decision to search and preserves polynomial time.
On the diagonal, the decision problem is exactly `cspDec A`.

Approximate graph colouring is `PCSP(K_k, K_c)` for `3 ≤ k ≤ c`, with the
decision and search versions obtained through `graphPcspInstance`. The added
isolated vertex preserves colourability and allows empty graphs. We follow the
prerequisite's conventions of nonempty relational domains and positive relation
arities; undecodable, malformed, or wrong-signature inputs are rejected.
Polynomial time uses the existing canonical bitstring encodings. Search procedures
are total, with correctness required only on promised inputs.

Sources: Libor Barto, Jakub Bulín, Andrei Krokhin and Jakub Opršal,
"Algebraic approach to promise constraint satisfaction", Journal of the ACM 68(4)
(2021), arXiv:1811.00970; Joshua Brakensiek and Venkatesan Guruswami,
"Promise Constraint Satisfaction: Algebraic Structure and a Symmetric Boolean
Dichotomy", ECCC TR16-183 (2016), arXiv:1704.01937. -/
public theorem pcsp_specification :
    (∀ (A B : FinRelStruct) (hA : TemplateWellFormed A)
        (hB : TemplateWellFormed B) (hSig : A.1 = B.1)
        (hAB : HomExists A B),
      (∀ (X : FinRelStruct) (hX : StructWellFormed X) (hXSig : X.1 = A.1),
        (pcspPromise A B (bitEncode X) ↔ HomExists X A ∨ ¬ HomExists X B) ∧
        (¬ pcspPromise A B (bitEncode X) ↔ HomExists X B ∧ ¬ HomExists X A) ∧
        (HomExists X A → ∃ w : List (ℕ × ℕ), pcspWitness X B w) ∧
        (∀ (D : DecisionProblem), pcspDecisionSolves A B D →
          (HomExists X A → D (bitEncode X) = true) ∧
          (¬ HomExists X B → D (bitEncode X) = false))) ∧
      (∀ (S : List Bool → List (ℕ × ℕ)), pcspSearchSolves A B S →
        pcspDecisionSolves A B (pcspDecisionFromSearch B S) ∧
        (IsPolyTime S → IsPolyTime (pcspDecisionFromSearch B S)))) ∧
    (∀ (A : FinRelStruct) (hA : TemplateWellFormed A) (D : DecisionProblem),
      (∀ x, pcspPromise A A x) ∧
      (pcspDecisionSolves A A D ↔ D = cspDec A)) ∧
    (∀ (k c : ℕ) (hk : 3 ≤ k) (hkc : k ≤ c),
      TemplateWellFormed (cliqueTemplate k) ∧
      TemplateWellFormed (cliqueTemplate c) ∧
      HomExists (cliqueTemplate k) (cliqueTemplate c) ∧
      ∀ (i : GraphColoringInstance) (hi : WellFormed i),
        StructWellFormed (graphPcspInstance i) ∧
        (cspDec (cliqueTemplate k) (bitEncode (graphPcspInstance i)) =
          graphColoringDec (bitEncode (i.1, i.2.1, k))) ∧
        (cspDec (cliqueTemplate c) (bitEncode (graphPcspInstance i)) =
          graphColoringDec (bitEncode (i.1, i.2.1, c))) ∧
        (∀ (D : DecisionProblem),
          pcspDecisionSolves (cliqueTemplate k) (cliqueTemplate c) D →
          (graphColoringDec (bitEncode (i.1, i.2.1, k)) = true →
            D (bitEncode (graphPcspInstance i)) = true) ∧
          (graphColoringDec (bitEncode (i.1, i.2.1, c)) = false →
            D (bitEncode (graphPcspInstance i)) = false)) ∧
        (∀ (S : List Bool → List (ℕ × ℕ)),
          pcspSearchSolves (cliqueTemplate k) (cliqueTemplate c) S →
          graphColoringDec (bitEncode (i.1, i.2.1, k)) = true →
          ∃ coloring : (Graph i).Coloring (Fin c),
            ∀ v : Fin i.1, (coloring v).val =
              ((S (bitEncode (graphPcspInstance i))).lookup v.val).getD 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ hB hSig hAB
    constructor
    · intro X hX hXSig
      have ha := accepts hX hXSig
      have hb := accepts hX (hXSig.trans hSig)
      have hb' : cspDec B (bitEncode X) = false ↔ ¬ HomExists X B :=
        Bool.eq_false_iff.trans (not_congr hb)
      have hp : pcspPromise A B (bitEncode X) ↔ HomExists X A ∨ ¬ HomExists X B :=
        or_congr ha hb'
      refine ⟨hp, by rw [hp, not_or, not_not, and_comm], fun h => table hX h hAB, ?_⟩
      intro D hD
      exact ⟨(hD _).1 ∘ ha.mpr, (hD _).2 ∘ hb'.mpr⟩
    · exact fun _ hS => ⟨fromSearch hSig hS, polyDecision hB⟩
  · intro A _ D
    refine ⟨fun x => ?_, ?_⟩
    · unfold pcspPromise
      cases cspDec A x <;> simp
    · constructor
      · intro h
        funext x
        cases hx : cspDec A x with
        | true => exact (h x).1 hx
        | false => exact (h x).2 hx
      · rintro rfl x
        exact ⟨id, id⟩
  · intro k c hk hkc
    have hk' : 0 < k := by omega
    have hc := hk'.trans_le hkc
    refine ⟨cliqueWF hk', cliqueWF hc, cliqueHom hkc, ?_⟩
    intro i hi
    have ek := graphDecision hi hk'
    have ec := graphDecision hi hc
    refine ⟨instanceWF hi, ek, ec, ?_, ?_⟩
    · intro D hD
      rw [← ek, ← ec]
      exact hD _
    · intro S hS hy
      rw [← ek, accepts (A := cliqueTemplate k) (instanceWF hi) rfl] at hy
      exact coloringOfHom (hS _ _ (bitDecode_bitEncode _) (instanceWF hi) rfl hy)

end MetaMathlibExt.Complexity.PCSP
