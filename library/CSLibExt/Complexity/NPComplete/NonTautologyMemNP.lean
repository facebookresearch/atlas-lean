/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NonTautologyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Flatten
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# NON-TAUTOLOGY belongs to NP

The certificate lists indices assigned true. It need only list indices that appear in the
input, even when the binary variable count is large. Filtering the second projection of the
tokens (including ignored operator fields) gives a certificate of at most four times the input
length.

The verifier evaluates the postfix expression directly on a stack of bits. While tokens remain,
each iteration consumes one frame and adds at most one stack bit. Once the input is exhausted,
the state stays fixed. `run_eq` relates this computation to parsing with `pushToken` and evaluating
every formula on the parser stack. The verifier also checks decodability and the bounds on
variable indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Evaluation on raw bits -/

/-- A final `false` marks the stack bottom; the empty bit string signals failure. -/
private def stackBits (σ : ℕ → Bool) : Option (List (Proposition (WithBot ℕ))) → List Bool
  | none => []
  | some s => s.map (Proposition.evalBool (valuation σ)) ++ [false]

/-- One stack operation, with `v` the variable lookup for the token's second field. -/
private def update (k : ℕ) (v : Bool) (s : List Bool) : List Bool :=
  let b := s.headD false
  let a := s.tail.headD false
  if s.isEmpty then []
  else if decide (k = 0) then v :: s
  else if s.tail.isEmpty then []
  else if decide (k = 1) then (!b) :: s.tail
  else if s.tail.tail.isEmpty then []
  else if decide (k = 2) then (a && b) :: s.tail.tail
  else if decide (k = 3) then (a || b) :: s.tail.tail
  else if decide (k = 4) then (!a || b) :: s.tail.tail
  else []

private theorem update_eq (σ : ℕ → Bool) (k x : ℕ) (s : Option (List (Proposition (WithBot ℕ)))) :
    update k (σ x) (stackBits σ s) = stackBits σ (pushToken s (k, x)) := by
  rcases s with _ | (_ | ⟨b, _ | ⟨a, s⟩⟩) <;>
    rcases k with _ | _ | _ | _ | _ | k <;> first | rfl |
      simp [update, stackBits, pushToken, Proposition.neg, Proposition.evalBool, valuation]

/-- The state contains the certificate, remaining token frames and evaluation stack. -/
private def packState (w ts s : List Bool) : List Bool := delimit w ++ (delimit ts ++ s)

private def step (q : List Bool) : List Bool :=
  let w := firstFrame q
  let ts := firstFrame (afterFrame q)
  let s := afterFrame (afterFrame q)
  let t := firstFrame ts
  let v := anyF (fun x y => decide (decodeNat y = decodeNat x)) (afterFrame t) w
  packState w (afterFrame ts) (if ts.isEmpty then s else update (decodeNat (firstFrame t)) v s)

private theorem run_eq {w : List Bool} {T : List ℕ} (hw : bitDecode w = some T)
    {σ : ℕ → Bool} {bs : List (List Bool)} {ts : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun b t => bitDecode b = some t) bs ts)
    (ha : ∀ t ∈ ts, (T.any fun y => decide (y = t.2)) = σ t.2)
    (s : Option (List (Proposition (WithBot ℕ)))) (m : ℕ) (hm : ts.length ≤ m) :
    step^[m] (packState w (bs.map delimit).flatten (stackBits σ s)) =
      packState w [] (stackBits σ (ts.foldl pushToken s)) := by
  induction h generalizing s m with
  | nil =>
    exact Function.iterate_fixed (by simp [step, packState]) m
  | @cons b t bs ts ht _ ih =>
    obtain ⟨k, x⟩ := t
    obtain ⟨hk, hx⟩ := decode_pair_fields ht
    have hv : anyF (fun x y => decide (decodeNat y = decodeNat x)) (afterFrame b) w = σ x := by
      rw [anyF_decode hw (Q := fun y => decide (y = x))]
      · exact ha (k, x) (by simp)
      · intro y z hz
        rw [(Option.some.inj hz : decodeNat y = z),
          (Option.some.inj hx : decodeNat (afterFrame b) = x)]
    cases m with
    | zero => simp at hm
    | succ m =>
      have hn : (delimit b).isEmpty = false := by cases b <;> rfl
      rw [Function.iterate_succ_apply]
      simp only [List.map_cons, List.flatten_cons, step, packState, firstFrame_delimit,
        afterFrame_delimit, List.isEmpty_append, hn, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, hv, (Option.some.inj hk : decodeNat (firstFrame b) = k), update_eq,
        List.foldl_cons]
      exact ih (fun t ht => ha t (List.mem_cons_of_mem _ ht)) _ m (by simpa using hm)

/-- A single value, false, above the bottom marker. -/
private def finalCheck (s : List Bool) : Bool :=
  !s.tail.isEmpty && s.tail.tail.isEmpty && !s.headD false

private def evaluate (w ts : List Bool) : Bool :=
  let q := packState w ts [false]
  finalCheck (afterFrame (afterFrame (step^[(bitEncode q).length + 1] q)))

private theorem evaluate_iff {w y : List Bool} {T : List ℕ} {ts : List (ℕ × ℕ)}
    (hw : bitDecode w = some T) (hy : bitDecode y = some ts) {σ : ℕ → Bool}
    (ha : ∀ t ∈ ts, (T.any fun z => decide (z = t.2)) = σ t.2) :
    evaluate w y = true ↔ ∃ E, parse ts = some E ∧ E.evalBool (valuation σ) = false := by
  have hm : ts.length ≤ (bitEncode (packState w y [false])).length + 1 := by
    have := decoded_list_length_le hy
    rw [length_bitEncode_bits]
    simp only [packState, List.length_append, length_delimit]
    omega
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some ts at hy
  obtain ⟨bs, hb, ht⟩ := Option.bind_eq_some_iff.mp hy
  have hr := run_eq hw (List.mapM_eq_some_iff_forall₂.mp ht) ha (some []) _ hm
  rw [← blocks_decode_sound hb] at hr
  change step^[_] (packState w y [false]) = _ at hr
  simp only [evaluate, hr]
  simp only [packState, afterFrame_delimit, parse]
  rcases ts.foldl pushToken (some []) with _ | (_ | ⟨E, _ | ⟨F, s⟩⟩) <;>
    simp [finalCheck, stackBits]

/-- Code zero has exactly the empty payload; only these tokens need a bounds check. -/
private def inRange (n t : List Bool) : Bool :=
  !(firstFrame t).isEmpty || decide (decodeNat (afterFrame t) < decodeNat n)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := NonTautologyInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    allF inRange (firstFrame q.1) (afterFrame q.1) && evaluate q.2 (afterFrame q.1)

private theorem verify_iff {w x : List Bool} {T : List ℕ} {i : NonTautologyInstance}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) {σ : ℕ → Bool}
    (ha : ∀ t ∈ i.2, (T.any fun z => decide (z = t.2)) = σ t.2) :
    verify (x, w) = true ↔ WellFormed i ∧
      ∃ E, parse i.2 = some E ∧ E.evalBool (valuation σ) = false := by
  obtain ⟨n, ts⟩ := i
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  have hr : allF inRange (firstFrame x) (afterFrame x) =
      ts.all (fun t => !decide (t.1 = 0) || decide (t.2 < n)) := by
    apply allF_decode ht
    rintro b ⟨k, z⟩ hb
    obtain ⟨hk, hz⟩ := decode_pair_fields hb
    have he : (firstFrame b).isEmpty = decide (k = 0) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← decodeNat_eq_zero_iff,
        (Option.some.inj hk : decodeNat (firstFrame b) = k)]
    rw [inRange, he, (Option.some.inj hz : decodeNat (afterFrame b) = z),
      (Option.some.inj hn : decodeNat (firstFrame x) = n)]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hr, Bool.and_eq_true,
    evaluate_iff hw ht ha, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, WellFormed]
  exact ⟨fun ⟨h, E, hp, he⟩ => ⟨⟨by simp [hp], h⟩, E, hp, he⟩,
    fun ⟨⟨_, h⟩, he⟩ => ⟨h, he⟩⟩

/-! ### Running time -/

private theorem polyUpdate {K S : List Bool → List Bool} {V : List Bool → Bool}
    (hk : IsPolyTime K) (hv : IsPolyTime V) (hs : IsPolyTime S) :
    IsPolyTime fun q => update (decodeNat (K q)) (V q) (S q) := by
  have eqCode (k : ℕ) : IsPolyTime fun q => decide (decodeNat (K q) = k) := by
    simpa only [decode_encodeNat] using polyNatEq hk (polyConst (encodeNat k))
  have push {f : List Bool → Bool} {g : List Bool → List Bool}
      (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun q => f q :: g q :=
    polyAppend (hf.comp isPolyTime_singleton) hg
  have ht := hs.comp polyTail
  have htt := ht.comp polyTail
  have hb := polyHead hs
  have ha := polyHead ht
  have nil := polyConst []
  exact polyIte (hs.comp polyIsEmpty) nil <|
    polyIte (eqCode 0) (push hv hs) <|
    polyIte (ht.comp polyIsEmpty) nil <|
    polyIte (eqCode 1) (push (polyNotB hb) ht) <|
    polyIte (htt.comp polyIsEmpty) nil <|
    polyIte (eqCode 2) (push (combine Bool.and ha hb) htt) <|
    polyIte (eqCode 3) (push (combine Bool.or ha hb) htt) <|
    polyIte (eqCode 4) (push (combine Bool.or (polyNotB ha) hb) htt) nil

private theorem polyStep : IsPolyTime step := by
  have ht := polyAfterFrame.comp polyFirstFrame
  have hs := polyAfterFrame.comp polyAfterFrame
  have hp := ht.comp polyFirstFrame
  have hv := polyAnyF (P := fun x y => decide (decodeNat y = decodeNat x))
    (polyNatEq polyAfterFrame polyFirstFrame) (hp.comp polyAfterFrame) polyFirstFrame
  exact polyPack polyFirstFrame (polyPack (ht.comp polyAfterFrame)
    (polyIte (ht.comp polyIsEmpty) hs (polyUpdate (hp.comp polyFirstFrame) hv hs)))

private theorem length_step (q : List Bool) : (step q).length ≤ q.length + 3 := by
  have hu (k : ℕ) (v : Bool) (s : List Bool) : (update k v s).length ≤ s.length + 1 := by
    unfold update
    split_ifs <;> simp only [List.length_cons, List.length_tail, List.length_nil] <;> omega
  have h₁ := length_frames q
  have h₂ := length_frames (afterFrame q)
  have h₃ := length_afterFrame_le (firstFrame (afterFrame q))
  simp only [step, packState, List.length_append, length_delimit]
  split
  · omega
  · exact Nat.add_le_add_left (Nat.add_le_add_left (hu _ _ _) _) _ |>.trans (by omega)

private theorem polyEvaluate {W Y : List Bool → List Bool} (hw : IsPolyTime W)
    (hy : IsPolyTime Y) : IsPolyTime fun q => evaluate (W q) (Y q) := by
  have hi := polyPack hw (polyPack hy (polyConst [false]))
  have hr := IsPolyTime.iterate polyStep 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_step s
    omega
  have hs := ((hi.comp hr).comp polyAfterFrame).comp polyAfterFrame
  have ht := hs.comp polyTail
  exact combine Bool.and (combine Bool.and (polyNotB (ht.comp polyIsEmpty))
    ((ht.comp polyTail).comp polyIsEmpty)) (polyNotB (polyHead hs))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable NonTautologyInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have ht := hx.comp polyAfterFrame
  have hb : IsPolyTime fun s => inRange (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty))
      (polyNatLt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hi _ hx)
    (polyDecodable_list polyDecodable_nat _ hw)) (polyAllF hb (hx.comp polyFirstFrame) ht))
    (polyEvaluate hw ht)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **NON-TAUTOLOGY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem nonTautology_mem_NP :
    nonTautologyDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 4 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NonTautologyInstance) x with
  | none => simp [nonTautologyDec, hx, verify]
  | some i =>
    simp only [nonTautologyDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨h, E, hp, σ, he⟩
      let T := (i.2.map Prod.snd).filter σ
      have ha : ∀ t ∈ i.2, (T.any fun z => decide (z = t.2)) = σ t.2 := by
        intro t ht
        have hm : t.2 ∈ i.2.map Prod.snd := List.mem_map_of_mem ht
        rw [Bool.eq_iff_iff]
        simp only [T, List.any_eq_true, decide_eq_true_eq, exists_eq_right, List.mem_filter,
          hm, true_and]
      refine ⟨bitEncode T, ?_, (verify_iff hx (bitDecode_bitEncode T) ha).mpr ⟨h, E, hp, he⟩⟩
      have hs : T.Sublist (i.2.map Prod.snd) := List.filter_sublist
      have hl : (bitEncode T).length ≤ (bitEncode (i.2.map Prod.snd)).length :=
        ((hs.map encodeNat).map delimit).flatten.length_le
      have ht := ListNatPair.projection_length_le (decode_pair_fields hx).2
      have := length_afterFrame_le x
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some T =>
        let σ := fun u => T.any fun z => decide (z = u)
        obtain ⟨h, E, hp, he⟩ := (verify_iff hx hw (σ := σ) (fun _ _ => rfl)).mp hv
        exact ⟨h, E, hp, σ, he⟩

end MetaMathlibExt.Complexity.NPComplete.NonTautology
