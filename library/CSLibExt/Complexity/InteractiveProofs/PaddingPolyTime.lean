/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.Padding
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Combinators
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Polynomial time of padded verifiers

The padded verifier of `CSLibExt.Complexity.InteractiveProofs.Padding` reads, from an encoded
triple `(x, c, t)` of an input, a coin string and a transcript, the first `2 * ρ x` entries of
`t`, checks their lengths against `κ x`, and truncates `c` to `σ x` coins. This file shows that
these operations are polynomial-time for the canonical bitstring encodings, from the stream
scans `StreamScan.field` and `StreamScan.unframeBits`, bounded iteration
(`IsPolyTime.iterate`) and the combinators of
`CSLibExt.Computability.Complexity.PolynomialEncoding.Combinators`.

* `ipFrames`: one bounded iteration that walks the frames of an encoded list of bit strings,
  keeping the first `|u|` entries and checking that each has length at most `|k|`
  (`ipFrames_encode`, `isPolyTime_ipFrames`).
* `qInput`, `qCoins`, `qTranscript`: decoders of an encoded verifier query.
* `isPolyTime_padMsg`, `isPolyTime_padDec`: the padded verifier functions are polynomial-time
  when the verifier is and the per-input numbers of rounds, coins and the cap are computable
  in unary in polynomial time.
-/

public section

namespace Cslib.Complexity.InteractiveProofs

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Walking the frames of an encoded transcript -/

/-- **States of the frame walk.** A state $(u, k, w, a, o)$ holds a unary counter $u$ of the
entries still to keep, a unary cap $k$, the rest $w$ of the encoded list, the list $a$ of the
entries kept so far and the flag $o$ recording that every kept entry respects the cap. -/
private abbrev FrameState := List Bool × List Bool × List Bool × List (List Bool) × Bool

/-- **Conditional append.** `ipAppendIf c a e` is $a \mathbin{+\!\!+} [e]$ if $c$ is true and
$a$ otherwise. -/
private def ipAppendIf (c : Bool) (a : List (List Bool)) (e : List Bool) : List (List Bool) :=
  if c then a ++ [e] else a

private theorem encode_ipAppendIf (c : Bool) (a : List (List Bool)) (e : List Bool) :
    bitEncode (ipAppendIf c a e) = bitEncode a ++ (if c then delimit (bitEncode e) else []) := by
  cases c <;> simp [ipAppendIf, encode_append_singleton]

/-- **One step of the frame walk.** From $(u, k, w, a, o)$, let $e$ be the decoded payload of the
first frame of $w$. The next state is $(u', k, w', a', o')$, where $u'$ drops one unit of $u$,
$w'$ is the rest of $w$ after its first frame, $a'$ is $a \mathbin{+\!\!+} [e]$ if both $u$ and
$w$ are nonempty and $a$ otherwise, and $o'$ is $o$ and, if $u$ is nonempty, $|e| \le |k|$. -/
private def ipFramesStep : FrameState → FrameState
  | (u, k, w, a, o) =>
    (u.tail, k, field false true w,
      ipAppendIf (!u.isEmpty && !w.isEmpty) a (unframeBits (field true false w)),
      o && (u.isEmpty || decide ((unframeBits (field true false w)).length ≤ k.length)))

/-- **The frame walk.** `ipFrames u k w` runs `ipFramesStep` from $(u, k, w, [], \mathrm{true})$
for one more step than the length of the encoding of that state, and returns the kept entries
and the flag. -/
def ipFrames (u k w : List Bool) : List (List Bool) × Bool :=
  (ipFramesStep^[(bitEncode ((u, k, w, [], true) : FrameState)).length + 1]
    (u, k, w, [], true)).2.2.2

/-- Raw view: the encoding of the first component. -/
private def frU (s : List Bool) : List Bool := field true false s

/-- Raw view: the encoding of the second component. -/
private def frK (s : List Bool) : List Bool := field true false (field false true s)

/-- Raw view: the encoding of the third component. -/
private def frW (s : List Bool) : List Bool :=
  field true false (field false true (field false true s))

/-- Raw view: the encoding of the fourth component. -/
private def frA (s : List Bool) : List Bool :=
  field true false (field false true (field false true (field false true s)))

/-- Raw view: the fifth component. -/
private def frO (s : List Bool) : Bool :=
  (field false true (field false true (field false true (field false true s)))).headD false

/-- Raw view: the decoded payload of the first frame of the third component. -/
private def frE (s : List Bool) : List Bool :=
  unframeBits (field true false (unframeBits (frW s)))

/-- **One raw step of the frame walk.** On the encoding of a state it writes the encoding of
the next state (`ipFramesRaw_encode`). -/
private def ipFramesRaw (s : List Bool) : List Bool :=
  delimit (field false true (frU s)) ++ (delimit (frK s) ++
    (delimit (bitEncode (field false true (unframeBits (frW s)))) ++
      (delimit (frA s ++ (if ((frU s).headD false && (frW s).headD false) then
          delimit (bitEncode (frE s)) else [])) ++
        [frO s && (!(frU s).headD false ||
          decide ((frE s).length ≤ (unframeBits (frK s)).length))])))

private theorem ipFramesRaw_encode (st : FrameState) :
    ipFramesRaw (bitEncode st) = bitEncode (ipFramesStep st) := by
  rcases st with ⟨u, k, w, a, o⟩
  simp [ipFramesRaw, frU, frK, frW, frA, frO, frE, ipFramesStep, encode_prod, encode_bool,
    field_delimit, unframeBits_encode, field_tail, head?_getD_encode_bits, encode_ipAppendIf]

private theorem isPolyTime_ipFramesRaw : IsPolyTime ipFramesRaw := by
  have f₁ := polyField false true
  have hU : IsPolyTime frU := polyField true false
  have hK : IsPolyTime frK := f₁.comp (polyField true false)
  have hW : IsPolyTime frW := (f₁.comp f₁).comp (polyField true false)
  have hA : IsPolyTime frA := ((f₁.comp f₁).comp f₁).comp (polyField true false)
  have hO : IsPolyTime frO := (((f₁.comp f₁).comp f₁).comp f₁).comp isPolyTime_headD
  have hW' := hW.comp isPolyTime_unframeBits
  have hE : IsPolyTime frE := (hW'.comp (polyField true false)).comp isPolyTime_unframeBits
  have hC := IsPolyTime.combine (fun a b => a && b) (hU.comp isPolyTime_headD)
    (hW.comp isPolyTime_headD)
  have p₁ := (hU.comp (polyField false true)).comp polyDelimit
  have p₂ := hK.comp polyDelimit
  have p₃ := ((hW'.comp (polyField false true)).comp
    (polyEncode (α := List Bool))).comp polyDelimit
  have p₄ := (polyAppend hA (isPolyTime_ite_nil hC
    ((hE.comp (polyEncode (α := List Bool))).comp polyDelimit))).comp polyDelimit
  have p₅ := (IsPolyTime.combine (fun a b => a && b) hO (IsPolyTime.combine (fun a b => a || b)
    (isPolyTime_not (hU.comp isPolyTime_headD))
    (isPolyTime_length_le hE (hK.comp isPolyTime_unframeBits)))).comp isPolyTime_singleton
  exact polyAppend p₁ (polyAppend p₂ (polyAppend p₃ (polyAppend p₄ p₅)))

private theorem isPolyTime_ipFramesStep : IsPolyTime ipFramesStep :=
  polyEncoded isPolyTime_ipFramesRaw ipFramesRaw_encode

private theorem ipFramesStep_length (st : FrameState) :
    (bitEncode (ipFramesStep st)).length ≤ (bitEncode st).length + 2 := by
  rcases st with ⟨u, k, w, a, o⟩
  have hw := field_length w
  have he := unframeBits_length (field true false w)
  have hif : ∀ c : Bool, (if c = true then
      delimit (bitEncode (unframeBits (field true false w))) else []).length ≤
        6 * (unframeBits (field true false w)).length + 1 := by
    intro c
    cases c
    · simp
    · simp [length_delimit, length_bitEncode_bits]
      omega
  have hc := hif (!u.isEmpty && !w.isEmpty)
  simp only [ipFramesStep, encode_prod, encode_ipAppendIf, encode_bool, List.length_append,
    length_delimit, length_bitEncode_bits, List.length_singleton, List.length_tail]
  omega

private theorem ipFramesStep_iterate_nil (k : List Bool) (a : List (List Bool)) (o : Bool) :
    ∀ (n : ℕ) (u : List Bool), (ipFramesStep^[n] (u, k, [], a, o)).2.2.2 = (a, o) := by
  intro n
  induction n with
  | zero => intro u; rfl
  | succ n ih =>
    intro u
    rw [Function.iterate_succ_apply]
    have hs : ipFramesStep (u, k, [], a, o) = (u.tail, k, [], a, o) := by
      simp [ipFramesStep, ipAppendIf]
    rw [hs, ih]

private theorem ipFramesStep_iterate (k : List Bool) (t : List (List Bool)) :
    ∀ (u : List Bool) (a : List (List Bool)) (o : Bool) (n : ℕ), t.length ≤ n →
      (ipFramesStep^[n] (u, k, bitEncode t, a, o)).2.2.2 =
        (a ++ t.take u.length,
          o && (t.take u.length).all fun e => decide (e.length ≤ k.length)) := by
  induction t with
  | nil =>
    intro u a o n _
    rw [encode_nil, ipFramesStep_iterate_nil]
    simp
  | cons e t ih =>
    intro u a o n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Function.iterate_succ_apply]
    have hs : ipFramesStep (u, k, bitEncode (e :: t), a, o) =
        (u.tail, k, bitEncode t, ipAppendIf (!u.isEmpty) a e,
          o && (u.isEmpty || decide (e.length ≤ k.length))) := by
      simp [ipFramesStep, encode_cons, field_delimit, unframeBits_encode, isEmpty_delimit]
    have hm : t.length ≤ m := by simp at hn; omega
    rw [hs]
    cases u with
    | nil => simpa [ipAppendIf] using ih [] a o m hm
    | cons b u =>
      simpa [ipAppendIf, List.take_succ_cons, List.all_cons, Bool.and_assoc] using
        ih u (a ++ [e]) (o && decide (e.length ≤ k.length)) m hm

/-- **The frame walk on an encoded list.** On the encoding of a list $t$ of bit strings,
`ipFrames u k` returns the first $|u|$ entries of $t$ and whether each of them has length at
most $|k|$. -/
theorem ipFrames_encode (u k : List Bool) (t : List (List Bool)) :
    ipFrames u k (bitEncode t) =
      (t.take u.length, (t.take u.length).all fun e => decide (e.length ≤ k.length)) := by
  rw [ipFrames, ipFramesStep_iterate k t u [] true]
  · simp
  · have h := length_le_encode_list t
    simp only [encode_prod, List.length_append, length_delimit, length_bitEncode_bits]
    omega

theorem isPolyTime_ipFrames {U K W : List Bool → List Bool} (hU : IsPolyTime U)
    (hK : IsPolyTime K) (hW : IsPolyTime W) :
    IsPolyTime (fun s => ipFrames (U s) (K s) (W s)) := by
  have hinit : IsPolyTime
      (fun s => ((U s, K s, W s, ([] : List (List Bool)), true) : FrameState)) :=
    isPolyTime_pair hU (isPolyTime_pair hK (isPolyTime_pair hW
      (isPolyTime_pair (polyDecode (polyConst (bitEncode ([] : List (List Bool)))))
        (polyDecode (polyConst (bitEncode true))))))
  have hiter := IsPolyTime.iterate isPolyTime_ipFramesStep 2 ipFramesStep_length
  have hproj : IsPolyTime (fun st : FrameState => st.2.2.2) :=
    polyEncoded (((polyField false true).comp (polyField false true)).comp
      (polyField false true)) (fun st => by
        rcases st with ⟨u, k, w, a, o⟩
        simp [encode_prod, field_delimit])
  exact (hinit.comp hiter).comp hproj

/-! ### Reading an encoded verifier query -/

/-- The input of an encoded query $(x, c, t)$. -/
def qInput (s : List Bool) : List Bool := unframeBits (field true false s)

/-- The coin string of an encoded query $(x, c, t)$. -/
def qCoins (s : List Bool) : List Bool := unframeBits (field true false (field false true s))

/-- The encoding of the transcript of an encoded query $(x, c, t)$. -/
def qTranscriptRaw (s : List Bool) : List Bool := field false true (field false true s)

/-- The transcript of an encoded query $(x, c, t)$, decoded by the frame walk. -/
def qTranscript (s : List Bool) : List (List Bool) :=
  (ipFrames (qTranscriptRaw s) [] (qTranscriptRaw s)).1

theorem qInput_encode (x c : List Bool) (t : List (List Bool)) :
    qInput (bitEncode (x, c, t)) = x := by
  simp [qInput, encode_prod, field_delimit, unframeBits_encode]

theorem qCoins_encode (x c : List Bool) (t : List (List Bool)) :
    qCoins (bitEncode (x, c, t)) = c := by
  simp [qCoins, encode_prod, field_delimit, unframeBits_encode]

theorem qTranscriptRaw_encode (x c : List Bool) (t : List (List Bool)) :
    qTranscriptRaw (bitEncode (x, c, t)) = bitEncode t := by
  simp [qTranscriptRaw, encode_prod, field_delimit]

theorem qTranscript_encode (x c : List Bool) (t : List (List Bool)) :
    qTranscript (bitEncode (x, c, t)) = t := by
  rw [qTranscript, qTranscriptRaw_encode, ipFrames_encode]
  exact List.take_of_length_le (length_le_encode_list t)

theorem isPolyTime_qInput : IsPolyTime qInput :=
  (polyField true false).comp isPolyTime_unframeBits

theorem isPolyTime_qCoins : IsPolyTime qCoins :=
  ((polyField false true).comp (polyField true false)).comp isPolyTime_unframeBits

theorem isPolyTime_qTranscriptRaw : IsPolyTime qTranscriptRaw :=
  (polyField false true).comp (polyField false true)

theorem isPolyTime_qTranscript : IsPolyTime qTranscript :=
  (isPolyTime_ipFrames isPolyTime_qTranscriptRaw
    (polyDecode (polyConst (bitEncode ([] : List Bool)))) isPolyTime_qTranscriptRaw
    ).comp (isPolyTime_prod_fst (α := List (List Bool)) (β := Bool))

/-! ### Polynomial time of the padded verifier -/

/-- **The padded message function is polynomial-time.** If $V_{\mathrm{msg}}$ is polynomial-time
and $x \mapsto 0^{\rho(x)}$ and $x \mapsto 0^{\sigma(x)}$ are polynomial-time, then so is
`padMsg Vmsg ρ σ`. -/
theorem isPolyTime_padMsg {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {ρ σ : List Bool → ℕ} (hV : IsPolyTime Vmsg)
    (hρ : IsPolyTime (fun x => List.replicate (ρ x) false))
    (hσ : IsPolyTime (fun x => List.replicate (σ x) false)) :
    IsPolyTime (padMsg Vmsg ρ σ) := by
  have hx := isPolyTime_qInput
  have htest : IsPolyTime (fun s => !decide (2 * ρ (qInput s) ≤ (qTranscript s).length)) := by
    have h := isPolyTime_not (isPolyTime_length_le (polyAppend (hx.comp hρ) (hx.comp hρ))
      (isPolyTime_qTranscript.comp isPolyTime_replicate_length))
    simpa only [Function.comp_def, List.length_append, List.length_replicate, two_mul] using h
  have hcoins : IsPolyTime (fun s => (qCoins s).take (σ (qInput s))) :=
    isPolyTime_take_replicate (n := fun s => σ (qInput s)) isPolyTime_qCoins (hx.comp hσ)
  have hq : IsPolyTime (fun s => Vmsg (qInput s, (qCoins s).take (σ (qInput s)),
      qTranscript s)) :=
    (isPolyTime_pair hx (isPolyTime_pair hcoins isPolyTime_qTranscript)).comp hV
  refine polyFromRaw (isPolyTime_ite_nil htest hq) (fun p => ?_)
  rcases p with ⟨x, c, t⟩
  simp only [qInput_encode, qCoins_encode, qTranscript_encode, padMsg]
  by_cases h : 2 * ρ x ≤ t.length <;> simp [h]

/-- **The padded decision function is polynomial-time.** If $V_{\mathrm{dec}}$ is
polynomial-time and $x \mapsto 0^{\rho(x)}$, $x \mapsto 0^{\sigma(x)}$ and
$x \mapsto 0^{\kappa(x)}$ are polynomial-time, then so is `padDec Vdec ρ σ κ`. -/
theorem isPolyTime_padDec {Vdec : List Bool × List Bool × List (List Bool) → Bool}
    {ρ σ κ : List Bool → ℕ} (hV : IsPolyTime Vdec)
    (hρ : IsPolyTime (fun x => List.replicate (ρ x) false))
    (hσ : IsPolyTime (fun x => List.replicate (σ x) false))
    (hκ : IsPolyTime (fun x => List.replicate (κ x) false)) :
    IsPolyTime (padDec Vdec ρ σ κ) := by
  have hx := isPolyTime_qInput
  have hR := isPolyTime_ipFrames (polyAppend (hx.comp hρ) (hx.comp hρ)) (hx.comp hκ)
    isPolyTime_qTranscriptRaw
  have hR₁ := hR.comp (isPolyTime_prod_fst (α := List (List Bool)) (β := Bool))
  have hR₂ := hR.comp (isPolyTime_prod_snd (α := List (List Bool)) (β := Bool))
  have hcoins : IsPolyTime (fun s => (qCoins s).take (σ (qInput s))) :=
    isPolyTime_take_replicate (n := fun s => σ (qInput s)) isPolyTime_qCoins (hx.comp hσ)
  have hq := (isPolyTime_pair hx (isPolyTime_pair hcoins hR₁)).comp hV
  refine polyFromRaw (IsPolyTime.combine (fun a b => a && b) hR₂ hq) (fun p => ?_)
  rcases p with ⟨x, c, t⟩
  simp only [Function.comp_apply, qInput_encode, qCoins_encode, qTranscriptRaw_encode,
    ipFrames_encode, List.length_append, List.length_replicate, padDec, two_mul]

end Cslib.Complexity.InteractiveProofs
