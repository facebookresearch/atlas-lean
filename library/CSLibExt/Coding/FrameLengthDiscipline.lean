/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FixedLengthCRCFrames

/-!
# Length and termination discipline of the fixed-length CRC frame parser

For the fixed-length frame parser `frameParser l r taps` over the tokens `start`, `bit b` and
`endTok`, this file proves which ends of a token list are rejected:

* a token list with no `start` at all (`rejects_of_start_not_mem`), and, when a prefix leaves
  the parser outside a body, a nonempty continuation without `start`
  (`rejects_missing_start_after`);
* a final frame closed by `endTok` with fewer or more than `l + r` body bits, past the
  saturation point of the length counter included (`wrongLengthBody_rejected`, in
  `CSLibExt.Coding.FixedLengthCRCFrames`);
* input that ends inside a frame, even after a complete zero-remainder body
  (`rejects_end_of_input_in_frame`).

Each of these is about the end of the stream. A stream is rejected when its last frame is
malformed, while an earlier malformed frame is discarded at the next `start`: it does not make
the stream rejected, and the bits it emitted stay in the accepted output, as
`translates_iff_zero_remainder_body` states.

The reset rule says that `start` moves every state to the fresh candidate state `freshState`
(`frame_step_start`, `run_start_cons`). Consequently a `start` inside an unfinished frame
discards it and opens a new candidate (`translates_restart_iff`): the stream is accepted
exactly when the new candidate is accepted on its own. The parser emits payload bits before it
validates a frame, so the output keeps the bits the unfinished frame emitted before the
restart. The headline `frameParser_length_discipline` bundles four clauses. CRC-3 instances in
the test module `CSLibExtTest.Coding.FrameLengthDiscipline` check truncated headers, bodies and
tails, an extra bit, a missing `endTok`, a resynchronizing `start` and two consecutive
frames.

A misaligned stream whose bits happen to form another valid codeword of the same length is not
detected; that is a limit of any CRC, and no claim is made about it.
-/

@[expose] public section

namespace CSLibExt.Coding.FrameLengthDiscipline

open Cslib.Automata
open CSLibExt.Coding.UnreflectedSerialCRC
open CSLibExt.Coding.FixedLengthCRCFrames

/-! ### Length counter -/

/-- **Length counter.** Reading body bits from the fresh state stays inside the body, with
the serial register of the bits read and the saturating count of how many were read. -/
theorem runState_freshState_bits (l r : ℕ) (taps : BitVec r) (body : List Bool) :
    (frameParser l r taps).runState (freshState l r) (body.map FrameToken.bit) =
      { phase := ParserPhase.inBody, register := runRegister r taps body,
        count := satCount l r body.length } := by
  rw [freshState, run_bits_inBody_state, satCount_add, Nat.zero_add]
  rfl

/-! ### Rejection clauses -/

/-- **Missing `start`.** A token list with no `start` at all is rejected. -/
theorem rejects_of_start_not_mem (l r : ℕ) (taps : BitVec r) (ts : List FrameToken)
    (hts : FrameToken.start ∉ ts) (out : List Bool) :
    ¬ (frameParser l r taps).Translates ts out := by
  intro h
  obtain ⟨pfx, body, _, _, rfl, _⟩ := (translates_iff_zero_remainder_body l r taps ts out).mp h
  exact hts (by simp)

private theorem step_nostart_failed (l r : ℕ) (taps : BitVec r)
    (q : ParserState l r) (a : FrameToken)
    (hphase : q.phase ≠ ParserPhase.inBody) (ha : FrameToken.start ≠ a) :
    ((frameParser l r taps).step q a).1.phase = ParserPhase.failed := by
  obtain ⟨phase, reg, count⟩ := q
  cases a <;> cases phase <;> first | rfl | contradiction

private theorem runState_nostart_failed (l r : ℕ) (taps : BitVec r)
    (q : ParserState l r) (ts : List FrameToken) (hphase : q.phase ≠ ParserPhase.inBody)
    (hne : ts ≠ []) (hts : FrameToken.start ∉ ts) :
    ((frameParser l r taps).runState q ts).phase = ParserPhase.failed := by
  induction ts, hne using List.recNeNil generalizing q with
  | singleton a =>
      rw [List.mem_singleton] at hts
      exact step_nostart_failed l r taps q a hphase hts
  | cons a ts _ ih =>
      rw [List.mem_cons, not_or] at hts
      rw [SequentialTransducer.runState_cons]
      refine ih _ ?_ hts.2
      rw [step_nostart_failed l r taps q a hphase hts.1]
      decide

/-- **Missing `start` mid-stream.** When the prefix leaves the parser outside a body (before
any frame, after an accepted frame, or after a failure), a nonempty continuation without a
`start` is rejected: its bits and `endTok`s belong to no frame. -/
theorem rejects_missing_start_after (l r : ℕ) (taps : BitVec r) (pfx ts : List FrameToken)
    (hpfx : ((frameParser l r taps).runState (frameParser l r taps).start pfx).phase ≠
      ParserPhase.inBody)
    (hne : ts ≠ []) (hts : FrameToken.start ∉ ts) (out : List Bool) :
    ¬ (frameParser l r taps).Translates (pfx ++ ts) out := by
  intro h
  have happ : ((frameParser l r taps).runState (frameParser l r taps).start
      (pfx ++ ts)).phase = ParserPhase.done := h.1
  rw [SequentialTransducer.runState_append,
    runState_nostart_failed l r taps _ ts hpfx hne hts] at happ
  exact ParserPhase.noConfusion happ

/-- **End of input during a frame.** After any prefix, input that stops after a `start` and
some body bits, with no closing `endTok`, is rejected, even when those bits form a complete
zero-remainder body of length `l + r`. -/
theorem rejects_end_of_input_in_frame (l r : ℕ) (taps : BitVec r) (pfx : List FrameToken)
    (body : List Bool) (out : List Bool) :
    ¬ (frameParser l r taps).Translates
        (pfx ++ (FrameToken.start :: body.map FrameToken.bit)) out := by
  intro h
  have happ : ((frameParser l r taps).runState (frameParser l r taps).start
      (pfx ++ (FrameToken.start :: body.map FrameToken.bit))).phase =
      ParserPhase.done := h.1
  rw [SequentialTransducer.runState_append, (run_start_cons l r taps _ _).1,
    runState_freshState_bits] at happ
  exact ParserPhase.noConfusion happ

/-- **A fresh `start` restarts.** A `start` arriving inside an unfinished frame discards it
and opens a new candidate: the whole stream is accepted exactly when the new candidate
`start :: rest` is accepted on its own, and the output is what was emitted before the
restart (the prefix's output, then the first `l` bits of the unfinished body) followed by
the new candidate's output. -/
theorem translates_restart_iff (l r : ℕ) (taps : BitVec r) (pfx : List FrameToken)
    (partialBody : List Bool) (rest : List FrameToken) (out : List Bool) :
    (frameParser l r taps).Translates
        (pfx ++ (FrameToken.start :: partialBody.map FrameToken.bit) ++
          (FrameToken.start :: rest)) out ↔
      ∃ out' : List Bool, (frameParser l r taps).Translates (FrameToken.start :: rest) out' ∧
        out = (frameParser l r taps).runOut (frameParser l r taps).start pfx ++
          partialBody.take l ++ out' := by
  have htake : (frameParser l r taps).runOut (freshState l r)
      (partialBody.map FrameToken.bit) = partialBody.take l := by
    rw [freshState, run_bits_inBody_out, satCount_val, Nat.zero_min, Nat.sub_zero]
  have hinit : (frameParser l r taps).initOut = [] := rfl
  have hfinal : ∀ q, (frameParser l r taps).finalOut q = [] := fun q => rfl
  simp only [SequentialTransducer.Translates, hinit, hfinal, List.nil_append, List.append_nil,
    SequentialTransducer.runState_append, SequentialTransducer.runOut_append, run_start_cons, htake]
  constructor
  · rintro ⟨hacc, hout⟩
    exact ⟨_, ⟨hacc, rfl⟩, hout.symm⟩
  · rintro ⟨_, ⟨hacc, rfl⟩, hout⟩
    exact ⟨hacc, hout.symm⟩

/-- **Frame length discipline (headline).** For the fixed-length token parser:
- a token list with no `start` at all is rejected;
- after any prefix, a final frame whose body has fewer or more than `l + r` bits is rejected;
- after any prefix, input that ends during a frame is rejected;
- after any prefix, a fresh `start` discards an unfinished frame and opens a new candidate,
  which alone decides acceptance, while the output keeps what was emitted before it.

Every clause is about the end of the stream: an earlier malformed frame is discarded at the
next `start` and does not make the stream rejected. -/
theorem frameParser_length_discipline (l r : ℕ) (taps : BitVec r) :
    (∀ (ts : List FrameToken) (out : List Bool), FrameToken.start ∉ ts →
        ¬ (frameParser l r taps).Translates ts out) ∧
      (∀ (pfx : List FrameToken) (body : List Bool) (out : List Bool), body.length ≠ l + r →
        ¬ (frameParser l r taps).Translates
          (pfx ++ (FrameToken.start :: body.map FrameToken.bit ++ [FrameToken.endTok])) out) ∧
      (∀ (pfx : List FrameToken) (body : List Bool) (out : List Bool),
        ¬ (frameParser l r taps).Translates
          (pfx ++ (FrameToken.start :: body.map FrameToken.bit)) out) ∧
      (∀ (pfx : List FrameToken) (partialBody : List Bool) (rest : List FrameToken)
          (out : List Bool),
        (frameParser l r taps).Translates
            (pfx ++ (FrameToken.start :: partialBody.map FrameToken.bit) ++
              (FrameToken.start :: rest)) out ↔
          ∃ out' : List Bool,
            (frameParser l r taps).Translates (FrameToken.start :: rest) out' ∧
            out = (frameParser l r taps).runOut (frameParser l r taps).start pfx ++
              partialBody.take l ++ out') := by
  exact ⟨fun ts out hts => rejects_of_start_not_mem l r taps ts hts out,
    fun pfx body out h => wrongLengthBody_rejected l r taps pfx body h out,
    fun pfx body out => rejects_end_of_input_in_frame l r taps pfx body out,
    fun pfx partialBody rest out => translates_restart_iff l r taps pfx partialBody rest out⟩

end CSLibExt.Coding.FrameLengthDiscipline
