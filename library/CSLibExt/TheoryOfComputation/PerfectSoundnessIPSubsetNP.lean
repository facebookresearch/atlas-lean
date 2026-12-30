/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.OfFn
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Interactive proofs with perfect soundness are in NP

Perfect completeness lets us fix the verifier's coins to the all-zero string. Our certificate
lists the messages, alternating between verifier and prover. At each round we check the
verifier's message and both length bounds, and transfer the two messages from the certificate
to the transcript. This keeps even the intermediate states of the simulation small.

Source:
O. Goldreich, "Computational Complexity: A Conceptual Perspective",
Cambridge University Press, 2008, Section 9.1.2, Proposition 9.2.
-/

@[expose] public section

namespace Cslib.PerfectSoundnessIPSubsetNPWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Interactive proofs with perfect completeness and perfect soundness.** A decision
problem $L$ is in this class when there are polynomials $s$, $r$ and $q$ with
natural-number coefficients and polynomial-time functions $V_{\mathrm{msg}}$ (the
verifier's message function) and $V_{\mathrm{dec}}$ (its decision function) with the
following property. For a bitstring $x$, a prover $P$ (an arbitrary function from
transcripts to bitstrings) and a coin string $c$, let $G(P, c)$ be the outcome of the
shared interactive-proof game `IPGame` with message length cap $q(|x|)$, verifier
$V_{\mathrm{msg}}$ and $V_{\mathrm{dec}}$, prover $P$, input $x$, coins $c$, $r(|x|)$ rounds
and the empty initial transcript. Then for every bitstring $x$: if $L(x)$ is true, some
prover $P$ makes $G(P, c)$ true for every coin string $c \in \{0,1\}^{s(|x|)}$
(perfect completeness); and if $L(x)$ is false, every prover $P$ makes $G(P, c)$ true
for no coin string $c \in \{0,1\}^{s(|x|)}$ (perfect soundness).

This is the perfect-completeness / perfect-soundness variant of interactive proofs. It
differs from the bounded-error class `IP` (completeness at least $2/3$, soundness at most
$1/3$), which equals `PSPACE`. -/
def PerfectSoundnessIP : DecisionComplexityClass :=
  {L | ∃ s r q : Polynomial ℕ,
    ∃ Vmsg : List Bool × List Bool × List (List Bool) → List Bool,
    ∃ Vdec : List Bool × List Bool × List (List Bool) → Bool,
    IsPolyTime Vmsg ∧ IsPolyTime Vdec ∧
    ∀ x,
      (L x = true →
        ∃ P : List (List Bool) → List Bool,
          ∀ coins : Fin (s.eval x.length) → Bool,
            IPGame (q.eval x.length) Vmsg Vdec P x (List.ofFn coins)
              (r.eval x.length) [] = true) ∧
      (L x = false →
        ∀ P : List (List Bool) → List Bool,
          Set.ncard {coins : Fin (s.eval x.length) → Bool |
            IPGame (q.eval x.length) Vmsg Vdec P x (List.ofFn coins)
              (r.eval x.length) [] = true} = 0)}

/-! ### The certificate checker -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)
open Cslib.Complexity.DenseSAT.Converter
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev View := Bits × Bits × List Bits

-- The transcript uses one frame per message. To call the verifier, convert the payloads
-- to the canonical list encoding, which also frames the individual bits of each message.
private theorem polyTranscript : IsPolyTime (fun u => (undelimitBlocks u).getD []) := by
  apply polyDecode
  let expand := blocks [] (fun b => [true, true, true, b, true, false]) (fun _ => [false])
  have hs (t : List Bits) : expand (t.map delimit).flatten = bitEncode t := by
    induction t with
    | nil => simp [expand, bitEncode_eq_flatMap]
    | cons m t ih =>
        unfold expand at ih ⊢
        rw [List.map_cons, List.flatten_cons, blocks_frame, ih, bitEncode_cons,
          bitEncode_list, delimit_eq, flatMap_delimit_encSnd]
        simp [encFst]
  have he : IsPolyTime expand := polyBlocks _ _ _
  convert polyIte polyUndelimitBlocksIsSome he (polyConst []) using 2 with u
  cases h : undelimitBlocks u with
  | none => rfl
  | some t =>
      change bitEncode t = expand u
      rw [blocks_decode_sound h, hs]

-- A state stores the input, a unary round counter, the unread certificate and the transcript.
-- The empty bit string is reserved for rejection.
private def state (x : Bits) (n : ℕ) (w : Bits) (t : List Bits) : Bits :=
  delimit x ++ (delimit (List.replicate n false) ++ (delimit w ++ (t.map delimit).flatten))

private def view (s : Polynomial ℕ) (z : Bits) : View :=
  (firstFrame z, List.replicate (s.eval (firstFrame z).length) false,
    (undelimitBlocks (afterFrame (afterFrame (afterFrame z)))).getD [])

private theorem polyView (s : Polynomial ℕ) : IsPolyTime (view s) := by
  apply polyDecode
  exact polyPack (polyFirstFrame.comp polyEncode)
    (polyPack ((polyFirstFrame.comp (polySize s)).comp polyEncode)
      ((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyTranscript).comp
        polyEncode))

private def step (s q : Polynomial ℕ) (msg : View → Bits) (z : Bits) : Bits :=
  let fuel := firstFrame (afterFrame z)
  let w := firstFrame (afterFrame (afterFrame z))
  let past := afterFrame (afterFrame (afterFrame z))
  let m := firstFrame w
  let a := firstFrame (afterFrame w)
  let cap := q.eval (firstFrame z).length
  if fuel.isEmpty then z
  else if (decide (m = msg (view s z)) && decide (m.length ≤ cap) && decide (a.length ≤ cap)) then
    delimit (firstFrame z) ++ (delimit fuel.tail ++ (delimit (afterFrame (afterFrame w)) ++
      (past ++ (delimit m ++ delimit a))))
  else []

-- This bound holds even on malformed states: a payload consumes two bits per bit read,
-- and the only possible overhead comes from restoring frame terminators.
private theorem length_step (s q : Polynomial ℕ) (msg : View → Bits) (z : Bits) :
    (step s q msg z).length ≤ z.length + 5 := by
  have h₁ := length_frames z
  have h₂ := length_frames (afterFrame z)
  have h₃ := length_frames (afterFrame (afterFrame z))
  have h₄ := length_frames (firstFrame (afterFrame (afterFrame z)))
  have h₅ := length_frames (afterFrame (firstFrame (afterFrame (afterFrame z))))
  unfold step
  dsimp only
  split
  · omega
  split
  · simp only [List.length_append, length_delimit, List.length_tail]
    omega
  · simp

private theorem polyStep (s q : Polynomial ℕ) {msg : View → Bits} (hm : IsPolyTime msg) :
    IsPolyTime (step s q msg) := by
  have hf := polyAfterFrame.comp polyFirstFrame
  have hw := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ht := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hmsg := hw.comp polyFirstFrame
  have ha := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hc := polyFirstFrame.comp (polySize q)
  have heq := (polyPair hmsg ((polyView s).comp hm)).comp polyListEq
  have hcheck := combine Bool.and (combine Bool.and heq ((polyPair hc hmsg).comp polyLengthLe))
    ((polyPair hc ha).comp polyLengthLe)
  have hnext := polyPack polyFirstFrame (polyPack (hf.comp polyTail)
    (polyPack ((hw.comp polyAfterFrame).comp polyAfterFrame)
      (polyAppend ht (polyPack hmsg (ha.comp polyDelimit)))))
  have hid : IsPolyTime (fun z : Bits => z) := polyDecode polyEncode
  apply polyIte (hf.comp polyIsEmpty) hid
  apply polyIte _ hnext (polyConst [])
  simpa only [Function.comp_def, List.length_replicate] using hcheck

private def finish (s : Polynomial ℕ) (dec : View → Bool) (z : Bits) : Bool :=
  !z.isEmpty && dec (view s z)

private def replay (s q : Polynomial ℕ) (msg : View → Bits) (dec : View → Bool)
    (x : Bits) (n : ℕ) (w : Bits) (t : List Bits) (k : ℕ) : Bool :=
  finish s dec ((step s q msg)^[k] (state x n w t))

-- `IsPolyTime.iterate` gives one step per encoded state bit plus one. The initial unary
-- counter guarantees enough steps, and the checker does nothing after the last round.
private def check (s r q : Polynomial ℕ) (msg : View → Bits) (dec : View → Bool)
    (p : Bits × Bits) : Bool :=
  let n := r.eval p.1.length
  replay s q msg dec p.1 n p.2 [] ((bitEncode (state p.1 n p.2 [])).length + 1)

private theorem polyCheck (s r q : Polynomial ℕ) {msg : View → Bits} {dec : View → Bool}
    (hm : IsPolyTime msg) (hd : IsPolyTime dec) : IsPolyTime (check s r q msg dec) := by
  have hinit : IsPolyTime (fun p : Bits × Bits => state p.1 (r.eval p.1.length) p.2 []) := by
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    apply polyFromRaw (polyPack hx (polyPack (hx.comp (polySize r))
      ((polyAfterFrame.comp hu).comp polyDelimit)))
    rintro ⟨x, w⟩
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
    simp [state, unframeBits_encode]
  have hiter := (polyStep s q hm).iterate 15 (fun z => by
    rw [length_bitEncode_list, length_bitEncode_list]
    have := length_step s q msg z
    omega)
  have hfin : IsPolyTime (finish s dec) :=
    combine Bool.and (polyNotB polyIsEmpty) ((polyView s).comp hd)
  exact (hinit.comp hiter).comp hfin

/-! ### Correctness of replay -/

section

variable (s q : Polynomial ℕ) (msg : List Bool × List Bool × List (List Bool) → List Bool)
  (dec : List Bool × List Bool × List (List Bool) → Bool) (x : List Bool)

private theorem replay_zero (w : Bits) (t : List Bits) (k : ℕ) :
    replay s q msg dec x 0 w t k = dec (x, List.replicate (s.eval x.length) false, t) := by
  have h : step s q msg (state x 0 w t) = state x 0 w t := by simp [step, state]
  rw [replay, Function.iterate_fixed h]
  have hn : (state x 0 w t).isEmpty = false := by
    simp [state, delimit]
  simp [finish, hn, show view s (state x 0 w t) = (x, List.replicate (s.eval x.length) false, t)
    by simp [view, state, undelimitBlocks_flatten_delimit]]

private theorem replay_succ (n : ℕ) (w : Bits) (t : List Bits) (k : ℕ) :
    let m := firstFrame w
    let a := firstFrame (afterFrame w)
    replay s q msg dec x (n + 1) w t (k + 1) = true ↔
      (m = msg (x, List.replicate (s.eval x.length) false, t) ∧
        m.length ≤ q.eval x.length ∧ a.length ≤ q.eval x.length) ∧
      replay s q msg dec x n (afterFrame (afterFrame w)) (t ++ [m, a]) k = true := by
  intro m a
  have hs : step s q msg (state x (n + 1) w t) =
      if m = msg (x, List.replicate (s.eval x.length) false, t) ∧
          m.length ≤ q.eval x.length ∧ a.length ≤ q.eval x.length then
        state x n (afterFrame (afterFrame w)) (t ++ [m, a])
      else [] := by
    simp [step, view, state, m, a, List.replicate_succ, undelimitBlocks_flatten_delimit,
      and_assoc]
  rw [replay, Function.iterate_succ_apply, hs]
  split
  · next h => rw [and_iff_right h]; rfl
  · next h =>
      have hreject : step s q msg [] = [] := by simp [step]
      rw [Function.iterate_fixed hreject]
      simp [finish, h]

-- Each accepted round contributes two frames of length at most twice the cap plus one.
private theorem complete (P : List Bits → Bits) (n : ℕ) (t : List Bits)
    (h : IPGame (q.eval x.length) msg dec P x (List.replicate (s.eval x.length) false) n t = true) :
    ∃ w : Bits, w.length ≤ n * (4 * q.eval x.length + 2) ∧
      ∀ k ≥ n, replay s q msg dec x n w t k = true := by
  induction n generalizing t with
  | zero =>
      refine ⟨[], by simp, fun k _ => ?_⟩
      rw [replay_zero]
      exact h
  | succ n ih =>
      let m := msg (x, List.replicate (s.eval x.length) false, t)
      let a := P (t ++ [m])
      rw [IPGame] at h
      split at h
      · next hcap =>
          change m.length ≤ q.eval x.length ∧ a.length ≤ q.eval x.length at hcap
          obtain ⟨w, hw, hrun⟩ := ih (t ++ [m, a]) h
          refine ⟨delimit m ++ (delimit a ++ w), ?_, ?_⟩
          · rw [List.length_append, List.length_append, length_delimit, length_delimit,
              Nat.succ_mul n]
            omega
          · rintro (_ | k) hk
            · omega
            apply (replay_succ s q msg dec x n _ t k).2
            simp only [firstFrame_delimit, afterFrame_delimit]
            exact ⟨⟨rfl, hcap⟩, hrun k (by omega)⟩
      · contradiction

-- Even a malformed certificate determines actual replies via the total frame readers.
-- Extend a prover on the short histories, so no later reply can change an earlier one.
private theorem sound (n : ℕ) (w : Bits) (t : List Bits) (k : ℕ) (hk : n ≤ k)
    (h : replay s q msg dec x n w t k = true) (P : List Bits → Bits) :
    ∃ P' : List Bits → Bits, (∀ u, u.length ≤ t.length → P' u = P u) ∧
      IPGame (q.eval x.length) msg dec P' x (List.replicate (s.eval x.length) false) n t =
        true := by
  induction n generalizing w t k P with
  | zero =>
      rw [replay_zero] at h
      exact ⟨P, fun _ _ => rfl, h⟩
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          obtain ⟨⟨hm, hcap⟩, hrun⟩ := (replay_succ s q msg dec x n w t k).1 h
          let m := firstFrame w
          let a := firstFrame (afterFrame w)
          obtain ⟨P', hP', hgame⟩ := ih _ _ k (by omega) hrun
            (fun u => if u.length ≤ t.length then P u else a)
          have ha : P' (t ++ [m]) = a := by rw [hP' _ (by simp)]; simp
          refine ⟨P', fun u hu => (hP' u (by simp; omega)).trans (ite_eq_left hu), ?_⟩
          rw [IPGame, ← hm]
          change (if m.length ≤ q.eval x.length ∧ (P' (t ++ [m])).length ≤ q.eval x.length then
            IPGame _ _ _ _ _ _ _ (t ++ [m, P' (t ++ [m])]) else false) = true
          rw [ha, ite_eq_left hcap]
          exact hgame

end

/-- **Interactive proofs with perfect soundness are in NP.** Let $L$ have an interactive
proof whose verifier runs in probabilistic polynomial time, which some prover makes accept
every $x \in L$ with probability one (perfect completeness) and which accepts no
$x \notin L$ with positive probability against any prover (perfect soundness). Then
$L \in \mathrm{NP}$: for $x \in L$ some transcript of polynomially many messages together
with the verifier's coin sequence leads to acceptance, a polynomial-length certificate
checked by rerunning the verifier on those coins and messages, while for $x \notin L$ no
such accepting transcript exists by perfect soundness.

Source: O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge
University Press, 2008, Section 9.1.2, Proposition 9.2. -/
public theorem perfect_soundness_ip_subset_np :
    PerfectSoundnessIP ⊆ NP := by
  rintro L ⟨s, r, q, msg, dec, hm, hd, hL⟩
  refine ⟨r * (Polynomial.C 4 * q + Polynomial.C 2), check s r q msg dec,
    polyCheck s r q hm hd, fun x => ?_⟩
  have enough (w : Bits) : r.eval x.length ≤
      (bitEncode (state x (r.eval x.length) w [])).length + 1 := by
    simp only [length_bitEncode_list, state, List.length_append, length_delimit,
      List.length_replicate]
    omega
  constructor
  · intro hx
    obtain ⟨P, hP⟩ := (hL x).1 hx
    have hg := hP (fun _ => false)
    rw [List.ofFn_const] at hg
    obtain ⟨w, hw, hrun⟩ := complete s q msg dec x P _ [] hg
    exact ⟨w, by simpa using hw, hrun _ (enough w)⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨P, -, hg⟩ := sound s q msg dec x _ w [] _ (enough w) hw (fun _ => [])
    by_contra hx
    have hz := (hL x).2 (Bool.eq_false_iff.mpr hx) P
    apply Nat.ne_of_gt _ hz
    rw [Set.ncard_pos]
    refine ⟨fun _ => false, ?_⟩
    simpa only [Set.mem_ofPred_eq, List.ofFn_const] using hg

end Cslib.PerfectSoundnessIPSubsetNPWanted
