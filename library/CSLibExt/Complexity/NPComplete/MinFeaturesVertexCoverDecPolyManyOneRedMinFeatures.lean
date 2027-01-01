/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinFeaturesDefs
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# VERTEX COVER reduces to MIN-FEATURES

This module proves `vertexCoverDec_polyManyOneRed_minFeatures` in the namespace
`MetaMathlibExt.Complexity.NPComplete.MinFeatures`.

The reduction follows Davies and Russell (1994). A vertex cover instance `(k, G)` with `G` on
`n` vertices and `k ≤ n` becomes the MIN-FEATURES instance with one input feature per vertex
and cardinality `k`.
Every pair slot `t` of the encoding (and one spare slot) gives an example: when the slot
holds an edge `ij`, the example has features `i` and `j` set and target true; otherwise it is the
all-false vector with target false. The spare slot always gives the all-false example with
target false. A feature set separates the examples with different targets exactly when it meets
every edge, that is, when it is a vertex cover of `G`.
For `k > n` or malformed strings the reduction emits the fixed zero-feature, size-one no-instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinFeatures

section Helpers

open BitstringEncoding Computability Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open ComplexityTheory Turing Function TM2Program

private abbrev Bits := List Bool

private def pack (x y : Bits) := delimit x ++ y

private theorem pid : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def un (n : ℕ) := List.replicate n false

private def PN (f : Bits → ℕ) := IsPolyTime fun x => un (f x)

private theorem plen {f : Bits → Bits} (hf : IsPolyTime f) : PN (fun x => (f x).length) := by
  simpa [PN, un, Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem pc (n : ℕ) : PN (fun _ => n) := polyConst _

private theorem padd {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    PN (fun x => f x + g x) := by
  unfold PN un at *
  simpa only [List.replicate_add] using polyAppend hf hg

private theorem PN.pre {f : Bits → ℕ} {g : Bits → Bits} (hf : PN f) (hg : IsPolyTime g) :
    PN (fun x => f (g x)) := hg.comp hf

private def trim (s : Bits) :=
  if (firstFrame s).isEmpty then s else pack (firstFrame s).tail (afterFrame s).tail

private theorem trim_run (n t : ℕ) (y : Bits) (ht : n ≤ t) :
    (trim^[t] (pack (un n) y) |> afterFrame) = y.drop n := by
  induction t generalizing n y with
  | zero => simp [Nat.eq_zero_of_le_zero ht, pack]
  | succ t ih =>
    cases n with
    | zero =>
      rw [iterate_succ_apply, show trim (pack (un 0) y) = pack (un 0) y by simp [trim, pack, un]]
      exact ih 0 y (by omega)
    | succ n =>
      rw [iterate_succ_apply, show trim (pack (un (n+1)) y) = pack (un n) y.tail by
        simp [trim, pack, un, List.replicate_succ], ih n y.tail (by omega)]
      exact List.drop_tail

private theorem pdrop {f : Bits → ℕ} {g : Bits → Bits} (hf : PN f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (g x).drop (f x)) := by
  have h : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) pid
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := h.iterate 3 (fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [pack, length_bitEncode_bits, List.length_append, length_delimit, List.length_tail]
    omega)
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run (f x) _ (g x) (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit, un,
      List.length_replicate]
    omega)).symm

private theorem psub {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    PN (fun x => f x - g x) := by
  simpa [PN, un] using plen (pdrop hg hf)

private def work (x : Bits) (i : ℕ) (fuel acc : Bits) :=
  pack x (pack (un i) (pack fuel acc))

private def step (F : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let a := afterFrame s
  let b := afterFrame a
  let i := firstFrame a
  let y := F (firstFrame s) i.tail.length
  if i.isEmpty then s else
    if decide (y.length ≤ (firstFrame b).length) then
      pack (firstFrame s) (pack i.tail (pack ((firstFrame b).drop y.length) (y ++ afterFrame b)))
    else s

private theorem pstep {F : Bits → ℕ → Bits}
    (h : ∀ {x : Bits → Bits} {i : Bits → ℕ}, IsPolyTime x → PN i →
      IsPolyTime (fun s => F (x s) (i s))) : IsPolyTime (step F) := by
  have hi := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have hy := h polyFirstFrame (plen (hi.comp polyTail))
  have hf := hb.comp polyFirstFrame
  exact polyIte (hi.comp polyIsEmpty) pid
    (polyIte ((polyPair hf hy).comp polyLengthLe)
      (polyPack polyFirstFrame (polyPack (hi.comp polyTail)
        (polyPack (pdrop (plen hy) hf) (polyAppend hy (hb.comp polyAfterFrame))))) pid)

private theorem step_bound (F : Bits → ℕ → Bits) (s : Bits) :
    (bitEncode (step F s)).length ≤ (bitEncode s).length + 9 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  simp only [step, length_bitEncode_bits, decide_eq_true_eq]
  split_ifs with h₁ h₂ <;> try simp only [pack, List.length_append, length_delimit,
    List.length_tail, List.length_drop] at h₂ ⊢
  all_goals omega

private theorem work_run (F : Bits → ℕ → Bits) (x : Bits) (M : ℕ) (t i : ℕ)
    (fuel acc : Bits) (ht : i ≤ t) (hf : i * M ≤ fuel.length)
    (h : ∀ j < i, (F x j).length ≤ M) :
    afterFrame (afterFrame (afterFrame ((step F)^[t] (work x i fuel acc)))) =
      (List.range i).flatMap (F x) ++ acc := by
  induction t generalizing i fuel acc with
  | zero => simp [Nat.eq_zero_of_le_zero ht, work, pack]
  | succ t ih =>
    rw [iterate_succ_apply]
    cases i with
    | zero =>
      rw [show step F (work x 0 fuel acc) = work x 0 fuel acc by simp [step, work, pack, un]]
      exact ih 0 fuel acc (by omega) hf h
    | succ i =>
      have hy := h i (by omega)
      rw [Nat.succ_mul] at hf
      have hl : (F x i).length ≤ fuel.length := by omega
      rw [show step F (work x (i+1) fuel acc) =
        work x i (fuel.drop (F x i).length) (F x i ++ acc) by
          simp [step, work, pack, un, List.replicate_succ, hl]]
      rw [ih i _ _ (by omega) (by rw [List.length_drop]; omega) (fun j hj => h j (by omega))]
      simp [List.range_succ]

private theorem pflat {n : Bits → ℕ} {F : Bits → ℕ → Bits} (hn : PN n)
    (h : ∀ {x : Bits → Bits} {i : Bits → ℕ}, IsPolyTime x → PN i →
      IsPolyTime (fun s => F (x s) (i s))) :
    IsPolyTime (fun x => (List.range (n x)).flatMap (F x)) := by
  obtain ⟨p, hp⟩ := (h polyFirstFrame (plen polyAfterFrame)).length_bound
  let q := Polynomial.X * p
  let start (x : Bits) := pack x (un (n x))
  have hs : IsPolyTime start := polyPack pid hn
  have ha : IsPolyTime (fun x => work x (n x) (un (q.eval (start x).length)) []) :=
    polyPack pid (polyPack hn (polyPack (hs.comp (polySize q)) (polyConst [])))
  have hi := (pstep h).iterate 9 (step_bound F)
  convert (((ha.comp hi).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
    using 2 with x
  have he : (start x).length = 2 * x.length + 1 + n x := by
    simp [start, pack, length_delimit, un]
  symm
  apply Eq.trans (work_run F x (p.eval (start x).length) _ _ _ _ ?_ ?_ ?_)
  · simp
  · simp only [length_bitEncode_bits, work, pack, List.length_append, length_delimit, un,
      List.length_replicate]
    omega
  · rw [un, List.length_replicate]
    simp only [q, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j hj
    have hj' := hp (pack x (un j))
    simp only [pack, firstFrame_delimit, afterFrame_delimit, un, List.length_replicate] at hj'
    exact hj'.trans (TM2Composition.eval_mono _ (by
      simp only [List.length_append, length_delimit, List.length_replicate]
      omega))

private theorem number : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private theorem PN.bin {f : Bits → ℕ} (hf : PN f) : IsPolyTime (fun x => bitEncode (f x)) := by
  simpa [Function.comp_def, un] using IsPolyTime.comp (show IsPolyTime _ from
    (show IsPolyTime (fun x => un (f x)) from hf)) number

private theorem plt {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa [BinaryNatEncoding.bitEncode_nat] using polyNatLt hf.bin hg.bin

private theorem peq {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    IsPolyTime (fun x => decide (f x = g x)) := by
  simpa [BinaryNatEncoding.bitEncode_nat] using polyNatEq hf.bin hg.bin

private theorem pif {f g : Bits → ℕ} {b : Bits → Bool} (hb : IsPolyTime b)
    (hf : PN f) (hg : PN g) : PN (fun x => if b x then f x else g x) := by
  unfold PN at *
  convert polyIte hb hf hg using 2 with x
  dsimp only
  split <;> rfl

private theorem emit_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Bits) :
    (l.filter p).flatMap f = l.flatMap (fun a => if p a then f a else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

private theorem ppairs {n : Bits → ℕ} {F : Bits → ℕ × ℕ → Bits} (hn : PN n)
    (h : ∀ {x : Bits → Bits} {i j : Bits → ℕ}, IsPolyTime x → PN i → PN j →
      IsPolyTime (fun s => F (x s) (i s, j s))) :
    IsPolyTime (fun s => (pairs (n s)).flatMap (F s)) := by
  have row (s : Bits) (i : ℕ) :
      ((((List.range (n s)).reverse.filter (i < ·)).map (i, ·)).flatMap (F s)) =
        (List.range (n s)).flatMap fun j =>
          if decide (i < n s - 1 - j) then F s (i, n s - 1 - j) else [] := by
    rw [List.flatMap_map, emit_filter]
    simp only [List.range_eq_range', List.reverse_range', List.flatMap_map,
      Nat.zero_add]
  simp only [pairs, List.flatMap_assoc, row]
  apply pflat hn
  intro x i hx hi
  apply pflat (hn.pre hx)
  intro y j hy hj
  have ht := psub (psub ((hn.pre hx).pre hy) (pc 1)) hj
  exact polyIte (plt (hi.pre hy) ht) (h (hy.comp hx) (hi.pre hy) ht) (polyConst [])

private theorem countPairs {n : Bits → ℕ} (hn : PN n) :
    PN (fun x => (pairs (n x)).length) := by
  have h := ppairs (F := fun _ _ => [false]) hn (fun _ _ _ => polyConst _)
  simpa using plen h

private def endpoint (n i : ℕ) (right : Bool) :=
  let e := (pairs n).getD i (0, 0)
  if right then e.2 else e.1

private theorem pendpoint {n i : Bits → ℕ} (hn : PN n) (hi : PN i) (r : Bool) :
    PN (fun x => endpoint (n x) (i x) r) := by
  let f (e : ℕ × ℕ) := un (if r then e.2 else e.1)
  have h := ppairs (F := fun _ e => delimit (f e)) hn (by
    intro x a b _ ha hb
    cases r
    · exact IsPolyTime.comp (show IsPolyTime (fun s => un (a s)) from ha) polyDelimit
    · exact IsPolyTime.comp (show IsPolyTime (fun s => un (b s)) from hb) polyDelimit)
  unfold PN
  convert polyFrameAt hi.bin h using 2 with x
  have he : (pairs (n x)).flatMap (fun e => delimit (f e)) =
      (((pairs (n x)).map f).map delimit).flatten := by
    rw [List.map_map, List.flatMap_def]
    rfl
  rw [he, frameAt, undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat,
    decode_encodeNat]
  change f ((pairs (n x)).getD (i x) (0, 0)) = ((pairs (n x)).map f).getD (i x) []
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (pairs (n x))[i x]? <;> simp [f, un]

open ComplexityTheory.IsPolyTime (combine)

private def readStep (active b : Bool) : Bool × Bits :=
  (active && b, if active && b then [false] else [])

private def readCount (s : Bits) := (scan readStep (fun _ => []) true s).length

private def rest (s : Bits) := s.drop (readCount s + 1)

private theorem read_spec (n : ℕ) (s : Bits) :
    readCount (List.replicate n true ++ false :: s) = n := by
  have h (y : Bits) : scan readStep (fun _ => []) false y = [] := by
    induction y with
    | nil => rfl
    | cons b y ih => exact ih
  unfold readCount
  induction n with
  | zero => exact congrArg List.length (h s)
  | succ n ih => simpa [List.replicate_succ, scan, readStep] using ih

private theorem rest_spec (n : ℕ) (s : Bits) :
    rest (List.replicate n true ++ false :: s) = s := by
  rw [rest, read_spec, ← List.drop_drop,
    show (List.replicate n true ++ false :: s).drop n = false :: s by
      simp]
  rfl

private theorem scan_off (y : Bits) : scan readStep (fun _ => []) false y = [] := by
  induction y with
  | nil => rfl
  | cons b y ih => exact ih

private theorem readCount_true (s : Bits) : readCount (true :: s) = readCount s + 1 := by
  simp [readCount, scan, readStep]

private theorem readCount_false (s : Bits) : readCount (false :: s) = 0 := by
  simp [readCount, scan, readStep, scan_off]

private theorem rest_true (s : Bits) : rest (true :: s) = rest s := by
  simp [rest, readCount_true]

private theorem rest_false (s : Bits) : rest (false :: s) = s := by
  simp [rest, readCount_false]

private theorem decomp (s : Bits) (h : s.length = readCount s + 1 + (rest s).length) :
    s = List.replicate (readCount s) true ++ false :: rest s := by
  induction s with
  | nil => simp [readCount, scan, rest] at h
  | cons b s ih =>
    cases b
    · simp [readCount_false, rest_false]
    · rw [readCount_true, rest_true] at h ⊢
      simp only [List.length_cons] at h
      rw [List.replicate_succ, List.cons_append, ← ih (by omega)]

private def valid (s : Bits) : Bool :=
  decide (readCount s ≤ readCount (rest s)) &&
    decide ((rest (rest s)).length = (pairs (readCount (rest s))).length) &&
    decide (s.length = readCount s + readCount (rest s) + 2 + (rest (rest s)).length)

private theorem ple {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    IsPolyTime (fun x => decide (f x ≤ g x)) := by
  convert polyNotB (plt hg hf) using 2 with x
  by_cases h : f x ≤ g x
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

private theorem valid_spec {s : Bits} (h : valid s = true) :
    s = encodeKG (readCount s) (readCount (rest s)) (rest (rest s)) ∧
      readCount s ≤ readCount (rest s) ∧
      (rest (rest s)).length = (pairs (readCount (rest s))).length := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have l1 : (rest s).length = s.length - (readCount s + 1) := by
    rw [rest, List.length_drop]
  have l2 : (rest (rest s)).length = (rest s).length - (readCount (rest s) + 1) := by
    rw [rest, List.length_drop]
  refine ⟨?_, h1, h2⟩
  rw [encodeKG, ← decomp (rest s) (by omega), ← decomp s (by omega)]

private theorem valid_encodeKG (k n : ℕ) (bits : Bits) :
    valid (encodeKG k n bits) = true ↔ k ≤ n ∧ bits.length = (pairs n).length := by
  have h1 : readCount (encodeKG k n bits) = k := read_spec _ _
  have h2 : rest (encodeKG k n bits) = List.replicate n true ++ false :: bits := rest_spec _ _
  have hl : (encodeKG k n bits).length = k + n + 2 + bits.length := by
    simp [encodeKG]
    omega
  simp [valid, h1, h2, read_spec, rest_spec, hl]

/-! ### The MIN-FEATURES instance -/

private def onE (bs : Bits) (t : ℕ) : Bool := (bs.drop t).headD false

private def cell (n : ℕ) (bs : Bits) (t l : ℕ) : Bool :=
  onE bs t && (decide (l = endpoint n t false) || decide (l = endpoint n t true))

private def ex (n : ℕ) (bs : Bits) (t : ℕ) : List Bool × Bool :=
  ((List.range n).map (cell n bs t), onE bs t)

private def target (n k : ℕ) (bs : Bits) : MinFeaturesInstance :=
  (n, (List.range ((pairs n).length + 1)).map (ex n bs), k)

private theorem encList {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map, List.flatMap_def]
  rfl

private def exCode (n : ℕ) (bs : Bits) (t : ℕ) : Bits :=
  delimit (pack ((List.range n).flatMap fun l => delimit [cell n bs t l]) [onE bs t])

private theorem enc_target (n k : ℕ) (bs : Bits) :
    bitEncode (target n k bs) = pack (bitEncode n)
      (pack ((List.range ((pairs n).length + 1)).flatMap (exCode n bs)) (bitEncode k)) := by
  change delimit (bitEncode n) ++
    (delimit (bitEncode ((List.range ((pairs n).length + 1)).map (ex n bs))) ++ bitEncode k) = _
  rw [encList, List.flatMap_map]
  simp only [pack, ex]
  congr 3
  refine congrArg (List.flatMap · _) (funext fun t => ?_)
  change delimit (delimit (bitEncode ((List.range n).map (cell n bs t))) ++ [onE bs t]) = _
  rw [encList, List.flatMap_map]
  rfl

private theorem pbool {b : Bits → Bool} (hb : IsPolyTime b) :
    IsPolyTime (fun s => [b s]) := by
  convert polyIte hb (polyConst [true]) (polyConst [false]) using 2 with s
  cases b s <;> rfl

private theorem pcell {n t l : Bits → ℕ} {bs : Bits → Bits} (hn : PN n) (hb : IsPolyTime bs)
    (ht : PN t) (hl : PN l) : IsPolyTime (fun s => cell (n s) (bs s) (t s) (l s)) :=
  combine Bool.and (polyHead (pdrop ht hb))
    (combine Bool.or (peq hl (pendpoint hn ht false)) (peq hl (pendpoint hn ht true)))

private theorem pexCode {n t : Bits → ℕ} {bs : Bits → Bits} (hn : PN n) (hb : IsPolyTime bs)
    (ht : PN t) : IsPolyTime (fun s => exCode (n s) (bs s) (t s)) := by
  unfold exCode
  refine (polyPack ?_ (pbool (polyHead (pdrop ht hb)))).comp polyDelimit
  apply pflat hn
  intro y j hy hj
  exact (pbool (pcell (hn.pre hy) (hy.comp hb) (ht.pre hy) hj)).comp polyDelimit

private theorem ptarget {n k : Bits → ℕ} {bs : Bits → Bits}
    (hn : PN n) (hk : PN k) (hb : IsPolyTime bs) :
    IsPolyTime (fun s => bitEncode (target (n s) (k s) (bs s))) := by
  simp only [enc_target]
  refine polyPack hn.bin (polyPack ?_ hk.bin)
  apply pflat (padd (countPairs hn) (pc 1))
  intro x i hx hi
  exact pexCode (hn.pre hx) (hx.comp hb) hi

private def transform (s : Bits) : Bits :=
  if valid s then bitEncode (target (readCount (rest s)) (readCount s) (rest (rest s)))
  else bitEncode (target 0 1 [])

private theorem ptransform : IsPolyTime transform := by
  have hr : PN readCount := plen (polyScan _ _ _)
  have ht : IsPolyTime rest := pdrop (padd hr (pc 1)) pid
  have hn : PN (fun s => readCount (rest s)) := hr.pre ht
  have hb : IsPolyTime (fun s => rest (rest s)) := ht.comp ht
  have hl : PN (fun s => s.length) := plen pid
  have hv : IsPolyTime valid := combine Bool.and (combine Bool.and (ple hr hn)
      (peq (plen hb) (countPairs hn)))
    (peq hl (padd (padd (padd hr hn) (pc 2)) (plen hb)))
  exact polyIte hv (ptarget hn hr hb) (polyConst _)

/-! ### Correctness -/

variable {n k : ℕ} {bs : List Bool}

private theorem edge_info (hb : bs.length = (pairs n).length) {t : ℕ}
    (he : onE bs t = true) :
    t < (pairs n).length ∧ endpoint n t false < endpoint n t true ∧ endpoint n t true < n ∧
      adjBits n bs (endpoint n t false) (endpoint n t true) = true := by
  unfold onE at he
  have ht : t < (pairs n).length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at he
    simp at he
  rw [List.drop_eq_getElem_cons (by omega), List.headD_cons] at he
  have hi := (pairs_nodup n).idxOf_getElem t ht
  have hm := List.getElem_mem ht
  have e1 : endpoint n t false = ((pairs n)[t]).1 := by simp [endpoint, ht]
  have e2 : endpoint n t true = ((pairs n)[t]).2 := by simp [endpoint, ht]
  rw [e1, e2]
  generalize (pairs n)[t] = p at hm hi ⊢
  obtain ⟨a, b⟩ := p
  obtain ⟨h1, h2⟩ := mem_pairs.1 hm
  refine ⟨ht, h1, h2, ?_⟩
  rw [adjBits_eq_getElem hb h1 h2]
  simpa [hi] using he

private theorem adj_slot (hb : bs.length = (pairs n).length) {x y : ℕ} (hxy : x < y)
    (hy : y < n) (h : adjBits n bs x y = true) :
    ∃ t < (pairs n).length, endpoint n t false = x ∧ endpoint n t true = y ∧
      onE bs t = true := by
  have hm : (x, y) ∈ pairs n := mem_pairs.2 ⟨hxy, hy⟩
  have ht := List.idxOf_lt_length_of_mem hm
  refine ⟨_, ht, ?_, ?_, ?_⟩
  · simp [endpoint, ht]
  · simp [endpoint, ht]
  · unfold onE
    rw [List.drop_eq_getElem_cons (by omega), List.headD_cons]
    rw [adjBits_eq_getElem hb hxy hy] at h
    exact h

private theorem getD_ex (t : ℕ) {j : ℕ} (hj : j < n) :
    (ex n bs t).1.getD j false = cell n bs t j := by
  simp [ex, List.getD_eq_getElem?_getD, hj]

private theorem onE_last (hb : bs.length = (pairs n).length) :
    onE bs (pairs n).length = false := by
  simp [onE, List.drop_eq_nil_of_le (le_of_eq hb)]

private theorem cell_off {t : ℕ} (h : onE bs t = false) (l : ℕ) : cell n bs t l = false := by
  simp [cell, h]

private theorem separates (hb : bs.length = (pairs n).length) {S : Finset (Fin n)}
    (hcov : (toGraph n bs).IsVertexCover (S : Set (Fin n))) {t t' : ℕ}
    (h1 : onE bs t = true) (h2 : onE bs t' = false) :
    ∃ j ∈ S, cell n bs t j ≠ cell n bs t' j := by
  obtain ⟨-, ha, hbn, hadj⟩ := edge_info hb h1
  have hG : (toGraph n bs).Adj ⟨_, ha.trans hbn⟩ ⟨_, hbn⟩ :=
    ⟨fun h => absurd (congrArg Fin.val h) (by simp; omega), hadj⟩
  rcases hcov hG with h | h
  · exact ⟨_, h, by rw [cell_off h2]; simp [cell, h1]⟩
  · exact ⟨_, h, by rw [cell_off h2]; simp [cell, h1]⟩

private theorem feasible_iff (hb : bs.length = (pairs n).length) :
    MinFeaturesFeasible (target n k bs) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bs).IsVertexCover (S : Set (Fin n)) := by
  have hdef : MinFeaturesFeasible (target n k bs) ↔ ∃ S : Finset (Fin n), S.card = k ∧
      ∀ x ∈ (List.range ((pairs n).length + 1)).map (ex n bs),
        ∀ y ∈ (List.range ((pairs n).length + 1)).map (ex n bs),
          (∀ j ∈ S, x.1.getD j false = y.1.getD j false) → x.2 = y.2 := Iff.rfl
  rw [hdef]
  constructor
  · rintro ⟨S, hS, hsep⟩
    refine ⟨S, hS, ?_⟩
    have key (x y : Fin n) (hxy : (x : ℕ) < y) (hadj : (toGraph n bs).Adj x y) :
        x ∈ S ∨ y ∈ S := by
      obtain ⟨t, ht, e1, e2, he⟩ := adj_slot hb hxy y.isLt hadj.2
      by_contra hc
      simp only [not_or] at hc
      have := hsep (ex n bs t) (List.mem_map.2 ⟨t, by simp; omega, rfl⟩)
        (ex n bs (pairs n).length) (List.mem_map.2 ⟨_, by simp, rfl⟩) (by
          intro j hj
          rw [getD_ex _ j.isLt, getD_ex _ j.isLt, cell_off (onE_last hb)]
          have h1 : (j : ℕ) ≠ x := fun h => hc.1 (by rwa [← Fin.ext h])
          have h2 : (j : ℕ) ≠ y := fun h => hc.2 (by rwa [← Fin.ext h])
          simp [cell, e1, e2, h1, h2])
      simp [ex, he, onE_last hb] at this
    intro x y hadj
    simp only [Finset.mem_coe]
    rcases lt_trichotomy (x : ℕ) y with h | h | h
    · exact key x y h hadj
    · exact absurd (Fin.ext h) hadj.ne
    · exact (key y x h hadj.symm).symm
  · rintro ⟨S, hS, hcov⟩
    refine ⟨S, hS, ?_⟩
    intro x hx y hy hag
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨t', -, rfl⟩ := List.mem_map.1 hy
    change onE bs t = onE bs t'
    have agree (j : Fin n) (hj : j ∈ S) : cell n bs t j = cell n bs t' j := by
      have := hag j hj
      rwa [getD_ex _ j.isLt, getD_ex _ j.isLt] at this
    cases h1 : onE bs t <;> cases h2 : onE bs t'
    · rfl
    · obtain ⟨j, hj, hne⟩ := separates hb hcov h2 h1
      exact absurd (agree j hj).symm hne
    · obtain ⟨j, hj, hne⟩ := separates hb hcov h1 h2
      exact absurd (agree j hj) hne
    · rfl

private theorem wf_target : WellFormed (target n k bs) := by
  intro x hx
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  simp [ex, target]

private theorem dec_target (hb : bs.length = (pairs n).length) :
    minFeaturesDec (bitEncode (target n k bs)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bs).IsVertexCover (S : Set (Fin n)) := by
  simp only [minFeaturesDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [← feasible_iff hb]
  exact ⟨fun h => h.2, fun h => ⟨wf_target, h⟩⟩

private theorem dec_bad : minFeaturesDec (bitEncode (target 0 1 [])) = false := by
  simp only [minFeaturesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, -⟩
  have := Finset.card_le_univ S
  change S.card ≤ Fintype.card (Fin 0) at this
  change S.card = 1 at hS
  rw [Fintype.card_fin] at this
  omega

private theorem correct (x : Bits) : vertexCoverDec x = minFeaturesDec (transform x) := by
  by_cases hv : valid x = true
  · obtain ⟨hx, -, hb⟩ := valid_spec hv
    have ht : transform x =
        bitEncode (target (readCount (rest x)) (readCount x) (rest (rest x))) := by
      simp [transform, hv]
    rw [ht]
    generalize readCount x = k at hx hb ⊢
    generalize readCount (rest x) = n at hx hb ⊢
    generalize rest (rest x) = bits at hx hb ⊢
    subst hx
    rw [Bool.eq_iff_iff, dec_target hb, vertexCoverDec, kgDec_encodeKG_eq_true]
    exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
  · have ht : transform x = bitEncode (target 0 1 []) := by
      simp [transform, hv]
    rw [ht, dec_bad, vertexCoverDec, kgDec, decide_eq_false_iff_not]
    rintro ⟨k, n, bits, rfl, hb, S, hS, -⟩
    apply hv
    refine (valid_encodeKG k n bits).2 ⟨?_, hb⟩
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    omega

private theorem reduction : PolyManyOneRed vertexCoverDec minFeaturesDec :=
  ⟨transform, ptransform, correct⟩

end Helpers

/-- **VERTEX COVER reduces to MIN-FEATURES.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Davies and Russell (1994). -/
public theorem vertexCoverDec_polyManyOneRed_minFeatures :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec minFeaturesDec
    := reduction

end MetaMathlibExt.Complexity.NPComplete.MinFeatures
