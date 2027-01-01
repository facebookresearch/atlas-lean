/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleLetterCFLMembershipDefs
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionHardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Languages.ContextFree.Yields
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SUBSET SUM reduces to single-letter context-free language membership

The start production writes one letter followed by one choice per input occurrence. A choice
for `n` writes either nothing or `2*n` letters. The target is `2*t + 1`, always positive.
To generate `2*n`, double the expansion for `n/2` and add two letters if the low bit is set.
The rules need only the successive binary suffixes of each number; equal suffixes can share
a nonterminal because its expansion has a fixed length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership

open BitstringEncoding ComplexityTheory Computability Cslib.Language
open QuasiRealTimeLanguageMembership (GrammarData toSum toEncodedCFG)
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.Karp

private abbrev Rule := ℕ × List (Bool × ℕ)
private abbrev zeroLetter : Bool × ℕ := (true, 0)
private abbrev nt (i : ℕ) := (false, i)

-- The two kinds of nonterminal are distinguished by their low bits. Zero is the start.
private def choice (n : ℕ) := 2 * n + 1
private def fixed (n : ℕ) := 2 * (2 * n + 1)

private def digit (n : ℕ) : Rule :=
  (fixed n, nt (fixed (n / 2)) :: nt (fixed (n / 2)) ::
    if n % 2 = 1 then [zeroLetter, zeroLetter] else [])

private def chain (n : ℕ) : List Rule :=
  if n = 0 then [] else digit n :: chain (n / 2)
termination_by n
decreasing_by omega

private def item (n : ℕ) : List Rule :=
  (choice n, []) :: (choice n, [nt (fixed n)]) :: chain n

private def choices (xs : List ℕ) := xs.map fun n => nt (choice n)

private def grammar (xs : List ℕ) : GrammarData :=
  (2 ^ ((bitEncode xs).length + 2), 0, (0, zeroLetter :: choices xs) ::
    (fixed 0, []) :: xs.flatMap item)

private theorem mem_chain {n : ℕ} {r : Rule} (h : r ∈ chain n) : ∃ m ≤ n, r = digit m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [chain] at h
    split at h
    · contradiction
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, le_rfl, rfl⟩
    obtain ⟨m, hm, he⟩ := ih (n / 2) (by omega) h
    exact ⟨m, by omega, he⟩

private theorem wellFormed (xs : List ℕ) (t : ℕ) : WellFormed (grammar xs, 2 * t + 1) := by
  let N := 2 ^ ((bitEncode xs).length + 2)
  have hN : 2 < N := by
    have : 0 < 2 ^ (bitEncode xs).length := Nat.two_pow_pos _
    unfold N
    rw [pow_add]
    omega
  have bounds (n : ℕ) (hn : n ∈ xs) : choice n < N ∧ fixed n < N := by
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hn
    have h : n.size ≤ (bitEncode (l ++ n :: r)).length := by
      change _ ≤ (((l ++ n :: r).map bitEncode).map delimit).flatten.length
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    have := Nat.size_le.mp h
    simp only [N, pow_add, choice, fixed]
    omega
  refine ⟨⟨show 0 < N by omega, ?_⟩, by omega⟩
  intro p hp
  change p.1 < N ∧ ∀ x ∈ p.2, if x.1 then x.2 < 1 else x.2 < N
  rcases List.mem_cons.mp hp with rfl | hp
  · refine ⟨by change 0 < N; omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.zero_lt_one
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    exact (bounds n hn).1
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨hN, by simp⟩
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨hc, hf⟩ := bounds n hn
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨hc, by simp⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨hc, by simpa [nt] using hf⟩
  obtain ⟨m, hm, rfl⟩ := mem_chain h
  have ha : fixed m < N ∧ fixed (m / 2) < N := by unfold fixed at *; omega
  unfold digit
  split <;> simp [ha.1, ha.2, nt, zeroLetter]

/-! ### Soundness by a valuation on word lengths -/

private def lengths (xs : List ℕ) (i : ℕ) : Language ℕ :=
  if i = 0 then {w | ∃ l : List ℕ, l.Sublist xs ∧ w.length = 2 * l.sum + 1}
  else if i % 2 = 1 then {w | w.length = 0 ∨ w.length = 2 * (i / 2)}
  else {w | w.length = 2 * (i / 4)}

private theorem mem_choice (xs : List ℕ) (n : ℕ) (w : List ℕ) :
    w ∈ lengths xs (choice n) ↔ w.length = 0 ∨ w.length = 2 * n := by
  simp only [lengths, show choice n ≠ 0 by unfold choice; omega,
    show choice n % 2 = 1 by unfold choice; omega, ↓reduceIte,
    show choice n / 2 = n by unfold choice; omega]
  rfl

private theorem mem_fixed (xs : List ℕ) (n : ℕ) (w : List ℕ) :
    w ∈ lengths xs (fixed n) ↔ w.length = 2 * n := by
  simp only [lengths, show fixed n ≠ 0 by unfold fixed; omega,
    show fixed n % 2 ≠ 1 by unfold fixed; omega, ↓reduceIte,
    show fixed n / 4 = n by unfold fixed; omega]
  rfl

private def form (u : List (Bool × ℕ)) := (u.map toSum).map EncodedCFG.decodeSymbol

private theorem choices_length (xs ys : List ℕ) {w : List ℕ}
    (hw : w ∈ evalForm (lengths xs) (form (choices ys))) :
    ∃ l : List ℕ, l.Sublist ys ∧ w.length = 2 * l.sum := by
  induction ys generalizing w with
  | nil =>
    have : w = [] := hw
    exact ⟨[], .slnil, by simp [this]⟩
  | cons n ys ih =>
    change w ∈ lengths xs (choice n) * evalForm (lengths xs) (form (choices ys)) at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨l, hl, he⟩ := ih hv
    rcases (mem_choice xs n u).mp hu with h | h
    · exact ⟨l, hl.cons n, by simp [h, he]⟩
    · exact ⟨n :: l, hl.cons_cons n, by simp [h, he, Nat.mul_add]⟩

private abbrev cfg (xs : List ℕ) := (toEncodedCFG (grammar xs)).toCFG

private theorem valuation (xs : List ℕ) : IsValuation (cfg xs) (lengths xs) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.mp hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  change evalForm (lengths xs) (form p.2) ≤ lengths xs p.1
  rcases List.mem_cons.mp hp with rfl | hp
  · intro w hw
    change w ∈ ({[0]} : Language ℕ) * evalForm (lengths xs) (form (choices xs)) at hw
    obtain ⟨_, rfl, v, hv, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨l, hl, he⟩ := choices_length xs xs hv
    exact ⟨l, hl, by simp [he]⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · rintro w (rfl : w = [])
    exact (mem_fixed xs 0 []).mpr rfl
  obtain ⟨n, _, h⟩ := List.mem_flatMap.mp hp
  rcases List.mem_cons.mp h with rfl | h
  · rintro w (rfl : w = [])
    exact (mem_choice xs n []).mpr (.inl rfl)
  rcases List.mem_cons.mp h with rfl | h
  · change lengths xs (fixed n) * 1 ≤ lengths xs (choice n)
    rw [mul_one]
    exact fun w hw => (mem_choice xs n w).mpr (.inr ((mem_fixed xs n w).mp hw))
  obtain ⟨m, _, rfl⟩ := mem_chain h
  intro w hw
  change w ∈ lengths xs (fixed (m / 2)) * (lengths xs (fixed (m / 2)) *
    evalForm (lengths xs) (form (if m % 2 = 1 then [zeroLetter, zeroLetter] else []))) at hw
  obtain ⟨u, hu, _, hy, rfl⟩ := Language.mem_mul.mp hw
  obtain ⟨v, hv, z, hz, rfl⟩ := Language.mem_mul.mp hy
  rw [mem_fixed] at hu hv
  apply (mem_fixed xs m _).mpr
  rw [List.length_append, List.length_append]
  split at hz
  · change z ∈ ({[0]} : Language ℕ) * ({[0]} * 1) at hz
    rw [mul_one] at hz
    obtain ⟨_, rfl, _, rfl, rfl⟩ := Language.mem_mul.mp hz
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have : z = [] := hz
    rw [this, List.length_nil]
    omega

/-! ### Realizing each sublist -/

private theorem rule_mem {xs : List ℕ} {i : ℕ} {u : List (Bool × ℕ)}
    (h : (i, u) ∈ (grammar xs).2.2) :
    (⟨i, form u⟩ : ContextFreeRule ℕ ℕ) ∈ (cfg xs).rules :=
  EncodedCFG.mem_toCFG_rules.mpr ⟨_, List.mem_map.mpr ⟨(i, u), h, rfl⟩, rfl⟩

private theorem fixed_yields (xs : List ℕ) (n : ℕ) (h : chain n ⊆ (grammar xs).2.2) :
    Yields (cfg xs) [.nonterminal (fixed n)] (List.replicate (2 * n) 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact yields_of_rule (g := cfg xs) (rule_mem (i := fixed 0) (u := [])
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))) .nil
    rw [chain, ite_eq_right hn] at h
    have hr := rule_mem (xs := xs) (i := fixed n) (u := (digit n).2) (h (List.mem_cons_self ..))
    have hy := ih (n / 2) (by omega) (fun _ hm => h (List.mem_cons_of_mem _ hm))
    apply yields_of_rule (g := cfg xs) hr
    change Yields (cfg xs) (form (digit n).2) _
    unfold digit
    split
    · rw [show 2 * n = 2 * (n / 2) + 2 * (n / 2) + 2 by omega,
        List.replicate_add, List.replicate_add]
      exact (hy.append hy).append (.terminal 0 (.terminal 0 .nil))
    · rw [show 2 * n = 2 * (n / 2) + 2 * (n / 2) by omega, List.replicate_add]
      exact hy.append hy

private theorem choices_yield (xs : List ℕ) {ys l : List ℕ} (hl : l.Sublist ys) (hy : ys ⊆ xs) :
    Yields (cfg xs) (form (choices ys)) (List.replicate (2 * l.sum) 0) := by
  have rules {n : ℕ} (hn : n ∈ xs) : item n ⊆ (grammar xs).2.2 := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨n, hn, h⟩))
  induction hl with
  | slnil => exact .nil
  | @cons l ys n _ ih =>
    have hn := rules (hy (List.mem_cons_self ..))
    exact Yields.nonterminal (g := cfg xs)
      (rule_mem (i := choice n) (u := []) (hn (List.mem_cons_self ..)))
      (w₁ := []) .nil (ih (fun _ h => hy (List.mem_cons_of_mem _ h)))
  | @cons_cons l ys n _ ih =>
    have hn := rules (hy (List.mem_cons_self ..))
    have hr := rule_mem (xs := xs) (i := choice n) (u := [nt (fixed n)])
      (hn (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rw [List.sum_cons, Nat.mul_add, List.replicate_add]
    exact Yields.nonterminal (g := cfg xs) hr
      (fixed_yields xs n fun _ h => hn (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (ih (fun _ h => hy (List.mem_cons_of_mem _ h)))

private theorem feasible_iff (xs : List ℕ) (t : ℕ) :
    SingleLetterCFLMembershipFeasible (grammar xs, 2 * t + 1) ↔
      ∃ l : List ℕ, l.Sublist xs ∧ l.sum = t := by
  change List.replicate (2 * t + 1) 0 ∈ (cfg xs).language ↔ _
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := language_le_of_valuation (valuation xs) h
    rw [List.length_replicate] at he
    exact ⟨l, hl, by omega⟩
  · rintro ⟨l, hl, rfl⟩
    rw [List.replicate_succ]
    exact mem_language_iff_yields.mpr (yields_of_rule (g := cfg xs)
      (rule_mem (i := 0) (u := zeroLetter :: choices xs) (List.mem_cons_self ..))
      (.terminal 0 (choices_yield xs hl (List.Subset.refl _))))

/-! ### A polynomial-time loop for concatenating output blocks

Both traversals below shorten the pending input: one removes a frame, the other removes a bit.
If the output block at length `n` has length at most `p(n)`, reserving `n * p(n)` bits pays
for each append and makes the entire state non-increasing in length.
-/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private def gather (next block : Bits → Bits) (x : Bits) : Bits :=
  if (next x).length < x.length then block x ++ gather next block (next x) else []
termination_by x.length

noncomputable section

private def state (p : Polynomial ℕ) (x out : Bits) : Bits :=
  delimit x ++ (delimit (List.replicate ((Polynomial.X * p).eval x.length) false) ++ out)

private def output (s : Bits) : Bits := afterFrame (afterFrame s)

private def advance (p : Polynomial ℕ) (next block : Bits → Bits) (s : Bits) : Bits :=
  state p (next (firstFrame s)) (output s ++ block (firstFrame s))

-- Enforce the length bound even on strings that do not encode a loop state.
private def step (p : Polynomial ℕ) (next block : Bits → Bits) (s : Bits) : Bits :=
  if decide ((firstFrame s).length ≤ (next (firstFrame s)).length) then s
  else if decide ((advance p next block s).length ≤ s.length) then advance p next block s else s

private theorem polyState (p : Polynomial ℕ) {x out : Bits → Bits} (hx : IsPolyTime x)
    (ho : IsPolyTime out) : IsPolyTime fun s => state p (x s) (out s) :=
  polyPack hx (polyPack (hx.comp (polySize (Polynomial.X * p))) ho)

private theorem run (p : Polynomial ℕ) (next block : Bits → Bits)
    (hp : ∀ x, (block x).length ≤ p.eval x.length) (x out : Bits) (k : ℕ) (hk : x.length ≤ k) :
    output ((step p next block)^[k] (state p x out)) = out ++ gather next block x := by
  induction k generalizing x out with
  | zero =>
    rw [gather, ite_eq_right (by omega)]
    simp [output, state]
  | succ k ih =>
    by_cases h : (next x).length < x.length
    · have hpad : (Polynomial.X * p).eval (next x).length + (block x).length ≤
          (Polynomial.X * p).eval x.length := by
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
        refine (Nat.add_le_add (Nat.mul_le_mul_left _ (TM2Composition.eval_mono p h.le))
          (hp x)).trans ?_
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ h
      have hlen : (state p (next x) (out ++ block x)).length ≤ (state p x out).length := by
        simp only [state, List.length_append, length_delimit, List.length_replicate]
        omega
      have hs : step p next block (state p x out) = state p (next x) (out ++ block x) := by
        simp only [step, advance, output, state, firstFrame_delimit, afterFrame_delimit,
          decide_eq_true_eq, not_le.mpr h, ↓reduceIte]
        exact ite_eq_left hlen
      rw [gather, ite_eq_left h, Function.iterate_succ_apply, hs, ih _ _ (by omega),
        List.append_assoc]
    · have hs : step p next block (state p x out) = state p x out := by
        simp only [step, state, firstFrame_delimit, decide_eq_true_eq, Nat.le_of_not_gt h,
          ↓reduceIte]
      rw [Function.iterate_fixed hs, gather, ite_eq_right h]
      simp [output, state]

private theorem polyGather {next block : Bits → Bits} (hn : IsPolyTime next)
    (hb : IsPolyTime block) : IsPolyTime (gather next block) := by
  obtain ⟨p, hp⟩ := hb.length_bound
  have hi := isPolyTime_id (α := Bits)
  have ho : IsPolyTime output := polyAfterFrame.comp polyAfterFrame
  have hn' := polyFirstFrame.comp hn
  have ha : IsPolyTime (advance p next block) :=
    polyState p hn' (polyAppend ho (polyFirstFrame.comp hb))
  have hs : IsPolyTime (step p next block) :=
    polyIte ((polyPair hn' polyFirstFrame).comp polyLengthLe) hi
      (polyIte ((polyPair hi ha).comp polyLengthLe) ha hi)
  have hit := hs.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, step, decide_eq_true_eq]
    split_ifs <;> omega)
  have he : gather next block = fun x =>
      let s := state p x []
      output ((step p next block)^[(bitEncode s).length + 1] s) := by
    funext x
    exact (run p next block hp x [] ((bitEncode (state p x [])).length + 1) (by
      simp only [length_bitEncode_bits, state, List.length_append, length_delimit]
      omega)).symm
  rw [he]
  exact ((polyState p hi (polyConst [])).comp hit).comp ho

end

/-! ### Encoding the grammar -/

-- A nonterminal in a right-hand side and a production in the list of rules each require
-- an outer frame. Their first fields (the flag and the left side) are themselves framed.
private def ntFrame (x : Bits) := delimit (delimit (bitEncode false) ++ x)
private def ruleFrame (x u : Bits) := delimit (delimit x ++ u)
private def choiceBits (x : Bits) := true :: x
private def fixedBits (x : Bits) := false :: true :: x

private theorem polyNt : IsPolyTime ntFrame :=
  (polyPack (polyConst (bitEncode false)) isPolyTime_id).comp polyDelimit

private theorem polyRule {x u : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u) :
    IsPolyTime fun s => ruleFrame (x s) (u s) := (polyPack hx hu).comp polyDelimit

private theorem polyChoice : IsPolyTime choiceBits :=
  polyAppend (polyConst [true]) isPolyTime_id

private theorem polyFixed : IsPolyTime fixedBits := polyAppend (polyConst [false]) polyChoice

private theorem choiceBits_eq (n : ℕ) : choiceBits (encodeNat n) = encodeNat (choice n) :=
  (Emit3.encodeNat_bit1 n).symm

private theorem fixedBits_eq (n : ℕ) : fixedBits (encodeNat n) = encodeNat (fixed n) := by
  rw [fixed, Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit1]
  rfl

private def writeDigit (x : Bits) : Bits :=
  let child := ntFrame (fixedBits x.tail)
  ruleFrame (fixedBits x) (child ++ (child ++
    if x.headD false then bitEncode [zeroLetter, zeroLetter] else []))

private theorem polyDigit : IsPolyTime writeDigit := by
  have h := (polyTail.comp polyFixed).comp polyNt
  have hi := isPolyTime_id (α := Bits)
  exact polyRule polyFixed (polyAppend h (polyAppend h
    (polyIte (polyHead hi) (polyConst (bitEncode [zeroLetter, zeroLetter])) (polyConst []))))

private theorem writeDigit_eq (n : ℕ) :
    writeDigit (encodeNat n) = delimit (bitEncode (digit n)) := by
  simp only [writeDigit, SSVerify.tail_encodeNat, SSVerify.headD_encodeNat, decide_eq_true_eq,
    fixedBits_eq, digit]
  split <;> rfl

private theorem gather_chain (n : ℕ) :
    gather List.tail writeDigit (encodeNat n) = bitEncode (chain n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [gather, chain]
    by_cases hn : n = 0
    · subst n
      rfl
    have h : (encodeNat n).tail.length < (encodeNat n).length := by
      rw [List.length_tail, BinaryNatEncoding.length_encodeNat]
      have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
      omega
    rw [ite_eq_left h, ite_eq_right hn, SSVerify.tail_encodeNat, ih _ (by omega),
      writeDigit_eq, bitEncode_cons]

private def writeItem (x : Bits) : Bits :=
  ruleFrame (choiceBits x) [] ++ (ruleFrame (choiceBits x) (ntFrame (fixedBits x)) ++
    gather List.tail writeDigit x)

private theorem polyItem : IsPolyTime writeItem :=
  polyAppend (polyRule polyChoice (polyConst [])) (polyAppend
    (polyRule polyChoice (polyFixed.comp polyNt)) (polyGather polyTail polyDigit))

private theorem writeItem_eq (n : ℕ) : writeItem (encodeNat n) = bitEncode (item n) := by
  have h : bitEncode [nt (fixed n)] = ntFrame (encodeNat (fixed n)) :=
    List.append_nil _
  rw [writeItem, choiceBits_eq, fixedBits_eq, gather_chain, ← h]
  rfl

private theorem gather_frames (f : Bits → Bits) (xs : List ℕ) :
    gather afterFrame (f ∘ firstFrame) (bitEncode xs) = xs.flatMap fun n => f (encodeNat n) := by
  induction xs with
  | nil => rw [gather]; rfl
  | cons n xs ih =>
    rw [bitEncode_cons, gather, afterFrame_delimit, ite_eq_left (by
      rw [List.length_append, length_delimit]; omega), Function.comp_apply,
      firstFrame_delimit, ih]
    rfl

private def writeRules (x : Bits) : Bits :=
  let rhs := delimit (bitEncode zeroLetter) ++
    gather afterFrame ((ntFrame ∘ choiceBits) ∘ firstFrame) x
  ruleFrame [] rhs ++ (delimit (bitEncode ((fixed 0, []) : Rule)) ++
    gather afterFrame (writeItem ∘ firstFrame) x)

private theorem polyRules : IsPolyTime writeRules := by
  have hc := polyGather polyAfterFrame (polyFirstFrame.comp (polyChoice.comp polyNt))
  exact polyAppend (polyRule (polyConst []) (polyAppend (polyConst (delimit (bitEncode zeroLetter)))
    hc)) (polyAppend (polyConst (delimit (bitEncode ((fixed 0, []) : Rule))))
      (polyGather polyAfterFrame (polyFirstFrame.comp polyItem)))

private theorem writeRules_eq (xs : List ℕ) : writeRules (bitEncode xs) =
    bitEncode (grammar xs).2.2 := by
  have hc : gather afterFrame ((ntFrame ∘ choiceBits) ∘ firstFrame) (bitEncode xs) =
      bitEncode (choices xs) := by
    rw [gather_frames, choices, bitEncode_eq_flatMap, List.flatMap_map]
    simp only [Function.comp_def, choiceBits_eq]
    rfl
  have hi : gather afterFrame (writeItem ∘ firstFrame) (bitEncode xs) =
      bitEncode (xs.flatMap item) := by
    rw [gather_frames]
    simp only [writeItem_eq, bitEncode_eq_flatMap, List.flatMap_assoc]
  simp only [writeRules, hc, hi]
  rfl

private def transform (s : Bits) : Bits :=
  let x := afterFrame s
  let count := List.replicate (x.length + 2) false ++ [true]
  delimit (delimit count ++ (delimit [] ++ writeRules x)) ++ choiceBits (firstFrame s)

private theorem polyTransform : IsPolyTime transform := by
  have hz := polySize (Polynomial.X + Polynomial.C 2)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hz
  have hc := polyAfterFrame.comp (polyAppend hz (polyConst [true]))
  exact polyPack (polyPack hc (polyPack (polyConst []) (polyAfterFrame.comp polyRules)))
    (polyFirstFrame.comp polyChoice)

private theorem transform_encode (xs : List ℕ) (t : ℕ) :
    transform (encodeSS xs t) = bitEncode (grammar xs, 2 * t + 1) := by
  have he : encodeSS xs t = delimit (encodeNat t) ++ bitEncode xs := by
    rw [encodeSS, bitEncode_eq_flatMap]
    rfl
  simp only [transform, he, afterFrame_delimit, firstFrame_delimit, writeRules_eq,
    ← Emit3.encodeNat_two_pow, choiceBits_eq]
  rfl

private theorem correct (xs : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS xs t) = singleLetterCFLMembershipDec (transform (encodeSS xs t)) := by
  rw [transform_encode, Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true,
    singleLetterCFLMembershipDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wellFormed, true_and, feasible_iff]

/-- **SUBSET SUM reduces to SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1983), problem [2]; Huynh
(1982, 1984). -/
public theorem subsetSumDec_polyManyOneRed_singleLetterCFLMembership :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.subsetSumDec singleLetterCFLMembershipDec := by
  -- The round trip through PARTITION preserves all answers and always returns canonical frames.
  have h := Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  refine ⟨_, h.comp polyTransform, fun x => ?_⟩
  rw [Partition.reduceFromSubsetSum_correct, Partition.reduceToSubsetSum_correct]
  simp only [Function.comp_apply, Partition.reduceToSubsetSum]
  split
  · exact correct _ _
  · exact correct [] 1

end MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership
