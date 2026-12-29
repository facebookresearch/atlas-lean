/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Decidability.PrimrecList
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Machines.Turing.SingleTape.PolyTime
import CSLibExt.Computability.Machines.Turing.SingleTape.OfRecursive
import CSLibExt.Computability.Machines.Turing.SingleTape.ToRecursive
import CSLibExt.Computability.Machines.Turing.Universal.PolyTime
import CSLibExt.Computability.OutputBitQuery
import MathlibExt.Computability.RE

/-!
# Ladner's theorem

If `P ≠ NP`, there is a language in `NP` outside `P` that is neither NP-hard nor NP-complete.
The proof uses delayed diagonalization. It alternates between retaining and discarding
words of dense CNF-SAT, advancing the stage when a clocked search finds a disagreement
with a polynomial-time decider or a proposed reduction from dense CNF-SAT.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.Ladner

open ComplexityTheory Cslib.Complexity
open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Cslib.Turing.Universal Cslib.Turing.Universal.Clocked
open _root_.Turing
open Cslib.Turing (SingleTapeTM BiTape)
open Relation Computability

private abbrev Word := List Bool

private def decodedBits (w : Word) : Word := (bitDecode w).elim [] id

private theorem poly_decodedBits : IsPolyTime decodedBits :=
  PolyRaw.decodeElim (polyCanonical_list polyCanonical_bool)
    (polyDecodable_list polyDecodable_bool) PolyRaw.id []

private theorem decodedBits_encode (w : Word) : decodedBits (bitEncode w) = w := by
  simp [decodedBits]

private theorem const_mem_P (b : Bool) : (fun _ : Word => b) ∈ P :=
  polyHead (polyConst [b])

private theorem short_mem_P (n : ℕ) (L : DecisionProblem)
    (hL : ∀ x, n ≤ x.length → L x = false) : L ∈ P := by
  induction n generalizing L with
  | zero =>
    have he : L = fun _ => false := funext fun x => hL x (Nat.zero_le _)
    exact he ▸ const_mem_P false
  | succ n ih =>
    have sub (b : Bool) : IsPolyTime (fun x : Word => L (b :: x)) :=
      ih _ fun x hx => hL _ (by simpa using Nat.succ_le_succ hx)
    have hp := polyIteB polyIsEmpty (const_mem_P (L []))
      (polyIteB (polyHead polyId) (polyTail.comp (sub true)) (polyTail.comp (sub false)))
    have he : (fun x : Word => if x.isEmpty then L [] else
        if x.headD false then L (true :: x.tail) else L (false :: x.tail)) = L := by
      funext x
      cases x with
      | nil => rfl
      | cons b x => cases b <;> rfl
    exact he ▸ hp

private theorem mem_P_of_tail_eq {A B : DecisionProblem} (hB : B ∈ P) (n : ℕ)
    (h : ∀ x, n ≤ x.length → A x = B x) : A ∈ P := by
  let E : DecisionProblem := fun x => Bool.xor (A x) (B x)
  have hE : E ∈ P := short_mem_P n E fun x hx => by
    simp [E, h x hx]
  have he : (fun x => Bool.xor (E x) (B x)) = A := by
    funext x
    simp only [E]
    cases A x <;> cases B x <;> rfl
  exact he ▸ combine_mem_P Bool.xor hE hB

private def restrict (A : DecisionProblem) (mask : Word → Bool) : DecisionProblem :=
  fun x => mask x && A x

private theorem restrict_mem_NP {A : DecisionProblem} {mask : DecisionProblem} (hA : A ∈ NP)
    (hAP : A ∉ P) (hm : mask ∈ P) : restrict A mask ∈ NP := by
  obtain ⟨z, hz⟩ : ∃ z, A z = false := by
    by_contra! h
    have he : A = fun _ => true := funext fun x => by
      cases hx : A x
      · exact (h x hx).elim
      · rfl
    exact hAP (he ▸ const_mem_P true)
  apply mem_NP_of_polyManyOneRed hA
  refine ⟨fun x => if mask x then x else z, polyIte hm polyId (polyConst z), fun x => ?_⟩
  cases hx : mask x <;> simp [restrict, hx, hz]

private abbrev Stage := ℕ × List Bool

private def admits (i : ℕ) : Bool := decide (i % 2 = 0)

private def advance (test : Stage → Bool) (s : Stage) : Stage :=
  let record := s.2 ++ [admits s.1]
  (if test (s.1, record) then s.1 + 1 else s.1, record)

private def schedule (test : Stage → Bool) : ℕ → Stage
  | 0 => (0, [])
  | n + 1 => advance test (schedule test n)

private def phase (test : Stage → Bool) (n : ℕ) : ℕ := (schedule test n).1

private def history (test : Stage → Bool) (n : ℕ) : List Bool := (schedule test n).2

private theorem history_succ (test : Stage → Bool) (n : ℕ) :
    history test (n + 1) = history test n ++ [admits (phase test n)] := rfl

private theorem length_history (test : Stage → Bool) (n : ℕ) :
    (history test n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history_succ, ih]

private theorem history_getD (test : Stage → Bool) {i n : ℕ} (h : i < n) :
    (history test n)[i]?.getD false = admits (phase test i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [history_succ]
    by_cases hi : i < n
    · rw [List.getElem?_append_left (by simpa only [length_history] using hi)]
      exact ih hi
    · have he : i = n := by omega
      subst i
      simp [length_history]

private theorem phase_succ (test : Stage → Bool) (n : ℕ) :
    phase test (n + 1) =
      if test (phase test n, history test (n + 1)) then phase test n + 1
      else phase test n := rfl

private theorem phase_mono (test : Stage → Bool) : Monotone (phase test) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [phase_succ]
  split <;> omega

private def language (A : DecisionProblem) (test : Stage → Bool) : DecisionProblem :=
  restrict A (fun x => admits (phase test x.length))

private def initialLanguage (A : DecisionProblem) (mask : List Bool) : DecisionProblem :=
  restrict A (fun x => mask[x.length]?.getD false)

private theorem prefix_agrees (A : DecisionProblem) (test : Stage → Bool) {n : ℕ} {x : Word}
    (hx : x.length < n) :
    initialLanguage A (history test n) x = language A test x := by
  simp only [initialLanguage, language, restrict, history_getD test hx]

private def mismatch (A : DecisionProblem) (D : ℕ → DecisionProblem) (R : ℕ → Word → Word)
    (i : ℕ) (B : DecisionProblem) (bound : ℕ → Prop) : Prop :=
  if i % 2 = 0 then
    ∃ x, bound x.length ∧ D (i / 2) x ≠ B x
  else
    ∃ x, bound (R (i / 2) x).length ∧ A x ≠ B (R (i / 2) x)

private theorem mismatch_iff_prefix (A : DecisionProblem) (D : ℕ → DecisionProblem)
    (R : ℕ → Word → Word) (test : Stage → Bool) (i n : ℕ) :
    mismatch A D R i (initialLanguage A (history test n)) (· < n) ↔
      mismatch A D R i (language A test) (· < n) := by
  unfold mismatch
  split
  · exact exists_congr fun x => and_congr_right fun hx => by rw [prefix_agrees A test hx]
  · exact exists_congr fun x => and_congr_right fun hx => by rw [prefix_agrees A test hx]

private theorem mismatch_if_stationary {A : DecisionProblem} (hA : A ∉ P)
    {D : ℕ → DecisionProblem} {R : ℕ → Word → Word} (hD : ∀ i, D i ∈ P)
    (hR : ∀ i, IsPolyTime (R i)) (test : Stage → Bool) {N i : ℕ}
    (hfix : ∀ n, N ≤ n → phase test n = i) :
    ∃ n, mismatch A D R i (language A test) (· < n) := by
  by_cases he : i % 2 = 0
  · have hne : D (i / 2) ≠ language A test := by
      intro hEq
      apply hA
      apply mem_P_of_tail_eq (hD (i / 2)) N
      intro x hx
      rw [hEq]
      simp [language, restrict, admits, hfix _ hx, he]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    refine ⟨x.length + 1, ?_⟩
    simp only [mismatch, he, ite_true]
    exact ⟨x, Nat.lt_succ_self _, hx⟩
  · have hL : language A test ∈ P := short_mem_P N _ fun x hx => by
      simp [language, restrict, admits, hfix _ hx, he]
    have hne : A ≠ language A test ∘ R (i / 2) := by
      intro hEq
      exact hA ((PolyManyOneRed.mem_P ⟨_, hR (i / 2), congrFun hEq⟩ hL))
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    refine ⟨(R (i / 2) x).length + 1, ?_⟩
    simp only [mismatch, he, ite_false]
    exact ⟨x, Nat.lt_succ_self _, hx⟩

private theorem phase_unbounded {test : Stage → Bool}
    (h : ∀ N i, (∀ n, N ≤ n → phase test n = i) → False) :
    ∀ i, ∃ n, phase test n = i := by
  intro i
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨N, hN⟩ := ih
    have hex : ∃ n, i < phase test n := by
      by_contra! hle
      apply h N i
      intro n hn
      exact le_antisymm (hle n) (hN ▸ phase_mono test hn)
    let n := Nat.find hex
    have hn : i < phase test n := Nat.find_spec hex
    cases hn' : n with
    | zero => simp [hn', phase, schedule] at hn
    | succ k =>
      have hk : phase test k ≤ i := Nat.le_of_not_gt (Nat.find_min hex (by omega))
      rw [hn', phase_succ] at hn
      refine ⟨n, ?_⟩
      rw [hn', phase_succ]
      by_cases ht : test (phase test k, history test (k + 1)) <;> simp [ht] at hn ⊢ <;> omega

private theorem mismatch_for_every_stage {A : DecisionProblem} (hA : A ∉ P)
    {D : ℕ → DecisionProblem} {R : ℕ → Word → Word} (hD : ∀ i, D i ∈ P)
    (hR : ∀ i, IsPolyTime (R i)) (test : Stage → Bool)
    (hsound : ∀ i n, test (i, history test n) →
      mismatch A D R i (initialLanguage A (history test n)) (· < n))
    (hcomplete : ∀ i, (∃ n, mismatch A D R i (language A test) (· < n)) →
      ∃ N, ∀ n, N ≤ n → test (i, history test n)) :
    ∀ i, ∃ n, mismatch A D R i (language A test) (· < n) := by
  have hreach := phase_unbounded (test := test) fun N i hfix => by
    obtain ⟨M, hM⟩ := hcomplete i (mismatch_if_stationary hA hD hR test hfix)
    let n := max N M
    have h₀ := hfix n (le_max_left _ _)
    have h₁ := hfix (n + 1) (by omega)
    have ht := hM (n + 1) ((le_max_right N M).trans (Nat.le_succ _))
    rw [phase_succ, h₀] at h₁
    simp only [ht, ite_true] at h₁
    omega
  intro i
  obtain ⟨n, hn⟩ := hreach (i + 1)
  have hex : ∃ n, i < phase test n := ⟨n, by omega⟩
  let k := Nat.find hex
  have hk : i < phase test k := Nat.find_spec hex
  cases he : k with
  | zero => simp [he, phase, schedule] at hk
  | succ m =>
    have hm : phase test m ≤ i := Nat.le_of_not_gt (Nat.find_min hex (by omega))
    rw [he, phase_succ] at hk
    split at hk
    next ht =>
      have heq : phase test m = i := by omega
      exact ⟨m + 1, (mismatch_iff_prefix A D R test i _).mp
        (hsound _ _ (heq ▸ ht))⟩
    next ht => omega

private theorem poly_admits : PolyRaw admits := by
  refine ⟨fun b => [!b.headD false], polyBit (polyNotB (polyHead polyId)), fun i => ?_⟩
  change [!(Computability.encodeNat i).headD false] = [admits i]
  rw [Cslib.Complexity.Karp.SSVerify.headD_encodeNat]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [admits, hi]

private theorem poly_advance {test : Stage → Bool} (htest : PolyRaw test) :
    PolyRaw (advance test) := by
  have hp : PolyRaw (fun s : Stage => s.2 ++ [admits s.1]) :=
    PolyRaw.append PolyRaw.snd (PolyRaw.singleton (PolyRaw.fst.comp poly_admits))
  exact PolyRaw.pair (((PolyRaw.pair PolyRaw.fst hp).comp htest).ite
    (PolyRaw.fst.comp PolyRaw.succ) PolyRaw.fst) hp

private theorem advance_length (test : Stage → Bool) (s : Stage) :
    (bitEncode (advance test s)).length ≤ (bitEncode s).length + 5 := by
  have hsucc : (bitEncode (s.1 + 1)).length ≤ (bitEncode s.1).length + 1 := by
    change (Computability.encodeNat (s.1 + 1)).length ≤ (Computability.encodeNat s.1).length + 1
    rw [← succBits_encodeNat]
    exact length_succBits _
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit, advance,
    length_bitEncode_bits, List.length_cons, List.length_nil]
  split <;> omega

private theorem fold_advance_length (test : Stage → Bool) (s : Stage) (x : Word) :
    (bitEncode (x.foldl (fun s _ => advance test s) s)).length ≤
      (bitEncode s).length + 5 * x.length := by
  induction x generalizing s with
  | nil => simp
  | cons b x ih =>
    rw [List.foldl_cons, List.length_cons]
    have h := ih (advance test s)
    have ha := advance_length test s
    omega

private theorem fold_advance_eq (test : Stage → Bool) (x : Word) (n : ℕ) :
    x.foldl (fun s _ => advance test s) (schedule test n) = schedule test (n + x.length) := by
  induction x generalizing n with
  | nil => simp
  | cons b x ih =>
    simp only [List.foldl_cons, List.length_cons]
    change x.foldl _ (schedule test (n + 1)) = _
    rw [ih]
    congr 1
    omega

private theorem poly_mask {test : Stage → Bool} (htest : PolyRaw test) :
    IsPolyTime (fun x : Word => admits (phase test x.length)) := by
  have hp : PolyRaw (fun p : Stage × Bool => advance test p.1) :=
    PolyRaw.fst.comp (poly_advance htest)
  have hf := PolyRaw.foldl hp (Polynomial.C 5 * Polynomial.X) (fun s x => by
    have h := fold_advance_length test s x
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_pair,
      List.length_append, length_delimit, length_bitEncode_bits]
    omega)
  have h := (((((PolyRaw.const ((0, []) : Stage)).pair PolyRaw.id).comp hf).comp
    PolyRaw.fst).comp poly_admits).isPolyTime
  convert h using 2 with x
  change admits (schedule test x.length).1 =
    admits (x.foldl (fun s _ => advance test s) (schedule test 0)).1
  rw [fold_advance_eq, Nat.zero_add]

private theorem intermediate_of_stage_test {A : DecisionProblem} (hA : A ∈ NP) (hAP : A ∉ P)
    {D : ℕ → DecisionProblem} {R : ℕ → Word → Word} (hD : ∀ i, D i ∈ P)
    (hR : ∀ i, IsPolyTime (R i)) (hD' : ∀ B ∈ P, ∃ i, D i = B)
    (hR' : ∀ f, IsPolyTime f → ∃ i, R i = f) (test : Stage → Bool) (htest : PolyRaw test)
    (hsound : ∀ i n, test (i, history test n) →
      mismatch A D R i (initialLanguage A (history test n)) (· < n))
    (hcomplete : ∀ i, (∃ n, mismatch A D R i (language A test) (· < n)) →
      ∃ N, ∀ n, N ≤ n → test (i, history test n)) :
    ∃ L ∈ NP, L ∉ P ∧ ¬ NPHard L := by
  have hm := mismatch_for_every_stage hAP hD hR test hsound hcomplete
  refine ⟨language A test, restrict_mem_NP hA hAP (poly_mask htest), ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := hD' _ h
    obtain ⟨n, hn⟩ := hm (2 * i)
    have hz : (2 * i) % 2 = 0 := by omega
    have hd : (2 * i) / 2 = i := by omega
    obtain ⟨x, -, hx⟩ := by simpa only [mismatch, hz, ite_true, hd] using hn
    exact hx (congrFun hi x)
  · intro h
    obtain ⟨f, hf, he⟩ := h A hA
    obtain ⟨i, hi⟩ := hR' f hf
    obtain ⟨n, hn⟩ := hm (2 * i + 1)
    have hz : ¬ (2 * i + 1) % 2 = 0 := by omega
    have hd : (2 * i + 1) / 2 = i := by omega
    obtain ⟨x, -, hx⟩ := by simpa only [mismatch, hz, ite_false, hd] using hn
    exact hx (by simpa only [hi] using he x)

private theorem poly_input_cells : IsPolyTime (fun w : Word => cells (input w)) := by
  let next (_ : Unit) (b : Bool) := ((), cell (bitSym b))
  have he : scan next (fun _ => []) () = fun w : Word => cells (input w) := by
    funext w
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, next, input, cells, ih]
  exact he ▸ polyScan next (fun _ => []) ()

private theorem poly_clocked {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (c : Code) (word : α → Word) (time : α → ℕ) (out : Option (List ℕ) → β)
    {W T O : Word → Word} (hW : IsPolyTime W) (hT : IsPolyTime T) (hO : IsPolyTime O)
    (hw : ∀ a, W (bitEncode a) = word a)
    (ht : ∀ a, T (bitEncode a) = List.replicate (time a) true)
    (ho : ∀ r, O (encOut r) = bitEncode (out r)) :
    IsPolyTime (fun a => out (c.evalSteps (word a) (time a))) := by
  have hprep := polyAppend (polyAppend hT (polyConst [false]))
    (polyAppend (hW.comp poly_input_cells) (polyConst (false :: (codeCells c).reverse)))
  obtain ⟨I⟩ := Cslib.Complexity.Preimage.raw_computable hprep
  obtain ⟨U⟩ := nonempty_univPolyTime
  obtain ⟨F⟩ := Cslib.Complexity.Preimage.raw_computable hO
  let prepare : TM2ComputableInPolyTime (bitEncode : α → Word)
      (fun a : Code × Word × ℕ => encIn a.1 a.2.1 a.2.2)
      (fun a : α => (c, word a, time a)) :=
    { toTM2ComputableAux := I.toTM2ComputableAux
      time := I.time
      outputsFun := fun a => by
        simpa [Function.comp_def, encIn, cell, hw a, ht a] using I.outputsFun (bitEncode a) }
  let readout : TM2ComputableInPolyTime encOut bitEncode out :=
    { toTM2ComputableAux := F.toTM2ComputableAux
      time := F.time
      outputsFun := fun r => by simpa [ho r] using F.outputsFun (encOut r) }
  exact ⟨TM2Composition.compComputable (TM2Composition.compComputable prepare U) readout⟩

private theorem poly_clocked_halts {α : Type} [BitstringEncoding α]
    (c : Code) (word : α → Word) (time : α → ℕ)
    {W T : Word → Word} (hW : IsPolyTime W) (hT : IsPolyTime T)
    (hw : ∀ a, W (bitEncode a) = word a)
    (ht : ∀ a, T (bitEncode a) = List.replicate (time a) true) :
    IsPolyTime (fun a => (c.evalSteps (word a) (time a)).isSome) := by
  refine poly_clocked c word time Option.isSome hW hT (polyBit (polyHead polyId)) hw ht ?_
  intro r
  cases r <;> rfl

-- The seed holds the stage number and the full prefix, whose length supplies the clock.
private abbrev Probe := Stage × Word

private abbrev ScanState := Stage × (Word × Bool)

private def scanStep (probe : Probe → Bool) (s : ScanState) (b : Bool) : ScanState :=
  let p := s.2.1 ++ [b]
  (s.1, p, s.2.2 || probe (s.1, p))

private def scanTest (probe : Probe → Bool) (s : Stage) : Bool :=
  (s.2.foldl (scanStep probe) (s, [], false)).2.2

private theorem scanStep_poly {probe : Probe → Bool} (h : PolyRaw probe) :
    PolyRaw (fun p : ScanState × Bool => scanStep probe p.1 p.2) := by
  have seed : PolyRaw (fun p : ScanState × Bool => p.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  have rest : PolyRaw (fun p : ScanState × Bool => p.1.2) :=
    PolyRaw.fst.comp PolyRaw.snd
  have record : PolyRaw (fun p : ScanState × Bool => p.1.2.1 ++ [p.2]) :=
    PolyRaw.append (rest.comp PolyRaw.fst) (PolyRaw.singleton PolyRaw.snd)
  exact seed.pair (record.pair (PolyRaw.boolOp Bool.or (rest.comp PolyRaw.snd)
    ((seed.pair record).comp h)))

private theorem scanStep_length (probe : Probe → Bool) (s : ScanState) (b : Bool) :
    (bitEncode (scanStep probe s b)).length = (bitEncode s).length + 6 := by
  simp only [scanStep, PolyRaw.encode_prod, List.length_append, length_delimit,
    length_bitEncode_bits, PolyRaw.encode_bool, List.length_cons, List.length_nil]
  omega

private theorem scanFold_length (probe : Probe → Bool) (s : ScanState) (p : Word) :
    (bitEncode (p.foldl (scanStep probe) s)).length = (bitEncode s).length + 6 * p.length := by
  induction p generalizing s with
  | nil => simp
  | cons b p ih =>
    rw [List.foldl_cons, ih, scanStep_length, List.length_cons]
    omega

private theorem scanTest_poly {probe : Probe → Bool} (h : PolyRaw probe) :
    PolyRaw (scanTest probe) := by
  have hf := PolyRaw.foldl (scanStep_poly h) (Polynomial.C 6 * Polynomial.X) (fun s p => by
    rw [scanFold_length]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_pair,
      List.length_append, length_delimit, length_bitEncode_bits]
    omega)
  have hi : PolyRaw (fun s : Stage => ((s, ([] : Word), false) : ScanState)) :=
    PolyRaw.id.pair (PolyRaw.nil.pair (PolyRaw.const false))
  have arg : PolyRaw (fun s : Stage => (((s, [], false) : ScanState), s.2)) :=
    hi.pair PolyRaw.snd
  exact ((arg.comp hf).comp PolyRaw.snd).comp PolyRaw.snd

private theorem scanFold_spec (probe : Probe → Bool) (s : ScanState) (l : Word) :
    (l.foldl (scanStep probe) s).2.2 = true ↔
      s.2.2 = true ∨ ∃ a b, l = a ++ b ∧ a ≠ [] ∧ probe (s.1, s.2.1 ++ a) = true := by
  induction l generalizing s with
  | nil =>
    simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    simp only [scanStep, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨a, b, hab, ha, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨[x], l, rfl, by simp, h⟩
      · exact Or.inr ⟨x :: a, b, by rw [hab]; rfl, by simp,
          by simpa only [List.append_assoc, List.singleton_append] using hp⟩
    · rintro (h | ⟨a, b, hab, ha, hp⟩)
      · exact Or.inl (Or.inl h)
      · cases a with
        | nil => exact (ha rfl).elim
        | cons y a =>
          obtain ⟨rfl, hl⟩ := List.cons.inj hab
          cases a with
          | nil => exact Or.inl (Or.inr hp)
          | cons z a =>
            exact Or.inr ⟨z :: a, b, hl, by simp,
              by simpa only [List.append_assoc, List.singleton_append] using hp⟩

private theorem scanTest_spec (probe : Probe → Bool) (s : Stage) :
    scanTest probe s = true ↔
      ∃ p q, s.2 = p ++ q ∧ p ≠ [] ∧ probe (s, p) = true := by
  rw [scanTest, scanFold_spec]
  simp

private theorem history_append (test : Stage → Bool) {m n : ℕ} (h : m ≤ n) :
    ∃ t, history test n = history test m ++ t := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n hn ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ [admits (phase test n)], by rw [history_succ, ht, List.append_assoc]⟩

private theorem mismatch_extend (A : DecisionProblem) (D : ℕ → DecisionProblem)
    (R : ℕ → Word → Word) (i : ℕ) (p q : Word)
    (h : mismatch A D R i (initialLanguage A p) (· < p.length)) :
    mismatch A D R i (initialLanguage A (p ++ q)) (· < (p ++ q).length) := by
  have hget (x : Word) (hx : x.length < p.length) :
      initialLanguage A (p ++ q) x = initialLanguage A p x := by
    simp only [initialLanguage, restrict, List.getElem?_append_left hx]
  unfold mismatch at h ⊢
  by_cases he : i % 2 = 0 <;> simp only [he, ite_true, ite_false] at h ⊢
  · obtain ⟨x, hx, hne⟩ := h
    exact ⟨x, by simp; omega, (hget x hx).symm ▸ hne⟩
  · obtain ⟨x, hx, hne⟩ := h
    exact ⟨x, by simp; omega, (hget _ hx).symm ▸ hne⟩

private theorem intermediate_of_clocked_test {A : DecisionProblem} (hA : A ∈ NP) (hAP : A ∉ P)
    {D : ℕ → DecisionProblem} {R : ℕ → Word → Word} (hD : ∀ i, D i ∈ P)
    (hR : ∀ i, IsPolyTime (R i)) (hD' : ∀ B ∈ P, ∃ i, D i = B)
    (hR' : ∀ f, IsPolyTime f → ∃ i, R i = f) (probe : Probe → Bool) (hprobe : PolyRaw probe)
    (hsound : ∀ i clock p, probe ((i, clock), p) →
      mismatch A D R i (initialLanguage A p) (· < p.length))
    (hcomplete : ∀ i p, mismatch A D R i (initialLanguage A p) (· < p.length) →
      ∃ T, ∀ clock, T ≤ clock.length → probe ((i, clock), p)) :
    ∃ L ∈ NP, L ∉ P ∧ ¬ NPHard L := by
  apply intermediate_of_stage_test hA hAP hD hR hD' hR' (scanTest probe) (scanTest_poly hprobe)
  · intro i n h
    obtain ⟨p, q, hp, -, hpq⟩ := (scanTest_spec probe _).mp h
    have hm := mismatch_extend A D R i p q (hsound _ _ _ hpq)
    rw [← hp, length_history] at hm
    exact hm
  · intro i
    rintro ⟨m, hm⟩
    let test := scanTest probe
    have hm' := (mismatch_iff_prefix A D R test i m).mpr hm
    have hpos : 0 < m := by
      unfold mismatch at hm
      split at hm <;> obtain ⟨x, hx, -⟩ := hm <;> omega
    have hne : history test m ≠ [] := by
      intro h
      have hl := length_history test m
      rw [h, List.length_nil] at hl
      omega
    obtain ⟨T, hT⟩ := hcomplete i (history test m) (by simpa only [length_history] using hm')
    refine ⟨max m T, fun n hn => (scanTest_spec probe _).mpr ?_⟩
    obtain ⟨q, hq⟩ := history_append test ((le_max_left m T).trans hn)
    refine ⟨history test m, q, hq, hne, hT _ ?_⟩
    rw [length_history]
    exact (le_max_right m T).trans hn

private def codeProbe (c : Code) (s : Probe) : Bool :=
  (c.evalSteps (bitEncode (s.1.1, s.2) ++ [true]) (3 * s.1.2.length)).isSome

private theorem codeProbe_poly (c : Code) : PolyRaw (codeProbe c) := by
  let getWord (x : Word) := (delimit (firstFrame (firstFrame x)) ++ afterFrame x) ++ [true]
  let getClock (x : Word) := (afterFrame (firstFrame x)).length
  have hword : IsPolyTime getWord :=
    polyAppend (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame) (polyConst [true])
  have hclock : IsPolyTime (fun x => List.replicate (getClock x) true) := by
    simpa only [getClock, Function.comp_def, Polynomial.eval_X] using
      (polyFirstFrame.comp polyAfterFrame).comp (polyReplicate Polynomial.X)
  have hraw := poly_clocked_halts c getWord getClock
    (poly_decodedBits.comp hword) (poly_decodedBits.comp hclock)
    (fun x => by simp only [Function.comp_apply, decodedBits_encode])
    (fun x => by simp only [Function.comp_apply, decodedBits_encode])
  refine ⟨_, polyBit hraw, fun s => ?_⟩
  have hw : getWord (bitEncode s) = bitEncode (s.1.1, s.2) ++ [true] := by
    simp only [getWord, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit]
  have ht : getClock (bitEncode s) = 3 * s.1.2.length := by
    simp only [getClock, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit,
      length_bitEncode_bits]
  change [(c.evalSteps (getWord (bitEncode s)) (getClock (bitEncode s))).isSome] =
    [(c.evalSteps (bitEncode (s.1.1, s.2) ++ [true]) (3 * s.1.2.length)).isSome]
  rw [hw, ht]

private theorem intermediate_of_recognizer {A : DecisionProblem} (hA : A ∈ NP) (hAP : A ∉ P)
    {D : ℕ → DecisionProblem} {R : ℕ → Word → Word} (hD : ∀ i, D i ∈ P)
    (hR : ∀ i, IsPolyTime (R i)) (hD' : ∀ B ∈ P, ∃ i, D i = B)
    (hR' : ∀ f, IsPolyTime f → ∃ i, R i = f) (c : Code)
    (hc : ∀ i p, (TM0.eval c.machine (input (bitEncode (i, p) ++ [true]))).Dom ↔
      mismatch A D R i (initialLanguage A p) (· < p.length)) :
    ∃ L ∈ NP, L ∉ P ∧ ¬ NPHard L := by
  apply intermediate_of_clocked_test hA hAP hD hR hD' hR' (codeProbe c) (codeProbe_poly c)
  · intro i clock p h
    exact (hc i p).mp ((c.dom_eval_iff_exists_isSome_evalSteps _).mpr
      ⟨3 * clock.length, h⟩)
  · intro i p h
    obtain ⟨T, hT⟩ := (c.dom_eval_iff_exists_isSome_evalSteps _).mp ((hc i p).mpr h)
    refine ⟨T, fun clock hlen => ?_⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hT
    have hm := Code.evalSteps_mono hw (show T ≤ 3 * clock.length by omega)
    simp [codeProbe, hm]

section SingleTape

variable {Γ : Type} [Inhabited Γ] [Fintype Γ] (M : SingleTapeTM Γ)

private abbrev TapeLabel (Q : Type) := Option Q ⊕ (Option Bool × Option Q)

local instance instTapeLabel : Inhabited (TapeLabel M.State) := ⟨.inl (some M.q₀)⟩

private def direction : Option Bool → Option Dir
  | none => none
  | some false => some .left
  | some true => some .right

private def directionBit : Option Dir → Option Bool
  | none => none
  | some .left => some false
  | some .right => some true

private theorem direction_decode (d : Option Dir) : direction (directionBit d) = d := by
  rcases d with _ | (_ | _) <;> rfl

-- First write the new symbol, then move (or rewrite the current symbol to stay put).
private def tapeProgram : TM0.Machine (Option Γ) (TapeLabel M.State)
  | .inl none, _ => none
  | .inl (some q), x =>
      let (cmd, next) := M.tr q x
      some (.inr (directionBit cmd.movement, next), .write cmd.symbol)
  | .inr (d, q), x =>
      some (.inl q, (direction d).elim (.write x) TM0.Stmt.move)

private def tapeConfig (x : M.Cfg) : TM0.Cfg (Option Γ) (TapeLabel M.State) :=
  ⟨.inl x.state, x.BiTape.toTape⟩

private theorem tape_two_steps (x : M.Cfg) :
    (flip bind (TM0.step (tapeProgram M)))^[2] (some (tapeConfig M x)) =
      (M.step x).map (tapeConfig M) := by
  obtain ⟨_ | q, t⟩ := x
  · rfl
  · rcases h : M.tr q t.head with ⟨⟨b, d⟩, q'⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, flip, bind,
      Option.bind_some, tapeConfig, TM0.step, tapeProgram, BiTape.head_toTape, h,
      Option.map_some, SingleTapeTM.step_some, direction_decode, BiTape.toTape_write,
      BiTape.toTape_optionMove]
    cases d <;> simp [Tape.write_self]

private theorem tape_even_steps (n : ℕ) (x : M.Cfg) :
    (flip bind (TM0.step (tapeProgram M)))^[2 * n] (some (tapeConfig M x)) =
      ((flip bind M.step)^[n] (some x)).map (tapeConfig M) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, tape_two_steps, Function.iterate_succ_apply]
    change (flip bind (TM0.step (tapeProgram M)))^[2 * n] ((M.step x).map (tapeConfig M)) =
      ((flip bind M.step)^[n] (M.step x)).map (tapeConfig M)
    cases h : M.step x with
    | none => simp only [Option.map_none, TM2Recursive.iterate_none_eq]
    | some y => exact ih y

private theorem tape_halt (x : M.Cfg) :
    TM0.step (tapeProgram M) (tapeConfig M x) = none ↔ M.step x = none := by
  obtain ⟨_ | q, t⟩ := x
  · simp [TM0.step, tapeConfig, tapeProgram]
  · simp [TM0.step, tapeConfig, tapeProgram]

private theorem tape_odd_not_halted (x : M.Cfg)
    {y : TM0.Cfg (Option Γ) (TapeLabel M.State)}
    (h : TM0.step (tapeProgram M) (tapeConfig M x) = some y) :
    TM0.step (tapeProgram M) y ≠ none := by
  obtain ⟨_ | q, t⟩ := x
  · simp [TM0.step, tapeConfig, tapeProgram] at h
  · have hy : y = ⟨.inr (directionBit (M.tr q t.head).1.movement, (M.tr q t.head).2),
        t.toTape.write (M.tr q t.head).1.symbol⟩ := by
      simpa [TM0.step, tapeConfig, tapeProgram, BiTape.head_toTape] using h.symm
    simp [hy, TM0.step, tapeProgram]

private theorem tape_dom {x : M.Cfg} :
    (StateTransition.eval (TM0.step (tapeProgram M)) (tapeConfig M x)).Dom ↔
      (StateTransition.eval M.step x).Dom := by
  simp only [MetaMathlibExt.TM2Recursive.dom_eval_iff_exists_iterate]
  constructor
  · rintro ⟨n, z, hz, hn⟩
    by_cases hEven : n % 2 = 0
    · have he : n = 2 * (n / 2) := by omega
      rw [he, tape_even_steps] at hz
      cases h : (flip bind M.step)^[n / 2] (some x) with
      | none => rw [h] at hz; cases hz
      | some y =>
        rw [h] at hz
        have heq : tapeConfig M y = z := Option.some.inj hz
        exact ⟨n / 2, y, h, (tape_halt M y).mp (heq ▸ hn)⟩
    · have he : n = 2 * (n / 2) + 1 := by omega
      rw [he, Function.iterate_succ_apply', tape_even_steps] at hz
      cases h : (flip bind M.step)^[n / 2] (some x) with
      | none => rw [h] at hz; cases hz
      | some y =>
        rw [h] at hz
        have hy : TM0.step (tapeProgram M) (tapeConfig M y) = some z := hz
        exact (tape_odd_not_halted M y hy hn).elim
  · rintro ⟨n, y, hy, hn⟩
    refine ⟨2 * n, tapeConfig M y, ?_, (tape_halt M y).mpr hn⟩
    exact (tape_even_steps M n x).trans (congrArg (Option.map (tapeConfig M)) hy)

private theorem tape_step_iterate {x y : M.Cfg} {n : ℕ}
    (h : RelatesInSteps M.TransitionRelation x y n) :
    (flip bind M.step)^[n] (some x) = some y := by
  induction h with
  | refl => rfl
  | tail _ _ n _ hstep ih =>
    rw [Function.iterate_succ_apply', ih]
    exact hstep

private theorem exists_tape_code (ι : Bool → Γ) (hι : Function.Injective ι) :
    ∃ c : Code,
      (∀ x, (TM0.eval c.machine (input x)).Dom ↔ M.HaltsOn (x.map ι)) ∧
      ∀ (x : Word) (b : Bool) (T : ℕ),
        M.OutputsWithinTime (x.map ι) [ι b] T →
          ((c.evalSteps x (2 * T)).map List.headI).getD 0 = bitSym b := by
  have hU : TM0.Supports (tapeProgram M) Set.univ := ⟨Set.mem_univ _, fun _ _ => Set.mem_univ _⟩
  obtain ⟨c, f, -, hbit, heval, htime⟩ := Code.exists_code (tapeProgram M) hU Set.finite_univ
    (some ∘ ι) (Option.some_injective _ |>.comp hι) (fun b => Option.some_ne_none _)
  have hmap (x : Word) : ((x.map ι).map some).map f = input x := by
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg₂ List.cons (hbit b) ih
  have hinit (x : Word) : TM0.init ((x.map ι).map some) = tapeConfig M (M.initCfg (x.map ι)) := by
    simp [TM0.init, SingleTapeTM.initCfg, tapeConfig, BiTape.toTape_mk₁]
    rfl
  refine ⟨c, fun x => ?_, fun x b T h => ?_⟩
  · rw [← hmap, heval, Part.map_Dom, TM0.eval, Part.map_Dom, hinit, tape_dom,
      SingleTapeTM.haltsOn_iff_dom_eval]
  · obtain ⟨n, hn, hrun⟩ := h
    let z := tapeConfig M (M.haltCfg [ι b])
    have hz : TM0.step (tapeProgram M) z = none := (tape_halt M _).mpr rfl
    have hi : (flip bind (TM0.step (tapeProgram M)))^[2 * n]
        (some (TM0.init ((x.map ι).map some))) = some z := by
      rw [hinit]
      exact (tape_even_steps M n _).trans
        (congrArg (Option.map (tapeConfig M)) (tape_step_iterate M hrun))
    have hc : HaltsWithin c.machine (input x) (2 * T) := by
      rw [← hmap, htime]
      exact ⟨2 * n, Nat.mul_le_mul_left 2 hn, z, hi, hz⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((c.isSome_evalSteps_iff _ _).mpr hc)
    have hm : z ∈ StateTransition.eval (TM0.step (tapeProgram M))
        (TM0.init ((x.map ι).map some)) := StateTransition.mem_eval.mpr
      ⟨MetaMathlibExt.TM2Recursive.reaches_of_iterate_eq_some hi, hz⟩
    have hsem : TM0.eval (tapeProgram M) ((x.map ι).map some) =
        Part.some (ListBlank.mk [some (ι b)]) := by
      rw [TM0.eval, Part.eq_some_iff]
      refine (Part.mem_map_iff _).mpr ⟨z, hm, ?_⟩
      simp [z, tapeConfig, SingleTapeTM.haltCfg, BiTape.toTape_mk₁]
      rfl
    have hout := Code.eval_eq_some_of_evalSteps_eq_some hw
    rw [← hmap, heval, hsem, Part.map_some] at hout
    have hhead : w.headI = bitSym b := by
      have heq : ListBlank.mk w = ListBlank.map f (ListBlank.mk [some (ι b)]) := by
        simpa using Part.eq_some_iff.mp hout
      calc
        w.headI = f (some (ι b)) := by
          simpa [ListBlank.map_mk, ListBlank.head_mk] using congrArg ListBlank.head heq
        _ = bitSym b := hbit b
    simp [hw, hhead]

end SingleTape

private def codeAnswer (o : Option (List ℕ)) : Bool :=
  (((o.map List.headI).getD 0) == bitSym true)

private def readAnswer (w : Word) : Bool :=
  w.headD false && w.tail.headD false && w.tail.tail.headD false &&
    !w.tail.tail.tail.headD false

private theorem poly_readAnswer : IsPolyTime readAnswer := by
  let h := polyHead polyId
  have h₁ := polyTail.comp h
  have h₂ := polyTail.comp h₁
  have h₃ := polyTail.comp h₂
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and h h₁) h₂) (polyNotB h₃)

private theorem readAnswer_encOut (o : Option (List ℕ)) :
    [readAnswer (encOut o)] = bitEncode (codeAnswer o) := by
  rcases o with _ | (_ | ⟨n, w⟩)
  · rfl
  · rfl
  · rcases n with _ | _ | _ | n <;> rfl

private noncomputable def runDecider (c : Code) (p : Polynomial ℕ) (x : Word) : Bool :=
  codeAnswer (c.evalSteps x (2 * p.eval x.length))

private theorem runDecider_mem_P (c : Code) (p : Polynomial ℕ) : runDecider c p ∈ P := by
  have ht := poly_decodedBits.comp (polyReplicate (Polynomial.C 2 * p))
  exact poly_clocked c id (fun x : Word => 2 * p.eval x.length) codeAnswer poly_decodedBits ht
    (polyBit poly_readAnswer) decodedBits_encode
    (fun x => by simp [decodedBits_encode]) readAnswer_encOut

private theorem exists_runDecider {L : DecisionProblem} (h : L ∈ P) :
    ∃ c p, runDecider c p = L := by
  obtain ⟨Γ, hΓ, hΓ', ι, hι, M, p, hM⟩ := P_subset_singleTapeP h
  let instAlphabet : Inhabited Γ := hΓ
  let instFiniteAlphabet : Fintype Γ := hΓ'
  obtain ⟨c, -, hc⟩ := exists_tape_code M ι hι
  refine ⟨c, p, funext fun x => ?_⟩
  have hx := hc x (L x) (p.eval x.length) (hM x)
  simp only [runDecider, codeAnswer, hx]
  cases L x <;> rfl

private noncomputable def clockPolynomial (coeffs : List ℕ) : Polynomial ℕ :=
  coeffs.foldr (fun a p => Polynomial.C a + Polynomial.X * p) 0

private theorem clockPolynomial_eval (coeffs : List ℕ) (n : ℕ) :
    (clockPolynomial coeffs).eval n = coeffs.foldr (fun a v => a + n * v) 0 := by
  induction coeffs with
  | nil => simp [clockPolynomial]
  | cons a l ih => simp [clockPolynomial, ← ih]

private theorem clockPolynomial_surj : Function.Surjective clockPolynomial := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    subst p
    subst q
    induction a generalizing b with
    | nil => exact ⟨b, by simp [clockPolynomial]⟩
    | cons x a ih =>
      cases b with
      | nil => exact ⟨x :: a, by simp [clockPolynomial]⟩
      | cons y b =>
        obtain ⟨l, hl⟩ := ih b
        exact ⟨(x + y) :: l, by
          change Polynomial.C (x + y) + Polynomial.X * clockPolynomial l = _
          rw [hl]
          simp [clockPolynomial, mul_add, add_add_add_comm]⟩
  | monomial n k =>
    induction n with
    | zero => exact ⟨[k], by simp [clockPolynomial]⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨0 :: l, ?_⟩
      change Polynomial.C 0 + Polynomial.X * clockPolynomial l = _
      rw [hl]
      simp [Polynomial.X_mul_monomial]

private abbrev DeciderCode := Code × List ℕ

private def enumCode (i : ℕ) : DeciderCode :=
  (Encodable.decode i).getD (⟨[]⟩, [])

private noncomputable def deciders (i : ℕ) : DecisionProblem :=
  runDecider (enumCode i).1 (clockPolynomial (enumCode i).2)

private theorem deciders_mem_P (i : ℕ) : deciders i ∈ P := runDecider_mem_P _ _

private theorem deciders_surj {L : DecisionProblem} (h : L ∈ P) :
    ∃ i, deciders i = L := by
  obtain ⟨c, p, hp⟩ := exists_runDecider h
  obtain ⟨l, hl⟩ := clockPolynomial_surj p
  refine ⟨Encodable.encode ((c, l) : DeciderCode), ?_⟩
  simpa [deciders, enumCode, Encodable.encodek, hl] using hp

private theorem primrec_clockEval :
    Primrec fun p : List ℕ × ℕ => (clockPolynomial p.1).eval p.2 := by
  simp only [clockPolynomial_eval]
  refine Primrec.list_foldr (h := fun (p : List ℕ × ℕ) (a, v) => a + p.2 * v)
    Primrec.fst (Primrec.const 0) ?_
  exact (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

private theorem primrec_deciders : Primrec fun p : ℕ × Word => deciders p.1 p.2 := by
  have hc : Primrec fun p : ℕ × Word => enumCode p.1 :=
    Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (Primrec.const _)
  have htime := Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_clockEval.comp ((Primrec.snd.comp hc).pair (Primrec.list_length.comp Primrec.snd)))
  have he := Code.primrec_evalSteps.comp ((Primrec.fst.comp hc).pair (Primrec.snd.pair htime))
  have hhead : Primrec (List.headI : List ℕ → ℕ) :=
    ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)).of_eq fun l => by cases l <;> rfl
  exact Primrec.beq.comp
    (Primrec.option_getD.comp (Primrec.option_map he (hhead.comp Primrec.snd).to₂)
      (Primrec.const (0 : ℕ))) (Primrec.const (bitSym true))

private abbrev Query := Word × ℕ × Bool

private theorem polyRaw_encode {α : Type} [BitstringEncoding α] :
    PolyRaw (bitEncode : α → Word) := ⟨bitEncode, polyEncode, fun _ => rfl⟩

private theorem polyRaw_get :
    PolyRaw (fun p : Word × ℕ => p.1[p.2]?.getD false) := by
  refine (PolyRaw.dropTakeOne.comp (PolyRaw.of_bits (polyHead polyId))).congr ?_
  rintro ⟨w, i⟩
  induction i generalizing w with
  | zero => cases w <;> rfl
  | succ i ih =>
    cases w with
    | nil => rfl
    | cons b w => exact ih w

private theorem polyRaw_query {f : Word → Word} (hf : IsPolyTime f) :
    PolyRaw (Cslib.Computability.outputBitQuery f) := by
  have hword : PolyRaw (fun q : Query => f q.1) := PolyRaw.fst.comp (PolyRaw.of_bits hf)
  have hindex : PolyRaw (fun q : Query => q.2.1) := PolyRaw.snd.comp PolyRaw.fst
  apply (PolyRaw.ite (PolyRaw.snd.comp PolyRaw.snd)
    ((hindex.pair (hword.comp PolyRaw.length)).comp PolyRaw.natLt)
    ((hword.pair hindex).comp polyRaw_get)).congr
  rintro ⟨x, i, b⟩
  cases b <;> rfl

private theorem exists_query_decider {f : Word → Word} (hf : IsPolyTime f) :
    ∃ i, ∀ q : Query, deciders i (bitEncode q) = Cslib.Computability.outputBitQuery f q := by
  have h := PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)) (polyRaw_query hf) false
  obtain ⟨i, hi⟩ := deciders_surj h
  exact ⟨i, fun q => by simp [hi]⟩

private noncomputable def buildOutput (D : DecisionProblem) (q : Polynomial ℕ) (x : Word) : Word :=
  ((List.range (q.eval x.length)).filter (fun j => D (bitEncode ((x, j, true) : Query)))).map
    (fun j => D (bitEncode ((x, j, false) : Query)))

private theorem buildOutput_poly {D : DecisionProblem} (hD : D ∈ P) (q : Polynomial ℕ) :
    IsPolyTime (buildOutput D q) := by
  have hrange : PolyRaw (fun x : Word => List.range (q.eval x.length)) := by
    simpa only [List.length_replicate] using
      (PolyRaw.of_bits (polyReplicate q)).comp PolyRaw.rangeLength
  have hquery (b : Bool) : PolyRaw (fun p : Word × ℕ => D (bitEncode ((p.1, p.2, b) : Query))) :=
    ((PolyRaw.fst.pair (PolyRaw.snd.pair (PolyRaw.const b))).comp polyRaw_encode).comp
      (PolyRaw.of_bits hD)
  have h := PolyRaw.listFlatMap (h := fun x : Word => List.range (q.eval x.length))
    (f := fun x j => if D (bitEncode ((x, j, true) : Query)) then
      [D (bitEncode ((x, j, false) : Query))] else []) hrange
    (PolyRaw.ite (hquery true) (PolyRaw.singleton (hquery false)) PolyRaw.nil)
  apply PolyRaw.isPolyTime (h.congr ?_)
  intro x
  unfold buildOutput
  induction List.range (q.eval x.length) with
  | nil => rfl
  | cons j r ih =>
    cases hj : D (bitEncode ((x, j, true) : Query)) <;> simp [hj, ih]

private theorem filter_small_indices (k n : ℕ) :
    ((List.range n).filter fun j => decide (j < k)) = List.range (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · simp [h, Nat.min_eq_right h.le, List.range_succ]
    · have hk : k ≤ n := le_of_not_gt h
      simp [h, Nat.min_eq_left hk, Nat.min_eq_left (hk.trans (Nat.le_succ n))]

private theorem buildOutput_exact {f : Word → Word} {D : DecisionProblem} {q : Polynomial ℕ}
    (hD : ∀ a : Query, D (bitEncode a) = Cslib.Computability.outputBitQuery f a)
    (hq : ∀ x, (f x).length ≤ q.eval x.length) : buildOutput D q = f := by
  funext x
  simp only [buildOutput, hD, Cslib.Computability.outputBitQuery, Bool.cond_true, Bool.cond_false]
  rw [filter_small_indices, Nat.min_eq_left (hq x)]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [List.getElem?_eq_getElem hi']

private abbrev ReductionCode := ℕ × List ℕ

private def enumReduction (i : ℕ) : ReductionCode := (Encodable.decode i).getD (0, [])

private noncomputable def reductions (i : ℕ) : Word → Word :=
  buildOutput (deciders (enumReduction i).1) (clockPolynomial (enumReduction i).2)

private theorem reductions_poly (i : ℕ) : IsPolyTime (reductions i) :=
  buildOutput_poly (deciders_mem_P _) _

private theorem reductions_surj (f : Word → Word) (hf : IsPolyTime f) :
    ∃ i, reductions i = f := by
  obtain ⟨j, hj⟩ := exists_query_decider hf
  obtain ⟨q, hq⟩ := hf.length_bound
  obtain ⟨l, hl⟩ := clockPolynomial_surj q
  refine ⟨Encodable.encode ((j, l) : ReductionCode), ?_⟩
  simpa only [reductions, enumReduction, Encodable.encodek, Option.getD_some, hl] using
    buildOutput_exact hj hq

private theorem primrec_pack : Primrec₂ (fun x y : Word => delimit x ++ y) := by
  refine (Primrec.list_foldr (h := fun (_ : Word × Word) (b, w) => true :: b :: w)
    Primrec.fst (Primrec.list_cons.comp (Primrec.const false) Primrec.snd) ?_).of_eq ?_
  · exact (Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))).to₂
  · rintro ⟨x, y⟩
    induction x with
    | nil => rfl
    | cons b x ih => simp [delimit, ih]

private theorem primrec_wordEncode : Primrec (bitEncode : Word → Word) := by
  refine (Primrec.list_flatMap Primrec.id (Primrec.dom_finite (fun b : Bool => [true, b, false])
    |>.comp Primrec.snd |>.to₂)).of_eq ?_
  change ∀ x : Word, x.flatMap (fun b => [true, b, false]) = bitEncode x
  intro x
  induction x with
  | nil => rfl
  | cons b x ih => simp [PolyRaw.encode_cons, PolyRaw.encode_bool, delimit, ih]

private theorem primrec_queryEncode : Primrec (bitEncode : Query → Word) :=
  primrec_pack.comp (primrec_wordEncode.comp Primrec.fst)
    (primrec_pack.comp (TM2Recursive.primrec_encodeNat.comp (Primrec.fst.comp Primrec.snd))
      ((Primrec.dom_finite fun b : Bool => [b]).comp (Primrec.snd.comp Primrec.snd)))

private theorem primrec_reductions : Primrec (fun p : ℕ × Word => reductions p.1 p.2) := by
  have hCode : Primrec fun p : ℕ × Word => enumReduction p.1 :=
    Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (Primrec.const _)
  have hbound : Primrec fun p : ℕ × Word =>
      (clockPolynomial (enumReduction p.1).2).eval p.2.length :=
    primrec_clockEval.comp ((Primrec.snd.comp hCode).pair (Primrec.list_length.comp Primrec.snd))
  have hquery (b : Bool) : Primrec₂ (fun (p : ℕ × Word) (j : ℕ) =>
      deciders (enumReduction p.1).1 (bitEncode ((p.2, j, b) : Query))) :=
    (primrec_deciders.comp (((Primrec.fst.comp hCode).comp Primrec.fst).pair
      (primrec_queryEncode.comp ((Primrec.snd.comp Primrec.fst).pair
        (Primrec.snd.pair (Primrec.const b)))))).to₂
  exact Primrec.list_map
    (Cslib.Decidability.primrec_list_filter (hquery true) (Primrec.list_range.comp hbound))
    (hquery false)

private theorem primrec_pairEncode : Primrec (bitEncode : Word × Word → Word) :=
  primrec_pack.comp (primrec_wordEncode.comp Primrec.fst) (primrec_wordEncode.comp Primrec.snd)

private theorem primrec_verifier {V : Word × Word → Bool} (hV : IsPolyTime V) :
    Primrec V := by
  have hc : PolyCanonical (Word × Word) :=
    polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_list polyCanonical_bool)
  have hd : PolyDecodable (Word × Word) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_list polyDecodable_bool)
  have hdecode := PolyRaw.decodeElim hc hd PolyRaw.id (([], []) : Word × Word)
  obtain ⟨i, hi⟩ := deciders_surj (hdecode.comp hV)
  refine (primrec_deciders.comp ((Primrec.const i).pair primrec_pairEncode)).of_eq ?_
  intro p
  simp [hi]

private def boundedWords : ℕ → List Word
  | 0 => [[]]
  | n + 1 => [] :: (boundedWords n).flatMap (fun w => [false :: w, true :: w])

private theorem mem_boundedWords (n : ℕ) (w : Word) :
    w ∈ boundedWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [boundedWords]
  | succ n ih =>
    cases w with
    | nil => simp [boundedWords]
    | cons b w => cases b <;> simp [boundedWords, List.mem_flatMap, ih]

private theorem primrec_boundedWords : Primrec boundedWords := by
  have hf : Primrec₂ (fun (_ : List Word) (w : Word) => [false :: w, true :: w]) :=
    (Primrec.list_cons.comp ((Primrec.list_cons.comp (Primrec.const false) Primrec.snd))
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
        (Primrec.const []))).to₂
  have hstep : Primrec₂ (fun (_ : ℕ) (l : List Word) =>
      [] :: l.flatMap (fun w => [false :: w, true :: w])) :=
    ((Primrec.list_cons.comp (Primrec.const []) (Primrec.list_flatMap Primrec.id hf)).comp
      Primrec.snd).to₂
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun l : List Word => [] :: l.flatMap (fun w => [false :: w, true :: w])) ih

private theorem primrec_of_mem_NP {A : DecisionProblem} (hA : A ∈ NP) : Primrec A := by
  obtain ⟨q, V, hV, hA⟩ := hA
  have hq : Primrec (fun x : Word => q.eval x.length) := by
    obtain ⟨l, hl⟩ := clockPolynomial_surj q
    rw [← hl]
    exact primrec_clockEval.comp ((Primrec.const l).pair Primrec.list_length)
  refine (Primrec.list_any (primrec_boundedWords.comp hq)
    (primrec_verifier hV).to₂).of_eq ?_
  intro x
  exact Bool.eq_iff_iff.mpr (by simpa only [List.any_eq_true, mem_boundedWords] using (hA x).symm)

private theorem primrec_stageEncode : Primrec (bitEncode : Stage → Word) :=
  primrec_pack.comp (TM2Recursive.primrec_encodeNat.comp Primrec.fst)
    (primrec_wordEncode.comp Primrec.snd)

private theorem primrec_initialLanguage {A : DecisionProblem} (hA : Primrec A) :
    Primrec₂ (initialLanguage A) := by
  have hget : Primrec (fun p : Word × Word => p.1[p.2.length]?.getD false) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst
      (Primrec.list_length.comp Primrec.snd)) (Primrec.const false)
  exact (Primrec.and.comp hget (hA.comp Primrec.snd)).to₂

private noncomputable def mismatchAt (A : DecisionProblem) (s : Stage) (x : Word) : Bool :=
  if s.1 % 2 = 0 then
    decide (x.length < s.2.length) && (deciders (s.1 / 2) x != initialLanguage A s.2 x)
  else
    let y := reductions (s.1 / 2) x
    decide (y.length < s.2.length) && (A x != initialLanguage A s.2 y)

private theorem mismatchAt_spec (A : DecisionProblem) (s : Stage) :
    (∃ x, mismatchAt A s x = true) ↔
      mismatch A deciders reductions s.1 (initialLanguage A s.2) (· < s.2.length) := by
  by_cases h : s.1 % 2 = 0 <;> simp [mismatchAt, mismatch, h]

private theorem primrec_mismatchAt {A : DecisionProblem} (hA : Primrec A) :
    Primrec₂ (mismatchAt A) := by
  have hi : Primrec (fun p : Stage × Word => p.1.1) := Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun p : Stage × Word => p.1.2) := Primrec.snd.comp Primrec.fst
  have hk := Primrec.nat_div.comp hi (Primrec.const 2)
  have heven := (Primrec.eq.comp (Primrec.nat_mod.comp hi (Primrec.const 2))
    (Primrec.const 0)).decide
  have hy := primrec_reductions.comp (hk.pair Primrec.snd)
  have bounded (f : Stage × Word → Word) (hf : Primrec f) :=
    (Primrec.nat_lt.comp (Primrec.list_length.comp hf) (Primrec.list_length.comp hp)).decide
  have hb (f : Stage × Word → Word) (hf : Primrec f) :=
    (primrec_initialLanguage hA).comp hp hf
  have hleft := Primrec.and.comp (bounded Prod.snd Primrec.snd)
    (Primrec.not.comp (Primrec.beq.comp (primrec_deciders.comp (hk.pair Primrec.snd))
      (hb Prod.snd Primrec.snd)))
  have hright := Primrec.and.comp (bounded _ hy)
    (Primrec.not.comp (Primrec.beq.comp (hA.comp Primrec.snd) (hb _ hy)))
  change Primrec (fun p : Stage × Word => mismatchAt A p.1 p.2)
  refine (Primrec.cond heven hleft hright).of_eq ?_
  intro p
  by_cases h : p.1.1 % 2 = 0
  · cases hd : deciders (p.1.1 / 2) p.2 <;> cases hl : initialLanguage A p.1.2 p.2 <;>
      simp [mismatchAt, h, hd, hl]
  · cases hd : A p.2 <;> cases hl : initialLanguage A p.1.2 (reductions (p.1.1 / 2) p.2) <;>
      simp [mismatchAt, h, hd, hl]

private theorem mismatch_re {A : DecisionProblem} (hA : Primrec A) :
    REPred (fun w : Word => ∃ s : Stage, bitEncode s = w ∧
      mismatch A deciders reductions s.1 (initialLanguage A s.2) (· < s.2.length)) := by
  have hp : Primrec (fun p : Stage × Word => mismatchAt A p.1 p.2) := primrec_mismatchAt hA
  have hm : REPred (fun s : Stage =>
      mismatch A deciders reductions s.1 (initialLanguage A s.2) (· < s.2.length)) :=
    (MetaMathlibExt.REPred.exists (R := fun s x => mismatchAt A s x = true)
      hp.to_comp.computablePred.to_re).of_eq (mismatchAt_spec A)
  exact MetaMathlibExt.REPred.exists (MetaMathlibExt.REPred.and
    (Primrec.eq.comp (primrec_stageEncode.comp Primrec.snd) Primrec.fst).computablePred.to_re
    (hm.comp Computable.snd))

private theorem code_recognizes (Q : Word → Prop) (hQ : REPred Q) :
    ∃ c : Code, ∀ w, (TM0.eval c.machine (input (w ++ [true]))).Dom ↔ Q w := by
  let strip (n : ℕ) := (Computability.encodeNat n).reverse.tail.reverse
  have hstrip : Primrec strip := Primrec.list_reverse.comp
    (Primrec.list_tail.comp (Primrec.list_reverse.comp TM2Recursive.primrec_encodeNat))
  obtain ⟨Γ, hΓ, hFin, ι, hι, tm, htm⟩ :=
    Cslib.Decidability.SingleTapeRecognizable.of_rePred (hQ.comp hstrip.to_comp)
  let instRecognizerInhabited := hΓ
  let instRecognizerFintype := hFin
  obtain ⟨c, hc, -⟩ := exists_tape_code tm ι hι
  refine ⟨c, fun w => ?_⟩
  let n := Cslib.Turing.SingleTapeTM.OfTM2.inputCode w.reverse
  have hn : encodeNat (Encodable.encode n) = w ++ [true] := by
    change encodeNat n = _
    simp [n, Cslib.Turing.SingleTapeTM.OfTM2.encodeNat_inputCode]
  rw [hc, ← hn, htm]
  change Q (strip n) ↔ Q w
  change encodeNat n = _ at hn
  simp [strip, hn]

open Cslib.Complexity.DenseSAT (denseSatDec)
open Cslib.Complexity.CookLevin.Hardness (denseSatDec_npComplete)

/-- **Ladner's theorem: NP-intermediate languages exist.** If P $\ne$ NP, then there is a decision
problem $L$ in NP that is not in P and to which not every decision problem in NP reduces by a
polynomial-time many-one reduction; that is, $L$ is in NP but is neither in P nor NP-complete.

Source: R. E. Ladner, "On the
structure of polynomial time reducibility", Journal of the ACM 22 (1975), 155-171. -/
public theorem ladner :
    MetaMathlibExt.ComplexityTheory.P ≠ MetaMathlibExt.ComplexityTheory.NP →
      ∃ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP ∧ L ∉ MetaMathlibExt.ComplexityTheory.P ∧
          ¬ (∀ L' : MetaMathlibExt.ComplexityTheory.DecisionProblem,
            L' ∈ MetaMathlibExt.ComplexityTheory.NP →
              Cslib.CookLevin.PolyManyOneRed L' L)
    := by
  intro h
  have hA : NPComplete denseSatDec := denseSatDec_npComplete
  have hAP : denseSatDec ∉ P := fun ha => h (hA.P_eq_NP ha)
  obtain ⟨c, hc⟩ := code_recognizes _ (mismatch_re (primrec_of_mem_NP hA.1))
  apply intermediate_of_recognizer hA.1 hAP deciders_mem_P reductions_poly
    (fun _ => deciders_surj) reductions_surj c
  intro i p
  rw [hc]
  constructor
  · rintro ⟨s, hcode, hm⟩
    have hs := congrArg (bitDecode (α := Stage)) hcode
    simp only [bitDecode_bitEncode, Option.some.injEq] at hs
    subst s
    exact hm
  · exact fun hm => ⟨(i, p), rfl, hm⟩

end MetaMathlibExt.Complexity.KeyTheorems.Ladner
