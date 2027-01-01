/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PCP.PerfectZeroKnowledgePCP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Probability.PMF

/-! # Tests for perfect zero-knowledge PCPs -/

namespace Cslib.Complexity.PCP

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Crypto.Framework Cslib.Probability.PMF
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Running an algorithm -/

-- Call the oracle on `x`, toss a coin, then output everything seen by then.
private def sample : List Bool × List (List Bool) → OracleStep
  | (x, []) => .call x
  | (_, [_]) => .toss
  | (_, h) => .halt h.flatten

-- After two steps only two of the three bits of the first reply are visible.
example : runOracle sample (fun y => some (y ++ [true, false])) [false] 3 [true] 1 [] =
    some [false, true, true] := rfl

-- One step, one coin or one call too few, or a call outside the domain of the oracle.
example : runOracle sample (fun y => some y) [false] 2 [true] 1 [] = none := rfl
example : runOracle sample (fun y => some y) [false] 3 [] 1 [] = none := rfl
example : runOracle sample (fun y => some y) [false] 3 [true] 0 [] = none := rfl
example : runOracle sample (fun _ => none) [false] 3 [true] 1 [] = none := rfl

section Steps

variable {next : List Bool × List (List Bool) → OracleStep} {O : List Bool → Option (List Bool)}
  {x y a : List Bool} {coins : List Bool} {time calls : ℕ} {replies : List (List Bool)}

private theorem run_toss {b : Bool}
    (h : next (x, replies.map (List.take replies.length)) = .toss) :
    runOracle next O x (time + 1) (b :: coins) calls replies =
      runOracle next O x time coins calls (replies ++ [[b]]) := by
  simp only [runOracle, h]

private theorem run_call (h : next (x, replies.map (List.take replies.length)) = .call y)
    (hO : O y = some a) : runOracle next O x (time + 1) coins (calls + 1) replies =
      runOracle next O x time coins calls (replies ++ [a]) := by
  simp only [runOracle, h, hO, Option.bind_some]

private theorem run_halt (h : next (x, replies.map (List.take replies.length)) = .halt y) :
    runOracle next O x (time + 1) coins calls replies = some y := by
  simp only [runOracle, h]

end Steps

/-! ### Views and black-box access -/

-- Read position 1, and position 0 only if the first answer is `true`.
private def adaptive : OracleComp (Fin 2) Bool Unit :=
  .liftBind 1 fun b => if b then .liftBind 0 fun _ => .pure () else .pure ()

example : FreeM.IsQueryBounded 2 adaptive := fun b => by
  cases b
  exacts [trivial, fun _ => trivial]

example : view adaptive ![false, true] = [true, false] := rfl
example : view adaptive ![true, false] = [false] := rfl

example : nextQuery adaptive [] = some 1 := rfl
example : nextQuery adaptive [true] = some 0 := rfl
example : nextQuery adaptive [false] = none := rfl

private theorem blackBox_encode {ℓ : ℕ} (V : OracleComp (Fin ℓ) Bool Unit) (as : List Bool) :
    blackBox V (bitEncode as) = some (bitEncode ((nextQuery V as).map Fin.val).toList) := by
  simp [blackBox]

/-! ### Polynomial-time steps -/

private theorem polyHalt {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {f : α → β}
    (hf : PolyRaw f) : PolyRaw fun a => OracleStep.halt (bitEncode (f a)) := by
  obtain ⟨F, hF, he⟩ := hf
  exact ⟨fun s => [true, true] ++ F s, polyAppend (polyConst _) hF, fun a =>
    congrArg ([true, true] ++ ·) (he a)⟩

private theorem polyCall {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {f : α → β}
    (hf : PolyRaw f) : PolyRaw fun a => OracleStep.call (bitEncode (f a)) := by
  obtain ⟨F, hF, he⟩ := hf
  exact ⟨fun s => [true, false] ++ F s, polyAppend (polyConst _) hF, fun a =>
    congrArg ([true, false] ++ ·) (he a)⟩

private theorem polyHeadD {α : Type} [BitstringEncoding α] {f : α → List Bool} (hf : PolyRaw f) :
    PolyRaw fun a => (f a).headD false :=
  hf.comp (PolyRaw.of_bits (polyHead PolyRaw.id.isPolyTime))

private theorem polyIsEmpty {β : Type} [BitstringEncoding β] :
    PolyRaw fun l : List β => l.isEmpty :=
  ((PolyRaw.length.pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun l => by cases l <;> simp

-- An algorithm that halts in its first step has a deterministic output.
private theorem oracleLaw_halt {next : List Bool × List (List Bool) → OracleStep}
    {x y : List Bool} (h : next (x, []) = .halt y) (O : List Bool → Option (List Bool))
    (t r q : ℕ) : oracleLaw next O x (t + 1) r q = PMF.pure (some y) := by
  rw [oracleLaw, ← PMF.map_const]
  congr 1
  exact funext fun ρ => run_halt h

private theorem verifierLaw_halt {V : List Bool × List (List Bool) → OracleStep} {x y : List Bool}
    (h : V (x, []) = .halt y) (r q : ℕ → ℕ) {ℓ : ℕ} (π : Fin ℓ → Bool) :
    verifierLaw V 1 r q x π = PMF.pure (some y) := by
  rw [verifierLaw, Polynomial.eval_one]
  exact oracleLaw_halt h _ 0 _ _

-- A fair coin: the output is `1` with probability `1 / 2`.
example (O : List Bool → Option (List Bool)) (x : List Bool) :
    oracleLaw (fun z => if z.2.isEmpty then .toss else .halt z.2.flatten) O x 2 1 0 (some [true]) =
      1 / 2 := by
  have h (ρ : Fin 1 → Bool) : runOracle (fun z => if z.2.isEmpty then .toss else .halt z.2.flatten)
      O x 2 (List.ofFn ρ) 0 [] = some [ρ 0] := by simp [List.ofFn_succ, runOracle]
  rw [oracleLaw, funext h, uniformOfFintype_fin_succ, PMF.map_bind]
  simp [PMF.map, Function.comp_def, PMF.bind_apply]

/-! ### The output of an algorithm without a time bound -/

section Output

variable {A : List Bool × List (List Bool) → OracleStep} {O : List Bool → Option (List Bool)}
  {x : List Bool}

-- A run that halts gives the same output with more steps and more coins.
private theorem run_mono {y : List Bool} (s : ℕ) (coins' : List Bool) (T : ℕ) :
    ∀ (coins : List Bool) (calls : ℕ) (replies : List (List Bool)),
      runOracle A O x T coins calls replies = some y →
        runOracle A O x (T + s) (coins ++ coins') calls replies = some y := by
  induction T with
  | zero => simp [runOracle]
  | succ T ih =>
    intro coins calls replies h
    rw [Nat.add_right_comm]
    rcases hA : A (x, replies.map (List.take replies.length)) with _ | _ | z | z
    · simp only [runOracle, hA] at h ⊢
      exact ih _ _ _ h
    · cases coins with
      | nil => simp [runOracle, hA] at h
      | cons b coins =>
        simp only [List.cons_append, runOracle, hA] at h ⊢
        exact ih _ _ _ h
    · cases calls with
      | zero => simp [runOracle, hA] at h
      | succ calls =>
        simp only [runOracle, hA] at h ⊢
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
        rw [ha, Option.bind_some]
        exact ih _ _ _ h
    · simp only [runOracle, hA] at h ⊢
      exact h

-- The laws with `T` and with `T + s` steps and coins, on the same `T + s` coins.
private theorem oracleLaw_eq_map_fst (T s calls : ℕ) : oracleLaw A O x T T calls =
    (uniformOfFintype ((Fin T → Bool) × (Fin s → Bool))).map fun ρ =>
      runOracle A O x T (List.ofFn ρ.1) calls [] := by
  rw [oracleLaw, ← uniformOfFintype_prod, PMF.map_bind]
  simp [PMF.map, Function.comp_def]

private theorem oracleLaw_add (T s calls : ℕ) : oracleLaw A O x (T + s) (T + s) calls =
    (uniformOfFintype ((Fin T → Bool) × (Fin s → Bool))).map fun ρ =>
      runOracle A O x (T + s) (List.ofFn ρ.1 ++ List.ofFn ρ.2) calls [] := by
  rw [oracleLaw, ← uniformOfFintype_map_equiv (Fin.appendEquiv T s), PMF.map_comp]
  congr 1
  funext ρ
  simp [Fin.appendEquiv, List.ofFn_fin_append]

-- If the algorithm always halts within `T₀` steps, the law of its output with `T₀` steps is also
-- the law of its output without a time bound. So a prover that is efficient, or that has any time
-- bound at all, meets the condition on provers.
private theorem output_law {μ : PMF (List Bool)} {T₀ : ℕ}
    (h : oracleLaw A O x T₀ T₀ 0 = μ.map some) (y : List Bool) :
    ⨆ T, oracleLaw A O x T T 0 (some y) = μ y := by
  have hy : (μ.map some) (some y) = μ y := by simp [PMF.map_apply]
  have hhalt (ρ : Fin T₀ → Bool) : ∃ z, runOracle A O x T₀ (List.ofFn ρ) 0 [] = some z := by
    have hρ : runOracle A O x T₀ (List.ofFn ρ) 0 [] ∈ (μ.map some).support := by
      rw [← h, oracleLaw, PMF.support_map]
      exact ⟨ρ, by simp, rfl⟩
    rw [PMF.support_map] at hρ
    obtain ⟨z, -, hz⟩ := hρ
    exact ⟨z, hz.symm⟩
  have hadd (s : ℕ) : oracleLaw A O x (T₀ + s) (T₀ + s) 0 = μ.map some := by
    rw [oracleLaw_add, ← h, oracleLaw_eq_map_fst T₀ s]
    congr 1
    funext ρ
    obtain ⟨z, hz⟩ := hhalt ρ.1
    rw [hz]
    exact run_mono s _ T₀ _ _ _ hz
  have hmono (T s : ℕ) :
      oracleLaw A O x T T 0 (some y) ≤ oracleLaw A O x (T + s) (T + s) 0 (some y) := by
    rw [oracleLaw_eq_map_fst T s, oracleLaw_add, PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun ρ => ?_
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (run_mono s _ T _ _ _ h₁.symm).symm h₂
    · exact zero_le
    · exact le_rfl
  refine le_antisymm (iSup_le fun T => (hmono T T₀).trans_eq ?_) (le_iSup_of_le T₀ ?_)
  · rw [Nat.add_comm, hadd, hy]
  · rw [h, hy]

private theorem output_halt {y₀ : List Bool} (h : A (x, []) = .halt y₀) (y : List Bool) :
    ⨆ T, oracleLaw A O x T T 0 (some y) = PMF.pure y₀ y :=
  output_law (T₀ := 1) ((oracleLaw_halt h O 0 1 0).trans (PMF.pure_map some y₀).symm) y

end Output

/-! ### A verifier that reads its proof -/

example : proofOracle ![false, true] (Computability.encodeNat 1) = some [true] := rfl
example : proofOracle ![false, true] (Computability.encodeNat 2) = none := rfl

-- Read position 0, and accept if both that bit and the first bit of the input are `1`.
private def reader (z : List Bool × List (List Bool)) : OracleStep :=
  if z.2.isEmpty then .call [] else .halt [z.2.flatten.headD false && z.1.headD false]

private theorem reader_law (x : List Bool) (π : Fin 1 → Bool) :
    verifierLaw reader 2 0 1 x π = PMF.pure (some [π 0 && x.headD false]) := by
  rw [verifierLaw, oracleLaw, ← PMF.map_const, Polynomial.eval_ofNat]
  rfl

private theorem reader_polyTime : IsPolyTime reader :=
  ((PolyRaw.snd.comp polyIsEmpty).ite (PolyRaw.const (OracleStep.call []))
    (polyHalt ((polyHeadD (PolyRaw.snd.comp PolyRaw.flatten)).boolOp and
      (polyHeadD PolyRaw.fst)))).isPolyTime

private noncomputable def readProof :
    PCPSystem {p | p.1.headD false = true} (fun _ => Bool) 0 1 where
  finite_alphabet _ := inferInstance
  proofLength _ := 1
  prover _ _ := PMF.pure fun _ => true
  prover_algorithm := ⟨fun _ => .halt (bitEncode [true]),
    (polyHalt (PolyRaw.const [true])).isPolyTime, fun x w _ y => by
      rw [PMF.pure_map]
      exact output_halt rfl y⟩
  verifier := reader
  verifier_polyTime := reader_polyTime
  time := 2
  halts x π := by simp [reader_law]
  complete x w h := by
    rw [PMF.pure_bind, reader_law, show x.headD false = true from h]
    simp
  sound x h π := by
    rw [reader_law, show x.headD false = false by simpa using h []]
    simp

-- The position to read does not depend on any answer.
example : readProof.IsNonadaptive := by
  refine ⟨fun _ => [0], fun z => z.2.1.flatten.headD false && z.1.headD false,
    (PolyRaw.const [0]).isPolyTime,
    ((polyHeadD ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.flatten)).boolOp and
      (polyHeadD PolyRaw.fst)).isPolyTime,
    fun x ρ => ⟨[(0 : Fin 1)], rfl, rfl, fun (π : Fin 1 → Bool) => ?_⟩⟩
  have h : runOracle reader (proofOracle π) x ((2 : Polynomial ℕ).eval x.length) (List.ofFn ρ) 1 []
      = some [π 0 && x.headD false] := by
    rw [Polynomial.eval_ofNat]
    rfl
  refine (Eq.congr_left h).trans ?_
  change _ ↔ ([[π 0]].flatten.headD false && x.headD false) = true
  simp

-- The proof is written in one step.
example : readProof.IsEfficient := by
  refine ⟨fun _ => .halt (bitEncode [true]), 1, (polyHalt (PolyRaw.const [true])).isPolyTime,
    fun x w _ => ?_⟩
  simp only [Polynomial.eval_one]
  exact (oracleLaw_halt rfl _ 0 _ _).trans
    (PMF.pure_map (fun π : Fin 1 → Bool => some (bitEncode (List.ofFn π))) fun _ => true).symm

/-! ### An adaptive verifier -/

-- Read position 0, then position 2 or 1 according to that bit, and output the second answer.
private def selector (z : List Bool × List (List Bool)) : OracleStep :=
  if z.2.isEmpty then .call [] else
    if z.2.tail.isEmpty then .call (bitEncode (if z.2.flatten.headD false then 2 else 1))
    else .halt [z.2.tail.flatten.headD false]

private theorem selector_run (x : List Bool) (π : Fin 3 → Bool) :
    runOracle selector (proofOracle π) x 3 [] 2 [] = some [π (if π 0 then 2 else 1)] := by
  have h₀ : proofOracle π [] = some [π 0] := rfl
  have h₁ : proofOracle π (Computability.encodeNat 1) = some [π 1] := rfl
  have h₂ : proofOracle π (Computability.encodeNat 2) = some [π 2] := rfl
  cases h : π 0 <;> simp [runOracle, selector, h₀, h₁, h₂, h]

private theorem selector_law (x : List Bool) (π : Fin 3 → Bool) :
    verifierLaw selector 3 0 2 x π = PMF.pure (some [π (if π 0 then 2 else 1)]) := by
  rw [verifierLaw, oracleLaw, ← PMF.map_const, Polynomial.eval_ofNat]
  congr 1
  exact funext fun _ => selector_run x π

private theorem polyTail {α : Type} [BitstringEncoding α] : PolyRaw fun l : List α => l.tail :=
  ⟨afterFrame, polyAfterFrame, fun l => by
    cases l with
    | nil => rfl
    | cons a l => simp [PolyRaw.encode_cons]⟩

private theorem selector_polyTime : IsPolyTime selector :=
  ((PolyRaw.snd.comp polyIsEmpty).ite (PolyRaw.const (OracleStep.call []))
    (((PolyRaw.snd.comp polyTail).comp polyIsEmpty).ite
      (polyCall ((polyHeadD (PolyRaw.snd.comp PolyRaw.flatten)).ite
        (PolyRaw.const 2) (PolyRaw.const 1)))
      (polyHalt (polyHeadD ((PolyRaw.snd.comp polyTail).comp PolyRaw.flatten))))).isPolyTime

private noncomputable def selectProof : PCPSystem Set.univ (fun _ => Bool) 0 2 where
  finite_alphabet _ := inferInstance
  proofLength _ := 3
  prover _ _ := PMF.pure ![false, true, true]
  prover_algorithm := ⟨fun _ => .halt (bitEncode [false, true, true]),
    (polyHalt (PolyRaw.const [false, true, true])).isPolyTime, fun x w _ y => by
      rw [PMF.pure_map]
      exact output_halt rfl y⟩
  verifier := selector
  verifier_polyTime := selector_polyTime
  time := 3
  halts x π := by simp [selector_law]
  complete x w _ := by
    rw [PMF.pure_bind, selector_law]
    simp
  sound _ h := (h [] (Set.mem_univ _)).elim

-- The second position depends on the first answer, so two positions chosen from the input and the
-- coins alone do not determine the verdict.
example : ¬ selectProof.IsNonadaptive := by
  rintro ⟨Q, D, -, -, h⟩
  obtain ⟨l, hl, -, h⟩ := h [] Fin.elim0
  replace hl : l.length = 2 := hl
  -- Proofs that agree at the positions in `l` get the same verdict.
  have hD (π π' : Fin 3 → Bool) (hπ : ∀ i ∈ l, π i = π' i) :
      π (if π 0 then 2 else 1) = π' (if π' 0 then 2 else 1) := by
    have run (π : Fin 3 → Bool) : runOracle selectProof.verifier (proofOracle π) []
        (selectProof.time.eval 0) (List.ofFn Fin.elim0) 2 [] =
          some [π (if π 0 then 2 else 1)] := by
      rw [show selectProof.time = 3 from rfl, Polynomial.eval_ofNat]
      exact selector_run [] π
    have h₁ := (Eq.congr_left (run π)).symm.trans (h π)
    have h₂ := (Eq.congr_left (run π')).symm.trans (h π')
    rw [List.map_congr_left fun i hi => congrArg bitEncode (hπ i hi)] at h₁
    refine Bool.eq_iff_iff.mpr ?_
    simpa only [Option.some.injEq, List.cons.injEq, and_true] using h₁.trans h₂.symm
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ∉ l := by
    by_contra! hall
    have h₃ : (Finset.univ : Finset (Fin 3)).card ≤ l.toFinset.card :=
      Finset.card_le_card fun i _ => List.mem_toFinset.mpr (hall i)
    exact absurd (h₃.trans (l.toFinset_card_le.trans hl.le)) (by decide)
  fin_cases i
  · have := hD ![false, false, true] ![true, false, true] fun j hj => by
      fin_cases j <;> first | rfl | exact absurd hj hi
    simp at this
  · have := hD ![false, false, false] ![false, true, false] fun j hj => by
      fin_cases j <;> first | rfl | exact absurd hj hi
    simp at this
  · have := hD ![true, false, false] ![true, false, true] fun j hj => by
      fin_cases j <;> first | rfl | exact absurd hj hi
    simp at this

/-! ### Languages in P, with empty proofs -/

private noncomputable def emptyProofs {L : List Bool → Bool} (hL : IsPolyTime L) :
    PCPSystem {p | L p.1 = true} (fun _ => Bool) 0 0 where
  finite_alphabet _ := inferInstance
  proofLength _ := 0
  prover _ _ := PMF.pure Fin.elim0
  prover_algorithm := ⟨fun _ => .halt [], (polyHalt (PolyRaw.nil (β := Bool))).isPolyTime,
    fun x w _ y => by
      rw [PMF.pure_map]
      exact output_halt rfl y⟩
  verifier z := .halt [L z.1]
  verifier_polyTime := (polyHalt (PolyRaw.fst.comp (PolyRaw.of_bits hL))).isPolyTime
  time := 1
  halts x π := by
    rw [verifierLaw_halt (y := [L x]) rfl]
    simp
  complete x w h := by
    rw [PMF.pure_bind, verifierLaw_halt (y := [L x]) rfl, show L x = true from h]
    simp
  sound x h π := by
    rw [verifierLaw_halt (y := [L x]) rfl, show L x = false by simpa using h []]
    simp

example {L : List Bool → Bool} (hL : IsPolyTime L) : L ∈ PZKPCP 0 0 := by
  simp only [PZKPCP, Set.mem_iInter]
  intro qStar _
  refine ⟨_, _, _, emptyProofs hL, fun x => ⟨fun h => ⟨[], h⟩, fun ⟨_, h⟩ => h⟩,
    ⟨0, 0, fun _ _ => by simp⟩, fun _ => .halt [], 1,
    (polyHalt (PolyRaw.nil (β := Bool))).isPolyTime, fun x V _ => ?_⟩
  have hV : ∀ π, view V π = [] := by
    cases V with
    | pure _ => exact fun _ => rfl
    | liftBind i _ => exact i.elim0
  have hS := oracleLaw_halt (next := fun _ => .halt []) (x := x) (y := []) rfl (blackBox V) 0 1 1
  simp only [Polynomial.eval_one, Nat.zero_add] at hS ⊢
  rw [hS]
  exact ⟨by simp, fun w _ => ((PMF.pure_map (fun π => some (bitEncode (view V π))) _).trans
    (congrArg (fun v : List Bool => PMF.pure (some (bitEncode v))) (hV _))).symm⟩

/-! ### Proofs of one bit -/

-- One algorithm outputs a bit with law `P w` on the pairs `(x, w)` with a witness `w` of one bit.
private def Samples (P : List Bool → PMF Bool) : Prop :=
  ∃ A : List Bool × List (List Bool) → OracleStep, IsPolyTime A ∧
    ∀ x w : List Bool, w.length = 1 → ∀ y : List Bool,
      ⨆ T, oracleLaw A (fun _ => none) (bitEncode (x, w)) T T 0 (some y) =
        ((P w).map fun b => bitEncode [b]) y

-- Every input is in the language, and the proof is one bit, drawn from a law that may depend on
-- the witness. The verifier accepts without reading it.
private noncomputable def oneBit (P : List Bool → PMF Bool) (hP : Samples P) :
    PCPSystem {p | p.2.length = 1} (fun _ => Bool) 0 0 where
  finite_alphabet _ := inferInstance
  proofLength _ := 1
  prover _ w := (P w).map fun b _ => b
  prover_algorithm := hP.imp fun _ h => ⟨h.1, fun x w hw y => by
    rw [PMF.map_comp]
    exact h.2 x w hw y⟩
  verifier _ := .halt [true]
  verifier_polyTime := (polyHalt (PolyRaw.const true)).isPolyTime
  time := 1
  halts x π := by
    rw [verifierLaw_halt (y := [true]) rfl]
    simp
  complete x w _ := by
    simp only [funext (verifierLaw_halt (V := fun _ => .halt [true]) (x := x) rfl 0 0),
      PMF.bind_const]
    simp
  sound _ h := absurd rfl (h [true])

-- One query to the bit.
private def readBit : OracleComp (Fin 1) Bool Unit := .liftBind 0 fun _ => .pure ()

-- Output the bit of the witness, which is the second bit of its encoding.
private theorem samples_witness : Samples fun w => PMF.pure (w.headD false) := by
  refine ⟨fun z => .halt (bitEncode [(afterFrame z.1).tail.headD false]),
    (polyHalt (polyHeadD ((PolyRaw.fst.comp (PolyRaw.of_bits polyAfterFrame)).comp
      polyTail)).singleton).isPolyTime, fun x w hw y => ?_⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hw
  rw [PMF.pure_map]
  refine output_halt ?_ y
  rw [PolyRaw.encode_pair, afterFrame_delimit]
  cases b <;> rfl

-- A proof that shows the witness is not zero knowledge, even against a single query: the view
-- differs between the two witnesses of an input, but the simulator sees only the input.
example : ¬ (oneBit _ samples_witness).IsBlackBoxPZK fun _ => 1 := by
  rintro ⟨S, t, -, h⟩
  have h := (h [] readBit fun _ => trivial).2
  have h := (h [true] rfl).symm.trans (h [false] rfl)
  simp only [oneBit, PMF.pure_map] at h
  have h : PMF.pure (some (bitEncode [true])) = PMF.pure (some (bitEncode [false])) := h
  have h := congrFun (congrArg DFunLike.coe h) (some (bitEncode [true]))
  rw [PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ (by decide)] at h
  simp at h

-- Toss a coin `b`, then run the verifier on the answers `b, b, …` until it stops. The first reply
-- is `[b]`, and a reply to a call is empty when the verifier has stopped.
private def coinSimulator (z : List Bool × List (List Bool)) : OracleStep :=
  if z.2.isEmpty then .toss else
    let answers := z.2.tail.flatMap fun a => if a.isEmpty then [] else z.2.headD []
    if answers.length = z.2.tail.length then .call (bitEncode answers)
    else .halt (bitEncode answers)

private theorem coinSimulator_polyTime : IsPolyTime coinSimulator := by
  have hh : PolyRaw fun z : List Bool × List (List Bool) => z.2 := PolyRaw.snd
  have ht : PolyRaw fun z : List Bool × List (List Bool) => z.2.tail := hh.comp polyTail
  have hd : PolyRaw fun z : List Bool × List (List Bool) => z.2.headD [] :=
    hh.comp (g := fun l => l.headD []) ⟨firstFrame, polyFirstFrame, fun l => by
      cases l with
      | nil => rfl
      | cons a l => simp [PolyRaw.encode_cons]⟩
  have ha : PolyRaw fun z : List Bool × List (List Bool) =>
      z.2.tail.flatMap fun a => if a.isEmpty then [] else z.2.headD [] :=
    PolyRaw.listFlatMap ht ((PolyRaw.snd.comp polyIsEmpty).ite PolyRaw.nil (PolyRaw.fst.comp hd))
  refine (((hh.comp polyIsEmpty).ite (PolyRaw.const OracleStep.toss)
    ((((ha.comp PolyRaw.length).pair (ht.comp PolyRaw.length)).comp PolyRaw.natEq).ite
      (polyCall ha) (polyHalt ha))).congr fun z => ?_).isPolyTime
  simp [coinSimulator]

-- The nonempty replies after the coin `b` turn into answers `b`.
private theorem answers_eq (b : Bool) (n : ℕ) (as : List (List Bool)) (has : ∀ a ∈ as, a ≠ []) :
    ((as.map (List.take (n + 1))).flatMap fun a => if a.isEmpty then [] else [b]) =
      List.replicate as.length b := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.flatMap_cons, ih fun a h => has a (List.mem_cons_of_mem _ h)]
    simp [List.replicate_succ, has a List.mem_cons_self]

private theorem coinSimulator_cons (b : Bool) (x : List Bool) (as : List (List Bool)) :
    coinSimulator (x, [b] :: as) =
      let answers := as.flatMap fun a => if a.isEmpty then [] else [b]
      if answers.length = as.length then .call (bitEncode answers) else .halt (bitEncode answers) :=
  rfl

private theorem coinSimulator_call (b : Bool) (x : List Bool) (as : List (List Bool))
    (has : ∀ a ∈ as, a ≠ []) :
    coinSimulator (x, ([b] :: as).map (List.take ([b] :: as).length)) =
      .call (bitEncode (List.replicate as.length b)) := by
  rw [List.map_cons, List.length_cons, List.take_succ_cons, List.take_nil, coinSimulator_cons,
    answers_eq b _ as has]
  simp

private theorem coinSimulator_halt (b : Bool) (x : List Bool) (as : List (List Bool))
    (has : ∀ a ∈ as, a ≠ []) :
    coinSimulator (x, ([b] :: (as ++ [[]])).map (List.take ([b] :: (as ++ [[]])).length)) =
      .halt (bitEncode (List.replicate as.length b)) := by
  have h := answers_eq b (as ++ [[]]).length as has
  rw [List.map_cons, List.length_cons, List.take_succ_cons, List.take_nil, coinSimulator_cons,
    List.map_append, List.flatMap_append, h]
  simp

-- Once `as.length` nonempty replies have arrived after the coin `b`, and `W` is what remains of
-- `V` after as many answers `b`, the simulator outputs the view of `V` on the constant proof `b`.
private theorem coinSimulator_run (V : OracleComp (Fin 1) Bool Unit) (b : Bool) (x : List Bool)
    (coins : List Bool) : ∀ (q time calls : ℕ) (W : OracleComp (Fin 1) Bool Unit)
      (as : List (List Bool)), FreeM.IsQueryBounded q W → (∀ a ∈ as, a ≠ []) →
      (∀ bs, nextQuery V (List.replicate as.length b ++ bs) = nextQuery W bs) →
      runOracle coinSimulator (blackBox V) x (time + q + 2) coins (calls + q + 1) ([b] :: as) =
        some (bitEncode (List.replicate as.length b ++ view W fun _ => b)) := by
  -- One step: the simulator asks for the next query of `V`.
  have hcall (time calls : ℕ) (as : List (List Bool)) (has : ∀ a ∈ as, a ≠ []) :
      runOracle coinSimulator (blackBox V) x (time + 1) coins (calls + 1) ([b] :: as) =
        runOracle coinSimulator (blackBox V) x time coins calls ([b] :: (as ++
          [bitEncode ((nextQuery V (List.replicate as.length b)).map Fin.val).toList])) :=
    run_call (coinSimulator_call b x as has) (blackBox_encode V _)
  intro q
  induction q with
  | zero =>
    intro time calls W as hW has hV
    cases W with
    | liftBind i k => exact hW.elim
    | pure u =>
      have h0 : nextQuery V (List.replicate as.length b) = none := by simpa [nextQuery] using hV []
      rw [show time + 0 + 2 = time + 1 + 1 by omega, hcall _ _ as has, h0]
      exact (run_halt (coinSimulator_halt b x as has)).trans (by simp [view, OracleComp.queries])
  | succ q ih =>
    intro time calls W as hW has hV
    cases W with
    | pure u =>
      have h := ih (time + 1) (calls + 1) (.pure u) as trivial has hV
      rwa [show time + 1 + q + 2 = time + (q + 1) + 2 by omega,
        show calls + 1 + q + 1 = calls + (q + 1) + 1 by omega] at h
    | liftBind i k =>
      have h0 : nextQuery V (List.replicate as.length b) = some i := by
        simpa [nextQuery] using hV []
      rw [show time + (q + 1) + 2 = time + q + 2 + 1 by omega,
        show calls + (q + 1) + 1 = calls + q + 1 + 1 by omega, hcall _ _ as has, h0,
        ih time calls (k b) _ (hW b)]
      · simp [view, OracleComp.queries, List.replicate_succ']
      · simp only [List.mem_append, List.mem_singleton]
        rintro a (ha | rfl)
        · exact has a ha
        · exact fun h => by simpa [PolyRaw.encode_cons] using congrArg List.length h
      · intro bs
        have := hV (b :: bs)
        simpa [nextQuery, List.replicate_succ'] using this

-- Toss a coin and output it.
private theorem samples_coin : Samples fun _ => uniformOfFintype Bool := by
  refine ⟨fun z => if z.2.isEmpty then .toss else .halt (bitEncode [z.2.flatten.headD false]),
    ((PolyRaw.snd.comp polyIsEmpty).ite (PolyRaw.const OracleStep.toss)
      (polyHalt (polyHeadD (PolyRaw.snd.comp PolyRaw.flatten)).singleton)).isPolyTime,
    fun x w _ => output_law (T₀ := 2) ?_⟩
  have hrun (ρ : Fin 2 → Bool) : runOracle
      (fun z => if z.2.isEmpty then .toss else .halt (bitEncode [z.2.flatten.headD false]))
      (fun _ => none) (bitEncode (x, w)) 2 (List.ofFn ρ) 0 [] = some (bitEncode [ρ 0]) := by
    rw [List.ofFn_succ]
    rfl
  rw [oracleLaw, funext hrun, uniformOfFintype_fin_succ, PMF.map_bind]
  simp [PMF.map, Function.comp_def]

-- A proof consisting of one random bit is black-box perfect zero knowledge for every query bound,
-- since the simulator gives the same random answer to every query.
example (qStar : ℕ → ℕ) : (oneBit _ samples_coin).IsBlackBoxPZK qStar := by
  refine ⟨coinSimulator, .X + 3, coinSimulator_polyTime, fun x V hV => ?_⟩
  let g : Bool → Option (List Bool) := fun b => some (bitEncode (view V fun _ => b))
  have hrun (ρ : Fin (x.length + qStar x.length + 3) → Bool) :
      runOracle coinSimulator (blackBox V) x (x.length + qStar x.length + 3) (List.ofFn ρ)
        (x.length + qStar x.length + 3) [] = g (ρ 0) := by
    have h := coinSimulator_run V (ρ 0) x (List.ofFn fun i => ρ i.succ) (qStar x.length) x.length
      (x.length + 2) V [] hV (by simp) fun _ => rfl
    rw [show x.length + 2 + qStar x.length + 1 = x.length + qStar x.length + 3 by omega] at h
    rw [List.ofFn_succ]
    exact (run_toss rfl).trans h
  have hlaw : oracleLaw coinSimulator (blackBox V) x (x.length + qStar x.length + 3)
      (x.length + qStar x.length + 3) (x.length + qStar x.length + 3) =
        (uniformOfFintype Bool).map g := by
    rw [oracleLaw, funext hrun, uniformOfFintype_fin_succ, PMF.map_bind]
    simp [PMF.map, Function.comp_def]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, hlaw]
  refine ⟨?_, fun w _ => ?_⟩
  · simp [PMF.map_apply, g]
  · exact (PMF.map_comp (fun b _ => b) (uniformOfFintype Bool)
      fun π : Fin 1 → Bool => some (bitEncode (view V π))).symm

end Cslib.Complexity.PCP
