/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two-processor UET concurrent scheduling with chains and release dates is in NP

`twoProcessorConcurrencyUnitChainsReleaseMakespan_mem_NP` checks a table of start times.
A list of indices closed under predecessor lets the verifier compare every pair and triple
of tasks without iterating up to the binary deadline. The chain condition is checked on pairs
of precedence pairs: two pairs sharing a source (or a target) are equal or one of them is
implied through an intermediate task.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespan

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat)
open Cslib.Complexity.FramedCNF
open ResourceConstrainedScheduling (Task req running bound)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance PrecedenceWellFormed Prec)
open ResourceConstrainedSchedulingChainsUnitResource (IsChains)
open ResourceConstrainedSchedulingForestPrecedence (ImmediatePredecessor)

private abbrev Bits := List Bool
private abbrev Inst := TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance
private abbrev Cert := ℕ × List ℕ × List ℕ
private abbrev Input := Inst × Cert
private abbrev Edge := ℕ × ℕ

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- A reader only promises a decodable result on decodable inputs. This allows
-- projections and loops to work directly with noncanonical binary payloads.
private def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧
    ∀ {x a}, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Checks (p : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧
    ∀ {x a}, bitDecode x = some a → (g x = true ↔ p a)

private theorem identityBits : IsPolyTime (fun s : Bits => s) := by
  let step (_ : Unit) (b : Bool) := ((), [b])
  have h : scan step (fun _ => []) () = fun s => s := by
    funext s
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, step, ih]
  rw [← h]
  exact polyScan _ _ _

private theorem selfRead : Reads (fun a : A => a) := ⟨_, identityBits, fun h => h⟩

private theorem Reads.left {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨_, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun hx => (decode_pair_fields (he hx)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨_, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun hx => (decode_pair_fields (he hx)).2⟩

private theorem readConst (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode _⟩

private theorem natRead {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem Reads.eqN {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun hx => ?_⟩
  rw [natRead (eu hx), natRead (ev hx), decide_eq_true_eq]

private theorem Reads.ltN {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun hx => ?_⟩
  rw [natRead (eu hx), natRead (ev hx), decide_eq_true_eq]

private theorem Reads.count {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).length = g a) := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  refine ⟨_, polyFrameCountEq hv hu, fun hx => ?_⟩
  rw [frameCountEq_decode (eu hx), natRead (ev hx), decide_eq_true_eq]

private theorem Reads.get {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) (b : B) :
    Reads (fun a => (f a).getD (g a) b) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyIte (polyFrameLt hv hu) (polyFrameAt hv hu) (polyConst (bitEncode b)), ?_⟩
  intro x a hx
  dsimp only
  rw [frameLt_decode (eu hx), ← natRead (ev hx)]
  by_cases h : decodeNat (v x) < (f a).length
  · simp only [h, decide_true, ite_true, List.getD_eq_getElem _ _ h]
    exact frameAt_decode (eu hx) h
  · simp [h, List.getD]

private theorem Checks.both {p q : A → Prop} (hp : Checks p) (hq : Checks q) :
    Checks (fun a => p a ∧ q a) := by
  obtain ⟨_, hu, eu⟩ := hp
  obtain ⟨_, hv, ev⟩ := hq
  refine ⟨_, combine Bool.and hu hv, fun hx => ?_⟩
  rw [Bool.and_eq_true, eu hx, ev hx]

private theorem Checks.either {p q : A → Prop} (hp : Checks p) (hq : Checks q) :
    Checks (fun a => p a ∨ q a) := by
  obtain ⟨_, hu, eu⟩ := hp
  obtain ⟨_, hv, ev⟩ := hq
  refine ⟨_, combine Bool.or hu hv, fun hx => ?_⟩
  rw [Bool.or_eq_true, eu hx, ev hx]

private theorem Checks.neg {p : A → Prop} (hp : Checks p) :
    Checks (fun a => ¬p a) := by
  obtain ⟨_, hu, eu⟩ := hp
  refine ⟨_, polyNotB hu, fun hx => ?_⟩
  simp [← eu hx]

private theorem pairRead {x y : Bits} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some i, some j => some (i, j)
      | _, _ => none) = some (a, b)
  simp [hx, hy]

private theorem Reads.every {f : A → List B} {p : A × B → Prop} (hf : Reads f)
    (hp : Checks p) : Checks (fun a => ∀ b ∈ f a, p (a, b)) := by
  classical
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hp
  let P := fun x y : Bits => v (delimit x ++ y)
  refine ⟨_, polyAllF (P := P) ((polyPack polyFirstFrame polyAfterFrame).comp hv)
    identityBits hu, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (p (a, b))) (eu hx) (by
    intro y b hy
    exact Bool.eq_iff_iff.mpr (by simpa [P] using ev (pairRead hx hy)))]
  simp [List.all_eq_true]

private theorem Reads.someOf {f : A → List B} {p : A × B → Prop} (hf : Reads f)
    (hp : Checks p) : Checks (fun a => ∃ b ∈ f a, p (a, b)) := by
  classical
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hp
  let P := fun x y : Bits => v (delimit x ++ y)
  refine ⟨_, polyAnyF (P := P) ((polyPack polyFirstFrame polyAfterFrame).comp hv)
    identityBits hu, ?_⟩
  intro x a hx
  rw [anyF_decode (Q := fun b => decide (p (a, b))) (eu hx) (by
    intro y b hy
    exact Bool.eq_iff_iff.mpr (by simpa [P] using ev (pairRead hx hy)))]
  simp [List.any_eq_true]

private def decStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

private theorem scan_decStep (l : List Bool) :
    scan decStep (fun _ => []) 0 l = decBits l := by
  have h₂ (l : List Bool) : scan decStep (fun _ => []) 2 l = l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, decStep, ih]
  have h₁ (l : List Bool) :
      scan decStep (fun _ => []) 1 l = if l = [] then [] else false :: l := by
    cases l with
    | nil => rfl
    | cons b l => simp [scan, decStep, h₂]
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [scan, decStep, decBits, ih, h₁]

private theorem polyDecBits : IsPolyTime decBits := by
  have h := polyScan decStep (fun _ => []) 0
  rwa [show scan decStep (fun _ => []) 0 = decBits from funext scan_decStep] at h

private theorem Reads.pred {f : A → ℕ} (hf : Reads f) : Reads (fun a => f a - 1) := by
  obtain ⟨u, hu, eu⟩ := hf
  refine ⟨_, (hu.comp NormalizeMachine.isPolyTime_normalizeNat).comp polyDecBits, ?_⟩
  intro x a hx
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, natRead (eu hx)]
  cases f a with
  | zero => rfl
  | succ n =>
    rw [decBits_encodeNat]
    exact bitDecode_bitEncode n

private theorem Reads.comp {f : A → B} {g : B → C} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => g (f a)) := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  exact ⟨_, hu.comp hv, fun hx => ev (eu hx)⟩

private theorem checksBetween {L : A → List Edge} {e : A → Edge} (hL : Reads L)
    (he : Reads e) :
    Checks (fun a => ∃ r ∈ L a, r.1 = (e a).1 ∧ ∃ s ∈ L a, s.1 = r.2 ∧ s.2 = (e a).2) := by
  have y := selfRead (A := A × Edge)
  have z := selfRead (A := (A × Edge) × Edge)
  exact hL.someOf <| (y.right.left.eqN (y.left.comp he).left).both <|
    (y.left.comp hL).someOf <| (z.right.left.eqN z.left.right.right).both
      (z.right.right.eqN (z.left.left.comp he).right)

private def useAt (i : Inst) (j : ℕ) := (i.1.1.2.2.2.1.getD j []).getD 0 0

private def time (w : Cert) (j : ℕ) := w.2.2.getD j 0

private def rel (i : Inst) (j : ℕ) := i.2.getD j 0

private def shape (i : Inst) (w : Cert) : Prop :=
  i.1.1.1 = 2 ∧ i.1.1.2.1 = 1 ∧ i.1.1.2.2.1.length = 1 ∧ bound i.1.1 0 = 2 ∧
  0 < i.1.1.2.2.2.2 ∧ i.1.1.2.2.2.1.length = w.1 ∧ w.2.2.length = w.1 ∧ i.2.length = w.1 ∧
  0 < w.1 ∧ (∀ r ∈ i.1.1.2.2.2.1, r.length = 1) ∧
  (∃ j ∈ w.2.1, j = w.1 - 1) ∧
  ∀ j ∈ w.2.1, j < w.1 ∧ ∃ k ∈ w.2.1, k = j - 1

private def edges (i : Inst) (w : Cert) : Prop :=
  ∀ p ∈ i.1.2, p.1 < w.1 ∧ p.2 < w.1 ∧ time w p.1 < time w p.2 ∧
    ∀ q ∈ i.1.2, ¬p.2 = q.1 ∨ ∃ r ∈ i.1.2, r.1 = p.1 ∧ r.2 = q.2

/-- The pair `p` is implied by two listed pairs through an intermediate task. -/
private def between (i : Inst) (p : Edge) : Prop :=
  ∃ r ∈ i.1.2, r.1 = p.1 ∧ ∃ s ∈ i.1.2, s.1 = r.2 ∧ s.2 = p.2

private def chains (i : Inst) : Prop :=
  ∀ p ∈ i.1.2, ∀ q ∈ i.1.2,
    (¬p.1 = q.1 ∨ p.2 = q.2 ∨ between i p ∨ between i q) ∧
    (¬p.2 = q.2 ∨ p.1 = q.1 ∨ between i p ∨ between i q)

private def slots (i : Inst) (w : Cert) : Prop :=
  ∀ j ∈ w.2.1, time w j < i.1.1.2.2.2.2 ∧ ¬time w j < rel i j ∧
    (useAt i j = 1 ∨ useAt i j = 2) ∧
    ∀ k ∈ w.2.1, ¬time w j = time w k ∨ j = k ∨
      (useAt i j = 1 ∧ useAt i k = 1) ∧
      ∀ l ∈ w.2.1, ¬time w j = time w l ∨ j = l ∨ k = l

private theorem checksShape : Checks (fun a : Input => shape a.1 a.2) := by
  have x := selfRead (A := Input)
  have y := selfRead (A := Input × ℕ)
  have z := selfRead (A := (Input × ℕ) × ℕ)
  have i := x.left.left.left
  have b := i.right.right.left
  have r := i.right.right.right.left
  have n := x.right.left
  have js := x.right.right.left
  have last := js.someOf (y.right.eqN y.left.right.left.pred)
  have prev := y.left.right.right.left.someOf (z.right.eqN z.left.right.pred)
  exact (i.left.eqN (readConst 2)).both <|
    (i.right.left.eqN (readConst 1)).both <|
    (b.count (readConst 1)).both <|
    ((b.get (readConst 0) 0).eqN (readConst 2)).both <|
    ((readConst 0).ltN i.right.right.right.right).both <|
    (r.count n).both <| (x.right.right.right.count n).both <| (x.left.right.count n).both <|
    ((readConst 0).ltN n).both <|
    (r.every ((selfRead (A := Input × List ℕ)).right.count (readConst 1))).both <|
    last.both <|
    js.every ((y.right.ltN y.left.right.left).both prev)

private theorem checksEdges : Checks (fun a : Input => edges a.1 a.2) := by
  have x := selfRead (A := Input)
  have y := selfRead (A := Input × Edge)
  have z := selfRead (A := (Input × Edge) × Edge)
  have t := selfRead (A := ((Input × Edge) × Edge) × Edge)
  have ts := y.left.right.right.right
  have n := y.left.right.left
  have trans := z.left.left.left.left.right.someOf <|
    (t.right.left.eqN t.left.left.right.left).both (t.right.right.eqN t.left.right.right)
  exact x.left.left.right.every <|
    (y.right.left.ltN n).both <| (y.right.right.ltN n).both <|
    ((ts.get y.right.left 0).ltN (ts.get y.right.right 0)).both <|
    y.left.left.left.right.every ((z.left.right.right.eqN z.right.left).neg.either trans)

private theorem checksChains : Checks (fun a : Input => chains a.1) := by
  have x := selfRead (A := Input)
  have y := selfRead (A := Input × Edge)
  have z := selfRead (A := (Input × Edge) × Edge)
  have bp := checksBetween z.left.left.left.left.right z.left.right
  have bq := checksBetween z.left.left.left.left.right z.right
  have p := z.left.right
  have q := z.right
  exact x.left.left.right.every <| y.left.left.left.right.every <|
    ((p.left.eqN q.left).neg.either <| (p.right.eqN q.right).either <| bp.either bq).both
      ((p.right.eqN q.right).neg.either <| (p.left.eqN q.left).either <| bp.either bq)

private theorem checksSlots : Checks (fun a : Input => slots a.1 a.2) := by
  have x := selfRead (A := Input)
  have y := selfRead (A := Input × ℕ)
  have z := selfRead (A := (Input × ℕ) × ℕ)
  have t := selfRead (A := ((Input × ℕ) × ℕ) × ℕ)
  have r := y.left.left.left.left.right.right.right.left
  have u := (r.get y.right []).get (readConst 0) 0
  have s := z.left.left.right.right.right
  have rows := z.left.left.left.left.left.right.right.right.left
  have ts := t.left.left.left.right.right.right
  have triple := z.left.left.right.right.left.every <|
    ((ts.get t.left.left.right 0).eqN (ts.get t.right 0)).neg.either <|
    (t.left.left.right.eqN t.right).either (t.left.right.eqN t.right)
  have pair := y.left.right.right.left.every <|
    ((s.get z.left.right 0).eqN (s.get z.right 0)).neg.either <|
    (z.left.right.eqN z.right).either <|
    ((((rows.get z.left.right []).get (readConst 0) 0).eqN (readConst 1)).both
      (((rows.get z.right []).get (readConst 0) 0).eqN (readConst 1))).both triple
  have tj := y.left.right.right.right.get y.right 0
  exact x.right.right.left.every <|
    (tj.ltN y.left.left.left.left.right.right.right.right).both <|
    (tj.ltN (y.left.left.right.get y.right 0)).neg.both <|
    ((u.eqN (readConst 1)).either (u.eqN (readConst 2))).both pair

private theorem covers {n : ℕ} {js : List ℕ}
    (last : n = 0 ∨ ∃ j ∈ js, j = n - 1)
    (prev : ∀ j ∈ js, j < n ∧ ∃ k ∈ js, k = j - 1) (j : ℕ) (hj : j < n) :
    j ∈ js := by
  suffices h : ∀ d, d < n → n - 1 - d ∈ js by
    simpa [show n - 1 - (n - 1 - j) = j by omega] using h (n - 1 - j) (by omega)
  intro d
  induction d with
  | zero =>
    intro hd
    rcases last with h | ⟨k, hk, he⟩
    · omega
    simpa [he] using hk
  | succ d ih =>
    intro hd
    obtain ⟨k, hk, he⟩ := (prev _ (ih (by omega))).2
    rwa [show n - 1 - (d + 1) = k by omega]

private theorem active (i : Inst) (σ : Task i.1.1 → ℕ) (u : ℕ) (j : Task i.1.1) :
    j ∈ running i.1.1 σ u ↔ σ j = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem sound {i : Inst} {w : Cert} (hs : shape i w) (he : edges i w) (hc : chains i)
    (ht : slots i w) :
    WellFormed i ∧ TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible i := by
  obtain ⟨hm, hr, hb, hB, hd, hn, -, hl, hpos, rows, last, prev⟩ := hs
  have mem (j : Task i.1.1) : j.val ∈ w.2.1 := covers (Or.inr last) prev _ (hn ▸ j.isLt)
  let σ : Task i.1.1 → ℕ := fun j => time w j.val
  have uses (j : Task i.1.1) : req i.1.1 j 0 = 1 ∨ req i.1.1 j 0 = 2 :=
    (ht _ (mem j)).2.2.1
  have le (j : Task i.1.1) : req i.1.1 j 0 ≤ bound i.1.1 0 := by
    rcases uses j with h | h <;> omega
  have ord (a b : Task i.1.1) (h : Prec i.1 a b) : σ a < σ b := (he _ h).2.2.1
  have strict : IsStrictOrder (Task i.1.1) (Prec i.1) := by
    refine { irrefl := fun a h => (Nat.lt_irrefl _) (ord a a h), trans := ?_ }
    intro a b c hab hbc
    rcases (he _ hab).2.2.2 _ hbc with h | ⟨⟨s, t⟩, h, hs, ht'⟩
    · exact (h rfl).elim
    change s = a.val at hs
    change t = c.val at ht'
    subst s t
    exact h
  have base : ResourceConstrainedScheduling.WellFormed i.1.1 := by
    refine ⟨by omega, by omega, hb.trans hr.symm, ?_, ?_, hd⟩
    · intro b h
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
      have h0 : k = 0 := by omega
      subst k
      have h2 := hB
      simp only [bound, List.getD_eq_getElem _ _ hk] at h2
      omega
    · intro r h
      refine ⟨(rows r h).trans hr.symm, fun k hk => ?_⟩
      have h0 : k = 0 := by omega
      subst k
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      simpa only [req, List.getD_eq_getElem _ _ hj, bound] using le ⟨j, hj⟩
  have names : ∀ p ∈ i.1.2, p.1 < i.1.1.2.2.2.1.length ∧ p.2 < i.1.1.2.2.2.1.length := by
    rw [hn]
    exact fun p h => ⟨(he p h).1, (he p h).2.1⟩
  have imm (a b : Task i.1.1) (h : ImmediatePredecessor i.1 a b) :
      ¬between i (a.val, b.val) := by
    rintro ⟨⟨r₁, r₂⟩, hr₁, h₁, ⟨s₁, s₂⟩, hs₁, h₂, h₃⟩
    change r₁ = a.val at h₁
    change s₁ = r₂ at h₂
    change s₂ = b.val at h₃
    subst h₁ h₂ h₃
    exact h.2 ⟨s₁, hn ▸ (he _ hr₁).2.1⟩ ⟨hr₁, hs₁⟩
  have isChains : IsChains i.1 := by
    constructor
    · intro t a b hta htb
      rcases (hc _ hta.1 _ htb.1).1 with h | h | h | h
      · exact (h rfl).elim
      · exact Fin.ext h
      · exact (imm _ _ hta h).elim
      · exact (imm _ _ htb h).elim
    · intro t a b hat hbt
      rcases (hc _ hat.1 _ hbt.1).2 with h | h | h | h
      · exact (h rfl).elim
      · exact Fin.ext h
      · exact (imm _ _ hat h).elim
      · exact (imm _ _ hbt h).elim
  have card (u : ℕ) : (running i.1.1 σ u).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, ha, b, hb', c, hc', ab, ac, bc⟩ := Finset.two_lt_card.mp h
    rw [active i] at ha hb' hc'
    rcases (ht _ (mem a)).2.2.2 _ (mem b) with h | h | ⟨-, h⟩
    · exact h (ha.trans hb'.symm)
    · exact ab (Fin.ext h)
    rcases h _ (mem c) with h | h | h
    · exact h (ha.trans hc'.symm)
    · exact ac (Fin.ext h)
    · exact bc (Fin.ext h)
  refine ⟨⟨⟨base, names, strict⟩, hm, hr, hB, uses, isChains,
    List.ne_nil_of_length_pos (by omega), hl.trans hn.symm⟩,
    σ, fun j => not_lt.mp (ht _ (mem j)).2.1, fun j => (ht _ (mem j)).1, ?_, ord, ?_⟩
  · intro u
    rw [hm]
    exact card u
  · intro u k hk
    have h0 : k = 0 := by omega
    subst k
    rw [hB]
    by_cases h : ∃ a ∈ running i.1.1 σ u, ∃ b ∈ running i.1.1 σ u, a ≠ b
    · obtain ⟨a, ha, b, hb', ab⟩ := h
      have hab : time w a.val = time w b.val :=
        ((active i σ u a).mp ha).trans ((active i σ u b).mp hb').symm
      rcases (ht _ (mem a)).2.2.2 _ (mem b) with h | h | ⟨⟨ua, ub⟩, third⟩
      · exact (h hab).elim
      · exact (ab (Fin.ext h)).elim
      have sub : running i.1.1 σ u ⊆ {a, b} := by
        intro c hc'
        rcases third _ (mem c) with h | h | h
        · exact (h (((active i σ u a).mp ha).trans ((active i σ u c).mp hc').symm)).elim
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h.symm))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h.symm)))
      refine (Finset.sum_le_sum_of_subset sub).trans ?_
      rw [Finset.sum_pair ab]
      change req i.1.1 a 0 = 1 at ua
      change req i.1.1 b 0 = 1 at ub
      omega
    · push Not at h
      by_cases hne : (running i.1.1 σ u).Nonempty
      · obtain ⟨a, ha⟩ := hne
        have sub : running i.1.1 σ u ⊆ {a} :=
          fun c hc' => Finset.mem_singleton.mpr (h c hc' a ha)
        refine (Finset.sum_le_sum_of_subset sub).trans ?_
        rw [Finset.sum_singleton]
        exact (le a).trans_eq hB
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Nat.zero_le _

private def certificate (i : Inst) (σ : Task i.1.1 → ℕ) : Cert :=
  (i.1.1.2.2.2.1.length, List.range i.1.1.2.2.2.1.length, List.ofFn σ)

private theorem time_certificate (i : Inst) (σ : Task i.1.1 → ℕ) (j : Task i.1.1) :
    time (certificate i σ) j.val = σ j := by
  simp [time, certificate, List.getD, j.isLt]

private theorem complete {i : Inst} (hw : WellFormed i) {σ : Task i.1.1 → ℕ}
    (hrel : ∀ t, releaseDate i t ≤ σ t) (hd : ∀ t, σ t + 1 ≤ i.1.1.2.2.2.2)
    (hc : ∀ u, (running i.1.1 σ u).card ≤ i.1.1.1)
    (ho : ∀ a b, Prec i.1 a b → σ a + 1 ≤ σ b)
    (hs : ∀ u, ∀ k < i.1.1.2.1, ∑ t ∈ running i.1.1 σ u, req i.1.1 t k ≤ bound i.1.1 k) :
    shape i (certificate i σ) ∧ edges i (certificate i σ) ∧ chains i ∧
      slots i (certificate i σ) := by
  obtain ⟨⟨⟨-, hr', hb, -, rows, hd'⟩, names, strict⟩, hm, hr, hB, uses, isChains, hne,
    hlen⟩ := hw
  have pos : 0 < i.1.1.2.2.2.1.length := List.length_pos_iff.mpr hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hm, hr, hb.trans hr, hB, hd', rfl, List.length_ofFn, hlen, pos, fun r h =>
      (rows r h).1.trans hr, ?_, ?_⟩
    · exact ⟨_, List.mem_range.mpr (by change i.1.1.2.2.2.1.length - 1 < _; omega), rfl⟩
    · intro j hj
      have h := List.mem_range.mp hj
      exact ⟨h, j - 1, List.mem_range.mpr (by omega), rfl⟩
  · intro p h
    obtain ⟨ha, hb'⟩ := names p h
    let a : Task i.1.1 := ⟨p.1, ha⟩
    let b : Task i.1.1 := ⟨p.2, hb'⟩
    refine ⟨ha, hb', ?_, fun q hq => ?_⟩
    · change time _ a.val < time _ b.val
      rw [time_certificate, time_certificate]
      exact ho a b h
    · by_cases e : p.2 = q.1
      · let c : Task i.1.1 := ⟨q.2, (names q hq).2⟩
        have hbc : Prec i.1 b c := by
          change (p.2, q.2) ∈ i.1.2
          rw [e]
          exact hq
        exact Or.inr ⟨(p.1, q.2), strict.trans a b c h hbc, rfl, rfl⟩
      exact Or.inl e
  · have nb (a b : ℕ) (hp : (a, b) ∈ i.1.2) (h : ¬between i (a, b)) :
        ImmediatePredecessor i.1 ⟨a, (names _ hp).1⟩ ⟨b, (names _ hp).2⟩ :=
      ⟨hp, fun c hc' => h ⟨(a, c.val), hc'.1, rfl, (c.val, b), hc'.2, rfl, rfl⟩⟩
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq
    constructor
    · by_cases e : a = c
      · subst e
        by_cases f : b = d
        · exact Or.inr (Or.inl f)
        by_cases g : between i (a, b)
        · exact Or.inr (Or.inr (Or.inl g))
        by_cases g' : between i (a, d)
        · exact Or.inr (Or.inr (Or.inr g'))
        exact (f (congrArg Fin.val (isChains.1 _ _ _ (nb a b hp g) (nb a d hq g')))).elim
      · exact Or.inl e
    · by_cases e : b = d
      · subst e
        by_cases f : a = c
        · exact Or.inr (Or.inl f)
        by_cases g : between i (a, b)
        · exact Or.inr (Or.inr (Or.inl g))
        by_cases g' : between i (c, b)
        · exact Or.inr (Or.inr (Or.inr g'))
        exact (f (congrArg Fin.val (isChains.2 _ _ _ (nb a b hp g) (nb c b hq g')))).elim
      · exact Or.inl e
  · intro j hj
    let a : Task i.1.1 := ⟨j, List.mem_range.mp hj⟩
    refine ⟨(time_certificate i σ a).symm ▸ (show σ a < _ from hd a), ?_, uses a, ?_⟩
    · change ¬time _ a.val < releaseDate i a
      rw [time_certificate]
      exact not_lt.mpr (hrel a)
    intro k hk
    let b : Task i.1.1 := ⟨k, List.mem_range.mp hk⟩
    by_cases e : time (certificate i σ) j = time (certificate i σ) k
    · by_cases d : j = k
      · exact Or.inr (Or.inl d)
      have ab : a ≠ b := fun h => d (congrArg Fin.val h)
      have ha := (active i σ (σ a) a).mpr rfl
      have hb' := (active i σ (σ a) b).mpr
        ((time_certificate i σ b).symm.trans (e.symm.trans (time_certificate i σ a)))
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · have sub : ({a, b} : Finset _) ⊆ running i.1.1 σ (σ a) := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact ha
          · exact hb'
        have hsum := (Finset.sum_le_sum_of_subset sub (f := fun t => req i.1.1 t 0)).trans
          (hs _ 0 hr')
        rw [Finset.sum_pair ab, hB] at hsum
        change req i.1.1 a 0 = 1 ∧ req i.1.1 b 0 = 1
        have := uses a
        have := uses b
        omega
      · intro l hl
        let c : Task i.1.1 := ⟨l, List.mem_range.mp hl⟩
        by_contra! h
        have hact := (active i σ (σ a) c).mpr
          ((time_certificate i σ c).symm.trans (h.1.symm.trans (time_certificate i σ a)))
        have hcard := Finset.two_lt_card.mpr ⟨a, ha, b, hb', c, hact, ab,
          fun he => h.2.1 (congrArg Fin.val he), fun he => h.2.2 (congrArg Fin.val he)⟩
        exact (Nat.not_lt_of_ge ((hc _).trans_eq hm)) hcard
    · exact Or.inl e

private theorem listLength (xs : List ℕ) (m : ℕ) (h : ∀ a ∈ xs, a.size ≤ m) :
    (bitEncode xs).length ≤ xs.length * (2 * m + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {σ : Task i.1.1 → ℕ} (hd : ∀ t, σ t + 1 ≤ i.1.1.2.2.2.2) :
    (bitEncode (certificate i σ)).length ≤ 10 * (x.length + 1) ^ 2 := by
  have bounds : i.1.1.2.2.2.1.length ≤ x.length ∧ i.1.1.2.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨_, _, rfl, h, -⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    obtain ⟨_, _, rfl, h, -⟩ := decoded_pair_parts (a := i.1.1) (b := i.1.2) h
    obtain ⟨_, _, rfl, -, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, -, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, -, h⟩ := decoded_pair_parts h
    obtain ⟨r, d, rfl, hr, he⟩ := decoded_pair_parts h
    have hs : i.1.1.2.2.2.2.size ≤ d.length + 1 := by
      have h0 := length_normalizeNat_le d
      rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, natRead he] at h0
      exact h0
    have hrows : i.1.1.2.2.2.1.length ≤ r.length := decoded_list_length_le hr
    simp only [List.length_append, length_delimit]
    omega
  let n := i.1.1.2.2.2.1.length
  have hn : n ≤ x.length := bounds.1
  have sn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hj := listLength (List.range n) n fun a ha =>
    (Nat.size_le_size (List.mem_range.mp ha).le).trans sn
  have ht := listLength (List.ofFn σ) (x.length + 1) (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (Nat.size_le_size (Nat.le_of_lt (hd j))).trans bounds.2)
  rw [List.length_range] at hj
  rw [List.length_ofFn] at ht
  change (bitEncode (List.ofFn σ)).length ≤ n * _ at ht
  change (delimit (bitEncode n) ++
    (delimit (bitEncode (List.range n)) ++ bitEncode (List.ofFn σ))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private def verify (v : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    v (delimit q.1 ++ q.2)

private theorem polyVerify {v : Bits → Bool} (hv : IsPolyTime v) : IsPolyTime (verify v) := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hl
      (polyDecodable_prod (polyDecodable_list hl) hn))))
    (polyDecodable_list (polyDecodable_prod hn hn))) hl
  have hw : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_prod hl hl)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hi _ hX) (hw _ hW)) ((polyPack hX hW).comp hv)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

end Helpers

open MetaMathlibExt.BitstringEncoding

/-- **TWO-PROCESSOR UET CONCURRENT TASK SCHEDULING WITH CHAINS AND RELEASE DATES (`P2|chains; rᵢ;
pᵢ = 1; sizeᵢ|C_max`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoProcessorConcurrencyUnitChainsReleaseMakespan_mem_NP :
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨v, hv, ev⟩ := checksShape.both (checksEdges.both (checksChains.both checksSlots))
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify v, polyVerify hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, hx, verify]
  | some i =>
    simp only [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hrel, hd, hc, ho, hs⟩
      refine ⟨bitEncode (certificate i σ), ?_, ?_⟩
      · simpa using short hx hd
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (ev (pairRead hx (bitDecode_bitEncode _))).mpr (complete hw hrel hd hc ho hs)
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at h
        obtain ⟨h₁, h₂, h₃, h₄⟩ := (ev (pairRead hx hw)).mp h
        exact sound h₁ h₂ h₃ h₄

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespan
