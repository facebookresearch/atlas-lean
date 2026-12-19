/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Two-processor task-size maximum lateness belongs to NP

The theorem `twoProcessorTaskSizeMaxLateness_mem_NP` establishes membership in NP
using a table of start times, completion times, processor masks and lateness slack.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat)
open Cslib.Complexity.FramedCNF

private abbrev Bits := List Bool
private abbrev Inst := TwoProcessorTaskSizeMaxLatenessInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Cert := ℕ × List ℕ × List Row
private abbrev Input := Inst × Cert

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

-- A four-summand subset-sum check implements binary addition, including on
-- noncanonical inputs after normalization.
private def addCheck (a b c d t : Bits) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck (delimit (normalizeNat t) ++
    (delimit (normalizeNat a) ++ (delimit (normalizeNat b) ++ (delimit (normalizeNat c) ++
      (delimit (normalizeNat d) ++ []))))) [true, true, true, true]

private theorem addCheck_eq (a b c d t : Bits) :
    addCheck a b c d t =
      decide (decodeNat a + decodeNat b + decodeNat c + decodeNat d = decodeNat t) := by
  simp only [addCheck, normalizeNat_eq_encode_decode]
  change Cslib.Complexity.Karp.SSVerify.ssCheck (Cslib.Complexity.Karp.encodeSS
    [decodeNat a, decodeNat b, decodeNat c, decodeNat d] (decodeNat t)) _ = _
  rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick, Nat.add_assoc]

private theorem Reads.add4 {f g h e c : A → ℕ} (hf : Reads f) (hg : Reads g) (hh : Reads h)
    (he : Reads e) (hc : Reads c) : Checks (fun a => f a + g a + h a + e a = c a) := by
  obtain ⟨u₁, p₁, e₁⟩ := hf
  obtain ⟨u₂, p₂, e₂⟩ := hg
  obtain ⟨u₃, p₃, e₃⟩ := hh
  obtain ⟨u₄, p₄, e₄⟩ := he
  obtain ⟨u₅, p₅, e₅⟩ := hc
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  refine ⟨fun x => addCheck (u₁ x) (u₂ x) (u₃ x) (u₄ x) (u₅ x), ?_, fun hx => ?_⟩
  · exact (polyPair (polyPack (p₅.comp hn) (polyPack (p₁.comp hn) (polyPack (p₂.comp hn)
      (polyPack (p₃.comp hn) (polyPack (p₄.comp hn) (polyConst []))))))
      (polyConst [true, true, true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  · dsimp only
    rw [addCheck_eq, natRead (e₁ hx), natRead (e₂ hx), natRead (e₃ hx), natRead (e₄ hx),
      natRead (e₅ hx), decide_eq_true_eq]

private def taskAt (i : Inst) (j : ℕ) : ℕ × ℕ × ℕ := i.1.getD j (0, 0, 0)

private def rowAt (w : Cert) (j : ℕ) : Row := w.2.2.getD j (0, 0, 0, 0, 0)

private theorem readTask {f : A → Input} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => taskAt (f a).1 (g a)) := hf.left.left.get hg (0, 0, 0)

private theorem readRow {f : A → Input} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => rowAt (f a).2 (g a)) := hf.right.right.right.get hg (0, 0, 0, 0, 0)

private def shape (i : Inst) (w : Cert) : Prop :=
  0 < w.1 ∧ i.1.length = w.1 ∧ w.2.2.length = w.1 ∧
  (∃ j ∈ w.2.1, j = w.1 - 1) ∧
  ∀ j ∈ w.2.1, j < w.1 ∧ ∃ k ∈ w.2.1, k = j - 1

private def localChecks (i : Inst) (w : Cert) (j : ℕ) : Prop :=
  ((taskAt i j).2.1 = 1 ∧ ((rowAt w j).2.2.1 = 1 ∨ (rowAt w j).2.2.1 = 2) ∨
    (taskAt i j).2.1 = 2 ∧ (rowAt w j).2.2.1 = 3) ∧
  (rowAt w j).1 + (taskAt i j).1 + 0 + 0 = (rowAt w j).2.1 ∧
  (taskAt i j).2.2 + i.2.1 + 0 + 0 = (rowAt w j).2.2.2.1 ∧
  (rowAt w j).1 + (taskAt i j).1 + i.2.2 + (rowAt w j).2.2.2.2 =
    (rowAt w j).2.2.2.1

private def pairChecks (i : Inst) (w : Cert) (j k : ℕ) : Prop :=
  j = k ∨
  ((rowAt w j).2.2.1 ≠ (rowAt w k).2.2.1 ∧
    (rowAt w j).2.2.1 ≠ 3 ∧ (rowAt w k).2.2.1 ≠ 3) ∨
  (taskAt i j).1 = 0 ∨ (taskAt i k).1 = 0 ∨
  ¬(rowAt w k).1 < (rowAt w j).2.1 ∨ ¬(rowAt w j).1 < (rowAt w k).2.1

private def checks (i : Inst) (w : Cert) : Prop :=
  shape i w ∧ (∀ j ∈ w.2.1, localChecks i w j) ∧
    ∀ j ∈ w.2.1, ∀ k ∈ w.2.1, pairChecks i w j k

private theorem checksShape : Checks (fun a : Input => shape a.1 a.2) := by
  have x := selfRead (A := Input)
  have y := selfRead (A := Input × ℕ)
  have z := selfRead (A := (Input × ℕ) × ℕ)
  have n := x.right.left
  have js := x.right.right.left
  have last := js.someOf (y.right.eqN y.left.right.left.pred)
  have prev := y.left.right.right.left.someOf (z.right.eqN z.left.right.pred)
  exact ((readConst 0).ltN n).both <|
    (x.left.left.count n).both <| (x.right.right.right.count n).both <|
    last.both (js.every ((y.right.ltN y.left.right.left).both prev))

private theorem checksLocal : Checks (fun a : Input => ∀ j ∈ a.2.2.1,
    localChecks a.1 a.2 j) := by
  have x := selfRead (A := Input)
  have y := selfRead (A := Input × ℕ)
  have t := readTask y.left y.right
  have r := readRow y.left y.right
  have mask := ((t.right.left.eqN (readConst 1)).both <|
    (r.right.right.left.eqN (readConst 1)).either
      (r.right.right.left.eqN (readConst 2))).either <|
    (t.right.left.eqN (readConst 2)).both (r.right.right.left.eqN (readConst 3))
  exact x.right.right.left.every <| mask.both <|
    (Reads.add4 r.left t.left (readConst 0) (readConst 0) r.right.left).both <|
    (Reads.add4 t.right.right y.left.left.right.left (readConst 0) (readConst 0)
      r.right.right.right.left).both <|
    Reads.add4 r.left t.left y.left.left.right.right r.right.right.right.right
      r.right.right.right.left

private theorem checksPair : Checks (fun a : Input => ∀ j ∈ a.2.2.1,
    ∀ k ∈ a.2.2.1, pairChecks a.1 a.2 j k) := by
  have x := selfRead (A := Input)
  have y := selfRead (A := Input × ℕ)
  have z := selfRead (A := (Input × ℕ) × ℕ)
  have a := z.left.left
  have j := z.left.right
  have k := z.right
  have r := readRow a j
  have s := readRow a k
  have separate := (r.right.right.left.eqN s.right.right.left).neg.both <|
    (r.right.right.left.eqN (readConst 3)).neg.both
      (s.right.right.left.eqN (readConst 3)).neg
  have pair := (j.eqN k).either <| separate.either <|
    ((readTask a j).left.eqN (readConst 0)).either <|
    ((readTask a k).left.eqN (readConst 0)).either <|
    (s.left.ltN r.right.left).neg.either (r.left.ltN s.right.left).neg
  exact x.right.right.left.every (y.left.right.right.left.every pair)

private theorem checksAll : Checks (fun a : Input => checks a.1 a.2) :=
  checksShape.both (checksLocal.both checksPair)

private theorem covers {n : ℕ} {js : List ℕ}
    (last : ∃ j ∈ js, j = n - 1)
    (prev : ∀ j ∈ js, j < n ∧ ∃ k ∈ js, k = j - 1) (j : ℕ) (hj : j < n) :
    j ∈ js := by
  suffices h : ∀ d, d < n → n - 1 - d ∈ js by
    simpa [show n - 1 - (n - 1 - j) = j by omega] using h (n - 1 - j) (by omega)
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨k, hk, he⟩ := last
    simpa [he] using hk
  | succ d ih =>
    intro hd
    obtain ⟨k, hk, he⟩ := (prev _ (ih (by omega))).2
    rwa [show n - 1 - (d + 1) = k by omega]

private def processors (m : ℕ) : Finset (Fin 2) :=
  if m = 1 then {0} else if m = 2 then {1} else Finset.univ

private theorem processors_card {p m : ℕ}
    (h : p = 1 ∧ (m = 1 ∨ m = 2) ∨ p = 2 ∧ m = 3) :
    (processors m).card = p := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp [processors]

private theorem processors_disjoint {p q m n : ℕ}
    (hm : p = 1 ∧ (m = 1 ∨ m = 2) ∨ p = 2 ∧ m = 3)
    (hn : q = 1 ∧ (n = 1 ∨ n = 2) ∨ q = 2 ∧ n = 3)
    (h : m ≠ n ∧ m ≠ 3 ∧ n ≠ 3) : Disjoint (processors m) (processors n) := by
  rcases hm with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hn with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> simp_all [processors]

private theorem intervals (a b p q : ℕ) :
    Disjoint (Finset.Ico a (a + p)) (Finset.Ico b (b + q)) ↔
      p = 0 ∨ q = 0 ∨ a + p ≤ b ∨ b + q ≤ a := by
  rw [Finset.disjoint_left]
  simp only [Finset.mem_Ico]
  constructor
  · intro h
    by_contra! hn
    exact h (a := max a b) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · rintro (h | h | h | h) t ht hu <;> omega

private theorem taskAt_get (i : Inst) (j : Fin i.1.length) :
    taskAt i j.val = i.1.get j := by
  simp [taskAt, List.getD, j.isLt]

private theorem sound {i : Inst} {w : Cert} (h : checks i w) :
    WellFormed i ∧ TwoProcessorTaskSizeMaxLatenessFeasible i := by
  obtain ⟨⟨hp, hn, _, last, prev⟩, rows, pair⟩ := h
  have mem (j : Fin i.1.length) : j.val ∈ w.2.1 := covers last prev _ (hn ▸ j.isLt)
  have loc (j : Fin i.1.length) := rows j.val (mem j)
  refine ⟨⟨?_, ?_⟩, (fun j => (rowAt w j).1),
    (fun j => processors (rowAt w j).2.2.1), ?_, ?_, ?_⟩
  · exact List.length_pos_iff.mp (by omega)
  · intro t ht
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem ht
    have h := (loc ⟨j, hj⟩).1
    rw [taskAt_get] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (he ▸ h)
    · exact Or.inr (he ▸ h)
  · intro j
    simpa only [taskAt_get] using processors_card (loc j).1
  · intro j k hjk hshare
    have h := pair _ (mem j) _ (mem k)
    rcases h with h | h | h | h | h | h
    · exact (hjk (Fin.ext h)).elim
    · exact (hshare (processors_disjoint (loc j).1 (loc k).1 h)).elim
    all_goals
      apply (intervals _ _ _ _).mpr
      have hj := (loc j).2.1
      have hk := (loc k).2.1
      simp only [taskAt_get] at h hj hk ⊢
      omega
  · intro j
    have h1 := (loc j).2.2.1
    have h2 := (loc j).2.2.2
    simp only [taskAt_get] at h1 h2 ⊢
    omega

private def mask (s : Finset (Fin 2)) : ℕ :=
  if s = {0} then 1 else if s = {1} then 2 else 3

private theorem mask_correct {s : Finset (Fin 2)} {p : ℕ}
    (hp : p = 1 ∨ p = 2) (hc : s.card = p) :
    (p = 1 ∧ (mask s = 1 ∨ mask s = 2) ∨ p = 2 ∧ mask s = 3) ∧
      processors (mask s) = s := by
  rcases hp with rfl | rfl
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hc
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl | rfl <;> simp [mask, processors]
  · have he : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hc)
    subst s
    have h0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by
      intro he
      have h := congrArg Finset.card he
      simp at h
    have h1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by
      intro he
      have h := congrArg Finset.card he
      simp at h
    simp [mask, processors, h0, h1]

private def certificate (i : Inst) (S : Fin i.1.length → ℕ)
    (π : Fin i.1.length → Finset (Fin 2)) : Cert :=
  (i.1.length, List.range i.1.length, List.ofFn fun j =>
    (S j, S j + (i.1.get j).1, mask (π j), (i.1.get j).2.2 + i.2.1,
      (i.1.get j).2.2 + i.2.1 - (S j + (i.1.get j).1 + i.2.2)))

private theorem certificate_row (i : Inst) (S : Fin i.1.length → ℕ)
    (π : Fin i.1.length → Finset (Fin 2)) (j : Fin i.1.length) :
    rowAt (certificate i S π) j.val =
      (S j, S j + (i.1.get j).1, mask (π j), (i.1.get j).2.2 + i.2.1,
        (i.1.get j).2.2 + i.2.1 - (S j + (i.1.get j).1 + i.2.2)) := by
  simp [rowAt, certificate, List.getD, j.isLt]

private theorem complete {i : Inst} (hw : WellFormed i)
    {S : Fin i.1.length → ℕ} {π : Fin i.1.length → Finset (Fin 2)}
    (hc : ∀ j, (π j).card = (i.1.get j).2.1)
    (hi : ∀ j k, j ≠ k → ¬ Disjoint (π j) (π k) →
      Disjoint (Finset.Ico (S j) (S j + (i.1.get j).1))
        (Finset.Ico (S k) (S k + (i.1.get k).1)))
    (hl : ∀ j, S j + (i.1.get j).1 + i.2.2 ≤ (i.1.get j).2.2 + i.2.1) :
    checks i (certificate i S π) := by
  have hn : 0 < i.1.length := List.length_pos_iff.mpr hw.1
  have hm (j : Fin i.1.length) := mask_correct (hw.2 _ (List.get_mem _ _)) (hc j)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hn, rfl, by simp [certificate], ?_, ?_⟩
    · exact ⟨i.1.length - 1, List.mem_range.mpr (by omega), rfl⟩
    · intro j hj
      have h := List.mem_range.mp hj
      exact ⟨h, j - 1, List.mem_range.mpr (by omega), rfl⟩
  · intro j hj
    let a : Fin i.1.length := ⟨j, List.mem_range.mp hj⟩
    change localChecks i (certificate i S π) a.val
    simp only [localChecks, certificate_row, taskAt_get]
    exact ⟨(hm a).1, by omega, by omega, by have := hl a; omega⟩
  · intro j hj k hk
    let a : Fin i.1.length := ⟨j, List.mem_range.mp hj⟩
    let b : Fin i.1.length := ⟨k, List.mem_range.mp hk⟩
    change pairChecks i (certificate i S π) a.val b.val
    simp only [pairChecks, certificate_row, taskAt_get]
    by_cases he : a = b
    · exact Or.inl (congrArg Fin.val he)
    by_cases hd : Disjoint (π a) (π b)
    · right; left
      have ma := (hm a).1
      have mb := (hm b).1
      have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
      rw [← (hm a).2, ← (hm b).2] at hd
      rcases ma with ⟨_, ha | ha⟩ | ⟨_, ha⟩ <;>
        rcases mb with ⟨_, hb | hb⟩ | ⟨_, hb⟩ <;>
        simp_all [processors]
    · have h := (intervals _ _ _ _).mp (hi a b he hd)
      rcases h with h | h | h | h <;> omega

private theorem nat_size_decode {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    n.size ≤ x.length + 1 := by
  have hs := length_normalizeNat_le x
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, natRead h] at hs
  exact hs

private theorem due_size_decode {x : Bits} {t : ℕ × ℕ × ℕ} (h : bitDecode x = some t) :
    t.2.2.size ≤ x.length + 1 := by
  obtain ⟨p, s, d⟩ := t
  obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
  obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
  have hs := nat_size_decode h
  simp only [List.length_append, length_delimit]
  omega

private theorem sum_member {α : Type} (f : α → ℕ) {xs : List α} {a : α} (h : a ∈ xs) :
    f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

private theorem input_sizes {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.size ≤ x.length + 1 ∧
      ∀ j : Fin i.1.length, (i.1.get j).2.2.size ≤ x.length + 1 := by
  obtain ⟨ts, kp, km⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  have hn := decoded_list_length_le hp
  obtain ⟨_, _, rfl, hkp, _⟩ := decoded_pair_parts hr
  have hk := nat_size_decode hkp
  have hs := sum_le_of_decode (fun t : ℕ × ℕ × ℕ => t.2.2.size - 1)
    (fun b t h => by have := due_size_decode h; omega) hp
  refine ⟨?_, ?_, fun j => ?_⟩
  · simp only [List.length_append, length_delimit]
    omega
  · simp only [List.length_append, length_delimit]
    omega
  · have h : (ts.get j).2.2.size - 1 ≤ _ :=
      sum_member (fun t : ℕ × ℕ × ℕ => t.2.2.size - 1) (List.get_mem ts j)
    simp only [List.length_append, length_delimit]
    omega

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem rows_length (rs : List Row) (m : ℕ)
    (h : ∀ r ∈ rs, (bitEncode r).length ≤ m) :
    (bitEncode rs).length ≤ rs.length * (2 * m + 1) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {S : Fin i.1.length → ℕ} {π : Fin i.1.length → Finset (Fin 2)}
    (hl : ∀ j, S j + (i.1.get j).1 + i.2.2 ≤ (i.1.get j).2.2 + i.2.1) :
    (bitEncode (certificate i S π)).length ≤ 256 * (x.length + 1) ^ 2 := by
  obtain ⟨hn, hk, hd⟩ := input_sizes hx
  set M := x.length + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have ht (j : Fin i.1.length) : ((i.1.get j).2.2 + i.2.1).size ≤ 3 * M :=
    (size_add_le _ _).trans (by have := hd j; omega)
  have hS (j : Fin i.1.length) : (S j).size ≤ 3 * M :=
    (Nat.size_le_size (by have := hl j; omega)).trans (ht j)
  have hC (j : Fin i.1.length) : (S j + (i.1.get j).1).size ≤ 3 * M :=
    (Nat.size_le_size (by have := hl j; omega)).trans (ht j)
  have hsl (j : Fin i.1.length) :
      ((i.1.get j).2.2 + i.2.1 - (S j + (i.1.get j).1 + i.2.2)).size ≤ 3 * M :=
    (Nat.size_le_size (Nat.sub_le _ _)).trans (ht j)
  have hm (s : Finset (Fin 2)) : (mask s).size ≤ 3 * M := by
    have h : mask s ≤ 3 := by unfold mask; split <;> (try split) <;> omega
    have hs := Nat.size_le_size h
    have he : Nat.size 3 = 2 := by decide
    omega
  have hr : (bitEncode (certificate i S π).2.2).length ≤ i.1.length * (60 * M + 9) := by
    have hlen : (certificate i S π).2.2.length = i.1.length := by
      simp only [certificate, List.length_ofFn]
    refine le_trans (rows_length (certificate i S π).2.2 (30 * M + 4) ?_) ?_
    rotate_left
    · rw [hlen, show 2 * (30 * M + 4) + 1 = 60 * M + 9 by omega]
    intro r h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    change (delimit (bitEncode (S j)) ++ (delimit (bitEncode (S j + (i.1.get j).1)) ++
      (delimit (bitEncode (mask (π j))) ++
        (delimit (bitEncode ((i.1.get j).2.2 + i.2.1)) ++
          bitEncode ((i.1.get j).2.2 + i.2.1 - (S j + (i.1.get j).1 + i.2.2)))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hS j
    have := hC j
    have := hsl j
    have := hm (π j)
    have := ht j
    omega
  have hj := bounded_nat_list_encode_length_le (List.range i.1.length) i.1.length
    (by simp) (fun a ha => List.mem_range.mp ha)
  have hns : i.1.length.size ≤ M :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  change (delimit (bitEncode i.1.length) ++
    (delimit (bitEncode (List.range i.1.length)) ++
      bitEncode (certificate i S π).2.2)).length ≤ 256 * M ^ 2
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hb : i.1.length * (60 * M + 9) ≤ M * (69 * M) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hb' : i.1.length * (2 * i.1.length + 1) ≤ M * (3 * M) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

private def verify (v : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    v (delimit q.1 ++ q.2)

private theorem polyVerify {v : Bits → Bool} (hv : IsPolyTime v) : IsPolyTime (verify v) := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have ht := polyDecodable_prod hn hp
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list ht) hp
  have hr := polyDecodable_prod hn (polyDecodable_prod hn ht)
  have hw : PolyDecodable Cert := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list hr))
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

/-- **ONE- AND TWO-PROCESSOR TASKS ON TWO PROCESSORS, maximum lateness (`P2|size_i|Lmax`) belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTaskSizeMaxLateness_mem_NP :
    twoProcessorTaskSizeMaxLatenessDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨v, hv, ev⟩ := checksAll
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 2, verify v, polyVerify hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoProcessorTaskSizeMaxLatenessDec, hx, verify]
  | some i =>
    simp only [twoProcessorTaskSizeMaxLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, π, hc, hi, hl⟩
      refine ⟨bitEncode (certificate i S π), ?_, ?_⟩
      · simpa using short hx hl
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (ev (pairRead hx (bitDecode_bitEncode _))).mpr (complete hw hc hi hl)
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at h
        exact sound ((ev (pairRead hx hw)).mp h)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness
