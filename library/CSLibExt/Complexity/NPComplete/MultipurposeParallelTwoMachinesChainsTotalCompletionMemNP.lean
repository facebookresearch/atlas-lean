/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two-machine multipurpose scheduling with chains and total completion time belongs to NP

The witness supplies a schedule, completion times, prefix sums and the strict reachability
relation. Along each arc the start time strictly increases, so the last-arc recursion uniquely
determines reachability. Testing covers in this relation allows redundant precedence arcs.
The indices in the witness are checked to cover exactly the jobs, including when there are none.

The verifier is built compositionally on decoded values. Its implementation on bit strings
checks both decoders and uses frame lookups and bounded scans, never a loop of length `K`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open MultipurposeParallelTwoMachinesChainsMakespan
  (MultipurposeParallelTwoMachinesChainsMakespanInstance WellFormed IsChains)
open MultipurposeParallelPrecedenceTotalCompletion
  (MultipurposeParallelPrecedenceTotalCompletionFeasible)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

private abbrev Bits := List Bool

/-! ### Reading fields and checking predicates on possibly noncanonical inputs -/

section Tests

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

/-- A polynomial-time operation on payloads implementing `f` on every successful decode. -/
private def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

/-- A polynomial-time test implementing `P` on every successful decode. -/
private def Tests (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ P a)

private theorem readsSelf : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem readsConst (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Reads.left {f : A → B × D} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun s a hs => (decode_pair_fields (h s a hs)).1⟩

private theorem Reads.right {f : A → B × D} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun s a hs => (decode_pair_fields (h s a hs)).2⟩

private theorem Reads.nat {f : A → ℕ} (hf : Reads f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → decodeNat (g s) = f a := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨g, hg, fun s a hs => Option.some.inj (h s a hs)⟩

private theorem Reads.lookup {l : A → List B} {j : A → ℕ} (hl : Reads l) (hj : Reads j) (d : B) :
    Reads (fun a => (l a).getD (j a) d) := by
  obtain ⟨u, hu, h⟩ := hl
  obtain ⟨v, hv, k⟩ := hj.nat
  refine ⟨_, polyIte (polyFrameLt hv hu) (polyFrameAt hv hu) (polyConst (bitEncode d)), ?_⟩
  intro s a hs
  dsimp only
  rw [frameLt_decode (h s a hs), ← k s a hs]
  by_cases hj' : decodeNat (v s) < (l a).length
  · rw [ite_eq_left (decide_eq_true hj'), List.getD_eq_getElem _ _ hj']
    exact frameAt_decode (h s a hs) hj'
  · simp [hj']

variable {P Q : A → Prop} {f g t : A → ℕ}

private theorem Tests.both (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∧ Q x) := by
  obtain ⟨_, hu, h⟩ := hp
  obtain ⟨_, hv, k⟩ := hq
  refine ⟨_, combine Bool.and hu hv, fun s a hs => ?_⟩
  rw [Bool.and_eq_true, h s a hs, k s a hs]

private theorem Tests.either (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∨ Q x) := by
  obtain ⟨_, hu, h⟩ := hp
  obtain ⟨_, hv, k⟩ := hq
  refine ⟨_, combine Bool.or hu hv, fun s a hs => ?_⟩
  rw [Bool.or_eq_true, h s a hs, k s a hs]

private theorem Tests.neg (hp : Tests P) : Tests (fun x => ¬ P x) := by
  obtain ⟨_, hu, h⟩ := hp
  refine ⟨_, polyNotB hu, fun s a hs => ?_⟩
  simp [← h s a hs]

private theorem Tests.impl (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x → Q x) := by
  simp only [imp_iff_not_or]
  exact hp.neg.either hq

private theorem Tests.iff (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ↔ Q x) := by
  simp only [iff_iff_implies_and_implies]
  exact (hp.impl hq).both (hq.impl hp)

private theorem pairDecoded {s y : Bits} {a : A} {b : B} (hs : bitDecode s = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit s ++ y) = some (a, b) := by
  change (match undelimit (delimit s ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := A) u, bitDecode (α := B) v with
      | some x, some z => some (x, z)
      | _, _ => none) = _
  simp [hs, hy]

private theorem Tests.existsMem {l : A → List B} {p : A → B → Prop} (hl : Reads l)
    (hp : Tests (fun q : A × B => p q.1 q.2)) : Tests (fun x => ∃ y ∈ l x, p x y) := by
  classical
  obtain ⟨u, hu, h⟩ := hl
  obtain ⟨v, hv, k⟩ := hp
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := fun c y => v (delimit c ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hu, ?_⟩
  intro s a hs
  rw [anyF_decode (Q := fun b => decide (p a b)) (h s a hs)]
  · simp
  · intro y b hy
    rw [Bool.eq_iff_iff, k _ _ (pairDecoded hs hy), decide_eq_true_eq]

private theorem Tests.forallMem {l : A → List B} {p : A → B → Prop} (hl : Reads l)
    (hp : Tests (fun q : A × B => p q.1 q.2)) : Tests (fun x => ∀ y ∈ l x, p x y) := by
  simpa only [not_exists, not_and, not_not] using
    (Tests.existsMem (p := fun a b => ¬ p a b) hl hp.neg).neg

private theorem Tests.eq (hf : Reads f) (hg : Reads g) : Tests (fun x => f x = g x) := by
  obtain ⟨_, hu, h⟩ := hf.nat
  obtain ⟨_, hv, k⟩ := hg.nat
  exact ⟨_, polyNatEq hu hv, fun s a hs => by rw [decide_eq_true_eq, h s a hs, k s a hs]⟩

private theorem Tests.lt (hf : Reads f) (hg : Reads g) : Tests (fun x => f x < g x) := by
  obtain ⟨_, hu, h⟩ := hf.nat
  obtain ⟨_, hv, k⟩ := hg.nat
  exact ⟨_, polyNatLt hu hv, fun s a hs => by rw [decide_eq_true_eq, h s a hs, k s a hs]⟩

private theorem Tests.le (hf : Reads f) (hg : Reads g) : Tests (fun x => f x ≤ g x) := by
  simpa only [not_lt] using (Tests.lt hg hf).neg

private theorem Tests.len {l : A → List B} (hl : Reads l) (hf : Reads f) :
    Tests (fun x => (l x).length = f x) := by
  obtain ⟨_, hu, h⟩ := hl
  obtain ⟨_, hv, k⟩ := hf.nat
  exact ⟨_, polyFrameCountEq hv hu, fun s a hs => by
    rw [frameCountEq_decode (h s a hs), decide_eq_true_eq, k s a hs]⟩

open Cslib.Complexity Karp FramedCNF in
/-- Test binary addition with the two selected summands of a subset-sum instance. -/
private theorem Tests.add (hf : Reads f) (hg : Reads g) (ht : Reads t) :
    Tests (fun x => f x + g x = t x) := by
  obtain ⟨u, hu, h⟩ := hf.nat
  obtain ⟨v, hv, k⟩ := hg.nat
  obtain ⟨w, hw, m⟩ := ht.nat
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have he := polyPack (hw.comp hn) (polyPack (hu.comp hn) ((hv.comp hn).comp polyDelimit))
  refine ⟨_, (polyPair he (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro s a hs
  have heq : delimit (normalizeNat (w s)) ++
      (delimit (normalizeNat (u s)) ++ delimit (normalizeNat (v s))) =
      encodeSS [f a, g a] (t a) := by
    simp [encodeSS, normalizeNat_eq_encode_decode, h s a hs, k s a hs, m s a hs]
  simp only [Function.comp_apply, heq, SSVerify.ssCheck_encode]
  simp [SSVerify.pick]

private theorem Reads.lift {u : A → D} (hu : Reads u) : Reads (fun q : A × B => u q.1) := by
  obtain ⟨_, hv, h⟩ := hu
  exact ⟨_, polyFirstFrame.comp hv, fun _ _ hs => h _ _ (decode_pair_fields hs).1⟩

private theorem Tests.mem {l : A → List ℕ} (hf : Reads f) (hl : Reads l) :
    Tests (fun a => f a ∈ l a) := by
  simpa using (Tests.existsMem (p := fun a b => b = f a) hl (Tests.eq readsSelf.right hf.lift))

private theorem Tests.arc {l : A → List (ℕ × ℕ)} (hf : Reads f) (hg : Reads g) (hl : Reads l) :
    Tests (fun a => (f a, g a) ∈ l a) := by
  simpa [← Prod.mk.injEq] using (Tests.existsMem (p := fun a b => b.1 = f a ∧ b.2 = g a) hl
    ((Tests.eq readsSelf.right.left hf.lift).both (Tests.eq readsSelf.right.right hg.lift)))

end Tests

/-! ### Certificate and local constraints -/

private abbrev Input := MultipurposeParallelTwoMachinesChainsMakespanInstance

/-- Machine, start, finish, inclusive prefix sum and reachable jobs. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × List ℕ

/-- The number of jobs, their indices and a table of rows indexed by job. -/
private abbrev Cert := ℕ × List ℕ × List Row

private def row (c : Cert) (j : ℕ) : Row := c.2.2.getD j (0, 0, 0, 0, [])
private def mach (c : Cert) (j : ℕ) := (row c j).1
private def start (c : Cert) (j : ℕ) := (row c j).2.1
private def finish (c : Cert) (j : ℕ) := (row c j).2.2.1
private def total (c : Cert) (j : ℕ) := (row c j).2.2.2.1
private def reaches (c : Cert) (j k : ℕ) := k ∈ (row c j).2.2.2.2
private def op (i : Input) (j : ℕ) := (i.1.2.1.getD j []).getD 0 (0, [])

private def indices (n : ℕ) (l : List ℕ) : Prop :=
  (n = 0 ∨ ∃ j ∈ l, j + 1 = n) ∧ (∀ j ∈ l, j < n ∧ (j = 0 ∨ ∃ k ∈ l, k + 1 = j))

private def shape (i : Input) (c : Cert) : Prop :=
  i.1.1 = 2 ∧ i.1.2.1.length = c.1 ∧ indices c.1 c.2.1 ∧
    (∀ job ∈ i.1.2.1, job.length = 1 ∧ ∀ o ∈ job, 0 < o.1 ∧ ∀ m ∈ o.2, 1 ≤ m ∧ m ≤ i.1.1) ∧
    ∀ e ∈ i.2, e.1 < c.1 ∧ e.2 < c.1

private def schedule (i : Input) (c : Cert) : Prop :=
  ∀ j ∈ c.2.1, mach c j ∈ (op i j).2 ∧ start c j + (op i j).1 = finish c j ∧
    total c j ≤ i.1.2.2 ∧ (j = 0 → total c j = finish c j) ∧
    ∀ k ∈ c.2.1, (k + 1 = j → total c k + finish c j = total c j) ∧
      ((j, k) ∈ i.2 → finish c j ≤ start c k) ∧
      (¬ j = k → mach c j = mach c k → finish c j ≤ start c k ∨ finish c k ≤ start c j)

private def closure (i : Input) (c : Cert) : Prop :=
  ∀ j ∈ c.2.1, ∀ k ∈ c.2.1, reaches c j k ↔
    (j, k) ∈ i.2 ∨ ∃ b ∈ c.2.1, reaches c j b ∧ (b, k) ∈ i.2

private def cover (c : Cert) (j k : ℕ) : Prop :=
  reaches c j k ∧ ∀ b ∈ c.2.1, ¬ (reaches c j b ∧ reaches c b k)

private def chains (c : Cert) : Prop :=
  ∀ j ∈ c.2.1, ∀ a ∈ c.2.1, ∀ b ∈ c.2.1,
    (cover c j a → cover c j b → a = b) ∧ (cover c a j → cover c b j → a = b)

private def accepts (i : Input) (c : Cert) : Prop :=
  shape i c ∧ schedule i c ∧ closure i c ∧ chains c

private theorem testsIndices {A : Type} [BitstringEncoding A] {n : A → ℕ} {l : A → List ℕ}
    (hn : Reads n) (hl : Reads l) : Tests (fun a => indices (n a) (l a)) := by
  unfold indices
  apply Tests.both
  · apply Tests.either (Tests.eq hn (readsConst 0))
    apply Tests.existsMem hl
    exact Tests.add readsSelf.right (readsConst 1) hn.lift
  · apply Tests.forallMem hl
    apply Tests.both (Tests.lt readsSelf.right hn.lift)
    apply Tests.either (Tests.eq readsSelf.right (readsConst 0))
    apply Tests.existsMem hl.lift
    exact Tests.add readsSelf.right (readsConst 1) readsSelf.left.right

private theorem testsShape : Tests (fun p : Input × Cert => shape p.1 p.2) := by
  unfold shape
  apply Tests.both (Tests.eq readsSelf.left.left.left (readsConst 2))
  apply Tests.both (Tests.len readsSelf.left.left.right.left readsSelf.right.left)
  apply Tests.both (testsIndices readsSelf.right.left readsSelf.right.right.left)
  apply Tests.both
  · apply Tests.forallMem readsSelf.left.left.right.left
    apply Tests.both (Tests.len readsSelf.right (readsConst 1))
    apply Tests.forallMem readsSelf.right
    apply Tests.both (Tests.lt (readsConst 0) readsSelf.right.left)
    apply Tests.forallMem readsSelf.right.right
    exact (Tests.le (readsConst 1) readsSelf.right).both
      (Tests.le readsSelf.right readsSelf.left.left.left.left.left.left)
  · apply Tests.forallMem readsSelf.left.right
    exact (Tests.lt readsSelf.right.left readsSelf.left.right.left).both
      (Tests.lt readsSelf.right.right readsSelf.left.right.left)

private theorem readsRow {A : Type} [BitstringEncoding A] {c : A → Cert} {j : A → ℕ}
    (hc : Reads c) (hj : Reads j) : Reads (fun a => row (c a) (j a)) :=
  hc.right.right.lookup hj (0, 0, 0, 0, [])

private theorem testsSchedule : Tests (fun p : Input × Cert => schedule p.1 p.2) := by
  unfold schedule mach start finish total op
  apply Tests.forallMem readsSelf.right.right.left
  have r := readsRow (A := (Input × Cert) × ℕ) readsSelf.left.right readsSelf.right
  have o := ((readsSelf (A := (Input × Cert) × ℕ)).left.left.left.right.left.lookup
    readsSelf.right []).lookup (readsConst 0) (0, [])
  apply Tests.both (Tests.mem r.left o.right)
  apply Tests.both (Tests.add r.right.left o.left r.right.right.left)
  apply Tests.both (Tests.le r.right.right.right.left readsSelf.left.left.left.right.right)
  apply Tests.both ((Tests.eq readsSelf.right (readsConst 0)).impl
    (Tests.eq r.right.right.right.left r.right.right.left))
  apply Tests.forallMem readsSelf.left.right.right.left
  have t := readsRow (A := ((Input × Cert) × ℕ) × ℕ) readsSelf.left.left.right readsSelf.right
  apply Tests.both ((Tests.add readsSelf.right (readsConst 1) readsSelf.left.right).impl
    (Tests.add t.right.right.right.left r.right.right.left.lift r.right.right.right.left.lift))
  apply Tests.both ((Tests.arc readsSelf.left.right readsSelf.right
    readsSelf.left.left.left.right).impl (Tests.le r.right.right.left.lift t.right.left))
  exact (Tests.eq readsSelf.left.right readsSelf.right).neg.impl <|
    (Tests.eq r.left.lift t.left).impl <| (Tests.le r.right.right.left.lift t.right.left).either
      (Tests.le t.right.right.left r.right.left.lift)

private theorem testsReach {A : Type} [BitstringEncoding A] {c : A → Cert} {j k : A → ℕ}
    (hc : Reads c) (hj : Reads j) (hk : Reads k) : Tests (fun a => reaches (c a) (j a) (k a)) :=
  Tests.mem hk (readsRow hc hj).right.right.right.right

private theorem testsClosure : Tests (fun p : Input × Cert => closure p.1 p.2) := by
  unfold closure
  apply Tests.forallMem readsSelf.right.right.left
  apply Tests.forallMem readsSelf.left.right.right.left
  apply Tests.iff (testsReach readsSelf.left.left.right readsSelf.left.right readsSelf.right)
  apply Tests.either (Tests.arc readsSelf.left.right readsSelf.right readsSelf.left.left.left.right)
  apply Tests.existsMem readsSelf.left.left.right.right.left
  exact (testsReach readsSelf.left.left.left.right readsSelf.left.left.right readsSelf.right).both
    (Tests.arc readsSelf.right readsSelf.left.right readsSelf.left.left.left.left.right)

private theorem testsCover {A : Type} [BitstringEncoding A] {c : A → Cert} {j k : A → ℕ}
    (hc : Reads c) (hj : Reads j) (hk : Reads k) : Tests (fun a => cover (c a) (j a) (k a)) := by
  unfold cover
  apply Tests.both (testsReach hc hj hk)
  apply Tests.forallMem hc.right.left
  exact ((testsReach hc.lift hj.lift readsSelf.right).both
    (testsReach hc.lift readsSelf.right hk.lift)).neg

private theorem testsChains : Tests (fun p : Input × Cert => chains p.2) := by
  unfold chains
  apply Tests.forallMem readsSelf.right.right.left
  apply Tests.forallMem readsSelf.left.right.right.left
  apply Tests.forallMem readsSelf.left.left.right.right.left
  have h := readsSelf (A := (((Input × Cert) × ℕ) × ℕ) × ℕ)
  have hc := h.left.left.left.right
  have hj := h.left.left.right
  have ha := h.left.right
  have hb := h.right
  exact ((testsCover hc hj ha).impl ((testsCover hc hj hb).impl (Tests.eq ha hb))).both
    ((testsCover hc ha hj).impl ((testsCover hc hb hj).impl (Tests.eq ha hb)))

/-- Both strings must decode; a failure on either side rejects before the local constraints
can witness a yes-instance. -/
private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accepts i c := by
  obtain ⟨f, hf, h⟩ := testsShape.both (testsSchedule.both (testsClosure.both testsChains))
  let v (q : Bits × Bits) := (bitDecode (α := Input) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && f (delimit q.1 ++ q.2)
  refine ⟨v, ?_, ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hi : PolyDecodable Input := by
      repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
    have hc : PolyDecodable Cert := by
      repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
    refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hf)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, v]
  · intro x w
    cases hx : bitDecode (α := Input) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c => simp [v, hx, hw, h _ _ (pairDecoded hx hw), accepts]

/-! ### Job indices, reachability and chains -/

private abbrev Job (i : Input) := Fin i.1.2.1.length
private def domain (i : Input) (c : Cert) := ∀ j, j ∈ c.2.1 ↔ j < i.1.2.1.length

variable {i : Input} {c : Cert}

private theorem shape.domain (h : shape i c) : domain i c := by
  obtain ⟨-, hn, ⟨last, prev⟩, -⟩ := h
  intro j
  rw [hn]
  refine ⟨fun hj => (prev j hj).1, fun hj => ?_⟩
  rcases last with he | ⟨m, hm, he⟩
  · omega
  have hjm : j ≤ m := by omega
  exact Nat.decreasingInduction (motive := fun k _ => k ∈ c.2.1) (fun k _ ih => by
    rcases (prev (k + 1) ih).2 with h0 | ⟨a, ha, h⟩
    · omega
    exact Nat.succ.inj h ▸ ha) hm hjm

private theorem domain.all {p : ℕ → Prop} (h : domain i c) :
    (∀ j ∈ c.2.1, p j) ↔ ∀ j : Job i, p j :=
  ⟨fun a j => a j ((h j).2 j.isLt), fun a j hj => a ⟨j, (h j).1 hj⟩⟩

private theorem domain.ex {p : ℕ → Prop} (h : domain i c) :
    (∃ j ∈ c.2.1, p j) ↔ ∃ j : Job i, p j := by
  constructor
  · rintro ⟨j, hj, hp⟩
    exact ⟨⟨j, (h j).1 hj⟩, hp⟩
  · rintro ⟨j, hp⟩
    exact ⟨j, (h j).2 j.isLt, hp⟩

private abbrev path (i : Input) : Job i → Job i → Prop := Relation.TransGen (Prec i.2)

private theorem closure_iff (hd : domain i c) : closure i c ↔
    ∀ j k : Job i, reaches c j k ↔ Prec i.2 j k ∨ ∃ b : Job i, reaches c j b ∧ Prec i.2 b k := by
  simp only [closure, hd.all, hd.ex, Prec]

private theorem closure_of_path (hd : domain i c)
    (hr : ∀ j k : Job i, reaches c j k ↔ path i j k) : closure i c := by
  rw [closure_iff hd]
  intro j k
  simp only [hr]
  constructor
  · intro h
    cases h with
    | single e => exact .inl e
    | tail p e => exact .inr ⟨_, p, e⟩
  · rintro (e | ⟨_, p, e⟩)
    · exact .single e
    · exact .tail p e

/-- Recursing on the last arc decreases the start time, ruling out spurious paths even if the
certificate supplies arbitrary rows. -/
private theorem path_of_closure (hd : domain i c) (hc : closure i c)
    (lt : ∀ j k : Job i, Prec i.2 j k → start c j < start c k) (j k : Job i) :
    reaches c j k ↔ path i j k := by
  have recStep := (closure_iff hd).mp hc
  constructor
  · generalize he : start c k = t
    induction t using Nat.strong_induction_on generalizing k with
    | ind t ih =>
      intro h
      rcases (recStep j k).mp h with e | ⟨b, hb, e⟩
      · exact .single e
      · exact .tail (ih _ (he ▸ lt b k e) b rfl hb) e
  · intro h
    induction h with
    | single e => exact (recStep _ _).mpr (.inl e)
    | tail _ e ih => exact (recStep _ _).mpr (.inr ⟨_, ih, e⟩)

private theorem chains_iff (hd : domain i c)
    (hr : ∀ j k : Job i, reaches c j k ↔ path i j k) : chains c ↔ IsChains i := by
  have cov (j k : Job i) : cover c j k ↔ ImmediatePredecessor i.2 j k := by
    simp only [cover, hd.all, hr, path, ImmediatePredecessor]
  simp only [chains, hd.all, cov, IsChains, ← Fin.ext_iff, forall_and]

/-! ### Relating rows to the unique operations -/

private def singleOp (i : Input) := ∀ job ∈ i.1.2.1, job.length = 1

private def jobsEquiv (h : singleOp i) : Job i ≃ Operation i.1 where
  toFun j := ⟨j, ⟨0, by rw [h _ (List.get_mem _ j)]; exact Nat.zero_lt_one⟩⟩
  invFun t := t.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, k⟩
    have hk := h _ (List.get_mem _ j)
    have he : k.val = 0 := by omega
    exact congrArg (Sigma.mk j) (Fin.ext he.symm)

private theorem op_get (h : singleOp i) (j : Job i) :
    op i j = (i.1.2.1.get j).get ((jobsEquiv h j).2) := by
  unfold op
  rw [List.getD_eq_getElem _ _ j.isLt]
  exact List.getD_eq_getElem _ _ (jobsEquiv h j).2.isLt

private theorem op_eq (h : singleOp i) (t : Operation i.1) :
    op i t.1 = (opLength i.1 t, eligible i.1 t) := by
  obtain ⟨j, rfl⟩ := (jobsEquiv h).surjective t
  exact op_get h j

private theorem sum_jobs (h : singleOp i) (f : Operation i.1 → ℕ) (g : ℕ → ℕ)
    (he : ∀ j : Job i, f (jobsEquiv h j) = g j) :
    ∑ t, f t = ∑ j ∈ Finset.range i.1.2.1.length, g j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (jobsEquiv h) _ _ fun j => (he j).symm).symm

private theorem schedule_sum (hd : domain i c) (hs : schedule i c) :
    ∑ j ∈ Finset.range i.1.2.1.length, finish c j ≤ i.1.2.2 := by
  have eq (j : ℕ) (hj : j < i.1.2.1.length) :
      ∑ k ∈ Finset.range (j + 1), finish c k = total c j := by
    induction j with
    | zero => simpa using ((hs 0 ((hd 0).2 hj)).2.2.2.1 rfl).symm
    | succ j ih =>
      have hj' : j < i.1.2.1.length := by omega
      rw [Finset.sum_range_succ, ih hj']
      exact ((hs _ ((hd _).2 hj)).2.2.2.2 j ((hd j).2 hj')).1 rfl
  generalize hn : i.1.2.1.length = n
  cases n with
  | zero => simp
  | succ j =>
    have hj : j < i.1.2.1.length := by omega
    rw [eq j hj]
    exact (hs _ ((hd _).2 hj)).2.2.1

private theorem sound (h : accepts i c) :
    WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i := by
  obtain ⟨hw, hs, hc, hch⟩ := h
  have hd := hw.domain
  obtain ⟨hm, hn, -, hjobs, harcs⟩ := hw
  have one : singleOp i := fun job hj => (hjobs job hj).1
  have entry (j : Job i) := hs j ((hd j).2 j.isLt)
  have pair (j k : Job i) := (entry j).2.2.2.2 k ((hd k).2 k.isLt)
  have pos (j : Job i) : 0 < (op i j).1 := by
    rw [op_get one j]
    exact ((hjobs _ (List.get_mem _ j)).2 _ (List.get_mem _ _)).1
  have lt (j k : Job i) (e : Prec i.2 j k) : start c j < start c k := by
    have h₁ := pos j
    have h₂ := (entry j).2.1
    have h₃ := (pair j k).2.1 e
    omega
  have inc {j k : Job i} (p : path i j k) : start c j < start c k := by
    induction p with
    | single e => exact lt _ _ e
    | tail _ e ih => exact ih.trans (lt _ _ e)
  have eq (t : Operation i.1) : start c t.1 + opLength i.1 t = finish c t.1 := by
    have he := (entry t.1).2.1
    rw [op_eq one t] at he
    exact he
  refine ⟨⟨⟨hm, ?_, ?_, ?_⟩, ?_, ⟨?_, fun _ p => (lt_irrefl _ (inc p))⟩,
    (chains_iff hd (path_of_closure hd hc lt)).mp hch⟩,
    fun t => mach c t.1, fun t => start c t.1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro job hj he
    simpa [he] using one job hj
  · intro job hj o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    have ha := (entry j).1
    rw [op_eq one ⟨j, k⟩] at ha
    exact List.ne_nil_of_mem ha
  · exact fun job hj o ho => ((hjobs job hj).2 o ho).2
  · exact fun job hj => ⟨one job hj, fun o ho => ((hjobs job hj).2 o ho).1⟩
  · rw [hn]
    exact harcs
  · intro t
    have ha := (entry t.1).1
    rw [op_eq one t] at ha
    exact ha
  · intro t u hne he _ _
    have hu : ¬ t.1.val = u.1.val := fun hh => hne ((jobsEquiv one).symm.injective (Fin.ext hh))
    rw [eq, eq]
    exact (pair t.1 u.1).2.2 hu he
  · intro j k k' hnext
    have hk := one _ (List.get_mem _ j)
    omega
  · intro t u e
    rw [eq]
    exact (pair t.1 u.1).2.1 e
  · rw [sum_jobs one _ (finish c) (fun j => eq (jobsEquiv one j))]
    exact schedule_sum hd hs

/-! ### Constructing a short certificate -/

private theorem range_indices (n : ℕ) : indices n (List.range n) := by
  simp only [indices, List.mem_range]
  constructor
  · cases n with
    | zero => exact .inl rfl
    | succ m => exact .inr ⟨m, by omega, rfl⟩
  · intro j hj
    refine ⟨hj, ?_⟩
    cases j with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨k, by omega, rfl⟩

/-- Bounds needed only for a witness constructed from a schedule. -/
private def small (i : Input) (c : Cert) : Prop :=
  c.1 = i.1.2.1.length ∧ c.2.1 = List.range c.1 ∧ c.2.2.length = c.1 ∧
    ∀ r ∈ c.2.2, r.1 ≤ 2 ∧ r.2.1 ≤ i.1.2.2 ∧ r.2.2.1 ≤ i.1.2.2 ∧
      r.2.2.2.1 ≤ i.1.2.2 ∧ r.2.2.2.2.length ≤ c.1 ∧ ∀ j ∈ r.2.2.2.2, j < c.1

private theorem complete (hw : WellFormed i)
    (hf : MultipurposeParallelPrecedenceTotalCompletionFeasible i) :
    ∃ c, accepts i c ∧ small i c := by
  classical
  obtain ⟨⟨hm, -, -, hmach⟩, hjobs, ⟨harcs, -⟩, hch⟩ := hw
  obtain ⟨a, σ, ⟨ha, sep, -⟩, prec, bound⟩ := hf
  have one : singleOp i := fun job hj => (hjobs job hj).1
  let e := jobsEquiv one
  let n := i.1.2.1.length
  let endAt (j : ℕ) := if h : j < n then σ (e ⟨j, h⟩) + opLength i.1 (e ⟨j, h⟩) else 0
  have he (j : Job i) : endAt j = σ (e j) + opLength i.1 (e j) := by
    simp [endAt, n]
  let running (j : ℕ) := ∑ k ∈ Finset.range (j + 1), endAt k
  have hsum : ∑ k ∈ Finset.range n, endAt k ≤ i.1.2.2 := by
    rw [← sum_jobs one (fun t => σ t + opLength i.1 t) endAt (fun j => (he j).symm)]
    exact bound
  have hrun (j : Job i) : running j ≤ i.1.2.2 :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)) hsum
  let succs (j : Job i) := ((List.finRange n).filter fun k => decide (path i j k)).map Fin.val
  let rows (j : Job i) : Row := (a (e j), σ (e j), endAt j, running j, succs j)
  let w : Cert := (n, List.range n, List.ofFn rows)
  have hd : domain i w := fun _ => List.mem_range
  have hr (j : Job i) : row w j = rows j := by
    have hj : j.val < (List.ofFn rows).length := by simp
    unfold row
    rw [show w.2.2 = List.ofFn rows from rfl, List.getD_eq_getElem _ _ hj, List.getElem_ofFn]
  have hrch (j k : Job i) : reaches w j k ↔ path i j k := by
    unfold reaches
    rw [hr]
    change k.val ∈ succs j ↔ _
    simp [succs, List.mem_finRange, ← Fin.ext_iff]
  have hop (j : Job i) : op i j = (opLength i.1 (e j), eligible i.1 (e j)) := op_eq one (e j)
  have pos (j : Job i) : 0 < opLength i.1 (e j) :=
    (hjobs _ (List.get_mem _ j)).2 _ (List.get_mem _ (e j).2)
  refine ⟨w, ⟨⟨hm, rfl, range_indices n, ?_, harcs⟩, ?_, closure_of_path hd hrch,
    (chains_iff hd hrch).mpr hch⟩, ?_⟩
  · exact fun job hj => ⟨one job hj, fun o ho => ⟨(hjobs job hj).2 o ho, hmach job hj o ho⟩⟩
  · simp only [schedule, hd.all, mach, start, finish, total, hr, rows, hop]
    intro j
    refine ⟨ha (e j), (he j).symm, hrun j, ?_, ?_⟩
    · intro hj
      simp [running, hj]
    · intro k
      refine ⟨?_, ?_, ?_⟩
      · intro hkj
        unfold running
        rw [Finset.sum_range_succ endAt j.val, hkj]
      · rw [he]
        exact prec (e j) (e k)
      · intro hne hsame
        rw [he, he]
        exact sep (e j) (e k) (fun h => hne (congrArg Fin.val (e.injective h))) hsame
          (pos j) (pos k)
  · refine ⟨rfl, rfl, List.length_ofFn, ?_⟩
    intro r hr'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr'
    have hval : endAt j ≤ running j := by
      rw [show running j = _ from Finset.sum_range_succ endAt j.val]
      exact Nat.le_add_left _ _
    have hend := hval.trans (hrun j)
    have hm' := (hmach _ (List.get_mem _ j) _ (List.get_mem _ (e j).2) _ (ha (e j))).2
    rw [hm] at hm'
    refine ⟨hm', ?_, hend, hrun j, ?_, ?_⟩
    · rw [he] at hend
      exact (Nat.le_add_right _ _).trans hend
    · change (succs j).length ≤ n
      unfold succs
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · intro k hk
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hk
      exact b.isLt

private theorem input_bounds {x : Bits} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
  obtain ⟨u, v, rfl, -, hv⟩ := decoded_pair_parts hp
  obtain ⟨jobs, k, rfl, hj, hk⟩ := decoded_pair_parts hv
  have hn : i.1.2.1.length ≤ jobs.length := decoded_list_length_le hj
  have hK := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    show decodeNat k = i.1.2.2 from Option.some.inj hk] at hK
  simp only [List.length_append, length_delimit]
  omega

private theorem rows_length (rs : List Row) (b : ℕ) (h : ∀ r ∈ rs, (bitEncode r).length ≤ b) :
    (bitEncode rs).length ≤ rs.length * (2 * b + 1) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul rs.length]
    have ht := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hh := h r List.mem_cons_self
    omega

private theorem short {x : Bits} (hx : bitDecode x = some i) (hs : small i c) :
    (bitEncode c).length ≤ 41 * (x.length + 2) ^ 3 := by
  let u := x.length + 2
  obtain ⟨hn, hK⟩ := input_bounds hx
  obtain ⟨hc, hl, hr, hrows⟩ := hs
  have hnu : c.1 ≤ u := by omega
  have hsize : c.1.size ≤ u := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hnu
  have hlist := bounded_nat_list_encode_length_le c.2.1 u (by rw [hl, List.length_range]; exact hnu)
    (fun j hj => (List.mem_range.mp (hl ▸ hj)).trans_le hnu)
  have hrow (r : Row) (h : r ∈ c.2.2) : (bitEncode r).length ≤ 8 * u + 4 + u * (2 * u + 1) := by
    obtain ⟨hm, ha, hb, hd, ht, hv⟩ := hrows r h
    have hml := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := r.1))).trans hm
    have hal := (Nat.size_le_size ha).trans hK
    have hbl := (Nat.size_le_size hb).trans hK
    have hdl := (Nat.size_le_size hd).trans hK
    have htl := bounded_nat_list_encode_length_le r.2.2.2.2 u (ht.trans hnu)
      fun j hj => (hv j hj).trans_le hnu
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ (delimit (bitEncode r.2.2.2.1) ++
        bitEncode r.2.2.2.2)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hrlen := (rows_length _ _ hrow).trans (Nat.mul_le_mul_right _ (hr.le.trans hnu))
  change (delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++ bitEncode c.2.2)).length ≤
    41 * u ^ 3
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hu : 1 ≤ u := by omega
  have hu₂ := Nat.le_mul_of_pos_right u hu
  have hu₃ := Nat.le_mul_of_pos_right (u * u) hu
  nlinarith

/-- **`PMPM2|chains|ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesChainsTotalCompletion_mem_NP :
    multipurposeParallelTwoMachinesChainsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 41 * (Polynomial.X + Polynomial.C 2) ^ 3, v, hv, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := Input) x with
    | none => simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, hx] at h
    | some i =>
      simp only [multipurposeParallelTwoMachinesChainsTotalCompletionDec, hx,
        decide_eq_true_eq] at h
      obtain ⟨c, hc, hs⟩ := complete h.1 h.2
      exact ⟨bitEncode c, by simpa using short hx hs,
        (spec _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hx, -, hc⟩ := (spec x w).mp hw
    simpa only [multipurposeParallelTwoMachinesChainsTotalCompletionDec, hx, decide_eq_true_eq]
      using sound hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
