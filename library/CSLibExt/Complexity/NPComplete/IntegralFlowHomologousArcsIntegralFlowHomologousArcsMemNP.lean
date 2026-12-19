/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP

`integralFlowHomologousArcs_mem_NP` uses one flow record per arc and certificates of the
incoming and outgoing sums at each incident vertex and the sink.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.Karp

private abbrev Bits := List Bool

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Tests (p : A → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → (r x = true ↔ p a)

private theorem input (A : Type) [BitstringEncoding A] : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.left {f : A → B × C} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x a ha => (decode_pair_fields (e x a ha)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x a ha => (decode_pair_fields (e x a ha)).2⟩

private theorem Tests.both {p q : A → Prop} (hp : Tests p) (hq : Tests q) :
    Tests fun a => p a ∧ q a := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, k, d⟩ := hq
  exact ⟨_, combine Bool.and h k, fun x a ha => by simp [e x a ha, d x a ha]⟩

private theorem Tests.neg {p : A → Prop} (hp : Tests p) : Tests fun a => ¬p a := by
  obtain ⟨_, h, e⟩ := hp
  exact ⟨_, polyNotB h, fun x a ha => by simp [← e x a ha]⟩

private theorem Tests.imp {p q : A → Prop} (hp : Tests p) (hq : Tests q) :
    Tests fun a => p a → q a := by
  simpa using (hp.both hq.neg).neg

private theorem zeroRead (A : Type) [BitstringEncoding A] : Reads fun _ : A => (0 : ℕ) :=
  ⟨_, polyConst [], fun _ _ _ => rfl⟩

private theorem Reads.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a < g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyNatLt h k, fun x a ha => by
    rw [decide_eq_true_eq, show decodeNat _ = f a from Option.some.inj (e x a ha),
      show decodeNat _ = g a from Option.some.inj (d x a ha)]⟩

private theorem Reads.eq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a = g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyNatEq h k, fun x a ha => by
    rw [decide_eq_true_eq, show decodeNat _ = f a from Option.some.inj (e x a ha),
      show decodeNat _ = g a from Option.some.inj (d x a ha)]⟩

-- Package just the arithmetic verifier, independently of the hardness reduction.
open Cslib.CookLevin Cslib.Complexity

private abbrev ssVerifyComp : Host.Comp where
  K := SSVerify.K
  Γ := fun _ => SatVerifier.Sym
  finΓ := fun _ => SatVerifier.Sym.instFintype
  L := SSVerify.Lab
  prog := SSVerify.prog
  ks := [.X, .W, .T, .A, .B, .P, .Q]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem isPolyTime_ssCheck :
    IsPolyTime fun q : List Bool × List Bool => SSVerify.ssCheck q.1 q.2 :=
  Host.isPolyTime_verifier (c := ssVerifyComp) (cX := SSVerify.K.X) (cW := SSVerify.K.W)
    (gX := SatVerifier.Sym.bit) (gW := SatVerifier.Sym.bit) (start := SSVerify.start)
    (yes := SSVerify.Lab.yes) (no := SSVerify.Lab.no) SSVerify.ssCheck
    (Polynomial.C 16 * (Polynomial.X + 1) ^ 3) (fun h => by cases h) (fun h => by cases h) rfl rfl
    fun x w => by
      obtain ⟨v', S', r⟩ := SSVerify.run x w false (Function.update (Function.update
        (fun _ => []) SSVerify.K.X (x.map SatVerifier.Sym.bit)) SSVerify.K.W
        (w.map SatVerifier.Sym.bit)) (by simp) (by simp) (fun k hX hW => by simp [hX, hW])
      exact ⟨v', S', r.mono (le_of_eq (by simp))⟩

private theorem Reads.addEq {f g j : A → ℕ} (hf : Reads f) (hg : Reads g) (hj : Reads j) :
    Tests fun a => f a + g a = j a := by
  obtain ⟨r, h, e⟩ := hf
  obtain ⟨s, k, d⟩ := hg
  obtain ⟨t, l, u⟩ := hj
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hp := polyPack (l.comp hn) (polyPack (h.comp hn) (polyPack (k.comp hn) (polyConst [])))
  refine ⟨_, (polyPair hp (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro x a ha
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode,
    show decodeNat (r x) = f a from Option.some.inj (e x a ha),
    show decodeNat (s x) = g a from Option.some.inj (d x a ha),
    show decodeNat (t x) = j a from Option.some.inj (u x a ha)]
  change SSVerify.ssCheck (encodeSS [f a, g a] (j a)) [true, true] = true ↔ _
  simp [SSVerify.ssCheck_encode, SSVerify.pick]

private theorem Reads.all {f : A → List B} (hf : Reads f) (p : A → B → Prop)
    (hp : Tests fun z : A × B => p z.1 z.2) : Tests fun a => ∀ b ∈ f a, p a b := by
  classical
  obtain ⟨r, h, e⟩ := hf
  obtain ⟨s, k, d⟩ := hp
  let P (x y : Bits) := s (delimit x ++ y)
  have hk : IsPolyTime fun x => P (firstFrame x) (afterFrame x) :=
    (polyPack polyFirstFrame polyAfterFrame).comp k
  refine ⟨_, polyAllF (P := P) hk (c := id) ?_ h, ?_⟩
  · exact ⟨Turing.idComputableInPolyTime bitEncode⟩
  intro x a ha
  rw [allF_decode (Q := fun b => decide (p a b)) (e x a ha)]
  · simp
  intro y b hb
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  apply d _ (a, b)
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (v, w) => match bitDecode (α := A) v, bitDecode (α := B) w with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [ha, hb]

private theorem Reads.any {f : A → List B} (hf : Reads f) (p : A → B → Prop)
    (hp : Tests fun z : A × B => p z.1 z.2) : Tests fun a => ∃ b ∈ f a, p a b := by
  classical
  simpa using (hf.all (fun a b => ¬p a b) hp.neg).neg


private theorem pairDecode {x y : Bits} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (v, w) => match bitDecode (α := A) v, bitDecode (α := B) w with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [hx, hy]

private def Aligned (p : B → C → Prop) (l : List B) (m : List C) :=
  l.length = m.length ∧ ∀ z ∈ l.zip m, p z.1 z.2

private theorem Reads.align {f : A → List B} {g : A → List C} (hf : Reads f) (hg : Reads g)
    (p : A → B → C → Prop) (hp : Tests fun z : A × B × C => p z.1 z.2.1 z.2.2) :
    Tests fun a => Aligned (p a) (f a) (g a) := by
  classical
  obtain ⟨r, h, e⟩ := hf
  obtain ⟨s, k, d⟩ := hg
  obtain ⟨t, l, u⟩ := hp
  let P (x y z : Bits) := t (delimit x ++ (delimit y ++ z))
  refine ⟨_, polyAll2 (P := P) (c := id)
    ((polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))).comp l)
    ⟨Turing.idComputableInPolyTime bitEncode⟩ h k, ?_⟩
  intro x a ha
  rw [all2_decode (Q := fun b c => decide (p a b c)) (e x a ha) (d x a ha)]
  · simp [Aligned]
  intro y z b c hb hc
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact u _ _ (pairDecode ha (pairDecode hb hc))

private theorem splitList {x : Bits} {a : A} {as : List A}
    (h : bitDecode x = some (a :: as)) :
    x ≠ [] ∧ bitDecode (firstFrame x) = some a ∧ bitDecode (afterFrame x) = some as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some (a :: as) at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he := blocks_decode_sound hb
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  cases hf with
  | @cons b _ bs _ ha hs =>
    rw [he, List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
    refine ⟨fun hh => ?_, ha, ?_⟩
    · have := congrArg List.length hh
      simp [length_delimit] at this
    · change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [undelimitBlocks_flatten_delimit]
      exact List.mapM_eq_some_iff_forall₂.mpr hs

private theorem nilDecode {x : Bits} (h : bitDecode x = some ([] : List A)) : x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some ([] : List A) at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he := blocks_decode_sound hb
  cases List.mapM_eq_some_iff_forall₂.mp hm
  exact he

private theorem Reads.head {f : A → List B} (hf : Reads f) (b : B) :
    Reads fun a => (f a).headD b := by
  obtain ⟨r, h, e⟩ := hf
  refine ⟨_, polyIte (h.comp polyIsEmpty) (polyConst (bitEncode b)) (h.comp polyFirstFrame), ?_⟩
  intro x a ha
  have he := e x a ha
  simp only [Function.comp_apply]
  cases hh : f a with
  | nil =>
    rw [hh] at he
    simp [nilDecode he]
  | cons c cs =>
    rw [hh] at he
    obtain ⟨hne, hc, -⟩ := splitList he
    simp [hne, hc]

-- A failed check leaves the input unchanged. Otherwise one frame is consumed.
private def scanStep (r : Bits → Bool) (x : Bits) :=
  if r x then afterFrame x else x

private def Tails (p : A → List A → Prop) : List A → Prop
  | [] => True
  | a :: l => p a l ∧ Tails p l

private theorem scan_correct {p : A → List A → Prop} {r : Bits → Bool}
    (hr : ∀ x (z : A × List A), bitDecode x = some z → (r x = true ↔ p z.1 z.2))
    {x : Bits} {l : List A} (hx : bitDecode x = some l) (n : ℕ) (hn : l.length ≤ n) :
    (scanStep r)^[n] x = [] ↔ Tails p l := by
  induction l generalizing x n with
  | nil =>
    rw [nilDecode hx, Function.iterate_fixed (show scanStep r [] = [] by simp [scanStep])]
    simp [Tails]
  | cons a l ih =>
    obtain ⟨hne, ha, hl⟩ := splitList hx
    have hp := hr x (a, l) (by
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp
        (show (undelimitBlocks x).bind (List.mapM bitDecode) = some (a :: l) from hx)
      have he := blocks_decode_sound hb
      cases List.mapM_eq_some_iff_forall₂.mp hm
      rw [he, List.map_cons, List.flatten_cons] at ha hl ⊢
      rw [firstFrame_delimit] at ha
      rw [afterFrame_delimit] at hl
      exact pairDecode ha hl)
    rw [Tails, ← hp]
    by_cases h : r x = true
    · cases n with
      | zero => simp at hn
      | succ n =>
        rw [Function.iterate_succ_apply, show scanStep r x = afterFrame x by simp [scanStep, h],
          ih hl n (by simpa using hn)]
        simp [h]
    · rw [Function.iterate_fixed (show scanStep r x = x by simp [scanStep, h])]
      simp [hne, h]

private theorem Reads.tails {f : A → List B} (hf : Reads f) (p : B → List B → Prop)
    (hp : Tests fun z : B × List B => p z.1 z.2) : Tests fun a => Tails p (f a) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨r, k, d⟩ := hp
  have hs : IsPolyTime (scanStep r) :=
    polyIte k polyAfterFrame (show IsPolyTime (id : Bits → Bits) from
      ⟨Turing.idComputableInPolyTime bitEncode⟩)
  have hi := hs.iterate 0 fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le x
    unfold scanStep
    split <;> omega
  refine ⟨_, (h.comp hi).comp polyIsEmpty, fun x a ha => ?_⟩
  simp only [Function.comp_apply, List.isEmpty_iff]
  apply scan_correct (p := p) d (e x a ha)
  rw [length_bitEncode_bits]
  have := decoded_list_length_le (e x a ha)
  omega


private abbrev Inst := IntegralFlowHomologousArcsInstance
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Trace := List (ℕ × ℕ)
private abbrev Account := ℕ × Trace × Trace
private abbrev Cert := List Row × List Account × ℕ

private def edge (a : Row) := (a.1, a.2.1)
private def total (l : Trace) := (l.headD (0, 0)).2
private def recurrence (z : ℕ × ℕ) (l : Trace) := z.1 + total l = z.2

private def Counts (rows : List Row) (v : ℕ) (side : Row → ℕ) (l : Trace) :=
  Tails recurrence l ∧ Aligned (fun a z => z.1 = if side a = v then a.2.2 else 0) rows l

private def Balanced (rows : List Row) (s t R k : ℕ) (b : Account) :=
  Counts rows b.1 (fun a => a.2.1) b.2.1 ∧ Counts rows b.1 Prod.fst b.2.2 ∧
  (b.1 ≠ s → b.1 ≠ t → total b.2.1 = total b.2.2) ∧
  (b.1 = t → R + total b.2.2 = k ∧ k ≤ total b.2.1)

private def Valid (i : Inst) (w : Cert) :=
  i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧ 0 < i.2.2.2.2.1 ∧
  Tails (fun a l => ∀ b ∈ l, edge a ≠ edge b) i.2.1 ∧
  (∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2) ∧
  Aligned (fun a b => edge a = edge b ∧ b.2.2 ≤ a.2.2) i.2.1 w.1 ∧
  (∀ h ∈ i.2.2.2.2.2, ∃ a ∈ w.1, ∃ b ∈ w.1,
    edge a = h.1 ∧ edge b = h.2 ∧ a.2.2 = b.2.2) ∧
  (∀ b ∈ w.2.1, Balanced w.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 w.2.2 b) ∧
  (∃ b ∈ w.2.1, b.1 = i.2.2.2.1) ∧
  ∀ a ∈ w.1, (∃ b ∈ w.2.1, b.1 = a.1) ∧ ∃ b ∈ w.2.1, b.1 = a.2.1

private theorem Reads.le {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a ≤ g a := by simpa using (hg.lt hf).neg

private theorem Reads.same {f g : A → ℕ × ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a = g a := by
  simpa only [Prod.ext_iff] using (hf.left.eq hg.left).both (hf.right.eq hg.right)

private theorem Reads.edgeOf {f : A → Row} (hf : Reads f) : Reads fun a => edge (f a) := by
  obtain ⟨_, h, e⟩ := hf.left
  obtain ⟨_, k, d⟩ := hf.right.left
  exact ⟨_, polyPack h k, fun x a ha => pairDecode (e x a ha) (d x a ha)⟩

private theorem Reads.sumOf {f : A → Trace} (hf : Reads f) : Reads fun a => total (f a) :=
  (hf.head (0, 0)).right

private theorem testCounts {f : A → List Row} {v : A → ℕ} {l : A → Trace}
    (hf : Reads f) (hv : Reads v) (hl : Reads l) (side : Row → ℕ)
    (hs : ∀ g : A × Row × ℕ × ℕ → Row, Reads g → Reads fun z => side (g z)) :
    Tests fun a => Counts (f a) (v a) side (l a) := by
  have z := input ((ℕ × ℕ) × Trace)
  refine (hl.tails recurrence (z.left.left.addEq z.right.sumOf z.left.right)).both ?_
  apply hf.align hl (fun a r u => u.1 = if side r = v a then r.2.2 else 0)
  have y := input (A × Row × ℕ × ℕ)
  obtain ⟨r, h, e⟩ := hv
  have hv' : Reads fun a : A × Row × ℕ × ℕ => v a.1 :=
    ⟨_, polyFirstFrame.comp h, fun x a ha => e _ _ (decode_pair_fields ha).1⟩
  have c := (hs _ y.right.left).eq hv'
  have b := y.right.right.left
  have aux (u x y r : ℕ) : (u = if x = y then r else 0) ↔
      ((x = y → u = r) ∧ (x ≠ y → u = 0)) := by by_cases h : x = y <;> simp [h]
  simpa only [aux] using
    (c.imp (b.eq y.right.left.right.right)).both (c.neg.imp (b.eq (zeroRead _)))

private theorem testBalanced :
    Tests fun z : (Inst × Cert) × Account =>
      Balanced z.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2.1 z.1.1.2.2.2.2.1 z.1.2.2.2 z.2 := by
  have y := input ((Inst × Cert) × Account)
  have rows := y.left.right.left
  have b := y.right
  have u := b.right.left.sumOf
  have v := b.right.right.sumOf
  have k := y.left.right.right.right
  have i := y.left.left.right.right
  have t := b.left.eq i.right.left
  exact (testCounts rows b.left b.right.left (fun a => a.2.1) (fun _ h => h.right.left)).both
    ((testCounts rows b.left b.right.right Prod.fst (fun _ h => h.left)).both
      (((b.left.eq i.left).neg.imp (t.neg.imp (u.eq v))).both
        (t.imp ((i.right.right.left.addEq v k).both (k.le u)))))

set_option maxHeartbeats 1000000 in
-- Elaborating all the projections of the nested verifier requires a larger budget.
private theorem testValid : Tests fun z : Inst × Cert => Valid z.1 z.2 := by
  have y := input (Inst × Cert)
  have i := y.left
  have d := i.right.right
  have w := y.right
  have x := input (Row × List Row)
  have q := input ((Row × List Row) × Row)
  have a := input ((Inst × Cert) × Row)
  have b := a.right
  have j := input ((Inst × Cert) × Row × Row)
  have h := input ((Inst × Cert) × ((ℕ × ℕ) × ℕ × ℕ))
  have m := input (((Inst × Cert) × ((ℕ × ℕ) × ℕ × ℕ)) × Row)
  have n := input ((((Inst × Cert) × ((ℕ × ℕ) × ℕ × ℕ)) × Row) × Row)
  have g := input ((Inst × Cert) × Account)
  have l := input (((Inst × Cert) × Row) × Account)
  unfold Valid
  refine (d.left.lt i.left).both ((d.right.left.lt i.left).both
    (((zeroRead _).lt d.right.right.left).both ((i.right.left.tails _ ?_).both
      ((i.right.left.all _ ?_).both ((i.right.left.align w.left _ ?_).both
        ((d.right.right.right.all _ ?_).both ((w.right.left.all _ testBalanced).both
          ((w.right.left.any _ ?_).both (w.left.all _ ?_)))))))))
  · exact x.right.all _ (q.left.left.edgeOf.same q.right.edgeOf).neg
  · exact (b.left.lt a.left.left.left).both ((b.right.left.lt a.left.left.left).both
      ((b.left.eq b.right.left).neg.both ((zeroRead _).lt b.right.right)))
  · exact (j.right.left.edgeOf.same j.right.right.edgeOf).both
      (j.right.right.right.right.le j.right.left.right.right)
  · exact h.left.right.left.any _ (m.left.left.right.left.any _
      ((n.left.right.edgeOf.same n.left.left.right.left).both
        ((n.right.edgeOf.same n.left.left.right.right).both
          (n.left.right.right.right.eq n.right.right.right))))
  · exact g.right.left.eq g.left.left.right.right.right.left
  · exact (a.left.right.right.left.any _ (l.right.left.eq l.left.right.left)).both
      (a.left.right.right.left.any _ (l.right.left.eq l.left.right.right.left))


private def amount (side : Row → ℕ) (v : ℕ) (a : Row) :=
  if side a = v then a.2.2 else 0

private def volume (side : Row → ℕ) (v : ℕ) (l : List Row) :=
  (l.map (amount side v)).sum

private def src (a : Row) := a.1
private def dst (a : Row) := a.2.1

private def value (l : List Row) (u v : ℕ) :=
  (l.map fun a => if edge a = (u, v) then a.2.2 else 0).sum

omit [BitstringEncoding B] [BitstringEncoding C] in
private theorem align_cons {p : B → C → Prop} {a : B} {b : C} {l : List B} {m : List C} :
    Aligned p (a :: l) (b :: m) ↔ p a b ∧ Aligned p l m := by
  simp [Aligned, and_left_comm]

private theorem counts_total {rows : List Row} {v : ℕ} {side : Row → ℕ} {l : Trace}
    (h : Counts rows v side l) : total l = volume side v rows := by
  induction rows generalizing l with
  | nil =>
    have hl : l = [] := List.length_eq_zero_iff.mp h.2.1.symm
    subst hl
    rfl
  | cons a rows ih =>
    cases l with
    | nil => simp [Counts, Aligned] at h
    | cons z l =>
      obtain ⟨⟨hz, hl⟩, he, hm⟩ := (show (recurrence z l ∧ Tails recurrence l) ∧ _ from
        ⟨h.1, align_cons.mp h.2⟩)
      change z.2 = amount side v a + volume side v rows
      rw [← show z.1 + total l = z.2 from hz, ih ⟨hl, hm⟩, he]
      rfl

private def traceOf (side : Row → ℕ) (v : ℕ) : List Row → Trace
  | [] => []
  | a :: l => (amount side v a, volume side v (a :: l)) :: traceOf side v l

private theorem counts_trace (side : Row → ℕ) (v : ℕ) (l : List Row) :
    Counts l v side (traceOf side v l) := by
  induction l with
  | nil => exact ⟨trivial, rfl, by simp⟩
  | cons a l ih =>
    rw [traceOf]
    refine ⟨⟨?_, ih.1⟩, align_cons.mpr ⟨rfl, ih.2⟩⟩
    change amount side v a + total (traceOf side v l) = volume side v (a :: l)
    rw [counts_total ih]
    rfl

private theorem distinct_iff (l : List Row) :
    Tails (fun a l => ∀ b ∈ l, edge a ≠ edge b) l ↔ (l.map edge).Nodup := by
  induction l with
  | nil => simp [Tails]
  | cons a l ih => rw [Tails, ih]; simp [eq_comm]

private theorem value_absent (l : List Row) (u v : ℕ) (h : (u, v) ∉ l.map edge) :
    value l u v = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change (if edge a = (u, v) then a.2.2 else 0) + value l u v = 0
    simp [Ne.symm h.1, ih h.2]

private theorem value_mem {l : List Row} (hd : (l.map edge).Nodup) {a : Row} (ha : a ∈ l) :
    value l a.1 a.2.1 = a.2.2 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    change (if edge b = edge a then b.2.2 else 0) + value l a.1 a.2.1 = _
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [value_absent l _ _ hd.1]
    · have hne : edge b ≠ edge a := fun he => hd.1 (he.symm ▸ List.mem_map_of_mem ha)
      simp [hne, ih hd.2 ha]

private theorem capacity_value (i : Inst) (h : (arcs i).Nodup) (u v : ℕ) :
    capacity i u v = value i.2.1 u v := by
  unfold capacity
  change (i.2.1.map edge).Nodup at h
  generalize i.2.1 = l at *
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    change _ = (if edge a = (u, v) then a.2.2 else 0) + value l u v
    by_cases he : edge a = (u, v)
    · have hz := value_absent l u v (he ▸ h.1)
      simp only [he, ↓reduceIte, hz, Nat.add_zero]
      simp [List.find?, (Prod.mk.inj he).1, (Prod.mk.inj he).2]
    · simp only [he, ↓reduceIte, Nat.zero_add, ← ih h.2]
      simp [List.find?, show ¬(a.1 = u ∧ a.2.1 = v) from fun hh => he (Prod.ext hh.1 hh.2)]

private theorem aligned_values {l m : List Row}
    (h : Aligned (fun a b => edge a = edge b ∧ b.2.2 ≤ a.2.2) l m) :
    l.map edge = m.map edge ∧ ∀ u v, value m u v ≤ value l u v := by
  induction l generalizing m with
  | nil =>
    have := h.1
    simp at this
    have : m = [] := List.length_eq_zero_iff.mp this.symm
    subst m
    exact ⟨rfl, fun _ _ => le_rfl⟩
  | cons a l ih =>
    cases m with
    | nil => simp [Aligned] at h
    | cons b m =>
      obtain ⟨⟨he, hb⟩, hm⟩ := align_cons.mp h
      obtain ⟨he', hi⟩ := ih hm
      refine ⟨by simp [he, he'], fun u v => ?_⟩
      unfold value
      simp only [List.map_cons, List.sum_cons, he]
      exact Nat.add_le_add (by split <;> first | exact hb | exact le_rfl) (hi u v)

private theorem sums {n : ℕ} {l : List Row}
    (hr : ∀ e ∈ l.map edge, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (v : Fin n) :
    (∑ u : Fin n, value l u v) = volume dst v l ∧
    (∑ u : Fin n, value l v u) = volume src v l := by
  induction l with
  | nil => simp [value, volume]
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hr
    obtain ⟨hi, ho⟩ := ih hr.2
    have h₁ (u : Fin n) : edge a = (u.val, v.val) ↔
        u = (⟨a.1, hr.1.1⟩ : Fin n) ∧ dst a = v.val := by
      simp [edge, dst, Fin.ext_iff, eq_comm]
    have h₂ (u : Fin n) : edge a = (v.val, u.val) ↔
        u = (⟨a.2.1, hr.1.2.1⟩ : Fin n) ∧ src a = v.val := by
      simp [edge, src, Fin.ext_iff, eq_comm, and_comm]
    unfold value volume at *
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, hi, ho, h₁, h₂,
      ite_and, amount]
    simp


private theorem sound {i : Inst} {w : Cert} (h : Valid i w) :
    WellFormed i ∧ IntegralFlowHomologousArcsFeasible i := by
  obtain ⟨hs, ht, hR, hd, ha, hal, hh, hb, ⟨bt, hbt, et⟩, hc⟩ := h
  have nd : (arcs i).Nodup := (distinct_iff _).mp hd
  obtain ⟨he, hle⟩ := aligned_values hal
  change arcs i = w.1.map edge at he
  have nw : (w.1.map edge).Nodup := he ▸ nd
  have hr : ∀ e ∈ arcs i, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := by
    intro e hem
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp hem
    exact ⟨(ha a ham).1, (ha a ham).2.1, (ha a ham).2.2.1⟩
  have hw := hr
  rw [he] at hw
  refine ⟨⟨⟨nd, hr⟩, fun a ham => (ha a ham).2.2.2, hs, ht, hR, ?_⟩,
    hs, ht, fun u v => value w.1 u v, ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ham, b, hbm, ea, eb, -⟩ := hh p hp
    rw [he, ← ea, ← eb]
    exact ⟨List.mem_map_of_mem ham, List.mem_map_of_mem hbm⟩
  · intro u v
    dsimp only
    rw [capacity_value i nd]
    exact Nat.cast_le.mpr (hle _ _)
  · intro v hvs hvt
    obtain ⟨hi, ho⟩ := sums hw v
    rw [← Nat.cast_sum, ← Nat.cast_sum, hi, ho]
    apply congrArg (Nat.cast : ℕ → ℝ)
    by_cases hv : ∃ b ∈ w.2.1, b.1 = v.val
    · obtain ⟨b, hbm, e⟩ := hv
      obtain ⟨h1, h2, h3, -⟩ := hb b hbm
      have eq := h3 (fun h => hvs (Fin.ext (e.symm.trans h)))
        (fun h => hvt (Fin.ext (e.symm.trans h)))
      rw [counts_total h1, counts_total h2, e] at eq
      exact eq
    · have hz (a : Row) (ham : a ∈ w.1) : a.1 ≠ v.val ∧ a.2.1 ≠ v.val := by
        obtain ⟨⟨b, hbm, eb⟩, c, hcm, ec⟩ := hc a ham
        exact ⟨fun h => hv ⟨b, hbm, eb.trans h⟩, fun h => hv ⟨c, hcm, ec.trans h⟩⟩
      unfold volume
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ham
      simp [amount, src, dst, (hz a ham).1, (hz a ham).2]
  · intro p hp u v u' v' huv huv'
    obtain ⟨a, ham, b, hbm, ea, eb, ef⟩ := hh p hp
    obtain ⟨eu, ev⟩ := Prod.mk.inj (huv.trans ea.symm)
    obtain ⟨eu', ev'⟩ := Prod.mk.inj (huv'.trans eb.symm)
    dsimp only
    rw [eu, ev, eu', ev', value_mem nw ham, value_mem nw hbm, ef]
  · obtain ⟨hi, ho⟩ := sums hw (⟨_, ht⟩ : Fin i.1)
    obtain ⟨h1, h2, -, h3⟩ := hb bt hbt
    have hk := (h3 et).1.le.trans (h3 et).2
    rw [counts_total h1, counts_total h2, et] at hk
    rw [le_sub_iff_add_le, ← Nat.cast_sum, ← Nat.cast_sum, hi, ho, ← Nat.cast_add]
    exact Nat.cast_le.mpr hk


private def book (l : List Row) (v : ℕ) : Account :=
  (v, traceOf dst v l, traceOf src v l)

private def certificate (i : Inst) (l : List Row) : Cert :=
  (l, (i.2.2.2.1 :: (l.map src ++ l.map dst)).map (book l),
    i.2.2.2.2.1 + volume src i.2.2.2.1 l)

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : IntegralFlowHomologousArcsFeasible i) :
    ∃ l, Valid i (certificate i l) ∧
      Aligned (fun a b => edge a = edge b ∧ b.2.2 ≤ a.2.2) i.2.1 l := by
  obtain ⟨⟨nd, hr⟩, hp, hs, ht, hR, hh⟩ := hw
  obtain ⟨_, _, f, ⟨-, hcap, hcons⟩, heq, hnet⟩ := hf
  let g (u v : ℕ) := if hu : u < i.1 then if hv : v < i.1 then f ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
  have gf (u v : Fin i.1) : g u v = f u v := by simp [g]
  have gc (u v : ℕ) : g u v ≤ capacity i u v := by
    unfold g
    split
    · split
      · exact Nat.cast_le (α := ℝ) |>.mp (hcap _ _)
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  let fill (a : Row) : Row := (a.1, a.2.1, g a.1 a.2.1)
  let l := i.2.1.map fill
  have em : l.map edge = arcs i := by simp [l, fill, edge, arcs, Function.comp_def]
  have nl : (l.map edge).Nodup := em.symm ▸ nd
  have hv (u v : ℕ) : value l u v = g u v := by
    by_cases h : (u, v) ∈ arcs i
    · obtain ⟨a, ha, e⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact value_mem nl (List.mem_map_of_mem ha (f := fill))
    · have hz := gc u v
      rw [capacity_value _ nd, value_absent _ _ _ h] at hz
      rw [value_absent _ _ _ (by rw [em]; exact h)]
      exact (Nat.eq_zero_of_le_zero hz).symm
  have hal : Aligned (fun a b => edge a = edge b ∧ b.2.2 ≤ a.2.2) i.2.1 l := by
    refine ⟨by simp [l], ?_⟩
    intro z hz
    have ha := (List.of_mem_zip hz).1
    have ez : z.2 = fill z.1 := by
      unfold l at hz
      generalize i.2.1 = as at hz
      clear ha
      induction as with
      | nil => simp at hz
      | cons a as ih =>
        rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · rfl
        · exact ih hz
    rw [ez]
    have hc := gc z.1.1 z.1.2.1
    rw [capacity_value _ nd, value_mem nd ha] at hc
    exact ⟨rfl, hc⟩
  have hl : ∀ e ∈ l.map edge, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := by rw [em]; exact hr
  have flow (v : Fin i.1) :
      (∑ u, (f u v : ℝ)) = (volume dst v l : ℝ) ∧
      (∑ u, (f v u : ℝ)) = (volume src v l : ℝ) := by
    obtain ⟨hi, ho⟩ := sums hl v
    simp only [hv, gf] at hi ho
    rw [← Nat.cast_sum, ← Nat.cast_sum, hi, ho]
    exact ⟨rfl, rfl⟩
  refine ⟨l, ⟨hs, ht, hR, (distinct_iff _).mpr nd, ?_, hal, ?_, ?_, ?_, ?_⟩, hal⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hr (edge a) (List.mem_map_of_mem ha)
    exact ⟨h1, h2, h3, hp a ha⟩
  · intro p hpm
    obtain ⟨h1, h2⟩ := hh p hpm
    obtain ⟨a, ha, ea⟩ := List.mem_map.mp h1
    obtain ⟨b, hb, eb⟩ := List.mem_map.mp h2
    obtain ⟨au, av, -⟩ := hr _ (List.mem_map_of_mem ha)
    obtain ⟨bu, bv, -⟩ := hr _ (List.mem_map_of_mem hb)
    refine ⟨fill a, List.mem_map_of_mem ha, fill b, List.mem_map_of_mem hb, ea, eb, ?_⟩
    change g a.1 a.2.1 = g b.1 b.2.1
    change a.1 < i.1 at au
    change a.2.1 < i.1 at av
    change b.1 < i.1 at bu
    change b.2.1 < i.1 at bv
    simpa [g, au, av, bu, bv] using heq p hpm ⟨_, au⟩ ⟨_, av⟩ ⟨_, bu⟩ ⟨_, bv⟩ ea eb
  · intro b hb
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hb
    have hvi : v < i.1 := by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ht
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        exact (hl _ (List.mem_map_of_mem ha)).1
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        exact (hl _ (List.mem_map_of_mem ha)).2.1
    refine ⟨counts_trace dst v l, counts_trace src v l, ?_, ?_⟩
    · intro hvs hvt
      have hc := hcons ⟨v, hvi⟩ (fun h => hvs (congrArg Fin.val h))
        (fun h => hvt (congrArg Fin.val h))
      rw [(flow _).1, (flow _).2] at hc
      simpa only [book, counts_total (counts_trace _ _ _)] using (Nat.cast_injective hc)
    · intro he
      change v = i.2.2.2.1 at he
      subst v
      rw [le_sub_iff_add_le, (flow _).1, (flow _).2, ← Nat.cast_add] at hnet
      simp only [book, certificate, counts_total (counts_trace _ _ _)]
      exact ⟨by trivial, Nat.cast_le.mp hnet⟩
  · exact ⟨book l _, List.mem_map_of_mem List.mem_cons_self, rfl⟩
  · intro a ha
    exact ⟨⟨book l (src a), List.mem_map_of_mem (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem ha))), rfl⟩,
      ⟨book l (dst a), List.mem_map_of_mem (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem ha))), rfl⟩⟩


omit [BitstringEncoding B] [BitstringEncoding C] in
private theorem aligned_mem {p : B → C → Prop} {l : List B} {m : List C} (h : Aligned p l m) :
    ∀ b ∈ m, ∃ a ∈ l, p a b := by
  induction l generalizing m with
  | nil =>
    have hm : m = [] := List.length_eq_zero_iff.mp h.1.symm
    subst hm
    simp
  | cons a l ih =>
    cases m with
    | nil => simp [Aligned] at h
    | cons b m =>
      obtain ⟨hab, hm⟩ := align_cons.mp h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨a, List.mem_cons_self, hab⟩
      · obtain ⟨a', ha', h'⟩ := ih hm c hc
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

private theorem natSize_of_decode {p : Bits} {m : ℕ} (h : bitDecode p = some m) :
    m.size ≤ p.length + 1 := by
  have hm : decodeNat p = m := Option.some.inj h
  have hb := length_normalizeNat_le p
  rw [normalizeNat_eq_encode_decode, hm, BinaryNatEncoding.length_encodeNat] at hb
  exact hb

private theorem capSize_of_decode (b : Bits) (a : Row) (h : bitDecode b = some a) :
    a.2.2.size ≤ b.length := by
  obtain ⟨u, v, c⟩ := a
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts h
  obtain ⟨q, r', rfl, -, hr'⟩ := decoded_pair_parts hr
  have := natSize_of_decode hr'
  simp only [List.length_append, length_delimit]
  omega

private theorem inst_bounds {x : Bits} {i : Inst} (hi : bitDecode x = some i) :
    i.1.size ≤ x.length + 1 ∧ i.2.1.length ≤ x.length ∧
      (∀ a ∈ i.2.1, a.2.2.size ≤ x.length) ∧ i.2.2.2.2.1.size ≤ x.length + 1 := by
  obtain ⟨n, A, s, t, R, H⟩ := i
  obtain ⟨p0, r0, rfl, h0, h1⟩ := decoded_pair_parts hi
  obtain ⟨p1, r1, rfl, h2, h3⟩ := decoded_pair_parts h1
  obtain ⟨p2, r2, rfl, -, h4⟩ := decoded_pair_parts h3
  obtain ⟨p3, r3, rfl, -, h5⟩ := decoded_pair_parts h4
  obtain ⟨p4, r4, rfl, h6, -⟩ := decoded_pair_parts h5
  have e0 := natSize_of_decode h0
  have e1 := decoded_list_length_le h2
  have e2 := sum_le_of_decode (fun a : Row => a.2.2.size) capSize_of_decode h2
  have e3 := natSize_of_decode h6
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, fun a ha => ?_, by omega⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Row => a.2.2.size) ha)
  omega

private theorem lenPair (a : A) (b : B) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem lenList (l : List A) (L : ℕ) (h : ∀ a ∈ l, (bitEncode a).length ≤ L) :
    (bitEncode l).length ≤ l.length * (2 * L + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [Nat.add_mul]
    omega

private theorem amount_le (side : Row → ℕ) (v : ℕ) (a : Row) : amount side v a ≤ a.2.2 := by
  unfold amount
  split <;> omega

private theorem volume_le (side : Row → ℕ) (v : ℕ) (l : List Row) :
    volume side v l ≤ (l.map fun a => a.2.2).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have h := amount_le side v a
    change amount side v a + volume side v l ≤ a.2.2 + (l.map fun a => a.2.2).sum
    omega

private theorem trace_le (side : Row → ℕ) (v : ℕ) (l : List Row) :
    ∀ z ∈ traceOf side v l, z.1 ≤ (l.map fun a => a.2.2).sum ∧
      z.2 ≤ (l.map fun a => a.2.2).sum := by
  induction l with
  | nil => simp [traceOf]
  | cons a l ih =>
    intro z hz
    rw [traceOf, List.mem_cons] at hz
    have hs : (List.map (fun a : Row => a.2.2) (a :: l)).sum =
        a.2.2 + (l.map fun a => a.2.2).sum := List.sum_cons
    rw [hs]
    rcases hz with rfl | hz
    · have h1 := amount_le side v a
      have h2 := volume_le side v (a :: l)
      rw [hs] at h2
      exact ⟨by dsimp only; omega, h2⟩
    · have := ih z hz
      omega

private theorem length_traceOf (side : Row → ℕ) (v : ℕ) (l : List Row) :
    (traceOf side v l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [traceOf, List.length_cons, ih, List.length_cons]

private theorem certificate_length {x : Bits} {i : Inst} {l : List Row}
    (hi : bitDecode x = some i) (hw : WellFormed i) (hlen : i.2.1.length = l.length)
    (hb : ∀ b ∈ l, ∃ a ∈ i.2.1, edge a = edge b ∧ b.2.2 ≤ a.2.2) :
    (bitEncode (certificate i l)).length ≤ 1000 * (x.length + 1) ^ 3 := by
  obtain ⟨hn, hA, hc, hR⟩ := inst_bounds hi
  obtain ⟨⟨-, hr⟩, -, -, ht, -, -⟩ := hw
  set N := x.length with hN
  set P := 2 ^ (N + 1) with hP
  have hpow (m : ℕ) (hm : m.size ≤ N + 1) : m < P :=
    (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by norm_num) hm)
  have hnP := hpow _ hn
  have hRP := hpow _ hR
  have hrow (b : Row) (hbm : b ∈ l) : b.1 < P ∧ b.2.1 < P ∧ b.2.2 < P := by
    obtain ⟨a, ha, he, hle⟩ := hb b hbm
    have := hr (edge a) (List.mem_map_of_mem ha)
    rw [he] at this
    have hca := hpow _ ((hc a ha).trans (Nat.le_succ N))
    exact ⟨this.1.trans hnP, this.2.1.trans hnP, hle.trans_lt hca⟩
  have hL : l.length ≤ N := hlen ▸ hA
  have hF : (l.map fun a => a.2.2).sum ≤ N * P := by
    have := List.sum_le_length_nsmul (l.map fun a => a.2.2) P (by
      intro y hy
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hy
      exact (hrow b hbm).2.2.le)
    rw [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hL)
  have hV : (N + 1) * P < 2 ^ (2 * N + 2) := by
    have h1 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * N + 2) = 2 * (2 ^ N * P) := by
      rw [hP, ← pow_add, ← pow_succ']
      ring_nf
    rw [h2]
    have h3 : 0 < P := by positivity
    nlinarith
  have hnat (v : ℕ) (hv : v ≤ (N + 1) * P) : (bitEncode v).length ≤ 2 * N + 2 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (hv.trans_lt hV)
  have hNP : N * P ≤ (N + 1) * P := Nat.mul_le_mul_right _ (Nat.le_succ N)
  have hPV : P ≤ (N + 1) * P := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hrows : (bitEncode l).length ≤ N * (20 * N + 25) := by
    refine (lenList l (10 * N + 12) fun b hbm => ?_).trans
      (Nat.mul_le_mul hL (by omega))
    obtain ⟨h1, h2, h3⟩ := hrow b hbm
    obtain ⟨u, v, f⟩ := b
    rw [lenPair, lenPair]
    have := hnat u (h1.le.trans hPV)
    have := hnat v (h2.le.trans hPV)
    have := hnat f (h3.le.trans hPV)
    omega
  have htr (side : Row → ℕ) (v : ℕ) :
      (bitEncode (traceOf side v l)).length ≤ N * (12 * N + 15) := by
    refine (lenList _ (6 * N + 7) fun z hz => ?_).trans
      (Nat.mul_le_mul (by rw [length_traceOf]; exact hL) (by omega))
    obtain ⟨h1, h2⟩ := trace_le side v l z hz
    rw [lenPair]
    have := hnat _ ((h1.trans hF).trans hNP)
    have := hnat _ ((h2.trans hF).trans hNP)
    omega
  have hvert : ∀ v ∈ i.2.2.2.1 :: (l.map src ++ l.map dst), v < P := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ht.trans hnP
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hv
      exact (hrow b hbm).1
    · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hv
      exact (hrow b hbm).2.1
  have haccs : (bitEncode ((i.2.2.2.1 :: (l.map src ++ l.map dst)).map (book l))).length ≤
      (2 * N + 1) * (2 * (4 * N + 6 + 3 * (N * (12 * N + 15))) + 1) := by
    refine (lenList _ (4 * N + 6 + 3 * (N * (12 * N + 15))) fun z hz => ?_).trans
      (Nat.mul_le_mul (by simp only [List.length_map, List.length_cons, List.length_append]; omega)
        le_rfl)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    rw [book, lenPair, lenPair]
    have := hnat _ ((hvert v hv).le.trans hPV)
    have := htr dst v
    have := htr src v
    omega
  have hk : (bitEncode (i.2.2.2.2.1 + volume src i.2.2.2.1 l)).length ≤ 2 * N + 2 := by
    refine hnat _ ?_
    have := (volume_le src i.2.2.2.1 l).trans hF
    have : (N + 1) * P = P + N * P := by ring
    omega
  rw [certificate, lenPair, lenPair]
  have hbig : 2 * (N * (20 * N + 25)) + 1 +
      (2 * ((2 * N + 1) * (2 * (4 * N + 6 + 3 * (N * (12 * N + 15))) + 1)) + 1 + (2 * N + 2)) ≤
      1000 * (N + 1) ^ 3 := by
    nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2), Nat.zero_le N]
  omega

private theorem polyDecodable_cert : PolyDecodable (Inst × Cert) := by
  have hn := polyDecodable_nat
  have hp : PolyDecodable (ℕ × ℕ) := polyDecodable_prod hn hn
  have hrow : PolyDecodable Row := polyDecodable_prod hn hp
  have htr : PolyDecodable Trace := polyDecodable_list hp
  exact polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hrow)
      (polyDecodable_prod hn (polyDecodable_prod hn
        (polyDecodable_prod hn (polyDecodable_list (polyDecodable_prod hp hp)))))))
    (polyDecodable_prod (polyDecodable_list hrow)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod htr htr)))
        hn))

private theorem verifier : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔
      ∃ z : Inst × Cert, bitDecode (delimit x ++ w) = some z ∧ Valid z.1 z.2 := by
  obtain ⟨r, hr, e⟩ := testValid
  have hu : IsPolyTime unframeBits := StreamScan.polyBlocks _ _ _
  have hy := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine ⟨fun q => (bitDecode (α := Inst × Cert) (delimit q.1 ++ q.2)).isSome &&
    r (delimit q.1 ++ q.2), ?_, fun x w => ?_⟩
  · refine polyFromRaw (combine Bool.and (polyDecodable_cert _ hy) (hy.comp hr)) fun ⟨x, w⟩ => ?_
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · cases h : bitDecode (α := Inst × Cert) (delimit x ++ w) with
    | none => simp [h]
    | some z => simp [h, e _ z h]

private theorem memNP : integralFlowHomologousArcsDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hV, eV⟩ := verifier
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 3, V, hV, fun x => ?_⟩
  cases hi : bitDecode (α := IntegralFlowHomologousArcsInstance) x with
  | none =>
    simp only [integralFlowHomologousArcsDec, hi, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    intro w _ hw
    obtain ⟨z, hz, -⟩ := (eV x w).mp hw
    have h1 := (decode_pair_fields hz).1
    rw [firstFrame_delimit, hi] at h1
    cases h1
  | some i =>
    simp only [integralFlowHomologousArcsDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨l, hv, hal⟩ := complete hw hf
      refine ⟨bitEncode (certificate i l), ?_,
        (eV _ _).mpr ⟨(i, certificate i l), pairDecode hi (bitDecode_bitEncode _), hv⟩⟩
      have hb : ∀ b ∈ l, ∃ a ∈ i.2.1, edge a = edge b ∧ b.2.2 ≤ a.2.2 := aligned_mem hal
      simpa using certificate_length hi hw hal.1 hb
    · rintro ⟨w, -, hw⟩
      obtain ⟨⟨j, c⟩, hz, hv⟩ := (eV x w).mp hw
      have h1 := (decode_pair_fields hz).1
      rw [firstFrame_delimit, hi] at h1
      obtain rfl : i = j := Option.some.inj h1
      exact sound hv

end Helpers

/-- **INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem integralFlowHomologousArcs_mem_NP :
    integralFlowHomologousArcsDec ∈ Cslib.Complexity.NP
    := memNP

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
