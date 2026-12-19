/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# EDGE DELETION k-PARTITION belongs to NP

`edgeDeletionKPartition_mem_NP` uses a sparse color table and suffix weights indexed by
edge position. Isolated vertices need no certificate entries.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition

/-- An instance: vertex count `n`, weighted edge list `(u, v, w)` and bound `K`. -/
abbrev EdgeDeletionKPartitionInstance := ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- The unweighted edges of an instance. -/
def edges (i : EdgeDeletionKPartitionInstance) : List (ℕ × ℕ) :=
  i.2.1.map fun e => (e.1, e.2.1)

/-- Well-formedness of an instance: the edges are distinct, in range, without loops or repeated
pairs; every weight is positive; and `0 < K`. -/
def WellFormed (i : EdgeDeletionKPartitionInstance) : Prop :=
  (edges i).Nodup ∧
    (∀ e ∈ edges i, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges i) ∧
    (∀ e ∈ i.2.1, 0 < e.2.2) ∧ 0 < i.2.2

/-- The weight of the edges whose endpoints get the same color under `c`. -/
def monochromaticWeight (i : EdgeDeletionKPartitionInstance) (c : List ℕ) : ℕ :=
  ((i.2.1.filter fun e => c.getD e.1 0 = c.getD e.2.1 0).map fun e => e.2.2).sum

/-- Some assignment of colors below `k` to the vertices has monochromatic weight at most `K`. -/
def EdgeDeletionKPartitionFeasible (k : ℕ) (i : EdgeDeletionKPartitionInstance) : Prop :=
  ∃ c : List ℕ, c.length = i.1 ∧ (∀ v < i.1, c.getD v 0 < k) ∧ monochromaticWeight i c ≤ i.2.2

open Classical in
/-- EDGE DELETION k-PARTITION, for the fixed `k`, as a decision problem over bitstrings. -/
noncomputable def edgeDeletionKPartitionDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EdgeDeletionKPartitionInstance) x with
  | some i => decide (WellFormed i ∧ EdgeDeletionKPartitionFeasible k i)
  | none => false

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- A reader can return any encoding of a field, including a noncanonical binary numeral.
variable {D A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {R : List Bool → D → Prop}

/-- Polynomial-time access to a field of a decoded record. -/
private def Read (R : List Bool → D → Prop) (a : D → A) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ s d, R s d → bitDecode (f s) = some (a d)

private def Test (R : List Bool → D → Prop) (P : D → Prop) : Prop :=
  ∃ f : List Bool → Bool, IsPolyTime f ∧ ∀ s d, R s d → (f s = true ↔ P d)

private theorem rL {a : D → A × B} (h : Read R a) :
    Read R (fun d => (a d).1) := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun s d r => (decode_pair_fields (h s d r)).1⟩

private theorem rR {a : D → A × B} (h : Read R a) :
    Read R (fun d => (a d).2) := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun s d r => (decode_pair_fields (h s d r)).2⟩

private theorem constant (n : ℕ) : Read R (fun _ => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem tAnd {P Q : D → Prop} (hp : Test R P) (hq : Test R Q) :
    Test R (fun d => P d ∧ Q d) := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, k⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun s d r => by simp [h s d r, k s d r]⟩

private theorem tNot {P : D → Prop} (hp : Test R P) :
    Test R (fun d => ¬ P d) := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, polyNotB hf, fun s d r => by simp [← h s d r]⟩

private theorem tImp {P Q : D → Prop} (hp : Test R P) (hq : Test R Q) :
    Test R (fun d => P d → Q d) := by
  classical
  simpa using tNot (tAnd hp (tNot hq))

private def extend (R : List Bool → D → Prop) (A : Type) [BitstringEncoding A] :
    List Bool → D × A → Prop :=
  fun s d => R (firstFrame s) d.1 ∧ bitDecode (afterFrame s) = some d.2

private theorem rUp {a : D → A} (h : Read R a) :
    Read (extend R B) (fun d => a d.1) := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, polyFirstFrame.comp hf, fun _ _ r => h _ _ r.1⟩

private theorem last : Read (extend R A) Prod.snd :=
  ⟨_, polyAfterFrame, fun _ _ r => r.2⟩

private theorem polySelf : IsPolyTime (id : List Bool → List Bool) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  have e : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () = id := by
    funext x
    induction x <;> simp_all [scan]
  rwa [e] at h

private theorem rAll {xs : D → List A} (h : Read R xs) {P : D → A → Prop}
    (hp : Test (extend R A) (fun d => P d.1 d.2)) :
    Test R (fun d => ∀ a ∈ xs d, P d a) := by
  classical
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, hg, hg'⟩ := hp
  let p := fun c x => g (delimit c ++ x)
  have ht : IsPolyTime fun s => p (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hg
  refine ⟨_, polyAllF ht polySelf hf, fun s d r => ?_⟩
  rw [allF_decode (Q := fun a => decide (P d a)) (hf' s d r) ?_]
  · simp
  · intro b a ha
    exact Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq]
      exact hg' _ (d, a) (by simp [extend, r, ha]))

private theorem rAny {xs : D → List A} (h : Read R xs) {P : D → A → Prop}
    (hp : Test (extend R A) (fun d => P d.1 d.2)) :
    Test R (fun d => ∃ a ∈ xs d, P d a) := by
  classical
  simpa using tNot (rAll h (P := fun d a => ¬ P d a) (tNot hp))

variable {a b v : D → ℕ} {xs : D → List A}

private theorem rEq (ha : Read R a) (hb : Read R b) :
    Test R (fun d => a d = b d) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hb
  exact ⟨_, polyNatEq hf hg, fun s d r => by
    have h₁ : decodeNat (f s) = a d := Option.some.inj (h s d r)
    have h₂ : decodeNat (g s) = b d := Option.some.inj (k s d r)
    simp [h₁, h₂]⟩

private theorem rLt (ha : Read R a) (hb : Read R b) :
    Test R (fun d => a d < b d) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hb
  exact ⟨_, polyNatLt hf hg, fun s d r => by
    have h₁ : decodeNat (f s) = a d := Option.some.inj (h s d r)
    have h₂ : decodeNat (g s) = b d := Option.some.inj (k s d r)
    simp [h₁, h₂]⟩

private theorem rIn (ha : Read R a) (hx : Read R xs) :
    Test R (fun d => a d < (xs d).length) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hx
  exact ⟨_, polyFrameLt hf hg, fun s d r => by
    have he : decodeNat (f s) = a d := Option.some.inj (h s d r)
    simp [frameLt_decode (k s d r), he]⟩

private theorem rAt (hx : Read R xs) (ha : Read R a) (z : A) :
    Read R (fun d => (xs d).getD (a d) z) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hx
  refine ⟨_, polyIte (polyFrameLt hf hg) (polyFrameAt hf hg) (polyConst (bitEncode z)),
    fun s d r => ?_⟩
  have he : decodeNat (f s) = a d := Option.some.inj (h s d r)
  beta_reduce
  rw [frameLt_decode (k s d r), ← he]
  split
  · next ht =>
    have hl := of_decide_eq_true ht
    rw [List.getD_eq_getElem _ _ hl]
    exact frameAt_decode (k s d r) hl
  · next ht =>
    have hl := of_decide_eq_false (Bool.eq_false_iff.mpr ht)
    simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hl), bitDecode_bitEncode]

private theorem rMem {l : D → List ℕ} (ha : Read R a) (hl : Read R l) :
    Test R (fun d => a d ∈ l d) := by
  simpa using rAny hl (P := fun d n => a d = n) (rEq (rUp ha) last)

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin

-- Package the verifier component directly, as in the subset sum completeness proof.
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

/-- The full selection mask turns subset sum into an equality test. -/
private theorem sumTest (ha : Read R a) (hb : Read R b) (hv : Read R v) :
    Test R (fun d => a d + b d = v d) := by
  obtain ⟨fa, pa, qa⟩ := ha
  obtain ⟨fb, pb, qb⟩ := hb
  obtain ⟨fv, pv, qv⟩ := hv
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hp := polyPack (pv.comp hn) (polyPack (pa.comp hn) (polyPack (pb.comp hn) (polyConst [])))
  refine ⟨_, (polyPair hp (polyConst (List.replicate 2 true))).comp
    isPolyTime_ssCheck, fun s d r => ?_⟩
  have na : decodeNat (fa s) = a d := Option.some.inj (qa s d r)
  have nb : decodeNat (fb s) = b d := Option.some.inj (qb s d r)
  have nv : decodeNat (fv s) = v d := Option.some.inj (qv s d r)
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, na, nb, nv]
  change Cslib.Complexity.Karp.SSVerify.ssCheck
    (Cslib.Complexity.Karp.encodeSS [a d, b d] (v d))
    (List.replicate 2 true) = true ↔ _
  rw [Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private abbrev Input := EdgeDeletionKPartitionInstance
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Table := List (ℕ × ℕ)
/-- Edge indices, vertex-color pairs and suffix weights, respectively. -/
private abbrev Cert := List ℕ × Table × List ℕ

/-- Successor closure supplies all edge indices and the position just past the last edge. -/
private def covers (l : List ℕ) (n : ℕ) : Prop :=
  0 ∈ l ∧ ∀ a ∈ l, a < n → ∃ b ∈ l, a + 1 = b

private theorem coversTest {l : D → List ℕ} (hl : Read R l) (hx : Read R xs) :
    Test R (fun d => covers (l d) (xs d).length) := by
  unfold covers
  refine tAnd (rMem (constant 0) hl) (rAll hl ?_)
  refine tImp (rIn last (rUp hx)) (rAny (rUp hl) ?_)
  exact sumTest (rUp last) (constant 1) last

private def every (l : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ l, j < n → P j

private theorem every_iff {l : List ℕ} {n : ℕ} (h : covers l n) (P : ℕ → Prop) :
    every l n P ↔ ∀ j : Fin n, P j.val := by
  have hm (j : ℕ) (hj : j ≤ n) : j ∈ l := by
    induction j with
    | zero => exact h.1
    | succ j ih =>
      obtain ⟨b, hb, e⟩ := h.2 j (ih (by omega)) hj
      exact e.symm ▸ hb
  exact ⟨fun q j => q _ (hm _ j.isLt.le) j.isLt, fun q j _ hj => q ⟨j, hj⟩⟩

private theorem rEvery {l : D → List ℕ} (hl : Read R l) (hx : Read R xs)
    {P : D → ℕ → Prop} (hp : Test (extend R ℕ) (fun d => P d.1 d.2)) :
    Test R (fun d => every (l d) (xs d).length (P d)) :=
  rAll hl (P := fun d j => j < (xs d).length → P d j) (tImp (rIn last (rUp hx)) hp)

private def edgeAt (i : Input) (j : ℕ) := i.2.1.getD j (0, 0, 0)

private def unique (i : Input) (l : List ℕ) :=
  every l i.2.1.length fun j => every l i.2.1.length fun t =>
    (edgeAt i j).1 = (edgeAt i t).1 → (edgeAt i j).2.1 = (edgeAt i t).2.1 → j = t

private def valid (i : Input) :=
  0 < i.2.2 ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧
    0 < e.2.2 ∧ ∀ f ∈ i.2.1, ¬ (f.1 = e.2.1 ∧ f.2.1 = e.1)

private def consistent (k : ℕ) (T : Table) :=
  ∀ a ∈ T, a.2 < k ∧ ∀ b ∈ T, a.1 = b.1 → a.2 = b.2

private def charge (T : Table) (e : Edge) (s t : ℕ) :=
  ∃ a ∈ T, ∃ b ∈ T, a.1 = e.1 ∧ b.1 = e.2.1 ∧
    (a.2 = b.2 → e.2.2 + t = s) ∧ (a.2 ≠ b.2 → t = s)

private def check (k : ℕ) (i : Input) (c : Cert) :=
  covers c.1 i.2.1.length ∧ valid i ∧ unique i c.1 ∧ consistent k c.2.1 ∧
    ¬ i.2.2 < c.2.2.getD 0 0 ∧
    every c.1 i.2.1.length fun j => ∃ t ∈ c.1, j + 1 = t ∧
      charge c.2.1 (edgeAt i j) (c.2.2.getD j 0) (c.2.2.getD t 0)

private theorem validTest {i : D → Input} (hi : Read R i) : Test R (fun d => valid (i d)) := by
  unfold valid
  have he : Read R (fun d => (i d).2.1) := rL (rR hi)
  refine tAnd (rLt (constant 0) (rR (rR hi))) (rAll he ?_)
  refine tAnd (rLt (rL last) (rUp (rL hi))) (tAnd (rLt (rL (rR last)) (rUp (rL hi))) ?_)
  refine tAnd (tNot (rEq (rL last) (rL (rR last)))) (tAnd (rLt (constant 0) (rR (rR last))) ?_)
  exact rAll (rUp he) (tNot (tAnd (rEq (rL last) (rUp (rL (rR last))))
    (rEq (rL (rR last)) (rUp (rL last)))))

private theorem uniqueTest {i : D → Input} {l : D → List ℕ} (hi : Read R i) (hl : Read R l) :
    Test R (fun d => unique (i d) (l d)) := by
  unfold unique edgeAt
  have he : Read R (fun d => (i d).2.1) := rL (rR hi)
  refine rEvery hl he (rEvery (rUp hl) (rUp he) ?_)
  have hj := rUp (B := ℕ) (rAt (rUp (B := ℕ) he) last (0, 0, 0))
  have ht := rAt (rUp (B := ℕ) (rUp (B := ℕ) he)) last (0, 0, 0)
  exact tImp (rEq (rL hj) (rL ht))
    (tImp (rEq (rL (rR hj)) (rL (rR ht))) (rEq (rUp last) last))

private theorem consistentTest {T : D → Table} (k : ℕ) (h : Read R T) :
    Test R (fun d => consistent k (T d)) := by
  unfold consistent
  refine rAll h ?_
  refine tAnd (rLt (rR last) (constant k)) (rAll (rUp h) ?_)
  exact tImp (rEq (rUp (rL last)) (rL last)) (rEq (rUp (rR last)) (rR last))

private theorem chargeTest {T : D → Table} {e : D → Edge} (h : Read R T) (he : Read R e)
    (ha : Read R a) (hb : Read R b) :
    Test R (fun d => charge (T d) (e d) (a d) (b d)) := by
  unfold charge
  refine rAny h ?_
  refine rAny (rUp h) ?_
  refine tAnd (rEq (rUp (rL last)) (rUp (rUp (rL he))))
    (tAnd (rEq (rL last) (rUp (rUp (rL (rR he))))) ?_)
  exact tAnd (tImp (rEq (rUp (rR last)) (rR last))
    (sumTest (rUp (rUp (rR (rR he)))) (rUp (rUp hb)) (rUp (rUp ha))))
    (tImp (tNot (rEq (rUp (rR last)) (rR last))) (rEq (rUp (rUp hb)) (rUp (rUp ha))))

private theorem checkTest {i : D → Input} (k : ℕ) {c : D → Cert} (hi : Read R i) (hc : Read R c) :
    Test R (fun d => check k (i d) (c d)) := by
  unfold check edgeAt
  have hl : Read R (fun d => (c d).1) := rL hc
  have he : Read R (fun d => (i d).2.1) := rL (rR hi)
  have hs : Read R (fun d => (c d).2.2) := rR (rR hc)
  refine tAnd (coversTest hl he) (tAnd (validTest hi) (tAnd (uniqueTest hi hl) ?_))
  refine tAnd (consistentTest k (rL (rR hc)))
    (tAnd (tNot (rLt (rR (rR hi)) (rAt hs (constant 0) 0))) ?_)
  refine rEvery hl he (rAny (rUp hl) (tAnd (sumTest (rUp last) (constant 1) last) ?_))
  exact chargeTest (rUp (rUp (rL (rR hc)))) (rUp (rAt (rUp he) last (0, 0, 0)))
    (rUp (rAt (rUp hs) last 0)) (rAt (rUp (rUp hs)) last 0)

private theorem valid_iff {I : Input} {l : List ℕ} (hl : covers l I.2.1.length) :
    valid I ∧ unique I l ↔ WellFormed I := by
  have hu : unique I l ↔ (edges I).Nodup := by
    simp only [unique, every_iff hl, edges, List.nodup_iff_injective_get]
    constructor
    · intro h s t hst
      have hs : s.val < I.2.1.length := by simpa using s.isLt
      have ht : t.val < I.2.1.length := by simpa using t.isLt
      apply Fin.ext
      have he := h ⟨s, hs⟩ ⟨t, ht⟩
      simp only [edgeAt, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at he
      simp only [List.get_eq_getElem, List.getElem_map, Prod.mk.injEq] at hst
      exact he hst.1 hst.2
    · intro h s t
      rw [edgeAt, edgeAt, List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ t.isLt]
      intro h₁ h₂
      have hs : s.val < (edges I).length := by simp [edges]
      have ht : t.val < (edges I).length := by simp [edges]
      have hh := @h ⟨s, hs⟩ ⟨t, ht⟩ (by simp [h₁, h₂])
      simpa using congrArg Fin.val hh
  rw [hu]
  constructor
  · rintro ⟨⟨hK, h⟩, hn⟩
    refine ⟨hn, ?_, fun e he => (h e he).2.2.2.1, hK⟩
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hu, hv, hn', -, hr⟩ := h e he
    refine ⟨hu, hv, hn', fun hm => ?_⟩
    obtain ⟨f, hf, heq⟩ := List.mem_map.mp hm
    exact hr f hf (Prod.mk.inj heq)
  · rintro ⟨hn, h, hw, hK⟩
    refine ⟨⟨hK, fun e he => ?_⟩, hn⟩
    obtain ⟨hu, hv, hne, hr⟩ := h _ (List.mem_map_of_mem he)
    exact ⟨hu, hv, hne, hw e he, fun f hf hrev =>
      hr (List.mem_map.mpr ⟨f, hf, Prod.ext hrev.1 hrev.2⟩)⟩

private def cost (C : List ℕ) (es : List Edge) :=
  ((es.filter fun e => C.getD e.1 0 = C.getD e.2.1 0).map fun e => e.2.2).sum

private theorem stepCost (C : List ℕ) (es : List Edge) (j : ℕ) (hj : j < es.length) :
    cost C (es.drop j) =
      (if C.getD es[j].1 0 = C.getD es[j].2.1 0 then es[j].2.2 else 0) +
        cost C (es.drop (j + 1)) := by
  conv => lhs; rw [List.drop_eq_getElem_cons hj]
  by_cases h : C.getD es[j].1 0 = C.getD es[j].2.1 0 <;>
    simp only [cost, List.filter_cons, decide_eq_true_eq, h, ↓reduceIte, List.map_cons,
      List.sum_cons, zero_add]

private theorem realize {k : ℕ} (hk : 2 ≤ k) {t : Table} (ht : consistent k t) (n : ℕ) :
    ∃ C : List ℕ, C.length = n ∧ (∀ v < n, C.getD v 0 < k) ∧
      ∀ a ∈ t, a.1 < n → C.getD a.1 0 = a.2 := by
  have hex (v : ℕ) : ∃ z < k, ∀ a ∈ t, a.1 = v → z = a.2 := by
    by_cases h : ∃ a ∈ t, a.1 = v
    · obtain ⟨b, hb, rfl⟩ := h
      exact ⟨b.2, (ht b hb).1, fun a ha e => (ht b hb).2 a ha e.symm⟩
    · exact ⟨0, by omega, fun a ha e => (h ⟨a, ha, e⟩).elim⟩
  choose f hf hp using hex
  refine ⟨List.ofFn (fun j : Fin n => f j), by simp, ?_, ?_⟩
  · intro v hv
    simpa [List.getD, hv] using hf v
  · intro a ha hv
    simpa [List.getD, hv] using hp a.1 a ha rfl

-- An arbitrary certificate may leave a positive final balance. Each recorded balance
-- bounds the cost of its suffix, which suffices for soundness.
private theorem sound {k : ℕ} (hk : 2 ≤ k) {I : Input} {c : Cert} (h : check k I c) :
    WellFormed I ∧ EdgeDeletionKPartitionFeasible k I := by
  obtain ⟨hl, hv, hu, ht, hb, hs⟩ := h
  obtain ⟨C, hc, hr, ha⟩ := realize hk ht I.1
  refine ⟨(valid_iff hl).mp ⟨hv, hu⟩, C, hc, hr, ?_⟩
  have bound (j : ℕ) (hj : j ≤ I.2.1.length) :
      cost C (I.2.1.drop j) ≤ c.2.2.getD j 0 := by
    induction hj using Nat.decreasingInduction with
    | self => simp [cost]
    | of_succ j hj ih =>
      obtain ⟨t, -, rfl, a, h₁, b, h₂, ea, eb, eq, ne⟩ :=
        (every_iff hl _).mp hs ⟨j, hj⟩
      simp only [edgeAt, List.getD_eq_getElem _ _ hj] at ea eb eq ne
      have he := hv.2 I.2.1[j] (by simp)
      have ax := ha a h₁ (ea.symm ▸ he.1)
      have bx := ha b h₂ (eb.symm ▸ he.2.1)
      rw [ea] at ax
      rw [eb] at bx
      rw [stepCost C _ j hj, ax, bx]
      split
      · next e => exact (Nat.add_le_add (Nat.le_refl _) ih).trans_eq (eq e)
      · next e => rw [zero_add]; exact ih.trans_eq (ne e)
  exact (show monochromaticWeight I C ≤ c.2.2.getD 0 0 from bound 0 (Nat.zero_le _)).trans
    (Nat.le_of_not_lt hb)

private def vertices (I : Input) := I.2.1.map Prod.fst ++ I.2.1.map (fun e => e.2.1)

private def cert (I : Input) (C : List ℕ) : Cert :=
  (List.range (I.2.1.length + 1), (vertices I).map (fun v => (v, C.getD v 0)),
    (List.range (I.2.1.length + 1)).map fun j => cost C (I.2.1.drop j))

private theorem vertex_lt {I : Input} (hv : valid I) {v : ℕ} (h : v ∈ vertices I) : v < I.1 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (hv.2 e he).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (hv.2 e he).2.1

private theorem suffix (I : Input) (C : List ℕ) (j : ℕ) (hj : j ≤ I.2.1.length) :
    (cert I C).2.2.getD j 0 = cost C (I.2.1.drop j) := by
  simp [cert, List.getD, Nat.lt_succ_of_le hj]

private theorem complete {k : ℕ} {I : Input} {C : List ℕ} (hw : WellFormed I)
    (hr : ∀ v < I.1, C.getD v 0 < k) (hb : monochromaticWeight I C ≤ I.2.2) :
    check k I (cert I C) := by
  have hl : covers (cert I C).1 I.2.1.length := by
    refine ⟨by simp [cert], fun a _ h => ⟨a + 1, ?_, rfl⟩⟩
    simpa [cert] using h
  obtain ⟨hv, hu⟩ := (valid_iff hl).mpr hw
  refine ⟨hl, hv, hu, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ha
    refine ⟨hr v (vertex_lt hv hv'), fun b h e => ?_⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp h
    exact congrArg (fun x => C.getD x 0) e
  · rw [suffix _ _ _ (Nat.zero_le _)]
    exact Nat.not_lt.mpr hb
  · intro j _ hj
    refine ⟨j + 1, by simpa [cert] using hj, rfl, ?_⟩
    rw [edgeAt, List.getD_eq_getElem _ _ hj, suffix _ _ _ hj.le, suffix _ _ _ hj,
      stepCost C _ _ hj]
    have h (v : ℕ) (hv : v ∈ vertices I) : (v, C.getD v 0) ∈ (cert I C).2.1 :=
      List.mem_map.mpr ⟨v, hv, rfl⟩
    refine ⟨_, h I.2.1[j].1 (List.mem_append_left _ (List.mem_map_of_mem (by simp))),
      _, h I.2.1[j].2.1 (List.mem_append_right _ (List.mem_map_of_mem (by simp))),
      rfl, rfl, ?_, ?_⟩
    · exact fun e => by rw [ite_eq_left e]
    · exact fun e => by rw [ite_eq_right e, zero_add]

private theorem size_of_decode {p : List Bool} {v : ℕ} (h : bitDecode p = some v) :
    v.size ≤ p.length + 1 := by
  have e : decodeNat p = v := Option.some.inj h
  subst e
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

private theorem input_bounds {x : List Bool} {I : Input} (hx : bitDecode x = some I) :
    I.2.1.length ≤ x.length ∧ I.1.size ≤ x.length + 1 ∧ I.2.2.size ≤ x.length + 1 := by
  obtain ⟨n, es, K⟩ := I
  obtain ⟨p, r, rfl, hn, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, t, rfl, he, ht⟩ := decoded_pair_parts hr
  have := decoded_list_length_le he
  have h₁ := size_of_decode hn
  have h₂ := size_of_decode ht
  simp only [List.length_append, length_delimit]
  omega

private theorem cert_size {k : ℕ} {x : List Bool} {I : Input} {C : List ℕ}
    (hx : bitDecode x = some I) (hw : WellFormed I)
    (hr : ∀ v < I.1, C.getD v 0 < k) (hb : monochromaticWeight I C ≤ I.2.2) :
    (bitEncode (cert I C)).length ≤ 64 * (x.length + k.size + 1) ^ 2 := by
  obtain ⟨hn, hi, hK⟩ := input_bounds hx
  let N := x.length + k.size + 1
  have hn' : I.2.1.length + 1 ≤ N := by unfold N; omega
  have h₀ : 1 ≤ N := by unfold N; omega
  have hl : (bitEncode (cert I C).1).length ≤ N * (2 * N + 1) := by
    apply bounded_nat_list_encode_length_le
    · simpa [cert] using hn'
    · intro a ha
      exact lt_of_lt_of_le (List.mem_range.mp ha) hn'
  have hv : valid I := (complete hw hr hb).2.1
  have ht : (bitEncode (cert I C).2.1).length ≤ (N + N) * (2 * (3 * N + 1) + 1) := by
    refine (length_encode_list_le _ (3 * N + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨v, h, rfl⟩ := List.mem_map.mp ha
      have hv' := vertex_lt hv h
      have hs := Nat.size_le_size hv'.le
      have hc := Nat.size_le_size (hr v hv').le
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      simp only
      unfold N
      omega
    · simp only [cert, vertices, List.length_map, List.length_append]
      omega
  have hs : (bitEncode (cert I C).2.2).length ≤ N * (2 * N + 1) := by
    refine (list_nat_encode_length_le _ N ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro s h
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
      have bound (t : ℕ) : cost C (I.2.1.drop t) ≤ I.2.2 := by
        induction t with
        | zero => exact hb
        | succ t ih =>
          by_cases h : t < I.2.1.length
          · rw [stepCost C _ _ h] at ih
            exact (Nat.le_add_left _ _).trans ih
          · rw [List.drop_eq_nil_of_le (by omega)]
            exact Nat.zero_le _
      exact (Nat.size_le_size (bound j)).trans (by unfold N; omega)
    · simpa [cert] using hn'
  change (delimit (bitEncode (cert I C).1) ++
    (delimit (bitEncode (cert I C).2.1) ++ bitEncode (cert I C).2.2)).length ≤ 64 * N ^ 2
  simp only [List.length_append, length_delimit]
  nlinarith

private theorem polyVerify {f : List Bool → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun q : List Bool × List Bool => (bitDecode (α := Input) q.1).isSome &&
      (bitDecode (α := Cert) q.2).isSome && f (delimit q.1 ++ q.2)) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hnn : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hl := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat hnn))
      polyDecodable_nat)
  have hcert : PolyDecodable Cert := polyDecodable_prod hl
    (polyDecodable_prod (polyDecodable_list hnn) hl)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    ((polyPack hX hW).comp hf)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

private theorem memNP (k : ℕ) (hk : 2 ≤ k) : edgeDeletionKPartitionDec k ∈ Cslib.Complexity.NP := by
  classical
  have hself : Read (fun (s : List Bool) (i : Input) => bitDecode s = some i) id :=
    ⟨id, polySelf, fun _ _ r => r⟩
  obtain ⟨f, hf, hfc⟩ := checkTest k (rUp (B := Cert) hself) (last (A := Cert))
  refine ⟨Polynomial.C 64 * (Polynomial.X + Polynomial.C k.size + 1) ^ 2,
    fun q => (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
      f (delimit q.1 ++ q.2), polyVerify hf, fun x => ?_⟩
  have key : ∀ (w : List Bool) (i : Input) (c : Cert), bitDecode x = some i →
      bitDecode w = some c → (f (delimit x ++ w) = true ↔ check k i c) := fun w i c hx hw =>
    hfc _ (i, c) ⟨by simpa using hx, by simpa using hw⟩
  cases hx : bitDecode (α := Input) x with
  | none =>
    simp [edgeDeletionKPartitionDec, hx]
  | some i =>
    simp only [edgeDeletionKPartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hfe⟩
      obtain ⟨C, -, hr, hb⟩ := hfe
      have hc := complete hw hr hb
      refine ⟨bitEncode (cert i C), ?_, ?_⟩
      · simpa using cert_size hx hw hr hb
      · simp only [bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (key _ i _ hx (bitDecode_bitEncode _)).2 hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [hw] at hv
      | some c =>
        simp only [hw, Option.isSome_some, Bool.true_and] at hv
        exact sound hk ((key w i c hx hw).1 hv)

end Helpers

/-- **EDGE DELETION k-PARTITION belongs to NP for every fixed `k ≥ 2`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem edgeDeletionKPartition_mem_NP (k : ℕ) (_hk : 2 ≤ k) :
    edgeDeletionKPartitionDec k ∈ Cslib.Complexity.NP
    := by
  exact memNP k _hk

end MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition
