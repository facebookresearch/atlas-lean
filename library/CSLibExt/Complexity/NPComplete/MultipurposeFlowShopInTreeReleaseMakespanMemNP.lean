/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Sort
import Mathlib.Order.Fin.Basic

/-!
# NP membership for the unit-time multipurpose flow shop with in-trees and release dates

The certificate supplies the job and stage indices and a table of start times and machines.
The verifier checks each index list by its length and by comparing successive entries, then
uses nested frame loops for all the constraints. In particular, it never iterates up to the
binary machine count or the makespan bound. The table is read with defaults, so even a ragged
table specifies total functions; it is their values that must satisfy every constraint.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime IsPrecedenceSchedule
  PrecedenceWellFormed StagesWellFormed)

/-! ### Lifting frame operations to predicates on decoded data

A reader need not canonicalise its result. This allows the same proofs to work on all
successfully decoded strings, including those with noncanonical binary numbers. Each `Tests.all`
loop extends the decoded context `A` by the current element `B`. In this extended context,
`Reads.self.snd` reads that element and `Reads.up` lifts any reader from the outer context.
-/

abbrev Bits := List Bool

section

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

/-- A polynomial-time reader computing `f` up to decoding. -/
def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

/-- A polynomial-time decision on the raw string, specified on successful decodings. -/
def Tests (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

theorem polySelf : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩

theorem Reads.self : Reads (id : A → A) := ⟨id, polySelf, fun _ _ h => h⟩

theorem Reads.fst {f : A → B × D} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (h x a hx)).1⟩

theorem Reads.snd {f : A → B × D} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (h x a hx)).2⟩

theorem Reads.up {f : A → B} (hf : Reads f) : Reads (fun p : A × D => f p.1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun x p hx => h _ _ (decode_pair_fields hx).1⟩

theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

theorem Reads.getD {L : A → List B} {i : A → ℕ} (hL : Reads L) (hi : Reads i) (d : B) :
    Reads (fun a => (L a).getD (i a) d) := by
  obtain ⟨l, hl, sl⟩ := hL
  obtain ⟨j, hj, sj⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hj hl) (polyFrameAt hj hl) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have e : decodeNat (j x) = i a := Option.some.inj (sj x a hx)
  simp only [frameLt_decode (sl x a hx), ← e, decide_eq_true_eq]
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ h]
    exact frameAt_decode (sl x a hx) h
  · rename_i h
    rw [List.getD_eq_default _ _ (le_of_not_gt h), bitDecode_bitEncode]

variable {P Q : A → Prop} {i j : A → ℕ} {L : A → List B}

theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨p, hp, sp⟩ := hp
  obtain ⟨q, hq, sq⟩ := hq
  exact ⟨_, combine Bool.and hp hq, fun x a hx => by
    rw [Bool.and_eq_true, sp x a hx, sq x a hx]⟩

theorem Tests.neg (hp : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨p, hp, sp⟩ := hp
  exact ⟨_, polyNotB hp, fun x a hx => by simp [← sp x a hx]⟩

theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

theorem Tests.all (hl : Reads L) {R : A → B → Prop}
    (hr : Tests (fun p : A × B => R p.1 p.2)) : Tests (fun a => ∀ b ∈ L a, R a b) := by
  classical
  obtain ⟨l, hl, sl⟩ := hl
  obtain ⟨r, hr, sr⟩ := hr
  refine ⟨_, polyAllF (P := fun c b => r (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hr) polySelf hl, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (R a b)) (sl x a hx) ?_]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  intro y b hy
  have h : bitDecode (delimit x ++ y) = some (a, b) := by
    rw [bitDecode_prod_eq, undelimit_delimit]
    simp [hx, hy]
  exact Bool.eq_iff_iff.mpr ((sr _ _ h).trans (iff_of_eq decide_eq_true_eq).symm)

theorem Reads.lt (hi : Reads i) (hj : Reads j) : Tests (fun a => i a < j a) := by
  obtain ⟨u, hu, su⟩ := hi
  obtain ⟨v, hv, sv⟩ := hj
  refine ⟨_, polyNatLt hu hv, fun x a hx => ?_⟩
  have e : decodeNat (u x) = i a := Option.some.inj (su x a hx)
  have f : decodeNat (v x) = j a := Option.some.inj (sv x a hx)
  rw [decide_eq_true_eq, e, f]

theorem Reads.eq (hi : Reads i) (hj : Reads j) : Tests (fun a => i a = j a) := by
  obtain ⟨u, hu, su⟩ := hi
  obtain ⟨v, hv, sv⟩ := hj
  refine ⟨_, polyNatEq hu hv, fun x a hx => ?_⟩
  have e : decodeNat (u x) = i a := Option.some.inj (su x a hx)
  have f : decodeNat (v x) = j a := Option.some.inj (sv x a hx)
  rw [decide_eq_true_eq, e, f]

theorem Reads.count (hl : Reads L) (hi : Reads i) : Tests (fun a => (L a).length = i a) := by
  obtain ⟨u, hu, su⟩ := hl
  obtain ⟨v, hv, sv⟩ := hi
  refine ⟨_, polyFrameCountEq hv hu, fun x a hx => ?_⟩
  have e : decodeNat (v x) = i a := Option.some.inj (sv x a hx)
  rw [frameCountEq_decode (su x a hx), decide_eq_true_eq, e]

theorem Reads.mem {xs : A → List ℕ} (hi : Reads i) (hl : Reads xs) :
    Tests (fun a => i a ∈ xs a) := by
  have ht : Tests (fun a => ∀ b ∈ xs a, ¬i a = b) := by
    apply Tests.all hl
    exact (hi.up.eq Reads.self.snd).neg
  simpa using ht.neg

theorem Reads.arc {es : A → List (ℕ × ℕ)} (he : Reads es) (hi : Reads i) (hj : Reads j) :
    Tests (fun a => (i a, j a) ∈ es a) := by
  have ht : Tests (fun a => ∀ b ∈ es a, ¬(i a = b.1 ∧ j a = b.2)) := by
    apply Tests.all he
    exact ((hi.up.eq Reads.self.snd.fst).and (hj.up.eq Reads.self.snd.snd)).neg
  simpa [Prod.forall, and_imp] using ht.neg

/-! ### Certifying the lists of indices -/

/-- Compare a list with its shift, using its claimed length as the final upper bound. -/
theorem Reads.increasing {xs : A → List ℕ} (hl : Reads xs) (hi : Reads i) :
    Tests (fun a => ((xs a) ++ [i a]).IsChain (· < ·)) := by
  obtain ⟨u, hu, su⟩ := hl
  obtain ⟨v, hv, sv⟩ := hi
  refine ⟨_, polyAll2 (P := fun _ p q => decide (decodeNat p < decodeNat q))
    (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) hu ((polyAppend hu (hv.comp polyDelimit)).comp polyAfterFrame), ?_⟩
  intro x a hx
  have e : decodeNat (v x) = i a := Option.some.inj (sv x a hx)
  have h := su x a hx
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, he⟩ := Option.map_eq_some_iff.mp h
  have shift : afterFrame (u x ++ delimit (v x)) =
      ((bs ++ [v x]).tail.map delimit).flatten := by
    rw [blocks_decode_sound hb]
    cases bs with
    | nil => simpa using afterFrame_delimit (v x) []
    | cons => simp [afterFrame_delimit]
  have he' : xs a ++ [i a] = (bs ++ [v x]).map decodeNat := by simp [he, e]
  simp only [Function.comp_apply, shift, he', List.isChain_map]
  rw [blocks_decode_sound hb, all2_frames, List.isChain_iff_forall₂, List.dropLast_concat,
    List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall]

abbrev Indices := ℕ × List ℕ

def Valid (data : List B) (u : Indices) : Prop :=
  data.length = u.1 ∧ u.2.length = u.1 ∧ (u.2 ++ [u.1]).IsChain (· < ·)

def indices (n : ℕ) : Indices := (n, List.range n)

omit [BitstringEncoding B] in
theorem valid_iff (data : List B) (u : Indices) : Valid data u ↔ u = indices data.length := by
  obtain ⟨n, xs⟩ := u
  constructor
  · rintro ⟨rfl, hl, hc⟩
    obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp (List.isChain_iff_pairwise.mp hc)
    have hs : xs ⊆ List.range data.length := fun a ha =>
      List.mem_range.mpr (hb a ha _ (List.mem_singleton_self _))
    have hperm := (hp.sortedLT.nodup.subperm hs).perm_of_length_le (by simpa using hl.ge)
    exact Prod.ext rfl (hperm.eq_of_pairwise' hp List.pairwise_lt_range)
  · intro h
    rw [h]
    refine ⟨rfl, List.length_range, ?_⟩
    change (List.range data.length ++ [data.length]).IsChain (· < ·)
    rw [← List.range_succ]
    exact List.pairwise_lt_range.isChain

theorem Reads.valid {u : A → Indices} (hl : Reads L) (hu : Reads u) :
    Tests (fun a => Valid (L a) (u a)) :=
  (hl.count hu.fst).and ((hu.snd.count hu.fst).and (hu.snd.increasing hu.fst))

end

/-! ### Checking the machine environment and the in-tree -/

abbrev Input := MultipurposeFlowShopInTreeReleaseMakespanInstance
abbrev Edges := List (ℕ × ℕ)

def StageCheck (m : ℕ) (μ : List (List ℕ)) (ss : List ℕ) : Prop :=
  (¬μ.length = 0) ∧ (∀ M ∈ μ, ∀ k ∈ M, k < m) ∧
    (∀ s ∈ ss, ∀ t ∈ ss, (μ.getD s []).toFinset = (μ.getD t []).toFinset → s = t) ∧
    ∀ M ∈ μ, ¬M.length = 0

theorem stageCheck_iff (m : ℕ) (μ : List (List ℕ)) :
    StageCheck m μ (List.range μ.length) ↔ StagesWellFormed m μ ∧ ∀ M ∈ μ, M ≠ [] := by
  have h : (μ.map List.toFinset).Nodup ↔
      ∀ s ∈ List.range μ.length, ∀ t ∈ List.range μ.length,
        (μ.getD s []).toFinset = (μ.getD t []).toFinset → s = t := by
    rw [List.nodup_iff_injective_getElem]
    simp only [List.mem_range]
    constructor
    · intro hn s hs t ht he
      rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at he
      have hs' : s < (μ.map List.toFinset).length := by simpa using hs
      have ht' : t < (μ.map List.toFinset).length := by simpa using ht
      exact congrArg Fin.val (@hn ⟨s, hs'⟩ ⟨t, ht'⟩ (by simpa only [List.getElem_map] using he))
    · intro hn s t he
      have hs : s.val < μ.length := by simpa using s.isLt
      have ht : t.val < μ.length := by simpa using t.isLt
      apply Fin.ext
      apply hn s hs t ht
      rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht]
      simpa only [List.getElem_map] using he
  simp only [StageCheck, StagesWellFormed, h, List.length_eq_zero_iff, ne_eq, and_assoc]

def Immediate (es : Edges) (js : List ℕ) (j k : ℕ) : Prop :=
  (j, k) ∈ es ∧ ∀ c ∈ js, ¬((j, c) ∈ es ∧ (c, k) ∈ es)

def TreeCheck (es : Edges) (u : Indices) : Prop :=
  (∀ q ∈ es, q.1 < u.1 ∧ q.2 < u.1) ∧ (∀ j ∈ u.2, (j, j) ∉ es) ∧
    (∀ j ∈ u.2, ∀ a ∈ u.2, ∀ b ∈ u.2, (j, a) ∈ es → (a, b) ∈ es → (j, b) ∈ es) ∧
    ∀ j ∈ u.2, ∀ a ∈ u.2, ∀ b ∈ u.2, Immediate es u.2 j a → Immediate es u.2 j b → a = b

theorem treeCheck_iff (i : Input) :
    TreeCheck i.2.2.2.1 (indices i.2.2.1.length) ↔
      PrecedenceWellFormed i.2.2.1.length i.2.2.2.1 ∧
      ∀ j a b, ImmediateSuccessor i j a → ImmediateSuccessor i j b → a = b := by
  have order : IsStrictOrder (Job i) (Prec i.2.2.2.1) ↔
      (∀ j : Job i, ¬Prec i.2.2.2.1 j j) ∧
      ∀ j a b : Job i, Prec i.2.2.2.1 j a → Prec i.2.2.2.1 a b → Prec i.2.2.2.1 j b := by
    constructor
    · intro h
      exact ⟨h.irrefl, h.trans⟩
    · rintro ⟨hr, ht⟩
      exact { irrefl := hr, trans := ht }
  simp only [TreeCheck, indices, PrecedenceWellFormed, order, ImmediateSuccessor, Immediate,
    Prec, Fin.forall_iff, List.mem_range, Fin.mk.injEq, and_assoc]

section

variable {A : Type} [BitstringEncoding A]

theorem Reads.setEq {u v : A → List ℕ} (hu : Reads u) (hv : Reads v) :
    Tests (fun a => (u a).toFinset = (v a).toFinset) := by
  have h : ∀ x y : List ℕ, x.toFinset = y.toFinset ↔
      (∀ k ∈ x, k ∈ y) ∧ (∀ k ∈ y, k ∈ x) := by
    intro x y
    simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]
  simp only [h]
  apply Tests.and
  · apply Tests.all hu
    exact Reads.self.snd.mem hv.up
  · apply Tests.all hv
    exact Reads.self.snd.mem hu.up

theorem Reads.stages {m : A → ℕ} {μ : A → List (List ℕ)} {ss : A → List ℕ}
    (hm : Reads m) (hμ : Reads μ) (hs : Reads ss) :
    Tests (fun a => StageCheck (m a) (μ a) (ss a)) := by
  unfold StageCheck
  refine (hμ.count (Reads.const 0)).neg.and (Tests.and ?_ (Tests.and ?_ ?_))
  · apply Tests.all hμ
    apply Tests.all Reads.self.snd
    exact Reads.self.snd.lt hm.up.up
  · apply Tests.all hs
    apply Tests.all hs.up
    have hx : Reads (fun p : (A × ℕ) × ℕ => p.1.2) := Reads.self.fst.snd
    have hy : Reads (fun p : (A × ℕ) × ℕ => p.2) := Reads.self.snd
    exact ((hμ.up.up.getD hx []).setEq (hμ.up.up.getD hy [])).imp (hx.eq hy)
  · apply Tests.all hμ
    exact (Reads.self.snd.count (Reads.const 0)).neg

theorem Reads.immediate {es : A → Edges} {js : A → List ℕ} {j k : A → ℕ}
    (he : Reads es) (hs : Reads js) (hj : Reads j) (hk : Reads k) :
    Tests (fun a => Immediate (es a) (js a) (j a) (k a)) := by
  unfold Immediate
  refine (he.arc hj hk).and ?_
  apply Tests.all hs
  exact ((he.up.arc hj.up Reads.self.snd).and (he.up.arc Reads.self.snd hk.up)).neg

theorem Reads.tree {es : A → Edges} {u : A → Indices} (he : Reads es) (hu : Reads u) :
    Tests (fun a => TreeCheck (es a) (u a)) := by
  unfold TreeCheck
  refine Tests.and ?_ (Tests.and ?_ (Tests.and ?_ ?_))
  · apply Tests.all he
    exact (Reads.self.snd.fst.lt hu.fst.up).and (Reads.self.snd.snd.lt hu.fst.up)
  · apply Tests.all hu.snd
    exact (he.up.arc Reads.self.snd Reads.self.snd).neg
  · apply Tests.all hu.snd
    apply Tests.all hu.snd.up
    apply Tests.all hu.snd.up.up
    have e : Reads (fun p : ((A × ℕ) × ℕ) × ℕ => es p.1.1.1) := he.up.up.up
    exact (e.arc Reads.self.fst.fst.snd Reads.self.fst.snd).imp
      ((e.arc Reads.self.fst.snd Reads.self.snd).imp (e.arc Reads.self.fst.fst.snd Reads.self.snd))
  · apply Tests.all hu.snd
    apply Tests.all hu.snd.up
    apply Tests.all hu.snd.up.up
    have e : Reads (fun p : ((A × ℕ) × ℕ) × ℕ => es p.1.1.1) := he.up.up.up
    exact (e.immediate hu.snd.up.up.up Reads.self.fst.fst.snd Reads.self.fst.snd).imp
      ((e.immediate hu.snd.up.up.up Reads.self.fst.fst.snd Reads.self.snd).imp
        (Reads.self.fst.snd.eq Reads.self.snd))

end

/-! ### Checking a timetable -/

abbrev Table := List (List (ℕ × ℕ))
abbrev Cert := Indices × Indices × Table

def cell (T : Table) (j s : ℕ) : ℕ × ℕ := (T.getD j []).getD s (0, 0)

/-- The machine belongs to the stage, and the unit interval fits in the time window. -/
def Placed (i : Input) (j s : ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 < i.1 ∧ p.2 ∈ i.2.1.getD s [] ∧ ¬p.1 < i.2.2.1.getD j 0 ∧ p.1 < i.2.2.2.2

/-- Compare two operations for stage order, precedence and machine collisions. -/
def Compatible (es : Edges) (j s k t : ℕ) (p q : ℕ × ℕ) : Prop :=
  (j = k → s < t → p.1 < q.1) ∧ ((j, k) ∈ es → p.1 < q.1) ∧
    (p.2 = q.2 → p.1 = q.1 → j = k ∧ s = t)

def Runs (i : Input) (js ss : List ℕ) (T : Table) : Prop :=
  ∀ j ∈ js, ∀ s ∈ ss, Placed i j s (cell T j s) ∧
    ∀ k ∈ js, ∀ t ∈ ss, Compatible i.2.2.2.1 j s k t (cell T j s) (cell T k t)

def Accept (i : Input) (c : Cert) : Prop :=
  Valid i.2.2.1 c.1 ∧ Valid i.2.1 c.2.1 ∧ StageCheck i.1 i.2.1 c.2.1.2 ∧
    TreeCheck i.2.2.2.1 c.1 ∧ Runs i c.1.2 c.2.1.2 c.2.2

section

variable {A : Type} [BitstringEncoding A] {i : A → Input} {T : A → Table} {j s k t : A → ℕ}
  {p q : A → ℕ × ℕ}

theorem Reads.cellAt (hT : Reads T) (hj : Reads j) (hs : Reads s) :
    Reads (fun a => cell (T a) (j a) (s a)) := (hT.getD hj []).getD hs (0, 0)

theorem Reads.placed (hi : Reads i) (hj : Reads j) (hs : Reads s) (hp : Reads p) :
    Tests (fun a => Placed (i a) (j a) (s a) (p a)) :=
  (hp.snd.lt hi.fst).and ((hp.snd.mem (hi.snd.fst.getD hs [])).and
    ((hp.fst.lt (hi.snd.snd.fst.getD hj 0)).neg.and (hp.fst.lt hi.snd.snd.snd.snd)))

theorem Reads.compatible {es : A → Edges} (he : Reads es) (hj : Reads j) (hs : Reads s)
    (hk : Reads k) (ht : Reads t) (hp : Reads p) (hq : Reads q) :
    Tests (fun a => Compatible (es a) (j a) (s a) (k a) (t a) (p a) (q a)) :=
  ((hj.eq hk).imp ((hs.lt ht).imp (hp.fst.lt hq.fst))).and
    (((he.arc hj hk).imp (hp.fst.lt hq.fst)).and
      ((hp.snd.eq hq.snd).imp ((hp.fst.eq hq.fst).imp ((hj.eq hk).and (hs.eq ht)))))

theorem Reads.runs {js ss : A → List ℕ} (hi : Reads i) (hj : Reads js) (hs : Reads ss)
    (hT : Reads T) : Tests (fun a => Runs (i a) (js a) (ss a) (T a)) := by
  unfold Runs
  apply Tests.all hj
  apply Tests.all hs.up
  have rj : Reads (fun x : (A × ℕ) × ℕ => x.1.2) := Reads.self.fst.snd
  have rs : Reads (fun x : (A × ℕ) × ℕ => x.2) := Reads.self.snd
  have hp := hT.up.up.cellAt rj rs
  refine (hi.up.up.placed rj rs hp).and ?_
  apply Tests.all hj.up.up
  apply Tests.all hs.up.up.up
  exact hi.snd.snd.snd.fst.up.up.up.up.compatible rj.up.up rs.up.up Reads.self.fst.snd
    Reads.self.snd hp.up.up (hT.up.up.up.up.cellAt Reads.self.fst.snd Reads.self.snd)

end

theorem tests_accept : Tests (fun z : Input × Cert => Accept z.1 z.2) := by
  have hi : Reads (fun z : Input × Cert => z.1) := Reads.self.fst
  have hc : Reads (fun z : Input × Cert => z.2) := Reads.self.snd
  exact (hi.snd.snd.fst.valid hc.fst).and ((hi.snd.fst.valid hc.snd.fst).and
    ((hi.fst.stages hi.snd.fst hc.snd.fst.snd).and ((hi.snd.snd.snd.fst.tree hc.fst).and
      (hi.runs hc.fst.snd hc.snd.fst.snd hc.snd.snd))))

/-! ### Soundness and completeness on decoded instances -/

/-- With the two enumerations checked, the loops visit exactly the operations of the instance. -/
theorem accept_iff (i : Input) (c : Cert) :
    Accept i c ↔ c.1 = indices i.2.2.1.length ∧ c.2.1 = indices i.2.1.length ∧ WellFormed i ∧
      ∀ (j : Job i) (s : Stage i), Placed i j s (cell c.2.2 j s) ∧
        ∀ (k : Job i) (t : Stage i),
          Compatible i.2.2.2.1 j s k t (cell c.2.2 j s) (cell c.2.2 k t) := by
  simp only [Accept, valid_iff]
  refine and_congr_right fun hj => and_congr_right fun hs => ?_
  rw [hj, hs, treeCheck_iff]
  simp only [indices, stageCheck_iff, WellFormed, Runs, List.mem_range, Fin.forall_iff, and_assoc]

theorem sound {i : Input} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ MultipurposeFlowShopInTreeReleaseMakespanFeasible i := by
  obtain ⟨-, -, hw, hc⟩ := (accept_iff i c).mp h
  let σ (j : Job i) (s : Stage i) := (cell c.2.2 j s).1
  let a (j : Job i) (s : Stage i) : Fin i.1 := ⟨(cell c.2.2 j s).2, (hc j s).1.1⟩
  refine ⟨hw, σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s
    have hm := (hc j s).1.2.1
    rw [List.getD_eq_getElem _ _ s.isLt] at hm
    exact hm
  · intro j s hs
    exact ((hc j s).2 j ⟨s.val + 1, hs⟩).1 rfl (Nat.lt_succ_self _)
  · intro j s k t hne ha
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    intro ht
    obtain ⟨hj, hs⟩ := ((hc j s).2 k t).2.2 (congrArg Fin.val ha) ht
    exact hne (Prod.ext (Fin.ext hj) (Fin.ext hs))
  · intro j k hjk t
    exact Finset.sup_le_iff.mpr fun s _ => ((hc j s).2 k t).2.1 hjk
  · intro j s
    have hr := le_of_not_gt (hc j s).1.2.2.1
    rw [List.getD_eq_getElem _ _ j.isLt] at hr
    exact hr
  · intro j
    exact Finset.sup_le_iff.mpr fun s _ => (hc j s).1.2.2.2

theorem stage_order {r : ℕ} {f : Fin r → ℕ}
    (h : ∀ (s : Fin r) (hs : s.val + 1 < r), f s + 1 ≤ f ⟨s.val + 1, hs⟩) : StrictMono f := by
  cases r with
  | zero => exact fun s => Fin.elim0 s
  | succ r => exact Fin.strictMono_iff_lt_succ.mpr fun s => h s.castSucc s.succ.isLt

def certificate (i : Input) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) : Cert :=
  (indices i.2.2.1.length, indices i.2.1.length,
    List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s).val))

theorem complete {i : Input} {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin i.1}
    (hw : WellFormed i) (hs : IsPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 σ a)
    (hr : ∀ j s, releaseDate i j ≤ σ j s)
    (hd : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    Accept i (certificate i σ a) := by
  have lookup (j : Job i) (s : Stage i) :
      cell (certificate i σ a).2.2 j s = (σ j s, (a j s).val) := by
    simp [cell, certificate, List.getD]
  refine (accept_iff _ _).mpr ⟨rfl, rfl, hw, fun j s => ?_⟩
  rw [lookup]
  constructor
  · unfold Placed
    rw [List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ j.isLt]
    exact ⟨(a j s).isLt, hs.1.1 j s, not_lt.mpr (hr j s),
      Finset.sup_le_iff.mp (hd j) s (Finset.mem_univ _)⟩
  · intro k t
    rw [lookup]
    refine ⟨?_, fun hjk => Finset.sup_le_iff.mp (hs.2 j k hjk t) s (Finset.mem_univ _), ?_⟩
    · intro hj hst
      obtain rfl := Fin.ext hj
      exact stage_order (hs.1.2.1 j) hst
    · intro hm ht
      by_contra hne
      have hdis := hs.1.2.2 j s k t (fun e => hne ⟨congrArg (fun p => p.1.val) e,
        congrArg (fun p => p.2.val) e⟩) (Fin.ext hm)
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hdis
      exact hdis ht

/-! ### A cubic bound on the canonical witness -/

theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.2.2.1.length ≤ x.length + 1 ∧ i.2.1.length ≤ x.length + 1 ∧
      i.1.size ≤ x.length + 1 ∧ i.2.2.2.2.size ≤ x.length + 1 := by
  have size {b : Bits} {n : ℕ} (h : bitDecode b = some n) : n.size ≤ b.length + 1 := by
    have e : decodeNat b = n := Option.some.inj h
    rw [← e, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  obtain ⟨m, μ, rs, es, K⟩ := i
  obtain ⟨w, a, rfl, hm, ha⟩ := decoded_pair_parts hx
  obtain ⟨u, b, rfl, hu, hb⟩ := decoded_pair_parts ha
  obtain ⟨r, c, rfl, hr, hc⟩ := decoded_pair_parts hb
  obtain ⟨e, d, rfl, -, hd⟩ := decoded_pair_parts hc
  have := size hm
  have := size hd
  have := decoded_list_length_le hu
  have := decoded_list_length_le hr
  simp only [List.length_append, length_delimit]
  omega

theorem indices_size {n y : ℕ} (hn : n ≤ y) :
    (bitEncode (indices n)).length ≤ 2 * y + 1 + y * (2 * y + 1) := by
  have hl := bounded_nat_list_encode_length_le (List.range n) y
    (by simpa using hn) fun _ ha => (List.mem_range.mp ha).trans_le hn
  have hs : n.size ≤ y := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  change (delimit (bitEncode n) ++ bitEncode (List.range n)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

theorem table_axis_size {A : Type} [BitstringEncoding A] {n y b : ℕ} (f : Fin n → A)
    (hn : n ≤ y) (hf : ∀ j, (bitEncode (f j)).length ≤ b) :
    (bitEncode (List.ofFn f)).length ≤ y * (2 * b + 1) := by
  have bound (l : List A) (h : ∀ a ∈ l, (bitEncode a).length ≤ b) :
      (bitEncode l).length ≤ l.length * (2 * b + 1) := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      have := h a (by simp)
      have := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
      omega
  refine (bound _ ?_).trans (Nat.mul_le_mul_right _ (by simpa using hn))
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact hf j

theorem certificate_size {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} (a : Job i → Stage i → Fin i.1)
    (hd : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    (bitEncode (certificate i σ a)).length ≤ 45 * (x.length + 1) ^ 3 := by
  obtain ⟨hj, hs, hm, hk⟩ := input_bounds hx
  set y := x.length + 1
  have ht : (bitEncode (certificate i σ a).2.2).length ≤
      y * (2 * (y * (2 * (3 * y + 1) + 1)) + 1) := by
    refine table_axis_size _ hj fun j => table_axis_size _ hs fun s => ?_
    have ht : σ j s < i.2.2.2.2 := Finset.sup_le_iff.mp (hd j) s (Finset.mem_univ _)
    have h₁ : (σ j s).size ≤ y := (Nat.size_le_size ht.le).trans hk
    have h₂ : (a j s).val.size ≤ y := (Nat.size_le_size (a j s).isLt.le).trans hm
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only
    omega
  have h₁ := indices_size hj
  have h₂ := indices_size hs
  change (delimit (bitEncode (indices i.2.2.1.length)) ++
    (delimit (bitEncode (indices i.2.1.length)) ++ (bitEncode (certificate i σ a).2.2))).length ≤ _
  simp only [List.length_append, length_delimit]
  have hy : 1 ≤ y := Nat.succ_pos _
  have hy₂ := Nat.le_mul_of_pos_right y hy
  have hy₃ := Nat.le_mul_of_pos_right (y * y) hy
  nlinarith

/-! ### The verifier on arbitrary strings -/

theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ (i : Input) (c : Cert),
      bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨r, hr, sr⟩ := tests_accept
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hu := polyDecodable_prod hn hl
  have hi : PolyDecodable Input := polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hl)
    (polyDecodable_prod hl (polyDecodable_prod he hn)))
  have hc : PolyDecodable Cert :=
    polyDecodable_prod hu (polyDecodable_prod hu (polyDecodable_list he))
  let v (z : Bits × Bits) := (bitDecode (α := Input) z.1).isSome &&
    (bitDecode (α := Cert) z.2).isSome && r (delimit z.1 ++ z.2)
  refine ⟨v, ?_, fun x w => ?_⟩
  · have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
    have px := polyFirstFrame.comp unframe
    have pw := polyAfterFrame.comp unframe
    apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ px) (hc _ pw))
      ((polyPack px pw).comp hr))
    rintro ⟨x, w⟩
    have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [Function.comp_apply, h, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, v]
  · cases hx : bitDecode (α := Input) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c =>
        have h : bitDecode (delimit x ++ w) = some (i, c) := by
          rw [bitDecode_prod_eq, undelimit_delimit]
          simp [hx, hw]
        simpa [v, hx, hw] using sr _ _ h

/-- **`FMPM|intree; r_i; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem multipurposeFlowShopInTreeReleaseMakespan_mem_NP :
    multipurposeFlowShopInTreeReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 45 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [multipurposeFlowShopInTreeReleaseMakespanDec, hx, spec]
  | some i =>
    simp only [multipurposeFlowShopInTreeReleaseMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, hs, hr, hd⟩
      refine ⟨bitEncode (certificate i σ a), ?_, (spec _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, complete hw hs hr hd⟩⟩
      simpa using certificate_size hx a hd
    · rintro ⟨w, -, h⟩
      obtain ⟨i', c, he, -, hc⟩ := (spec x w).mp h
      obtain rfl := Option.some.inj (he.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan
