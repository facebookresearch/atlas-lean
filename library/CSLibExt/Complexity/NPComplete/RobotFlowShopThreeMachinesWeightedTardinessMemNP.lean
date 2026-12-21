/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-machine robot flow shop with total weighted tardiness belongs to NP

Delete globally idle time units to bound the five starts of each job. A certificate lists
these starts, transport lengths, tardiness, weighted cost and a binary multiplication trace.
Suffix counts and costs let the verifier distinguish even identical input jobs and check the
objective by local additions. All checks run on framed strings; none iterates over time units.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness

open ComplexityTheory BitstringEncoding Computability BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Reading and testing fields, including noncanonical encodings -/

section
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- The raw computation must work on *every* representation of the argument. Its result too
-- may be noncanonical. Decodability is checked separately, once, at the outermost level.
private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → (r s = true ↔ P a)

private theorem packed {s t : Bits} {a : A} {b : B} (ha : bitDecode s = some a)
    (hb : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, q) => match bitDecode p, bitDecode q with
      | some x, some y => some (x, y)
      | _, _ => none) = some (a, b)
  simp [ha, hb]

private theorem input (A : Type) [BitstringEncoding A] : Reads (fun x : A => x) :=
  ⟨id, polyDecode polyEncode, fun _ _ h => h⟩

private theorem fixed (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × C} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s a ha => (decode_pair_fields (e s a ha)).1⟩

private theorem Reads.snd {f : A → B × C} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s a ha => (decode_pair_fields (e s a ha)).2⟩

private theorem Reads.pair {f : A → B} {g : A → C} (h : Reads f) (k : Reads g) :
    Reads (fun x => (f x, g x)) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  exact ⟨_, polyPack hr ht, fun s a ha => packed (e s a ha) (d s a ha)⟩

private theorem Reads.cons {f : A → B} {g : A → List B} (h : Reads f) (k : Reads g) :
    Reads (fun x => f x :: g x) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyPack hr ht, fun s a ha => ?_⟩
  simp [decode_list_delimit, e s a ha, d s a ha]

private theorem Reads.finish {f : A → List B} (h : Reads f) (b : B) :
    Reads (fun x => f x ++ [b]) := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, polyAppend hr (polyConst (delimit (bitEncode b))), fun s a ha => ?_⟩
  have he := e s a ha
  change (undelimitBlocks (r s)).bind (List.mapM bitDecode) = some (f a) at he
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  have eq : r s ++ delimit (bitEncode b) = ((bs ++ [bitEncode b]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  change (undelimitBlocks (r s ++ delimit (bitEncode b))).bind (List.mapM bitDecode) = _
  rw [eq, undelimitBlocks_flatten_delimit]
  simp [List.mapM_append, hm]

-- The target field of the public PARTITION reduction contains the sum of its input list.
private theorem Reads.add {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Reads (fun x => f x + g x) := by
  obtain ⟨r, hr, e⟩ := h.cons (k.cons (fixed []))
  refine ⟨_, (hr.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, fun s a ha => ?_⟩
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, e s a ha,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, List.sum_cons, List.sum_nil, add_zero]
  exact bitDecode_bitEncode _

private theorem Reads.eq {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun x => f x = g x) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyNatEq hr ht, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r s) = f a from Option.some.inj (e s a ha),
    show decodeNat (t s) = g a from Option.some.inj (d s a ha)]

private theorem Reads.le {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun x => f x ≤ g x) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyNotB (polyNatLt ht hr), fun s a ha => ?_⟩
  simp [show decodeNat (r s) = f a from Option.some.inj (e s a ha),
    show decodeNat (t s) = g a from Option.some.inj (d s a ha)]

private theorem Tests.and {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun x => P x ∧ Q x) := by
  obtain ⟨_, hr, e⟩ := h
  obtain ⟨_, ht, d⟩ := k
  exact ⟨_, combine Bool.and hr ht, fun s a ha => by simp [e s a ha, d s a ha]⟩

private theorem Tests.or {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun x => P x ∨ Q x) := by
  obtain ⟨_, hr, e⟩ := h
  obtain ⟨_, ht, d⟩ := k
  exact ⟨_, combine Bool.or hr ht, fun s a ha => by simp [e s a ha, d s a ha]⟩

private theorem Tests.not {P : A → Prop} (h : Tests P) : Tests (fun x => ¬ P x) := by
  obtain ⟨_, hr, e⟩ := h
  exact ⟨_, polyNotB hr, fun s a ha => by simp [← e s a ha]⟩

private theorem checkEach {f : A → List B} (hf : Reads f) (P : A → B → Prop)
    (hP : Tests (fun p : A × B => P p.1 p.2)) : Tests (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨t, ht, d⟩ := hf
  obtain ⟨r, hr, e⟩ := hP
  let raw := fun c x => r (delimit c ++ x)
  have h : IsPolyTime (fun s => raw (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hr
  refine ⟨_, polyAllF h (show IsPolyTime (id : Bits → Bits) from polyDecode polyEncode) ht,
    fun s a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (d s a ha) (fun x b hb =>
    Bool.eq_iff_iff.mpr ((e _ _ (packed ha hb)).trans (iff_of_eq decide_eq_true_eq).symm))]
  simp

private theorem checkZip {f : A → List B} {g : A → List C} (hf : Reads f) (hg : Reads g)
    (P : A → B → C → Prop) (hP : Tests (fun p : A × B × C => P p.1 p.2.1 p.2.2)) :
    Tests (fun a => List.Forall₂ (P a) (f a) (g a)) := by
  classical
  obtain ⟨t, ht, d⟩ := hf
  obtain ⟨u, hu, j⟩ := hg
  obtain ⟨r, hr, e⟩ := hP
  let raw := fun c x y => r (delimit c ++ (delimit x ++ y))
  have h : IsPolyTime (fun s => raw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :=
    (polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))).comp hr
  refine ⟨_, polyAll2 h (show IsPolyTime (id : Bits → Bits) from polyDecode polyEncode) ht hu,
    fun s a ha => ?_⟩
  rw [all2_decode (Q := fun b c => decide (P a b c)) (d s a ha) (j s a ha)
    (fun x y b c hb hc => Bool.eq_iff_iff.mpr
      ((e _ _ (packed ha (packed hb hc))).trans (iff_of_eq decide_eq_true_eq).symm))]
  simp [List.forall₂_iff_zip, Prod.forall]

end

/-! ### Two local recurrences: multiplication and suffix accounting -/

-- Check each adjacent pair, including both endpoints, by two offset scans of the same list.
private def Walk {A : Type} (R : A → A → Prop) (u : A) (xs : List A) (v : A) : Prop :=
  List.Forall₂ R (u :: xs) (xs ++ [v])

private theorem walk_cons {A : Type} {R : A → A → Prop} {u x v : A} {xs : List A} :
    Walk R u (x :: xs) v ↔ R u x ∧ Walk R x xs v := List.forall₂_cons

private abbrev Trace := List (ℕ × ℕ)

-- Drop one bit of the weight and update its product with the tardiness `t`.
private def Digit (t : ℕ) (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 + q.1 ∧ p.2 = q.2 + q.2) ∨
  (p.1 = q.1 + q.1 + 1 ∧ p.2 = q.2 + q.2 + t)

private theorem product_of_walk {t : ℕ} {p : ℕ × ℕ} {xs : Trace}
    (h : Walk (Digit t) p xs (0, 0)) : p.2 = p.1 * t := by
  induction xs generalizing p with
  | nil =>
    have hs : Digit t p (0, 0) := (List.forall₂_cons.mp h).1
    rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  | cons q xs ih =>
    obtain ⟨hs, ht⟩ := walk_cons.mp h
    rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, ih ht, Nat.add_mul]

private theorem short_trace (w t : ℕ) :
    ∃ xs : Trace, Walk (Digit t) (w, w * t) xs (0, 0) ∧ xs.length ≤ w.size ∧
      ∀ p ∈ xs, p.1 ≤ w ∧ p.2 ≤ w * t := by
  induction w using Nat.binaryRec' with
  | zero => exact ⟨[], .cons (.inl ⟨rfl, by simp⟩) .nil, le_rfl, by simp⟩
  | bit b n hb ih =>
    obtain ⟨xs, hx, hl, hm⟩ := ih
    have hn : Nat.bit b n ≠ 0 := by
      rw [Nat.bit_val]
      cases b <;> simp at hb ⊢
      omega
    have hle : n ≤ Nat.bit b n := by rw [Nat.bit_val]; omega
    have hmul := Nat.mul_le_mul_right t hle
    refine ⟨(n, n * t) :: xs, walk_cons.mpr ⟨?_, hx⟩, ?_, ?_⟩
    · cases b
      · left; simp [two_mul, add_mul]
      · right; simp [two_mul, add_mul]
    · rw [List.length_cons, Nat.size_bit hn]
      exact Nat.succ_le_succ hl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact ⟨hle, hmul⟩
      · exact ⟨(hm _ h).1.trans hle, (hm _ h).2.trans hmul⟩

private abbrev Instance := RobotFlowShopThreeMachinesWeightedTardinessInstance
private abbrev Spec := ℕ × ℕ × ℕ × ℕ
private abbrev Starts := ℕ × ℕ × ℕ × ℕ × ℕ
-- Starts, transport lengths, tardiness bound, cost and multiplication trace.
private abbrev Record := Starts × (ℕ × ℕ) × ℕ × ℕ × Trace
-- Number of jobs including this one and cost of the jobs strictly after it.
private abbrev Row := (ℕ × ℕ) × Record
private abbrev Certificate := (ℕ × ℕ) × List Row

private def cost (r : Record) := r.2.2.2.1

private def Link (p q : Row) : Prop :=
  p.1.1 = q.1.1 + 1 ∧ p.1.2 = q.1.2 + cost q.2

private def dummy : Record := ((0, 0, 0, 0, 0), (0, 0), 0, 0, [])

private def Fits (s : Spec) (r : Record) : Prop :=
  let a := r.1.1
  let b := r.1.2.1
  let c := r.1.2.2.1
  let e := r.1.2.2.2.1
  let f := r.1.2.2.2.2
  r.2.1.1 = s.1 ∧ r.2.1.2 = s.2.1 ∧
    a + 1 ≤ b ∧ b + s.1 ≤ c ∧ c + 1 ≤ e ∧ e + s.2.1 ≤ f ∧
    f + 1 ≤ s.2.2.1 + r.2.2.1 ∧ Walk (Digit r.2.2.1) (s.2.2.2, cost r) r.2.2.2.2 (0, 0)

private def Apart (u d v l : ℕ) : Prop := d = 0 ∨ l = 0 ∨ u + d ≤ v ∨ v + l ≤ u

private def Separate (r s : Record) : Prop :=
  r.1.1 ≠ s.1.1 ∧ r.1.2.2.1 ≠ s.1.2.2.1 ∧ r.1.2.2.2.2 ≠ s.1.2.2.2.2 ∧
  Apart r.1.2.1 r.2.1.1 s.1.2.1 s.2.1.1 ∧
  Apart r.1.2.2.2.1 r.2.1.2 s.1.2.2.2.1 s.2.1.2 ∧
  Apart r.1.2.1 r.2.1.1 s.1.2.2.2.1 s.2.1.2

private def Accept (i : Instance) (w : Certificate) : Prop :=
  w.1.2 ≤ i.2 ∧ Walk Link (w.1, dummy) w.2 ((0, 0), dummy) ∧
  List.Forall₂ (fun s r => Fits s r.2) i.1 w.2 ∧
  ∀ p ∈ w.2, ∀ q ∈ w.2, p.1.1 = q.1.1 ∨ Separate p.2 q.2

private theorem testApart {A : Type} [BitstringEncoding A] {u d v l : A → ℕ}
    (hu : Reads u) (hd : Reads d) (hv : Reads v) (hl : Reads l) :
    Tests (fun a => Apart (u a) (d a) (v a) (l a)) :=
  (hd.eq (fixed 0)).or ((hl.eq (fixed 0)).or (((hu.add hd).le hv).or ((hv.add hl).le hu)))

private theorem testSeparate {A : Type} [BitstringEncoding A] {r s : A → Record}
    (hr : Reads r) (hs : Reads s) : Tests (fun a => Separate (r a) (s a)) := by
  have x := hr.fst
  have y := hs.fst
  have u := hr.snd.fst
  have v := hs.snd.fst
  exact (x.fst.eq y.fst).not.and <| (x.snd.snd.fst.eq y.snd.snd.fst).not.and <|
    (x.snd.snd.snd.snd.eq y.snd.snd.snd.snd).not.and <|
    (testApart x.snd.fst u.fst y.snd.fst v.fst).and <|
    (testApart x.snd.snd.snd.fst u.snd y.snd.snd.snd.fst v.snd).and
    (testApart x.snd.fst u.fst y.snd.snd.snd.fst v.snd)

private theorem testProduct {A : Type} [BitstringEncoding A] {t w c : A → ℕ} {xs : A → Trace}
    (ht : Reads t) (hw : Reads w) (hc : Reads c) (hx : Reads xs) :
    Tests (fun a => Walk (Digit (t a)) (w a, c a) (xs a) (0, 0)) := by
  apply checkZip ((hw.pair hc).cons hx) (hx.finish (0, 0)) (fun a => Digit (t a))
  have z := input (A × (ℕ × ℕ) × ℕ × ℕ)
  have p := z.snd.fst
  have q := z.snd.snd
  have u := q.fst.add q.fst
  have v := q.snd.add q.snd
  obtain ⟨r, hr, e⟩ := ht
  have h : Reads (fun a : A × (ℕ × ℕ) × ℕ × ℕ => t a.1) :=
    ⟨_, polyFirstFrame.comp hr, fun _ _ ha => e _ _ (decode_pair_fields ha).1⟩
  exact ((p.fst.eq u).and (p.snd.eq v)).or
    ((p.fst.eq (u.add (fixed 1))).and (p.snd.eq (v.add h)))

private theorem testFits {A : Type} [BitstringEncoding A] {s : A → Spec} {r : A → Record}
    (hs : Reads s) (hr : Reads r) : Tests (fun a => Fits (s a) (r a)) := by
  have x := hr.fst
  have u := hr.snd.fst
  have t := hr.snd.snd.fst
  have one : Reads (fun _ : A => 1) := fixed (1 : ℕ)
  exact (u.fst.eq hs.fst).and <| (u.snd.eq hs.snd.fst).and <|
    ((x.fst.add one).le x.snd.fst).and <| ((x.snd.fst.add hs.fst).le x.snd.snd.fst).and <|
    ((x.snd.snd.fst.add one).le x.snd.snd.snd.fst).and <|
    ((x.snd.snd.snd.fst.add hs.snd.fst).le x.snd.snd.snd.snd).and <|
    ((x.snd.snd.snd.snd.add one).le (hs.snd.snd.fst.add t)).and
    (testProduct t hs.snd.snd.snd hr.snd.snd.snd.fst hr.snd.snd.snd.snd)

private theorem testAccept : Tests (fun p : Instance × Certificate => Accept p.1 p.2) := by
  have z := input (Instance × Certificate)
  have rs := z.snd.snd
  refine (z.snd.fst.snd.le z.fst.snd).and (Tests.and ?_ (Tests.and ?_ ?_))
  · apply checkZip ((z.snd.fst.pair (fixed dummy)).cons rs) (rs.finish ((0, 0), dummy))
      (fun _ => Link)
    have h := (input ((Instance × Certificate) × Row × Row)).snd
    exact (h.fst.fst.fst.eq (h.snd.fst.fst.add (fixed 1))).and
      (h.fst.fst.snd.eq (h.snd.fst.snd.add h.snd.snd.snd.snd.snd.fst))
  · apply checkZip z.fst.fst rs (fun _ s r => Fits s r.2)
    have h := (input ((Instance × Certificate) × Spec × Row)).snd
    exact testFits h.fst h.snd.snd
  · apply checkEach rs (fun a p => ∀ q ∈ a.2.2, p.1.1 = q.1.1 ∨ Separate p.2 q.2)
    apply checkEach (input ((Instance × Certificate) × Row)).fst.snd.snd
      (fun a q => a.2.1.1 = q.1.1 ∨ Separate a.2.2 q.2)
    have h := input (((Instance × Certificate) × Row) × Row)
    exact (h.fst.snd.fst.fst.eq h.snd.fst.fst).or (testSeparate h.fst.snd.snd h.snd.snd)

/-! ### Soundness -/

open Finset

private theorem apart_iff {u d v l : ℕ} :
    Apart u d v l ↔ Disjoint (Ico u (u + d)) (Ico v (v + l)) := by
  simp only [Apart, disjoint_left, mem_Ico]
  constructor
  · intro h x hx hy
    omega
  · intro h
    by_contra! hn
    exact h (a := max u v) (by omega) (by omega)

private theorem accounting {p : Row} {xs : List Row} (h : Walk Link p xs ((0, 0), dummy)) :
    p.1.1 = xs.length + 1 ∧ p.1.2 = (xs.map fun r => cost r.2).sum ∧
    ∀ j : Fin xs.length, (xs.get j).1.1 + j.val = xs.length := by
  induction xs generalizing p with
  | nil =>
    have hp : Link p ((0, 0), dummy) := (List.forall₂_cons.mp h).1
    exact ⟨hp.1, hp.2, fun j => Fin.elim0 j⟩
  | cons r xs ih =>
    obtain ⟨⟨h₁, h₂⟩, ht⟩ := walk_cons.mp h
    obtain ⟨hl, hs, hi⟩ := ih ht
    refine ⟨by simp [h₁, hl], by simp [h₂, hs, add_comm], ?_⟩
    rintro ⟨_ | k, hk⟩
    · simpa using hl
    · rw [List.get_cons_succ]
      exact congrArg Nat.succ (hi ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem sound {i : Instance} {w : Certificate} (hw : Accept i w) :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible i := by
  obtain ⟨p, xs⟩ := w
  obtain ⟨hk, hw, hz, hp⟩ := hw
  change List.Forall₂ (fun s r => Fits s r.2) i.1 xs at hz
  obtain ⟨r, rfl⟩ : ∃ r : Job i → Row, xs = List.ofFn r := by
    refine ⟨_, (List.ofFn_get xs).symm.trans (List.ofFn_congr hz.length_eq.symm xs.get)⟩
  obtain ⟨-, hsum, hid⟩ := accounting hw
  have fit (j : Job i) : Fits (i.1.get j) (r j).2 := by
    simpa using hz.get j.isLt (by simp)
  have idx (j : Job i) : (r j).1.1 + j.val = i.1.length := by
    simpa using hid ⟨j.val, by simp⟩
  have sep (j k : Job i) (hne : j ≠ k) : Separate (r j).2 (r k).2 := by
    refine (hp (r j) (List.mem_ofFn.mpr ⟨j, rfl⟩) (r k)
      (List.mem_ofFn.mpr ⟨k, rfl⟩)).resolve_left ?_
    intro he
    apply hne
    exact Fin.ext (by have := idx j; have := idx k; omega)
  refine ⟨fun j => (r j).2.1.1, fun j => (r j).2.1.2.1, fun j => (r j).2.1.2.2.1,
    fun j => (r j).2.1.2.2.2.1, fun j => (r j).2.1.2.2.2.2, ?_, ?_⟩
  · refine ⟨fun j => ?_, fun j k he => ?_, fun j k he => ?_, fun j k he => ?_,
      fun j k hn => ?_, fun j k hn => ?_, fun j k => ?_⟩
    · obtain ⟨-, -, ha, hb, hc, he, -⟩ := fit j
      exact ⟨ha, hb, hc, he⟩
    · exact by_contra fun hn => (sep j k hn).1 he
    · exact by_contra fun hn => (sep j k hn).2.1 he
    · exact by_contra fun hn => (sep j k hn).2.2.1 he
    · rw [← (fit j).1, ← (fit k).1]
      exact apart_iff.mp (sep j k hn).2.2.2.1
    · rw [← (fit j).2.1, ← (fit k).2.1]
      exact apart_iff.mp (sep j k hn).2.2.2.2.1
    · by_cases hn : j = k
      · subst k
        obtain ⟨-, -, -, hb, hc, -⟩ := fit j
        exact apart_iff.mp (.inr (.inr (.inl (hb.trans (Nat.le_of_succ_le hc)))))
      rw [← (fit j).1, ← (fit k).2.1]
      exact apart_iff.mp (sep j k hn).2.2.2.2.2
  · change p.2 = ((List.ofFn r).map fun x => cost x.2).sum at hsum
    rw [List.map_ofFn, List.sum_ofFn] at hsum
    refine le_trans (b := ∑ j, cost (r j).2) (sum_le_sum fun j _ => ?_) (hsum.symm.le.trans hk)
    obtain ⟨-, -, -, -, -, -, ht, hm⟩ := fit j
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr ht)).trans (product_of_walk hm).symm.le

/-! ### Deleting idle time -/

private def clock (S : Finset ℕ) (t : ℕ) := (S ∩ range t).card

private theorem clock_gap {S : Finset ℕ} {u d v : ℕ} (hs : Ico u (u + d) ⊆ S)
    (h : u + d ≤ v) : clock S u + d ≤ clock S v := by
  have hd : Disjoint (S ∩ range u) (Ico u (u + d)) := by
    simp only [disjoint_left, mem_inter, mem_range, mem_Ico]
    omega
  have hsub : (S ∩ range u) ∪ Ico u (u + d) ⊆ S ∩ range v := by
    intro t ht
    simp only [mem_union, mem_inter, mem_range, mem_Ico] at ht ⊢
    rcases ht with ⟨ht, hl⟩ | ht
    · exact ⟨ht, by omega⟩
    · exact ⟨hs (mem_Ico.mpr ht), by omega⟩
  simpa [clock, card_union_of_disjoint hd] using card_le_card hsub

private theorem clock_inj {S : Finset ℕ} {A : Type} {a : A → ℕ} (ha : Function.Injective a)
    (hs : ∀ j, Ico (a j) (a j + 1) ⊆ S) : Function.Injective (fun j => clock S (a j)) := by
  intro j k he
  apply ha
  change clock S (a j) = clock S (a k) at he
  rcases lt_trichotomy (a j) (a k) with h | h | h
  · have := clock_gap (hs j) h
    omega
  · exact h
  · have := clock_gap (hs k) h
    omega

private theorem clock_disjoint {S : Finset ℕ} {u d v l : ℕ}
    (hu : Ico u (u + d) ⊆ S) (hv : Ico v (v + l) ⊆ S)
    (h : Disjoint (Ico u (u + d)) (Ico v (v + l))) :
    Disjoint (Ico (clock S u) (clock S u + d)) (Ico (clock S v) (clock S v + l)) := by
  apply apart_iff.mp
  rcases apart_iff.mpr h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (clock_gap hu h)))
  · exact .inr (.inr (.inr (clock_gap hv h)))

private def horizon (i : Instance) := ∑ j : Job i, (3 + (i.1.get j).1 + (i.1.get j).2.1)

private theorem compress {i : Instance}
    (h : RobotFlowShopThreeMachinesWeightedTardinessFeasible i) :
    ∃ a b c e f, IsRobotSchedule i a b c e f ∧
      (∑ j, (i.1.get j).2.2.2 * (f j + 1 - (i.1.get j).2.2.1)) ≤ i.2 ∧
      ∀ j, f j ≤ horizon i := by
  obtain ⟨a, b, c, e, f, ⟨ho, ha, hc, hf, hb, he, hbe⟩, hk⟩ := h
  let B j := Ico (b j) (b j + (i.1.get j).1)
  let E j := Ico (e j) (e j + (i.1.get j).2.1)
  let busy j := insert (a j) (insert (c j) (insert (f j) (B j ∪ E j)))
  let S := univ.biUnion busy
  have sub (j : Job i) : busy j ⊆ S := fun _ ht => mem_biUnion.mpr ⟨j, mem_univ _, ht⟩
  have ha' (j) : Ico (a j) (a j + 1) ⊆ S := by
    apply Subset.trans _ (sub j)
    simp [Nat.Ico_succ_singleton, busy]
  have hc' (j) : Ico (c j) (c j + 1) ⊆ S := by
    apply Subset.trans _ (sub j)
    simp [Nat.Ico_succ_singleton, busy]
  have hf' (j) : Ico (f j) (f j + 1) ⊆ S := by
    apply Subset.trans _ (sub j)
    simp [Nat.Ico_succ_singleton, busy]
  have hb' (j) : B j ⊆ S := fun _ ht => sub j (by simp [busy, ht])
  have he' (j) : E j ⊆ S := fun _ ht => sub j (by simp [busy, ht])
  refine ⟨clock S ∘ a, clock S ∘ b, clock S ∘ c, clock S ∘ e, clock S ∘ f,
    ⟨fun j => ?_, clock_inj ha ha', clock_inj hc hc', clock_inj hf hf',
      fun j k hn => clock_disjoint (hb' j) (hb' k) (hb j k hn),
      fun j k hn => clock_disjoint (he' j) (he' k) (he j k hn),
      fun j k => clock_disjoint (hb' j) (he' k) (hbe j k)⟩, ?_, ?_⟩
  · obtain ⟨x, y, z, w⟩ := ho j
    exact ⟨clock_gap (ha' j) x, clock_gap (hb' j) y, clock_gap (hc' j) z, clock_gap (he' j) w⟩
  · apply le_trans _ hk
    refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ?_ _)
    exact Nat.succ_le_succ ((card_le_card inter_subset_right).trans (card_range _).le)
  · intro j
    refine le_trans (b := S.card) (card_le_card inter_subset_left) ?_
    apply card_biUnion_le.trans
    refine sum_le_sum fun k _ => ?_
    have h₁ := card_insert_le (a k) (insert (c k) (insert (f k) (B k ∪ E k)))
    have h₂ := card_insert_le (c k) (insert (f k) (B k ∪ E k))
    have h₃ := card_insert_le (f k) (B k ∪ E k)
    have h₄ := card_union_le (B k) (E k)
    have h₅ : (B k).card = (i.1.get k).1 := by simp [B]
    have h₆ : (E k).card = (i.1.get k).2.1 := by simp [E]
    unfold busy
    omega

/-! ### Bit bounds -/

-- Include a possible extra high bit when the last payload bit is false.
private theorem instance_bounds {x : Bits} {i : Instance} (h : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.size ≤ x.length + 1 ∧
    ∀ j : Job i, (i.1.get j).1.size ≤ x.length + 1 ∧
      (i.1.get j).2.1.size ≤ x.length + 1 ∧ (i.1.get j).2.2.2.size ≤ x.length + 1 := by
  have num {s : Bits} {k : ℕ} (hs : bitDecode s = some k) : k.size ≤ s.length + 1 := by
    have he : decodeNat s = k := Option.some.inj hs
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he, length_encodeNat]
      using Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  have hx := length_frames x
  refine ⟨(decoded_list_length_le h₁).trans (by omega), (num h₂).trans (by omega), fun j => ?_⟩
  let width (s : Spec) := max s.1.size (max s.2.1.size s.2.2.2.size) - 1
  have hb : (i.1.map width).sum ≤ (firstFrame x).length := by
    refine sum_le_of_decode width (fun b a ha => ?_) h₁
    obtain ⟨hu, hr⟩ := decode_pair_fields ha
    obtain ⟨hv, ht⟩ := decode_pair_fields hr
    have hw := (decode_pair_fields ht).2
    have := length_frames b
    have := length_frames (afterFrame b)
    have := length_frames (afterFrame (afterFrame b))
    apply Nat.sub_le_iff_le_add.mpr
    exact max_le ((num hu).trans (by omega))
      (max_le ((num hv).trans (by omega)) ((num hw).trans (by omega)))
  have hj : width (i.1.get j) ≤ (i.1.map width).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.get_mem _ j, rfl⟩)
  have hs := Nat.sub_le_iff_le_add.mp (hj.trans hb)
  exact max_le_iff.mp (hs.trans (by omega)) |>.imp_right max_le_iff.mp

private theorem horizon_size {x : Bits} {i : Instance} (h : bitDecode x = some i) :
    (horizon i + 1).size ≤ 2 * x.length + 4 := by
  obtain ⟨hl, -, hj⟩ := instance_bounds h
  have hb : horizon i ≤ i.1.length * 2 ^ (x.length + 3) := by
    have hs : horizon i ≤ ∑ _j : Job i, 2 ^ (x.length + 3) := by
      refine sum_le_sum fun j _ => ?_
      have hu := Nat.size_le.mp (hj j).1
      have hv := Nat.size_le.mp (hj j).2.1
      rw [show x.length + 3 = x.length + 1 + 2 by omega, pow_add]
      have : 0 < 2 ^ (x.length + 1) := by positivity
      omega
    simpa [Job] using hs
  have hh : horizon i < 2 ^ (2 * x.length + 3) := by
    rw [show 2 * x.length + 3 = x.length + (x.length + 3) by omega, pow_add]
    exact hb.trans_lt (Nat.mul_lt_mul_of_lt_of_le (hl.trans_lt Nat.lt_two_pow_self) le_rfl
      (by positivity))
  rw [Nat.size_le, pow_succ]
  omega

private theorem pair_length {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (p : A × B) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, length_delimit]

private theorem framed_length {A : Type} [BitstringEncoding A] {xs : List A} {n m : ℕ}
    (hl : xs.length ≤ n) (hm : ∀ a ∈ xs, (bitEncode a).length ≤ m) :
    (bitEncode xs).length ≤ n * (2 * m + 1) := by
  change ((xs.map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * m + 1) ?_).trans ?_
  · simpa using hm
  · simpa using Nat.mul_le_mul_right (2 * m + 1) hl

private def recordBound (m : ℕ) := 32 * m + 16 + m * (2 * (3 * m + 1) + 1)

private theorem record_length {a b c e f u v t z m : ℕ} {xs : Trace}
    (ha : a.size ≤ m) (hb : b.size ≤ m) (hc : c.size ≤ m) (he : e.size ≤ m)
    (hf : f.size ≤ m) (hu : u.size ≤ m) (hv : v.size ≤ m) (ht : t.size ≤ m)
    (hz : z.size ≤ m) (hl : xs.length ≤ m) (hx : ∀ p ∈ xs, p.1.size ≤ m ∧ p.2.size ≤ m) :
    (bitEncode (((a, b, c, e, f), (u, v), t, z, xs) : Record)).length ≤ recordBound m := by
  have hs : (bitEncode xs).length ≤ m * (2 * (3 * m + 1) + 1) := by
    refine framed_length hl fun p hp => ?_
    rw [bitEncode_pair_nat_length]
    obtain ⟨h₁, h₂⟩ := hx p hp
    omega
  simp only [pair_length, length_bitEncode, recordBound]
  omega

/-! ### Supplying the suffix fields -/

private def stamp : List Record → List Row
  | [] => []
  | r :: xs => ((xs.length + 1, (xs.map cost).sum), r) :: stamp xs

private theorem stamp_map (xs : List Record) : (stamp xs).map Prod.snd = xs := by
  induction xs <;> simp [stamp, *]

private theorem stamp_walk (xs : List Record) (r : Record) :
    Walk Link ((xs.length + 1, (xs.map cost).sum), r) (stamp xs) ((0, 0), dummy) := by
  induction xs generalizing r with
  | nil => exact .cons ⟨rfl, rfl⟩ .nil
  | cons a xs ih =>
    rw [stamp, walk_cons]
    exact ⟨⟨rfl, by simp [add_comm]⟩, ih a⟩

private def issue (xs : List Record) : Certificate :=
  ((xs.length + 1, (xs.map cost).sum), stamp xs)

private theorem issue_accept {i : Instance} (r : Job i → Record)
    (hfit : ∀ j, Fits (i.1.get j) (r j)) (hsep : ∀ j k, j ≠ k → Separate (r j) (r k))
    (hk : ∑ j, cost (r j) ≤ i.2) : Accept i (issue (List.ofFn r)) := by
  let rows := stamp (List.ofFn r)
  have hm : rows.map Prod.snd = List.ofFn r := stamp_map _
  have hl : rows.length = i.1.length := by simpa using congrArg List.length hm
  have hr (j : Fin rows.length) : (rows.get j).2 = r (j.cast hl) := by
    have h := congrArg (fun l => l[j.val]?) hm
    change rows[j.val].2 = r ⟨j.val, by omega⟩
    simpa [j.isLt, show j.val < i.1.length by omega] using h
  refine ⟨?_, stamp_walk _ _, ?_, ?_⟩
  · simpa [issue, List.map_ofFn, List.sum_ofFn, Function.comp_def] using hk
  · change List.Forall₂ (fun s p => Fits s p.2) i.1 rows
    refine List.forall₂_of_length_eq_of_get hl.symm fun k hk hk' => ?_
    rw [hr]
    exact hfit ⟨k, hk⟩
  · change ∀ p ∈ rows, ∀ q ∈ rows, p.1.1 = q.1.1 ∨ Separate p.2 q.2
    intro p hp q hq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hq
    by_cases h : j = k
    · exact .inl (by rw [h])
    · right
      rw [hr, hr]
      exact hsep _ _ (fun he => h (Fin.ext (congrArg (@Fin.val i.1.length) he)))

private theorem stamp_length {xs : List Record} {m : ℕ} (hl : xs.length ≤ m)
    (hs : (xs.map cost).sum.size ≤ m) (hb : ∀ r ∈ xs, (bitEncode r).length ≤ recordBound m) :
    ∀ p ∈ stamp xs, (bitEncode p).length ≤ 6 * m + 3 + recordBound m := by
  induction xs with
  | nil => simp [stamp]
  | cons a xs ih =>
    rw [List.length_cons] at hl
    simp only [List.map_cons, List.sum_cons] at hs
    have ht := (Nat.size_le_size (Nat.le_add_left (xs.map cost).sum (cost a))).trans hs
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [pair_length, bitEncode_pair_nat_length]
      have hn : (xs.length + 1).size ≤ m :=
        (Nat.size_le.mpr Nat.lt_two_pow_self).trans hl
      have := hb a List.mem_cons_self
      dsimp only
      omega
    · exact ih (Nat.le_of_succ_le hl) ht (fun r hr => hb _ (List.mem_cons_of_mem _ hr)) p hp

open Polynomial

private noncomputable def budget : Polynomial ℕ :=
  let m := 2 * X + 4
  let b := 32 * m + 16 + m * (2 * (3 * m + 1) + 1)
  6 * m + 3 + X * (2 * (6 * m + 3 + b) + 1)

private theorem issue_length {xs : List Record} {n : ℕ} (hl : xs.length ≤ n)
    (hs : (xs.map cost).sum.size ≤ 2 * n + 4)
    (hb : ∀ r ∈ xs, (bitEncode r).length ≤ recordBound (2 * n + 4)) :
    (bitEncode (issue xs)).length ≤ budget.eval n := by
  have hn : (xs.length + 1).size ≤ 2 * n + 4 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hr : (stamp xs).length ≤ n := by
    have he := congrArg List.length (stamp_map xs)
    simpa only [List.length_map] using he.le.trans hl
  have hh := framed_length hr (stamp_length (by omega) hs hb)
  rw [issue, pair_length, bitEncode_pair_nat_length]
  simp only [budget, eval_add, eval_mul, eval_ofNat, eval_one, eval_X, recordBound] at hh ⊢
  omega

/-! ### Completeness -/

private theorem complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (h : RobotFlowShopThreeMachinesWeightedTardinessFeasible i) :
    ∃ w, (bitEncode w).length ≤ budget.eval x.length ∧ Accept i w := by
  obtain ⟨a, b, c, e, f, ⟨ho, ha, hc, hf, hb, he, hbe⟩, hk, hbound⟩ := compress h
  let s := i.1.get
  let t (j : Job i) := f j + 1 - (s j).2.2.1
  let z (j : Job i) := (s j).2.2.2 * t j
  choose trace hm hl hp using fun j => short_trace (s j).2.2.2 (t j)
  let r (j : Job i) : Record :=
    ((a j, b j, c j, e j, f j), ((s j).1, (s j).2.1), t j, z j, trace j)
  refine ⟨issue (List.ofFn r), ?_, issue_accept r ?_ ?_ hk⟩
  · obtain ⟨hn, hK, hj⟩ := instance_bounds hx
    apply issue_length (by simpa using hn)
    · rw [List.map_ofFn, List.sum_ofFn]
      exact (Nat.size_le_size hk).trans (by omega)
    intro p hmem
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
    obtain ⟨hu, hv, hw⟩ := hj j
    let m := 2 * x.length + 4
    have small (d : ℕ) (hd : d ≤ horizon i + 1) : d.size ≤ m :=
      (Nat.size_le_size hd).trans (horizon_size hx)
    have hz : z j ≤ i.2 := (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hk
    have hzm : (z j).size ≤ m := (Nat.size_le_size hz).trans (by unfold m; omega)
    have hwm : (s j).2.2.2.size ≤ m := hw.trans (by unfold m; omega)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ho j
    have h₅ := hbound j
    refine record_length (small (a j) (by omega)) (small (b j) (by omega))
      (small (c j) (by omega)) (small (e j) (by omega)) (small (f j) (by omega))
      (hu.trans (by omega)) (hv.trans (by omega))
      (small (t j) (by unfold t; omega)) hzm ((hl j).trans hwm) ?_
    intro q hq
    exact ⟨(Nat.size_le_size (hp j q hq).1).trans hwm,
      (Nat.size_le_size (hp j q hq).2).trans hzm⟩
  · intro j
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ho j
    exact ⟨rfl, rfl, h₁, h₂, h₃, h₄, Nat.sub_le_iff_le_add'.mp le_rfl, hm j⟩
  · intro j k hn
    exact ⟨fun h => hn (ha h), fun h => hn (hc h), fun h => hn (hf h),
      apart_iff.mpr (hb j k hn), apart_iff.mpr (he j k hn), apart_iff.mpr (hbe j k)⟩

/-! ### The verifier on arbitrary pairs of strings -/

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨r, hr, hspec⟩ := testAccept
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hp))) hn
  have ht : PolyDecodable Starts := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn hp))
  have hd : PolyDecodable Record := polyDecodable_prod ht (polyDecodable_prod hp
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hp))))
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod hp (polyDecodable_list (polyDecodable_prod hp hd))
  let V (p : Bits × Bits) := (bitDecode (α := Instance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome && r (delimit p.1 ++ p.2)
  refine ⟨V, ?_, ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have h₁ := polyFirstFrame.comp hu
    have h₂ := polyAfterFrame.comp hu
    apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ h₁) (hc _ h₂))
      ((polyPack h₁ h₂).comp hr))
    rintro ⟨x, w⟩
    have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp [hp, unframeBits_encode, V]
  · intro x w
    cases hx : bitDecode (α := Instance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [V, hw]
      | some c => simp [V, hx, hw, hspec _ _ (packed hx hw)]

/-- **ROBOT FLOW SHOP, TOTAL WEIGHTED TARDINESS `F3;R1|p_ij=1;t_ik|Σw_iT_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesWeightedTardiness_mem_NP :
    robotFlowShopThreeMachinesWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hV, hv⟩ := verifier
  refine ⟨budget, V, hV, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := Instance) x with
    | none => simp [robotFlowShopThreeMachinesWeightedTardinessDec, hx] at h
    | some i =>
      have hi : RobotFlowShopThreeMachinesWeightedTardinessFeasible i := by
        simpa [robotFlowShopThreeMachinesWeightedTardinessDec, hx] using h
      obtain ⟨c, hl, hc⟩ := complete hx hi
      exact ⟨bitEncode c, hl, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, hc⟩⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hx, -, hc⟩ := (hv _ _).mp hw
    simpa [robotFlowShopThreeMachinesWeightedTardinessDec, hx] using sound hc

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
