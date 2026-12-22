/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HiroimonoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.CookLevin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# HIROIMONO belongs to NP

The certificate labels each pickup with its time, starting at zero. To compare signed
coordinates given as differences `p - q`, translate the entire grid by a common offset `d`.
For each coordinate the certificate supplies a natural `u` and a common sum `s`; the checks
`u + q = s` and `p + d = s` identify `u - d` with the input coordinate. All remaining
geometric tests use only comparisons of the translated coordinates.

The time labels must include the last time and be closed under predecessors down to zero.
Different times must represent different stones. Thus taking one representative per time
already gives a permutation of the input. Triples of entries suffice to check both the
stones passed over and the prohibition on reversing direction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Hiroimono

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Composing checks on possibly noncanonical encodings -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- On any raw representation of the argument, extract a representation of a field.
private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧
    ∀ {s a}, bitDecode s = some a → bitDecode (g s) = some (f a)

-- The test need only agree with the predicate on successfully decoded inputs.
private def Tests (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧
    ∀ {s a}, bitDecode s = some a → (g s = true ↔ P a)

private theorem selfRead (α : Type) [BitstringEncoding α] : Reads (fun a : α => a) :=
  ⟨id, polyDecode polyEncode, fun h => h⟩

private theorem Reads.left {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun h => (decode_pair_fields (he h)).1⟩

private theorem Reads.right {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun h => (decode_pair_fields (he h)).2⟩

private theorem natRead (n : ℕ) : Reads (fun _ : α => n) :=
  ⟨_, polyConst (bitEncode n), fun _ => bitDecode_bitEncode n⟩

variable {P Q : α → Prop}

private theorem Tests.conj (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, combine Bool.and hp hq, fun h => by rw [Bool.and_eq_true, ep h, eq h]⟩

private theorem Tests.disj (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∨ Q x) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, combine Bool.or hp hq, fun h => by rw [Bool.or_eq_true, ep h, eq h]⟩

private theorem Tests.neg (hp : Tests P) : Tests (fun x => ¬P x) := by
  obtain ⟨p, hp, ep⟩ := hp
  exact ⟨_, polyNotB hp, fun h => by simp [← ep h]⟩

private theorem Tests.iffOf (hp : Tests P) (h : ∀ a, P a ↔ Q a) : Tests Q :=
  funext (fun a => propext (h a)) ▸ hp

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x → Q x) :=
  (hp.neg.disj hq).iffOf fun _ => imp_iff_not_or.symm

variable {f g k : α → ℕ}

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Tests (fun a => f a = g a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyNatEq hp hq, fun h => by
    rw [decide_eq_true_eq, Option.some.inj (ep h), Option.some.inj (eq h)]⟩

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Tests (fun a => f a < g a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyNatLt hp hq, fun h => by
    rw [decide_eq_true_eq, Option.some.inj (ep h), Option.some.inj (eq h)]⟩

private theorem Reads.sumEq (hf : Reads f) (hg : Reads g) (hk : Reads k) :
    Tests (fun a => f a + g a = k a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  obtain ⟨r, hr, er⟩ := hk
  exact ⟨_, ResourceConstrainedScheduling.polyAddEq hp hq hr, fun h => by
    rw [decide_eq_true_eq, Option.some.inj (ep h), Option.some.inj (eq h), Option.some.inj (er h)]⟩

private theorem Reads.succEq (hf : Reads f) (hg : Reads g) : Tests (fun a => f a + 1 = g a) :=
  hf.sumEq (natRead 1) hg

variable {l : α → List β}

private theorem Reads.lengthEq (hl : Reads l) (hf : Reads f) :
    Tests (fun a => (l a).length = f a) := by
  obtain ⟨p, hp, ep⟩ := hl
  obtain ⟨q, hq, eq⟩ := hf
  exact ⟨_, polyFrameCountEq hq hp, fun h => by
    rw [frameCountEq_decode (ep h), decide_eq_true_eq, Option.some.inj (eq h)]⟩

private theorem decodePack {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ x y).mpr rfl]
  simp [hx, hy]

private theorem Reads.allMem (hl : Reads l) {R : α × β → Prop} (hr : Tests R) :
    Tests (fun a => ∀ b ∈ l a, R (a, b)) := by
  classical
  obtain ⟨p, hp, ep⟩ := hl
  obtain ⟨q, hq, eq⟩ := hr
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := fun s b => q (delimit s ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hq) hi hp, ?_⟩
  intro s a ha
  rw [allF_decode (Q := fun b => decide (R (a, b))) (ep ha) (fun t b hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, eq (decodePack ha hb)])]
  simp

private theorem Reads.someMem (hl : Reads l) {R : α × β → Prop} (hr : Tests R) :
    Tests (fun a => ∃ b ∈ l a, R (a, b)) :=
  (hl.allMem hr.neg).neg.iffOf fun _ => by simp

end

/-! ### The time-labelled pickups -/

private abbrev PointCode := (ℕ × ℕ) × (ℕ × ℕ)

-- The pickup time, the translated coordinates, and the two common sums.
private abbrev Entry := ℕ × (ℕ × ℕ) × (ℕ × ℕ)

-- The number of stones, the translation, and the table of pickups.
private abbrev Certificate := ℕ × ℕ × List Entry

private def pos (d : ℕ) (a : Entry) : ℤ × ℤ :=
  ((a.2.1.1 : ℤ) - d, (a.2.1.2 : ℤ) - d)

private def Matches (d : ℕ) (a : Entry) (p : PointCode) : Prop :=
  p.1.1 + d = a.2.2.1 ∧ a.2.1.1 + p.1.2 = a.2.2.1 ∧
  p.2.1 + d = a.2.2.2 ∧ a.2.1.2 + p.2.2 = a.2.2.2

private def Moves (d : ℕ) (L : List Entry) (a b : Entry) : Prop :=
  (pos d a = pos d b → a.1 = b.1) ∧
  (a.1 + 1 = b.1 →
    ((pos d a).1 = (pos d b).1 ∨ (pos d a).2 = (pos d b).2) ∧
    ∀ c ∈ L, (StrictlyBetween (pos d a) (pos d b) (pos d c) → c.1 < a.1) ∧
      (c.1 + 1 = a.1 → direction (pos d c) (pos d a) ≠ -direction (pos d a) (pos d b)))

private def Check (i : HiroimonoInstance) (n d : ℕ) (L : List Entry) : Prop :=
  i.length = n ∧ (∃ a ∈ L, a.1 + 1 = n) ∧
    ∀ a ∈ L, (a.1 = 0 ∨ ∃ c ∈ L, c.1 + 1 = a.1) ∧
      (∃ p ∈ i, Matches d a p) ∧ ∀ b ∈ L, Moves d L a b

-- Opposite consecutive displacements have equal signs when both are directed into the
-- middle point. This includes a zero displacement along one axis.
private theorem sign_iff (x y z : ℤ) :
    (y - x).sign = -(z - y).sign ↔
      (x < y ∧ z < y) ∨ (y < x ∧ y < z) ∨ (x = y ∧ z = y) := by
  rcases lt_trichotomy x y with h | h | h <;> rcases lt_trichotomy z y with k | k | k <;>
    simp [h, k, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg] <;> omega

section

variable {α : Type} [BitstringEncoding α] {d : α → ℕ} {a b c : α → Entry}

private theorem testMatches {p : α → PointCode} (hd : Reads d) (ha : Reads a) (hp : Reads p) :
    Tests (fun x => Matches (d x) (a x) (p x)) :=
  (hp.left.left.sumEq hd ha.right.right.left).conj
    ((ha.right.left.left.sumEq hp.left.right ha.right.right.left).conj
      ((hp.right.left.sumEq hd ha.right.right.right).conj
        (ha.right.left.right.sumEq hp.right.right ha.right.right.right)))

private theorem testBetween (d : α → ℕ) (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests (fun x => StrictlyBetween (pos (d x) (a x)) (pos (d x) (b x)) (pos (d x) (c x))) := by
  have axis {f g k : α → ℕ} (hf : Reads f) (hg : Reads g) (hk : Reads k) :=
    ((hf.lt hk).disj (hg.lt hk)).conj ((hk.lt hf).disj (hk.lt hg))
  have X := ha.right.left.left
  have Y := ha.right.left.right
  have U := hb.right.left.left
  have V := hb.right.left.right
  have S := hc.right.left.left
  have T := hc.right.left.right
  refine (((X.eq U).conj ((S.eq X).conj (axis Y V T))).disj
    ((Y.eq V).conj ((T.eq Y).conj (axis X U S)))).iffOf fun x => ?_
  simp [StrictlyBetween, pos, min_lt_iff, lt_max_iff]

private theorem testReverse (d : α → ℕ) (hc : Reads c) (ha : Reads a) (hb : Reads b) :
    Tests (fun x => direction (pos (d x) (c x)) (pos (d x) (a x)) =
      -direction (pos (d x) (a x)) (pos (d x) (b x))) := by
  have axis {f g k : α → ℕ} (hf : Reads f) (hg : Reads g) (hk : Reads k) :=
    ((hf.lt hg).conj (hk.lt hg)).disj
      (((hg.lt hf).conj (hg.lt hk)).disj ((hf.eq hg).conj (hk.eq hg)))
  refine ((axis hc.right.left.left ha.right.left.left hb.right.left.left).conj
    (axis hc.right.left.right ha.right.left.right hb.right.left.right)).iffOf fun x => ?_
  simp only [direction, Prod.mk.injEq, Prod.neg_mk, sign_iff]
  simp [pos]

private theorem testMoves {L : α → List Entry} (d : α → ℕ)
    (hl : Reads L) (ha : Reads a) (hb : Reads b) :
    Tests (fun x => Moves (d x) (L x) (a x) (b x)) := by
  have hx := ha.right.left.left.eq hb.right.left.left
  have hy := ha.right.left.right.eq hb.right.left.right
  have same : Tests (fun x => pos (d x) (a x) = pos (d x) (b x)) :=
    (hx.conj hy).iffOf fun _ => by simp [pos]
  have line : Tests (fun x => (pos (d x) (a x)).1 = (pos (d x) (b x)).1 ∨
      (pos (d x) (a x)).2 = (pos (d x) (b x)).2) :=
    (hx.disj hy).iffOf fun _ => by simp [pos]
  have liftRead {f : α → Entry} (hf : Reads f) : Reads (fun t : α × Entry => f t.1) := by
    obtain ⟨p, hp, ep⟩ := hf
    exact ⟨_, polyFirstFrame.comp hp, fun h => ep (decode_pair_fields h).1⟩
  have A := liftRead ha
  have B := liftRead hb
  have C := (selfRead (α × Entry)).right
  exact (same.imp (ha.left.eq hb.left)).conj ((ha.left.succEq hb.left).imp
    (line.conj (hl.allMem (((testBetween (fun t => d t.1) A B C).imp (C.left.lt A.left)).conj
      ((C.left.succEq A.left).imp (testReverse (fun t => d t.1) C A B).neg)))))

end

private theorem testCheck : Tests (fun x : HiroimonoInstance × Certificate =>
    Check x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let D := HiroimonoInstance × Certificate
  have h := selfRead D
  have e := selfRead (D × Entry)
  have u := selfRead ((D × Entry) × PointCode)
  have v := selfRead ((D × Entry) × Entry)
  have rows := h.right.right.right
  have rows' := e.left.right.right.right
  have pred := (e.right.left.eq (natRead 0)).disj
    (rows'.someMem (v.right.left.succEq v.left.right.left))
  have stone := e.left.left.someMem (testMatches u.left.left.right.right.left u.left.right u.right)
  have moves := rows'.allMem (testMoves (fun t => t.1.1.2.2.1)
    v.left.left.right.right.right v.left.right v.right)
  exact (h.left.lengthEq h.right.left).conj
    ((rows.someMem (e.right.left.succEq e.left.right.left)).conj
      (rows.allMem (pred.conj (stone.conj moves))))

/-! ### Soundness -/

private theorem checkSound {i : HiroimonoInstance} {n d : ℕ} {L : List Entry}
    (h : Check i n d L) : WellFormed i ∧ HiroimonoFeasible i := by
  obtain ⟨hlen, ⟨last, hl, hend⟩, hall⟩ := h
  have cover (j : Fin n) : ∃ a ∈ L, a.1 = j.val := by
    have hj : j.val ≤ last.1 := by omega
    generalize j.val = m at hj ⊢
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨last, hl, rfl⟩
    | of_succ k _ ih =>
      obtain ⟨a, ha, hka⟩ := ih
      rcases (hall a ha).1 with hzero | ⟨c, hc, hca⟩
      · omega
      · exact ⟨c, hc, by omega⟩
  choose e he ht using cover
  let order := List.ofFn (fun j => pos d (e j))
  have hlen' : order.length = n := List.length_ofFn
  have hm (j k : Fin n) : Moves d L (e j) (e k) := (hall _ (he j)).2.2 _ (he k)
  have nd : order.Nodup := by
    apply List.nodup_ofFn.mpr
    intro j k hjk
    exact Fin.ext ((ht j).symm.trans (((hm j k).1 hjk).trans (ht k)))
  have sub : order ⊆ stones i := by
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨p, hp, hmatch⟩ := (hall _ (he j)).2.1
    refine List.mem_map.mpr ⟨p, hp, ?_⟩
    unfold Matches at hmatch
    simp only [GeometricTravelingSalesman.point, GeometricTravelingSalesman.toInt, pos,
      Prod.mk.injEq]
    omega
  have perm : order.Perm (stones i) :=
    (List.subperm_of_subset nd sub).perm_of_length_le (by simpa [stones, hlen'] using hlen.le)
  refine ⟨⟨fun hi => by simp [hi] at hlen; omega, perm.nodup_iff.mp nd⟩, order, perm, ?_⟩
  intro k hk
  let u : Fin n := ⟨k, by omega⟩
  let v : Fin n := ⟨k + 1, by omega⟩
  obtain ⟨line, rest⟩ := (hm u v).2 (by rw [ht, ht])
  have hu : order[k] = pos d (e u) := List.getElem_ofFn _
  have hv : order[k + 1] = pos d (e v) := List.getElem_ofFn _
  rw [hu, hv]
  refine ⟨line, ?_, ?_⟩
  · intro z hz hbet
    have hz' := perm.mem_iff.mpr hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz'
    rw [List.mem_take_iff_idxOf_lt (List.getElem_mem hj), nd.idxOf_getElem j hj]
    let w : Fin n := ⟨j, by omega⟩
    have hw : order[j] = pos d (e w) := List.getElem_ofFn _
    rw [hw] at hbet
    have hlt := (rest _ (he w)).1 hbet
    rw [ht, ht] at hlt
    exact hlt
  · intro hk0
    let w : Fin n := ⟨k - 1, by omega⟩
    have hw : order[k - 1] = pos d (e w) := List.getElem_ofFn _
    rw [hw]
    exact (rest _ (he w)).2 (by rw [ht, ht]; exact Nat.sub_add_cancel hk0)

/-! ### Constructing a short certificate -/

-- Even a noncanonical natural payload uses at most one implicit top bit.
private theorem coordBound {x : Bits} {i : HiroimonoInstance} (hx : bitDecode x = some i)
    {p : PointCode} (hp : p ∈ i) :
    p.1.1 < 2 ^ (x.length + 1) ∧ p.1.2 < 2 ^ (x.length + 1) ∧
    p.2.1 < 2 ^ (x.length + 1) ∧ p.2.2 < 2 ^ (x.length + 1) := by
  let width (q : PointCode) := max (max q.1.1.size q.1.2.size) (max q.2.1.size q.2.2.size)
  have hsum := sum_le_of_decode (fun q => width q - 1) (fun s q hq => by
    obtain ⟨⟨p₁, p₂⟩, p₃, p₄⟩ := q
    obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hq
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts ha
    obtain ⟨w, z, rfl, hw, hz⟩ := decoded_pair_parts hb
    have bound {y : Bits} {r : ℕ} (hy : bitDecode y = some r) : r.size ≤ y.length + 1 := by
      rw [← Option.some.inj hy]
      exact MinimumEquivalentDigraph.size_decodeNat_le y
    have := bound hu
    have := bound hv
    have := bound hw
    have := bound hz
    simp only [width, List.length_append, length_delimit]
    omega) hx
  have h : width p - 1 ≤ x.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => width q - 1) hp)).trans hsum
  simpa only [width, Nat.sub_le_iff_le_add, max_le_iff, Nat.size_le, and_assoc] using h

private def pickup (d k : ℕ) (p : PointCode) : Entry :=
  (k, (p.1.1 + d - p.1.2, p.2.1 + d - p.2.2), (p.1.1 + d, p.2.1 + d))

private theorem pickupLength {x : Bits} {i : HiroimonoInstance} (hx : bitDecode x = some i)
    {p : PointCode} (hp : p ∈ i) (k : ℕ) (hk : k < i.length) :
    (bitEncode (pickup (2 ^ (x.length + 1)) k p)).length ≤ 11 * (x.length + 2) + 5 := by
  have hi := decoded_list_length_le hx
  have hs : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨hx₁, _, hy₁, _⟩ := coordBound hx hp
  let d := 2 ^ (x.length + 1)
  have bound {r : ℕ} (hr : r < d) (s : ℕ) : (r + d - s).size ≤ x.length + 2 := by
    rw [Nat.size_le, pow_succ]
    unfold d at *
    omega
  have h₁ := bound hx₁ p.1.2
  have h₂ := bound hy₁ p.2.2
  have h₃ := bound hx₁ 0
  have h₄ := bound hy₁ 0
  simp only [Nat.sub_zero] at h₃ h₄
  let a := pickup d k p
  change (delimit (bitEncode k) ++ (delimit (bitEncode a.2.1) ++ bitEncode a.2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.bitEncode_pair_nat_length, a, pickup]
  omega

private theorem checkComplete {x : Bits} {i : HiroimonoInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : HiroimonoFeasible i) :
    ∃ t : Certificate, (bitEncode t).length ≤ 64 * (x.length + 1) ^ 2 ∧
      Check i t.1 t.2.1 t.2.2 := by
  obtain ⟨order, perm, legal⟩ := hf
  have hlen : order.length = i.length := by simpa [stones] using perm.length_eq
  have nd := perm.nodup_iff.mpr hw.2
  have hn : 0 < order.length := hlen.symm ▸ List.length_pos_of_ne_nil hw.1
  have repr (j : Fin order.length) : ∃ p ∈ i, GeometricTravelingSalesman.point p = order[j.val] :=
    List.mem_map.mp (perm.mem_iff.mp (List.getElem_mem j.isLt))
  choose p hp hpt using repr
  let d := 2 ^ (x.length + 1)
  let e (j : Fin order.length) := pickup d j.val (p j)
  let L := List.ofFn e
  have mem (j : Fin order.length) : e j ∈ L := List.mem_ofFn.mpr ⟨j, rfl⟩
  have time (j : Fin order.length) : (e j).1 = j.val := rfl
  have matchP (j : Fin order.length) : Matches d (e j) (p j) := by
    obtain ⟨-, h₁, -, h₂⟩ := coordBound hx (hp j)
    exact ⟨rfl, Nat.sub_add_cancel (h₁.le.trans (Nat.le_add_left _ _)),
      rfl, Nat.sub_add_cancel (h₂.le.trans (Nat.le_add_left _ _))⟩
  have position (j : Fin order.length) : pos d (e j) = order[j.val] := by
    rw [← hpt]
    have h := matchP j
    unfold Matches at h
    simp only [GeometricTravelingSalesman.point, GeometricTravelingSalesman.toInt, pos,
      Prod.mk.injEq]
    omega
  refine ⟨(order.length, d, L), ?_, hlen.symm, ?_, ?_⟩
  · have hL := MinimumEquivalentDigraph.length_encode_list_le L (11 * (x.length + 2) + 5)
      (fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact pickupLength hx (hp j) j.val (by rw [← hlen]; exact j.isLt))
    have hn' : order.length ≤ x.length := hlen.le.trans (decoded_list_length_le hx)
    have hs : order.length.size ≤ order.length := Nat.size_le.mpr Nat.lt_two_pow_self
    have hlenL : L.length = order.length := List.length_ofFn
    rw [hlenL] at hL
    change (delimit (bitEncode order.length) ++ (delimit (bitEncode d) ++ bitEncode L)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, d,
      Nat.size_pow]
    nlinarith [Nat.mul_le_mul_right (2 * (11 * (x.length + 2) + 5) + 1) hn']
  · exact ⟨_, mem ⟨order.length - 1, by omega⟩, Nat.sub_add_cancel hn⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨?_, ⟨_, hp j, matchP j⟩, ?_⟩
    · by_cases hj : j.val = 0
      · exact .inl hj
      · exact .inr ⟨_, mem ⟨j.val - 1, by omega⟩, Nat.sub_add_cancel (by omega : 1 ≤ j.val)⟩
    intro b hb
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    simp only [Moves, time, position]
    refine ⟨fun heq => congrArg Fin.val (nd.get_inj_iff.mp heq), fun hjk => ?_⟩
    have hstep := legal j.val (by omega)
    simp only [hjk] at hstep
    refine ⟨hstep.1, ?_⟩
    intro c hc
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    rw [time, position]
    refine ⟨fun hbet => ?_, fun hr => ?_⟩
    · have hr := List.getElem_mem (l := order) r.isLt
      have ht := hstep.2.1 _ (perm.mem_iff.mp hr) hbet
      rw [List.mem_take_iff_idxOf_lt hr, nd.idxOf_getElem] at ht
      exact ht
    · have ht := hstep.2.2 (by omega)
      simpa only [show j.val - 1 = r.val by omega] using ht

/-! ### Verification on raw bit strings -/

-- Pairing the raw input with the raw certificate retains noncanonical inputs. Reject a
-- malformed pair before using the correctness specification of its test.
private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ (i : HiroimonoInstance) (t : Certificate),
      bitDecode x = some i ∧ bitDecode w = some t ∧ Check i t.1 t.2.1 t.2.2 := by
  obtain ⟨test, ht, correct⟩ := testCheck
  let V (q : Bits × Bits) := (bitDecode (α := HiroimonoInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && test (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have hpoint := polyDecodable_prod hpair hpair
    have hi : PolyDecodable HiroimonoInstance := polyDecodable_list hpoint
    have hw : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat hpoint)))
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have X := polyFirstFrame.comp hu
    have W := polyAfterFrame.comp hu
    refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ X) (hw _ W))
      ((polyPack X W).comp ht)) fun ⟨x, w⟩ => ?_
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, V]
  · intro x w
    cases hx : bitDecode (α := HiroimonoInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [V, hw]
      | some t => simp [V, hx, hw, correct (decodePack hx hw)]

/-- **HIROIMONO (Goishi Hiroi) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hiroimono_mem_NP :
    hiroimonoDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hV, spec⟩ := verifier
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := HiroimonoInstance) x with
  | none => simp [hiroimonoDec, hx, spec]
  | some i =>
    simp only [hiroimonoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨t, ht, hc⟩ := checkComplete hx hw hf
      exact ⟨bitEncode t, by simpa using ht, (spec _ _).mpr ⟨i, t, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', t, hi, -, hc⟩ := (spec _ _).mp hv
      obtain rfl := Option.some.inj (hx.symm.trans hi)
      exact checkSound hc

end MetaMathlibExt.Complexity.NPComplete.Hiroimono
