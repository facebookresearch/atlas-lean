/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TilepaintDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# TILEPAINT belongs to NP

The certificate gives a colour bit for each tile name, binary prefix counts on each line,
and a rank for each cell. In a tile, at most one cell has rank zero and every other cell
has a neighbour of smaller rank. Thus even the connectivity condition on the input can be
checked locally. Row and column index lists let the verifier loop over cells without computing
linearised indices or iterating up to an unchecked binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tilepaint

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw Bits)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Composing frame operations on decoded inputs

`Reads f` produces a payload decoding to `f a` on **every** payload decoding to `a`. In
particular we cannot assume that the input uses canonical binary naturals. The raw machine
runs in polynomial time even on failed decodes; `verifier` rejects these separately. In a
list loop the new context pairs the enclosing context with the current frame's payload.
-/

private def Reads {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (f : A → B) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ x a, bitDecode x = some a → bitDecode (F x) = some (f a)

private def Tests {A : Type} [BitstringEncoding A] (P : A → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ x a, bitDecode x = some a → (F x = true ↔ P a)

section
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem polySelf : IsPolyTime (fun x : Bits => x) := by
  let step (_ : Unit) (b : Bool) := ((), [b])
  convert polyScan step (fun _ => []) () using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih => simpa only [scan, step, List.singleton_append] using congrArg (b :: ·) ih

private theorem Reads.input : Reads (fun a : A => a) := ⟨_, polySelf, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, hp.comp polyFirstFrame, fun x a ha => (decode_pair_fields (he x a ha)).1⟩

private theorem Reads.snd {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, hp.comp polyAfterFrame, fun x a ha => (decode_pair_fields (he x a ha)).2⟩

private theorem Reads.up {f : A → B} (h : Reads f) : Reads (fun a : A × C => f a.1) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hp, fun _ _ ha => he _ _ (decode_pair_fields ha).1⟩

private theorem Reads.get {xs : A → List B} {j : A → ℕ} (h : Reads xs) (k : Reads j) (d : B) :
    Reads (fun a => (xs a).getD (j a) d) := by
  obtain ⟨X, hp, he⟩ := h
  obtain ⟨J, hq, hf⟩ := k
  refine ⟨_, polyIte (polyFrameLt hq hp) (polyFrameAt hq hp) (polyConst (bitEncode d)), ?_⟩
  intro x a ha
  have hj : decodeNat (J x) = j a := Option.some.inj (hf x a ha)
  rw [frameLt_decode (he x a ha), hj]
  by_cases hlt : j a < (xs a).length
  · have ht := frameAt_decode (he x a ha) (j := J x) (by rwa [hj])
    simpa [List.getD, hlt, hj] using ht
  · simp [List.getD, hlt]

private def carry (c b : Bool) := (c && b, [xor c b])
private def finish (c : Bool) : Bits := if c then [true] else []

private theorem increment (n : ℕ) : scan carry finish true (encodeNat n) = encodeNat (n + 1) := by
  have copy (x : Bits) : scan carry finish false x = x := by
    induction x <;> simp_all [scan, carry, finish]
  have inc (p : PosNum) : scan carry finish true (encodePosNum p) = encodePosNum p.succ := by
    induction p with
    | one => rfl
    | bit0 p => simp [scan, encodePosNum, PosNum.succ, carry, copy]
    | bit1 p ih => simp [scan, encodePosNum, PosNum.succ, carry, ih]
  unfold encodeNat
  rw [Nat.cast_succ, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact inc p

private theorem Reads.succ {f : A → ℕ} (h : Reads f) : Reads (fun a => f a + 1) := by
  obtain ⟨F, hp, he⟩ := h
  refine ⟨_, (hp.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
    (polyScan carry finish true), fun x a ha => ?_⟩
  have hf : decodeNat (F x) = f a := Option.some.inj (he x a ha)
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    increment, hf]
  exact bitDecode_bitEncode (f a + 1)

private theorem Reads.eq {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, hq, hf⟩ := k
  exact ⟨_, polyNatEq hp hq, fun x a ha => by
    rw [decide_eq_true_iff, Option.some.inj (he x a ha), Option.some.inj (hf x a ha)]⟩

private theorem Reads.lt {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, hq, hf⟩ := k
  exact ⟨_, polyNatLt hp hq, fun x a ha => by
    rw [decide_eq_true_iff, Option.some.inj (he x a ha), Option.some.inj (hf x a ha)]⟩

private theorem Reads.len {xs : A → List B} {f : A → ℕ} (h : Reads xs) (k : Reads f) :
    Tests (fun a => (xs a).length = f a) := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, hq, hf⟩ := k
  exact ⟨_, polyFrameCountEq hq hp, fun x a ha => by
    rw [frameCountEq_decode (he x a ha), decide_eq_true_iff, Option.some.inj (hf x a ha)]⟩

private theorem Reads.bit {f : A → Bool} (h : Reads f) : Tests (fun a => f a = true) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, polyHead hp, fun x a ha => by rw [bool_eq_of_decode (he x a ha)]; rfl⟩

variable {P Q : A → Prop}

private theorem Tests.and (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, hq, hf⟩ := k
  exact ⟨_, combine Bool.and hp hq, fun x a ha => by rw [Bool.and_eq_true, he x a ha, hf x a ha]⟩

private theorem Tests.or (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∨ Q a) := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, hq, hf⟩ := k
  exact ⟨_, combine Bool.or hp hq, fun x a ha => by rw [Bool.or_eq_true, he x a ha, hf x a ha]⟩

private theorem Tests.neg (h : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨_, hp, he⟩ := h
  exact ⟨_, polyNotB hp, fun x a ha => by simp [← he x a ha]⟩

private theorem Tests.imp (h : Tests P) (k : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [← imp_iff_not_or] using h.neg.or k

private theorem decodePack {x y : Bits} {a : A} {b : B} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := A) u, bitDecode (α := B) v with
      | some p, some q => some (p, q)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hx, hy]

private theorem Reads.every {xs : A → List B} (h : Reads xs) {R : A → B → Prop}
    (k : Tests (fun p : A × B => R p.1 p.2)) : Tests (fun a => ∀ b ∈ xs a, R a b) := by
  classical
  obtain ⟨X, hp, he⟩ := h
  obtain ⟨F, hq, hf⟩ := k
  let f := fun x y => F (delimit x ++ y)
  refine ⟨_, polyAllF (P := f) ((polyPack polyFirstFrame polyAfterFrame).comp hq) polySelf hp,
    fun x a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (R a b)) (he x a ha) (fun y b hb =>
    Bool.eq_iff_iff.mpr ((hf _ _ (decodePack ha hb)).trans decide_eq_true_iff.symm))]
  simp

private theorem Reads.some {xs : A → List B} (h : Reads xs) {R : A → B → Prop}
    (k : Tests (fun p : A × B => R p.1 p.2)) : Tests (fun a => ∃ b ∈ xs a, R a b) := by
  simpa only [not_forall, not_imp, not_not, exists_prop] using
    (h.every (R := fun a b => ¬R a b) k.neg).neg

end

/-! ### The checks on numbers and lists -/

private abbrev Table := List (List ℕ)
private abbrev Paint := List (ℕ × Bool)
private abbrev Cert := ℕ × ℕ × List ℕ × List ℕ × Paint × Table × Table × Table

private def entry (t : Table) (r c : ℕ) := (t.getD r []).getD c 0

-- The honest table has one entry per name. Even missing or conflicting entries define a
-- single colour per tile: black exactly when the table contains a positive entry for it.
private def Black (b : Paint) (n : ℕ) := ∃ e ∈ b, e.1 = n ∧ e.2 = true

private def Indices (xs : List ℕ) (n : ℕ) :=
  (∃ j ∈ xs, j = 0) ∧ ∀ j ∈ xs, j < n ∧ (j + 1 < n → ∃ k ∈ xs, k = j + 1)

private def Step (P : Prop) (a b : ℕ) := (P → a + 1 = b) ∧ (¬P → a = b)

private def Line (xs : List ℕ) (n target : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) :=
  f 0 = 0 ∧ f n = target ∧ ∀ j ∈ xs, Step (P j) (f j) (f (j + 1))

private def Beside (r c s t : ℕ) :=
  ((r + 1 = s ∨ s + 1 = r) ∧ c = t) ∨ ((c + 1 = t ∨ t + 1 = c) ∧ r = s)

private def Tree (g d : Table) (rs cs : List ℕ) :=
  ∀ r ∈ rs, ∀ c ∈ cs,
    (entry d r c = 0 → ∀ s ∈ rs, ∀ t ∈ cs,
      entry g r c = entry g s t → entry d s t = 0 → r = s ∧ c = t) ∧
    (¬entry d r c = 0 → ∃ s ∈ rs, ∃ t ∈ cs,
      entry g r c = entry g s t ∧ Beside r c s t ∧ entry d s t < entry d r c)

private def Valid (i : TilepaintInstance) (h w : ℕ) (rs cs : List ℕ) (b : Paint)
    (d u v : Table) :=
  i.1.length = h ∧ (∀ row ∈ i.1, row.length = w) ∧
  i.2.1.length = h ∧ i.2.2.length = w ∧ Indices rs h ∧ Indices cs w ∧ Tree i.1 d rs cs ∧
  (∀ r ∈ rs, Line cs w (i.2.1.getD r 0) (fun c => Black b (entry i.1 r c)) (entry u r)) ∧
    ∀ c ∈ cs, Line rs h (i.2.2.getD c 0) (fun r => Black b (entry i.1 r c)) (entry v c)

private def Accept (i : TilepaintInstance) (z : Cert) :=
  Valid i z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2

section
variable {A : Type} [BitstringEncoding A]

private theorem Reads.cell {g : A → Table} {r c : A → ℕ} (hg : Reads g) (hr : Reads r)
    (hc : Reads c) : Reads (fun a => entry (g a) (r a) (c a)) := (hg.get hr []).get hc 0

private theorem Reads.black {b : A → Paint} {n : A → ℕ} (hb : Reads b) (hn : Reads n) :
    Tests (fun a => Black (b a) (n a)) := by
  unfold Black
  apply hb.some
  exact (Reads.input.snd.fst.eq hn.up).and Reads.input.snd.snd.bit

private theorem Reads.indices {xs : A → List ℕ} {n : A → ℕ} (hx : Reads xs) (hn : Reads n) :
    Tests (fun a => Indices (xs a) (n a)) := by
  unfold Indices
  refine Tests.and (hx.some ?_) (hx.every ?_)
  · exact Reads.input.snd.eq (.const 0)
  · have j : Reads (fun p : A × ℕ => p.2) := Reads.input.snd
    refine (j.lt hn.up).and ((j.succ.lt hn.up).imp (hx.up.some ?_))
    exact Reads.input.snd.eq j.succ.up

private theorem Reads.line {xs : A → List ℕ} {n m : A → ℕ} {P : A → ℕ → Prop}
    {u : A → Table} {r : A → ℕ} (hx : Reads xs) (hn : Reads n) (hm : Reads m)
    (hu : Reads u) (hr : Reads r) (hp : Tests (fun p : A × ℕ => P p.1 p.2)) :
    Tests (fun a => Line (xs a) (n a) (m a) (P a) (entry (u a) (r a))) := by
  unfold Line
  refine Tests.and ((hu.cell hr (.const 0)).eq (.const 0))
    (((hu.cell hr hn).eq hm).and (hx.every ?_))
  have j : Reads (fun p : A × ℕ => p.2) := Reads.input.snd
  have lo := hu.up.cell hr.up j
  have hi := hu.up.cell hr.up j.succ
  exact (hp.imp (lo.succ.eq hi)).and (hp.neg.imp (lo.eq hi))

private theorem Reads.beside {r c s t : A → ℕ} (hr : Reads r) (hc : Reads c) (hs : Reads s)
    (ht : Reads t) : Tests (fun a => Beside (r a) (c a) (s a) (t a)) :=
  (((hr.succ.eq hs).or (hs.succ.eq hr)).and (hc.eq ht)).or
    (((hc.succ.eq ht).or (ht.succ.eq hc)).and (hr.eq hs))

private theorem Reads.tree {g d : A → Table} {rs cs : A → List ℕ} (hg : Reads g) (hd : Reads d)
    (hr : Reads rs) (hc : Reads cs) : Tests (fun a => Tree (g a) (d a) (rs a) (cs a)) := by
  unfold Tree
  apply hr.every
  apply hc.up.every
  have r : Reads (fun p : (A × ℕ) × ℕ => p.1.2) := Reads.input.fst.snd
  have c : Reads (fun p : (A × ℕ) × ℕ => p.2) := Reads.input.snd
  have s : Reads (fun p : (((A × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) := Reads.input.fst.snd
  have t : Reads (fun p : (((A × ℕ) × ℕ) × ℕ) × ℕ => p.2) := Reads.input.snd
  have rank := hd.up.up.cell r c
  have same := (hg.up.up.cell r c).up.up.eq (hg.up.up.up.up.cell s t)
  have other := hd.up.up.up.up.cell s t
  have zero := rank.eq (.const 0)
  refine (zero.imp (hr.up.up.every ?_)).and (zero.neg.imp (hr.up.up.some ?_))
  · apply hc.up.up.up.every
    exact same.imp ((other.eq (.const 0)).imp ((r.up.up.eq s).and (c.up.up.eq t)))
  · apply hc.up.up.up.some
    exact same.and ((r.up.up.beside c.up.up s t).and (other.lt rank.up.up))

end

private theorem testsAccept : Tests (fun a : TilepaintInstance × Cert => Accept a.1 a.2) := by
  have x := Reads.input (A := TilepaintInstance × Cert)
  have i := x.fst
  have z := x.snd
  have h := z.fst
  have w := z.snd.fst
  have rs := z.snd.snd.fst
  have cs := z.snd.snd.snd.fst
  have b := z.snd.snd.snd.snd.fst
  have rest := z.snd.snd.snd.snd.snd
  unfold Accept Valid
  refine (i.fst.len h).and ((i.fst.every ?_).and ((i.snd.fst.len h).and ((i.snd.snd.len w).and
    ((rs.indices h).and ((cs.indices w).and ((i.fst.tree rest.fst rs cs).and
      ((rs.every ?_).and (cs.every ?_))))))))
  · exact Reads.input.snd.len w.up
  · apply cs.up.line w.up (i.snd.fst.up.get Reads.input.snd 0) rest.snd.fst.up Reads.input.snd
    exact b.up.up.black (i.fst.up.up.cell Reads.input.fst.snd Reads.input.snd)
  · apply rs.up.line h.up (i.snd.snd.up.get Reads.input.snd 0) rest.snd.snd.up Reads.input.snd
    exact b.up.up.black (i.fst.up.up.cell Reads.input.snd Reads.input.fst.snd)

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x y,
    V (x, y) = true ↔ ∃ i z, bitDecode x = some i ∧ bitDecode y = some z ∧ Accept i z := by
  obtain ⟨F, hp, he⟩ := testsAccept
  let V := fun p : Bits × Bits => (bitDecode (α := TilepaintInstance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && F (delimit p.1 ++ p.2)
  refine ⟨V, ?_, ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have X := polyFirstFrame.comp hu
    have Y := polyAfterFrame.comp hu
    have l := polyDecodable_list polyDecodable_nat
    have t := polyDecodable_list l
    have b := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool)
    have inst := polyDecodable_prod t (polyDecodable_prod l l)
    have cert := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod b
        (polyDecodable_prod t (polyDecodable_prod t t))))))
    have hv := combine Bool.and (combine Bool.and (inst _ X) (cert _ Y)) ((polyPack X Y).comp hp)
    refine polyFromRaw hv ?_
    rintro ⟨x, y⟩
    have enc : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
    simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · intro x y
    cases hx : bitDecode (α := TilepaintInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hy : bitDecode (α := Cert) y with
      | none => simp [V, hy]
      | some z => simp [V, hx, hy, he _ _ (decodePack hx hy)]

/-! ### Soundness of the local rules -/

private theorem Indices.pos {xs : List ℕ} {n : ℕ} (h : Indices xs n) : 0 < n := by
  obtain ⟨j, hj, rfl⟩ := h.1
  exact (h.2 0 hj).1

private theorem Indices.mem {xs : List ℕ} {n : ℕ} (h : Indices xs n) {j : ℕ} : j ∈ xs ↔ j < n := by
  refine ⟨fun hj => (h.2 j hj).1, fun hj => ?_⟩
  induction j with
  | zero => simpa using h.1
  | succ j ih => simpa using (h.2 j (ih (by omega))).2 hj

private theorem indices_range {n : ℕ} (hn : 0 < n) : Indices (List.range n) n := by
  simp [Indices, hn]

open Classical in
private noncomputable def tally (P : ℕ → Prop) (n : ℕ) := ((Finset.range n).filter P).card

private theorem tally_step (P : ℕ → Prop) (n : ℕ) : Step (P n) (tally P n) (tally P (n + 1)) := by
  classical
  unfold Step tally
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : P n <;> simp [h]

private theorem tally_fin {n : ℕ} {P : ℕ → Prop} {b : Fin n → Bool}
    (hb : ∀ j, b j = true ↔ P j) :
    (Finset.univ.filter fun j => b j = true).card = tally P n := by
  classical
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (hb j).mp (Finset.mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    obtain ⟨hj, hp⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hb _).mpr hp⟩, rfl⟩

private theorem Line.total {xs : List ℕ} {n m : ℕ} {P : ℕ → Prop} {f : ℕ → ℕ}
    (h : Line xs n m P f) (hx : Indices xs n) : tally P n = m := by
  have eq (j : ℕ) (hj : j ≤ n) : tally P j = f j := by
    induction j with
    | zero => simpa [tally] using h.1.symm
    | succ j ih =>
      have hs := h.2.2 j (hx.mem.mpr hj)
      have he := ih (by omega)
      by_cases hp : P j
      · rw [← (tally_step P j).1 hp, he, hs.1 hp]
      · rw [← (tally_step P j).2 hp, he, hs.2 hp]
  exact (eq n le_rfl).trans h.2.1

private abbrev Cell (i : TilepaintInstance) := Fin (rows i) × Fin (cols i)

private theorem adjacent {i : TilepaintInstance} (p q : Cell i) :
    (tileGraph i).Adj p q ↔ tile i p = tile i q ∧ Beside p.1 p.2 q.1 q.2 := by
  have h : (grid (rows i) (cols i)).Adj p q ↔ Beside p.1 p.2 q.1 q.2 := by
    simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff, Beside]
  rw [tileGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨e, _, he⟩ => ⟨he.elim id Eq.symm, h.mp e⟩,
    fun ⟨he, hv⟩ => ⟨h.mpr hv, (h.mpr hv).ne, Or.inl he⟩⟩

private theorem connected {i : TilepaintInstance} {d : Table} {rs cs : List ℕ}
    (hr : Indices rs (rows i)) (hc : Indices cs (cols i)) (ht : Tree i.1 d rs cs)
    (p q : Cell i) (he : tile i p = tile i q) : (tileGraph i).Reachable p q := by
  let rank := fun p : Cell i => entry d p.1 p.2
  have root (a : Cell i) : ∃ b : Cell i,
      (tileGraph i).Reachable a b ∧ tile i a = tile i b ∧ rank b = 0 := by
    induction a using WellFounded.induction (measure rank).wf with
    | h a ih =>
      by_cases hz : rank a = 0
      · exact ⟨a, .refl _, rfl, hz⟩
      obtain ⟨s, hs, t, ht', heq, hn, hlt⟩ :=
        (ht _ (hr.mem.mpr a.1.isLt) _ (hc.mem.mpr a.2.isLt)).2 hz
      let b : Cell i := (⟨s, hr.mem.mp hs⟩, ⟨t, hc.mem.mp ht'⟩)
      obtain ⟨c, hbc, hec, hzc⟩ := ih b hlt
      exact ⟨c, ((adjacent a b).mpr ⟨heq, hn⟩).reachable.trans hbc, heq.trans hec, hzc⟩
  obtain ⟨a, ha, hpa, hza⟩ := root p
  obtain ⟨b, hb, hqb, hzb⟩ := root q
  have hu := (ht _ (hr.mem.mpr a.1.isLt) _ (hc.mem.mpr a.2.isLt)).1 hza
    _ (hr.mem.mpr b.1.isLt) _ (hc.mem.mpr b.2.isLt) (hpa.symm.trans (he.trans hqb)) hzb
  have hab : a = b := Prod.ext (Fin.ext hu.1) (Fin.ext hu.2)
  exact ha.trans (hab.symm ▸ hb.symm : (tileGraph i).Reachable a q)

private theorem sound {i : TilepaintInstance} {z : Cert} (ha : Accept i z) :
    WellFormed i ∧ TilepaintFeasible i := by
  classical
  obtain ⟨h, w, rs, cs, b, d, u, v⟩ := z
  change Valid i h w rs cs b d u v at ha
  obtain ⟨rfl, hrect, hrows, hcols, hr, hc, ht, hu, hv⟩ := ha
  have hw : cols i = w := by
    apply hrect
    have hn := hr.pos
    cases he : i.1 with
    | nil => simp [he] at hn
    | cons => simp
  cases hw
  refine ⟨⟨hr.pos, hc.pos, hrect, hrows, hcols, connected hr hc ht⟩,
    fun p => decide (Black b (tile i p)), fun p q he => by simp only [he], fun r => ?_, fun c => ?_⟩
  · refine (tally_fin ?_).trans ((hu _ (hr.mem.mpr r.isLt)).total hc)
    intro j
    exact decide_eq_true_iff
  · refine (tally_fin ?_).trans ((hv _ (hc.mem.mpr c.isLt)).total hr)
    intro j
    exact decide_eq_true_iff

/-! ### Constructing the tables -/

private def tab (m n : ℕ) (f : ℕ → ℕ → ℕ) : Table :=
  (List.range m).map fun r => (List.range n).map (f r)

private theorem entry_tab {m n r c : ℕ} {f : ℕ → ℕ → ℕ} (hr : r < m) (hc : c < n) :
    entry (tab m n f) r c = f r c := by
  simp [entry, tab, List.getD, List.getElem?_range hr, List.getElem?_range hc]

private theorem line_tab {m n r k : ℕ} {P : ℕ → ℕ → Prop} (hr : r < m)
    (hk : tally (P r) n = k) : Line (List.range n) n k (P r)
      (entry (tab m (n + 1) (fun s => tally (P s))) r) := by
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [entry_tab hr (Nat.zero_lt_succ _)]
    simp [tally]
  · rw [entry_tab hr (Nat.lt_succ_self _), hk]
  · have hj' := List.mem_range.mp hj
    rw [entry_tab hr (by omega), entry_tab hr (by omega)]
    exact tally_step _ _

-- Distances are taken only within a tile. The choice of destination depends on the name,
-- not the cell, so two rank-zero cells in the same tile must coincide.
private theorem tree_tab {i : TilepaintInstance} (hw : WellFormed i) :
    ∃ f : ℕ → ℕ → ℕ, (∀ r c, f r c ≤ rows i * cols i) ∧
      Tree i.1 (tab (rows i) (cols i) f) (List.range (rows i)) (List.range (cols i)) := by
  classical
  let _ : Nonempty (Cell i) := ⟨(⟨0, hw.1⟩, ⟨0, hw.2.1⟩)⟩
  let dest (p : Cell i) := Function.invFun (tile i) (tile i p)
  have reach (p : Cell i) : (tileGraph i).Reachable p (dest p) :=
    hw.2.2.2.2.2 p _ (Function.invFun_eq ⟨p, rfl⟩).symm
  let f (r c : ℕ) := if hr : r < rows i then if hc : c < cols i then
    let p : Cell i := (⟨r, hr⟩, ⟨c, hc⟩)
    (tileGraph i).dist p (dest p) else 0 else 0
  let d := tab (rows i) (cols i) f
  have rank (p : Cell i) : entry d p.1 p.2 = (tileGraph i).dist p (dest p) := by
    rw [entry_tab p.1.isLt p.2.isLt]
    simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro r c
    unfold f
    split_ifs with hr hc
    · obtain ⟨w, hp, he⟩ := (reach (⟨r, hr⟩, ⟨c, hc⟩)).exists_path_of_dist
      simpa [Nat.card_eq_fintype_card, he] using hp.length_lt_natCard.le
    all_goals exact Nat.zero_le _
  · intro r hr c hc
    let p : Cell i := (⟨r, List.mem_range.mp hr⟩, ⟨c, List.mem_range.mp hc⟩)
    constructor
    · intro hp s hs t ht htile hq
      let q : Cell i := (⟨s, List.mem_range.mp hs⟩, ⟨t, List.mem_range.mp ht⟩)
      have ep := (reach p).dist_eq_zero_iff.mp ((rank p).symm.trans hp)
      have eq := (reach q).dist_eq_zero_iff.mp ((rank q).symm.trans hq)
      have hpq : p = q := ep.trans ((congrArg (Function.invFun (tile i)) htile).trans eq.symm)
      exact ⟨congrArg (fun a : Cell i => a.1.val) hpq, congrArg (fun a : Cell i => a.2.val) hpq⟩
    · intro hn
      have descend {a b : Cell i} (walk : (tileGraph i).Walk a b)
          (he : walk.length = (tileGraph i).dist a b) (hne : (tileGraph i).dist a b ≠ 0) :
          ∃ q, (tileGraph i).Adj a q ∧ (tileGraph i).dist q b < (tileGraph i).dist a b := by
        cases walk with
        | nil => exact (hne he.symm).elim
        | cons ha w =>
          refine ⟨_, ha, (SimpleGraph.dist_le w).trans_lt ?_⟩
          rw [← he, SimpleGraph.Walk.length_cons]
          exact Nat.lt_succ_self _
      obtain ⟨w, he⟩ := (reach p).exists_walk_length_eq_dist
      obtain ⟨q, ha, hlt⟩ := descend w he (fun h => hn ((rank p).trans h))
      obtain ⟨heq, hb⟩ := (adjacent p q).mp ha
      refine ⟨q.1, List.mem_range.mpr q.1.isLt, q.2, List.mem_range.mpr q.2.isLt, heq, hb, ?_⟩
      change entry d q.1 q.2 < entry d p.1 p.2
      have hd : dest p = dest q := congrArg (Function.invFun (tile i)) heq
      rw [rank, rank, ← hd]
      exact hlt

/-! ### Bounding the certificate on arbitrary successful decodes -/

private theorem list_bound {A : Type} [BitstringEncoding A] {xs : List A} {k : ℕ}
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ k) : (bitEncode xs).length ≤ xs.length * (2 * k + 1) := by
  induction xs with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem pair_size {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem tab_bound {m n N : ℕ} {f : ℕ → ℕ → ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (hf : ∀ r < m, ∀ c < n, f r c ≤ N * N) :
    (bitEncode (tab m n f)).length ≤ N * (2 * (N * (2 * (N * N) + 1)) + 1) := by
  refine (list_bound (k := N * (2 * (N * N) + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [tab] using hm))
  intro row hrow
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
  refine (list_nat_encode_length_le _ (N * N) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hn))
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  exact Nat.size_le.mpr ((hf r (List.mem_range.mp hr) c (List.mem_range.mp hc)).trans_lt
    Nat.lt_two_pow_self)

private theorem member_le {A : Type} (f : A → ℕ) {a : A} {xs : List A} (ha : a ∈ xs) :
    f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

-- A tile name can be exponentially large. Bound its bit length rather than its value.
private theorem tile_size {x : Bits} {i : TilepaintInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (p : Cell i) : (tile i p).size ≤ x.length + 1 := by
  let cost (a : ℕ) := a.size - 1
  have hcost (y : Bits) (a : ℕ) (ha : bitDecode y = some a) : cost a ≤ y.length := by
    have hn : decodeNat y = a := Option.some.inj ha
    have hl := Cslib.Complexity.FramedCNF.length_normalizeNat_le y
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn,
      BinaryNatEncoding.length_encodeNat] at hl
    unfold cost
    omega
  let weight (l : List ℕ) := (l.map cost).sum
  have bound := sum_le_of_decode weight (fun _ _ h => sum_le_of_decode cost hcost h)
    (decode_pair_fields hx).1
  have hr : i.1.getD p.1 [] ∈ i.1 := by
    rw [List.getD_eq_getElem _ _ p.1.isLt]
    exact List.getElem_mem _
  have hc : tile i p ∈ i.1.getD p.1 [] := by
    rw [tile, List.getD_eq_getElem (i.1.getD p.1 []) 0 (by rw [hw.2.2.1 _ hr]; exact p.2.isLt)]
    exact List.getElem_mem _
  have h := (member_le cost hc).trans ((member_le weight hr).trans bound)
  have := length_frames x
  unfold cost at h
  omega

private theorem paint_table {x : Bits} {i : TilepaintInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (black : Cell i → Bool)
    (ht : ∀ p q, tile i p = tile i q → black p = black q) :
    ∃ b : Paint, (∀ p, black p = true ↔ Black b (tile i p)) ∧
      (bitEncode b).length ≤ rows i * cols i * (2 * (2 * (x.length + 1) + 2) + 1) := by
  classical
  let names := Finset.univ.image (tile i)
  let _ : Nonempty (Cell i) := ⟨(⟨0, hw.1⟩, ⟨0, hw.2.1⟩)⟩
  let colour (n : ℕ) := black (Function.invFun (tile i) n)
  let b := names.toList.map (fun n => (n, colour n))
  refine ⟨b, fun p => ?_, ?_⟩
  · have hm : tile i p ∈ names := Finset.mem_image_of_mem _ (Finset.mem_univ p)
    have he : colour (tile i p) = black p := ht _ _ (Function.invFun_eq ⟨p, rfl⟩)
    simp [Black, b, hm, he]
  · have hl : b.length ≤ rows i * cols i := by
      simp only [b, List.length_map, Finset.length_toList]
      simpa [names] using (Finset.card_image_le (s := Finset.univ) (f := tile i))
    refine (list_bound ?_).trans (Nat.mul_le_mul_right _ hl)
    intro e he
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hn)
    rw [pair_size, BinaryNatEncoding.length_bitEncode]
    have hb : (bitEncode (colour (tile i p))).length = 1 := rfl
    have := tile_size hx hw p
    omega

private theorem cert_bound {n h w : ℕ} {b : Paint} {d u v : ℕ → ℕ → ℕ} (hh : h ≤ n) (hw : w ≤ n)
    (hb : (bitEncode b).length ≤ h * w * (2 * (2 * (n + 1) + 2) + 1))
    (hd : ∀ r c, d r c ≤ (n + 1) * (n + 1))
    (hu : ∀ r, ∀ c ≤ w, u r c ≤ (n + 1) * (n + 1))
    (hv : ∀ r, ∀ c ≤ h, v r c ≤ (n + 1) * (n + 1)) :
    (bitEncode (h, w, List.range h, List.range w, b, tab h w d, tab h (w + 1) u,
      tab w (h + 1) v)).length ≤ 100 * (n + 1) ^ 4 := by
  have H := bounded_nat_list_encode_length_le (List.range h) n (by simpa using hh)
    (fun _ hj => (List.mem_range.mp hj).trans_le hh)
  have W := bounded_nat_list_encode_length_le (List.range w) n (by simpa using hw)
    (fun _ hj => (List.mem_range.mp hj).trans_le hw)
  have B := hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hh hw))
  have D := tab_bound (m := h) (n := w) (N := n + 1) (by omega) (by omega)
    (fun r _ c _ => hd r c)
  have U := tab_bound (m := h) (n := w + 1) (N := n + 1) (by omega) (by omega)
    (fun r _ c hc => hu r c (Nat.le_of_lt_succ hc))
  have V := tab_bound (m := w) (n := h + 1) (N := n + 1) (by omega) (by omega)
    (fun r _ c hc => hv r c (Nat.le_of_lt_succ hc))
  have hs : h.size ≤ n := Nat.size_le.mpr (hh.trans_lt Nat.lt_two_pow_self)
  have ws : w.size ≤ n := Nat.size_le.mpr (hw.trans_lt Nat.lt_two_pow_self)
  simp only [pair_size, BinaryNatEncoding.length_bitEncode]
  nlinarith only [H, W, B, D, U, V, hs, ws, Nat.zero_le n, Nat.zero_le (n ^ 2),
    Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]

private theorem complete {x : Bits} {i : TilepaintInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : TilepaintFeasible i) :
    ∃ z, Accept i z ∧ (bitEncode z).length ≤ 100 * (x.length + 1) ^ 4 := by
  classical
  obtain ⟨black, ht, hr, hc⟩ := hf
  obtain ⟨b, hb, hsize⟩ := paint_table hx hw black ht
  obtain ⟨d, hd, htree⟩ := tree_tab hw
  let P (r c : ℕ) := Black b (entry i.1 r c)
  let Q (c r : ℕ) := P r c
  let u := fun r => tally (P r)
  let v := fun c => tally (Q c)
  refine ⟨(rows i, cols i, List.range (rows i), List.range (cols i), b,
    tab (rows i) (cols i) d, tab (rows i) (cols i + 1) u, tab (cols i) (rows i + 1) v), ?_, ?_⟩
  · refine ⟨rfl, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, indices_range hw.1,
      indices_range hw.2.1, htree, fun r h => ?_, fun c h => ?_⟩
    · let j : Fin (rows i) := ⟨r, List.mem_range.mp h⟩
      apply line_tab (P := P) j.isLt
      exact (tally_fin (b := fun c => black (j, c)) (fun c => hb (j, c))).symm.trans (hr j)
    · let j : Fin (cols i) := ⟨c, List.mem_range.mp h⟩
      apply line_tab (P := Q) j.isLt
      exact (tally_fin (b := fun r => black (r, j)) (fun r => hb (r, j))).symm.trans (hc j)
  · have hm : rows i ≤ x.length := decoded_fst_list_length_le hx
    have hn : cols i ≤ x.length := by
      rw [← hw.2.2.2.2.1]
      exact (decoded_snd_list_length_le (decode_pair_fields hx).2).trans (length_afterFrame_le x)
    have count (R : ℕ → Prop) (k : ℕ) (hk : k ≤ x.length) :
        tally R k ≤ (x.length + 1) * (x.length + 1) := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_range]
      exact (hk.trans (Nat.le_succ _)).trans (Nat.le_mul_self _)
    exact cert_bound hm hn hsize
      (fun r c => (hd r c).trans (Nat.mul_le_mul (hm.trans (Nat.le_succ _))
        (hn.trans (Nat.le_succ _))))
      (fun r c h => count (P r) c (h.trans hn)) (fun c r h => count (Q c) r (h.trans hm))

/-- **TILEPAINT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem tilepaint_mem_NP :
    tilepaintDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hp, he⟩ := verifier
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 4, V, hp, fun x => ?_⟩
  cases hx : bitDecode (α := TilepaintInstance) x with
  | none => simp [tilepaintDec, hx, he]
  | some i =>
    simp only [tilepaintDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨z, hz, hl⟩ := complete hx hw hf
      exact ⟨bitEncode z, by simpa using hl, (he _ _).mpr ⟨i, z, hx, bitDecode_bitEncode z, hz⟩⟩
    · rintro ⟨y, _, hy⟩
      obtain ⟨j, z, hj, _, hz⟩ := (he _ _).mp hy
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact sound hz

end MetaMathlibExt.Complexity.NPComplete.Tilepaint
