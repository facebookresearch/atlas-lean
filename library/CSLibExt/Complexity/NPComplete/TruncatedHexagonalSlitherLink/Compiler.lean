/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Clues
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Polynomial-time compilation of the incidence matrix

The dimensions are affine in the number of rows and occurrences. Generate each range
from lists of these lengths, never from the binary bound on labels. All lookups and tests
can be implemented by scans; each incidence emits only a fixed template of marks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet Cslib.Complexity.PolynomialEncoding

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem ltP {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp PolyRaw.natLt

private theorem eqP {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp PolyRaw.natEq

private theorem leP {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≤ g a)) := (hf.pair hg).comp BinaryNatArith.natLe_raw

private theorem andP {f g : α → Prop} [DecidablePred f] [DecidablePred g]
    (hf : PolyRaw (fun a => decide (f a))) (hg : PolyRaw (fun a => decide (g a))) :
    PolyRaw (fun a => decide (f a ∧ g a)) := by
  exact (PolyRaw.boolOp Bool.and hf hg).congr fun a => by simp

private theorem ifP {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw (fun a => decide (p a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) := by
  exact (hp.ite hf hg).congr fun a => by simp

private theorem parityP {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => f a % 2) :=
  (hf.pair (.const 2)).comp BinaryNatArith.natMod_raw

private theorem filterP {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) :
    PolyRaw (fun a => (l a).filter (p a)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite PolyRaw.snd.singleton .nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => simp only [List.flatMap_cons, List.filter_cons, ih]; split <;> simp

private theorem anyP {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) :
    PolyRaw (fun a => (l a).any (p a)) := by
  refine (ltP (.const 0) ((filterP (p := p) hl hp).comp PolyRaw.length)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_pos_iff_exists_mem, List.any_eq_true]
  simp [List.mem_filter]

private theorem allP {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) :
    PolyRaw (fun a => (l a).all (p a)) := by
  have hn := anyP (p := fun a b => !(p a b)) hl (hp.ite (.const false) (.const true)
    |>.congr fun z => by cases h : p z.1 z.2 <;> rfl)
  refine (hn.ite (.const false) (.const true)).congr fun a => ?_
  rw [List.all_eq_not_any_not]; split <;> simp_all

private theorem getP {l : α → List β} {i : α → ℕ} {d : α → β}
    (hl : PolyRaw l) (hi : PolyRaw i) (hd : PolyRaw d) :
    PolyRaw (fun a => [(l a).getD (i a) (d a)]) := by
  refine (ifP (ltP hi (hl.comp PolyRaw.length)) ((hl.pair hi).comp PolyRaw.dropTakeOne)
    hd.singleton).congr fun a => ?_
  split
  · rename_i h; rw [List.take_one_drop_eq_of_lt_length h, List.getD_eq_getElem _ _ h]; rfl
  · rename_i h; rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]

/-- Check label bounds and reject repeated entries within a row. -/
def valid (a : ExactHittingSetInstance) : Bool :=
  a.2.all fun row => row.all fun x => decide (x < a.1) && decide (row.count x < 2)

/-- The input guard recognizes precisely well-formed exact hitting set instances. -/
theorem valid_iff (a : ExactHittingSetInstance) : valid a ↔ ExactHittingSet.WellFormed a := by
  simp only [valid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ExactHittingSet.WellFormed, List.nodup_iff_count_le_one]
  constructor
  · intro h s hs
    refine ⟨fun x => ?_, fun x hx => (h s hs x hx).1⟩
    by_cases hx : x ∈ s
    · exact Nat.le_of_lt_succ (h s hs x hx).2
    · rw [List.count_eq_zero_of_not_mem hx]; decide
  · exact fun h s hs x hx => ⟨(h s hs).2 x hx, Nat.lt_succ_of_le ((h s hs).1 x)⟩

private theorem countPTime {l : α → List ℕ} {x : α → ℕ} (hl : PolyRaw l) (hx : PolyRaw x) :
    PolyRaw (fun a => (l a).count (x a)) := by
  have h := filterP (p := fun a b => decide (b = x a)) hl (eqP .snd (PolyRaw.fst.comp hx))
  refine (h.comp PolyRaw.length).congr fun a => ?_
  rw [List.count_eq_length_filter]
  congr 1

/-- The input guard runs in polynomial time on canonical encodings. -/
theorem valid_poly : PolyRaw valid := by
  unfold valid
  apply allP PolyRaw.snd
  apply allP PolyRaw.snd
  exact PolyRaw.boolOp Bool.and (ltP .snd (PolyRaw.fst.comp (PolyRaw.fst.comp .fst)))
    (ltP (countPTime (PolyRaw.fst.comp .snd) .snd) (.const 2))

private theorem labelsP : PolyRaw labels := PolyRaw.fst.cons (PolyRaw.snd.comp .flatten)

private theorem hitP {a : α → ExactHittingSetInstance} {i j : α → ℕ}
    (ha : PolyRaw a) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun t => hit (a t) (i t) (j t)) := by
  have cols := getP (ha.comp labelsP) hj (ha.comp .fst)
  have rows := (getP (ha.comp .snd) hi (.const [])).comp PolyRaw.flatten
  have inner := anyP (l := fun z : α × ℕ => [(a z.1).2.getD (i z.1) []].flatten)
    (p := fun z x => decide (x = z.2)) (PolyRaw.fst.comp rows) (eqP .snd (PolyRaw.fst.comp .snd))
  refine (anyP (p := fun t b => ([(a t).2.getD (i t) []].flatten).any fun x =>
    decide (x = b)) cols inner).congr fun t => ?_
  rw [Bool.eq_iff_iff]
  simp [hit, List.any_eq_true]

private theorem spanP : PolyRaw span :=
  (PolyRaw.const 8).natMul ((PolyRaw.snd.comp .length).natAdd (labelsP.comp .length))
    |>.natAdd (.const 16)

private theorem tileP {a : α → ExactHittingSetInstance} {i j : α → ℕ}
    (ha : PolyRaw a) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun t => tile (a t) (i t) (j t)) := by
  have hg := ((hitP ha hi hj).ite (.const (crossing true)) (.const (crossing false)))
  have hc : PolyRaw (fun t => crossing (hit (a t) (i t) (j t))) :=
    hg.congr fun t => by cases hit (a t) (i t) (j t) <;> rfl
  exact (hc.append (ifP (eqP hj (.const 0)) (.const [(6,0,0)]) .nil)).append
    (ifP (eqP (hj.natAdd (.const 1)) ((ha.comp labelsP).comp .length)) (.const [(14,8,1)]) .nil)

private theorem emitP {a : α → ExactHittingSetInstance} {i j : α → ℕ}
    (ha : PolyRaw a) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun t => (tile (a t) (i t) (j t)).map fun p =>
      (left (a t) (i t) (j t) + p.1, top (i t) (j t) + p.2.1, p.2.2)) := by
  have l : PolyRaw (fun t => left (a t) (i t) (j t)) :=
    ((ha.comp spanP).natAdd (.const 8)).natAdd ((PolyRaw.const 8).natMul
      ((((ha.comp .snd).comp .length).natSub hi).natAdd hj))
  have t : PolyRaw (fun t => top (i t) (j t)) :=
    (PolyRaw.const 8).natAdd ((PolyRaw.const 8).natMul (hi.natAdd hj))
  apply PolyRaw.listMap (tileP ha hi hj)
  exact ((PolyRaw.fst.comp l).natAdd (PolyRaw.snd.comp .fst)).pair
    (((PolyRaw.fst.comp t).natAdd (PolyRaw.snd.comp .snd_fst)).pair
      (PolyRaw.snd.comp .snd_snd))

private theorem circuitP : PolyRaw circuit := by
  unfold circuit
  apply PolyRaw.listFlatMap (PolyRaw.snd.comp .rangeLength)
  apply PolyRaw.listFlatMap ((PolyRaw.fst.comp labelsP).comp .rangeLength)
  exact emitP (PolyRaw.fst.comp .fst) (PolyRaw.fst.comp .snd) .snd

private theorem memberP {l : α → List Mark} {x y : α → ℕ} (hl : PolyRaw l)
    (hx : PolyRaw x) (hy : PolyRaw y) (k : ℕ) :
    PolyRaw (fun t => decide ((x t, y t, k) ∈ l t)) := by
  have he := anyP (p := fun t z => decide (x t = z.1 ∧ y t = z.2.1 ∧ k = z.2.2)) hl
    (andP (eqP (PolyRaw.fst.comp hx) (PolyRaw.snd.comp .fst))
      (andP (eqP (PolyRaw.fst.comp hy) (PolyRaw.snd.comp .snd_fst))
        (eqP (.const k) (PolyRaw.snd.comp .snd_snd))))
  refine he.congr fun t => ?_
  rw [Bool.eq_iff_iff]; simp [List.any_eq_true]

private theorem selectP (n : ℕ) {lo hi : α → Bool} (hl : PolyRaw lo) (hh : PolyRaw hi) :
    PolyRaw (fun t => selectClue n (lo t) (hi t)) :=
  hl.ite (hh.ite (.const 14) (.const (n + 1))) (hh.ite (.const (n + 2)) (.const 0))

private theorem triP {a : α → ExactHittingSetInstance} {x y : α → ℕ}
    (ha : PolyRaw a) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun t => triEntry (span (a t)) (circuit (a t)) (x t) (y t)) := by
  have hl := ltP (.const 6) hx
  have hr := ltP hx (((PolyRaw.const 3).natMul (ha.comp spanP)).natAdd (.const 5))
  have hh := leP hy ((ha.comp spanP).natAdd (.const 3))
  have hp := eqP (parityP (hx.natAdd hy)) (.const 1)
  have hm := memberP (ha.comp circuitP) hx hy
  unfold triEntry
  exact ifP (andP hl (andP hr (eqP hy (.const 3)))) (.const 1)
    (ifP (andP hl (andP hr (andP (leP (.const 4) hy) (andP hh hp)))) (.const 2)
      (selectP 1 (hm 0) (hm 1)))

private theorem affineRange {l : α → List ℕ} (hl : PolyRaw l) (k c : ℕ) :
    PolyRaw (fun t => List.range (k * (l t).length + c)) := by
  have hk := (PolyRaw.listFlatMap (f := fun _ _ => List.range k) hl (.const _)).append
    (.const (List.range c))
  have hlen (xs : List ℕ) : (xs.flatMap (fun _ => List.range k)).length = k * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.mul_add, Nat.add_comm]
  exact (hk.comp .rangeLength).congr fun t => by rw [List.length_append, hlen, List.length_range]

private theorem rangeSpan : PolyRaw (fun a => List.range (span a)) := by
  have h := (PolyRaw.snd.comp (PolyRaw.rangeLength (α := List ℕ))).append labelsP
  exact (affineRange h 8 16).congr fun t => by simp [span]

private theorem dimension (k c : ℕ) : PolyRaw (fun a => List.range (k * span a + c)) :=
  (affineRange rangeSpan k c).congr fun t => by rw [List.length_range]

private theorem tableP {h w : α → ℕ} {f : α → ℕ → ℕ → ℕ}
    (hh : PolyRaw (fun a => List.range (h a))) (hw : PolyRaw (fun a => List.range (w a)))
    (hf : PolyRaw (fun z : (α × ℕ) × ℕ => f z.1.1 z.2 z.1.2)) :
    PolyRaw (fun a => table (h a) (w a) (f a)) := by
  unfold table
  exact PolyRaw.listMap (f := fun a y => (List.range (w a)).map fun x => f a x y) hh
    (PolyRaw.listMap (f := fun z x => f z.1 x z.2) (PolyRaw.fst.comp hw) hf)

/-- **Polynomial-time board construction.** On canonical encodings, tabulating both clue
grids takes polynomial time in the encoded exact hitting set instance. -/
theorem board_poly : PolyRaw board := by
  unfold board
  apply PolyRaw.pair
  · apply tableP (h := fun a => span a + 8) (w := fun a => 3 * span a + 16)
      (f := fun a c y => dodEntry (circuit a) (2 * c + y % 2) y)
      ((dimension 1 8).congr fun a => by simp) (dimension 3 16)
    have ha : PolyRaw (fun z : (ExactHittingSetInstance × ℕ) × ℕ => z.1.1) :=
      PolyRaw.fst.comp .fst
    have hy : PolyRaw (fun z : (ExactHittingSetInstance × ℕ) × ℕ => z.1.2) :=
      PolyRaw.fst.comp .snd
    have hm := memberP (ha.comp circuitP) (((PolyRaw.const 2).natMul .snd).natAdd
      (parityP hy)) hy
    exact selectP 6 (hm 2) (hm 3)
  · exact tableP (h := fun a => span a + 9) (w := fun a => 2 * (3 * span a + 16) + 2)
      (f := fun a => triEntry (span a) (circuit a))
      ((dimension 1 9).congr fun a => by simp) ((dimension 6 34).congr fun a => by
        congr 1; omega) (triP (PolyRaw.fst.comp .fst) .snd (PolyRaw.fst.comp .snd))

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
