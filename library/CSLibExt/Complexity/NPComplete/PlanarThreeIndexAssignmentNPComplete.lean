/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarThreeIndexAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.GetD

/-!
# PLANAR 3-INDEX ASSIGNMENT is NP-complete

The certificate lists the symbols of a Latin square in row-major order. The verifier adds
the two natural components of the selected costs separately, then compares cross sums.

For hardness, each variable gets a cyclic palette of symbols. Its row must either keep the
palette in order or shift it by one. A common clause row can use a literal's symbol only if
the corresponding variable chose the satisfying shift. Two nested permutations fill the
entire square from a satisfying assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarThreeIndexAssignment

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw

private abbrev Input := PlanarThreeIndexAssignmentInstance
private abbrev Plan := Input × List ℕ

/-! ### Operations on encoded lists -/

private theorem rawGet {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw fun p : List α × ℕ => p.1.getD p.2 d := by
  -- Append a fallback frame, so the first frame exists even for an out-of-range index.
  obtain ⟨f, hf, he⟩ := (dropTakeOne (β := α)).append (const [d])
  refine ⟨_, hf.comp polyFirstFrame, fun p => ?_⟩
  simp only [Function.comp_apply, he, List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases p.1[p.2]? <;> simp [encode_cons, firstFrame_delimit]

private theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).all (p a) := by
  have fold := PolyRaw.foldl (boolOp (· && ·) fst snd) 1 (by simp [encode_bool])
  refine (((const true).pair (listMap (f := p) hl hp)).comp fold).congr fun a => ?_
  suffices ∀ (xs : List β) (b : Bool),
      (xs.map (p a)).foldl (· && ·) b = (b && xs.all (p a)) by simp [this]
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

private theorem rawSum : PolyRaw fun l : List ℕ => l.sum := by
  -- A summand's frame pays for its bits and a carry bit.
  have bound (c : ℕ) (l : List ℕ) :
      (l.foldl (· + ·) c).size ≤ c.size + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      have ha : (c + a).size ≤ max c.size a.size + 1 := by
        rw [Nat.size_le, pow_succ]
        have := Nat.size_le.mp (le_max_left c.size a.size)
        have := Nat.size_le.mp (le_max_right c.size a.size)
        omega
      rw [List.foldl_cons, encode_cons, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      exact (ih (c + a)).trans (by omega)
  have fold := PolyRaw.foldl (natAdd fst snd) Polynomial.X fun c l => by
    rw [Polynomial.eval_X, encode_pair c l, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
    exact (bound c l).trans (by omega)
  exact (((const 0).pair PolyRaw.id).comp fold).congr fun _ => List.sum_eq_foldl.symm

private theorem pack_val {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
  change j.val + n * i.val = _
  rw [Nat.mul_comm, Nat.add_comm]

/-! ### Checking a proposed square -/

private def indices (i : Input) : List ℕ := List.range (min i.1 i.2.1.length)

private def entry (z : Plan) (a b : ℕ) : ℕ := z.2.getD (a * z.1.1 + b) 0

private def price (z : Plan) (a b : ℕ) : ℕ × ℕ :=
  z.1.2.1.getD ((a * z.1.1 + b) * z.1.1 + entry z a b) (0, 0)

private def total (pr : ℕ × ℕ → ℕ) (z : Plan) : ℕ :=
  ((indices z.1).map fun a => ((indices z.1).map fun b => pr (price z a b)).sum).sum

private def distinct (z : Plan) (a b c : ℕ) : Bool :=
  decide (b = c) || (!(decide (entry z a b = entry z a c)) &&
    !(decide (entry z b a = entry z c a)))

private def check (z : Plan) : Bool :=
  let n := z.1.1
  (decide (0 < n) && decide (z.1.2.1.length = n * n * n)) &&
    ((indices z.1).all fun a => (indices z.1).all fun b =>
      decide (entry z a b < n) && (indices z.1).all (distinct z a b)) &&
    !(decide (total Prod.snd z + z.1.2.2.1 < total Prod.fst z + z.1.2.2.2))

private theorem rawIndices : PolyRaw indices := by
  have n : PolyRaw (fun i : Input => i.1) := fst
  have l := ((snd (α := ℕ) (β := List (ℕ × ℕ) × ℕ × ℕ)).comp fst).comp length
  have hm : PolyRaw (fun i : Input => min i.1 i.2.1.length) :=
    (((n.pair l).comp natLt).ite n l).congr fun i => by
      simp only [decide_eq_true_eq, min_def]
      split_ifs <;> omega
  apply PolyRaw.range hm Polynomial.X
  intro i
  rw [Polynomial.eval_X]
  exact (min_le_right _ _).trans (decoded_middle_list_length_le (bitDecode_bitEncode i))

private theorem rawEntry {α : Type} [BitstringEncoding α] {z : α → Plan} {a b : α → ℕ}
    (hz : PolyRaw z) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => entry (z x) (a x) (b x) :=
  ((hz.comp snd).pair ((ha.natMul (hz.comp (fst.comp fst))).natAdd hb)).comp (rawGet 0)

private theorem rawTotal {pr : ℕ × ℕ → ℕ} (hp : PolyRaw pr) : PolyRaw (total pr) := by
  have z : PolyRaw fun p : (Plan × ℕ) × ℕ => p.1.1 := fst.comp fst
  have n := z.comp (fst.comp fst)
  have a : PolyRaw fun p : (Plan × ℕ) × ℕ => p.1.2 := fst.comp snd
  have t := (((a.natMul n).natAdd snd).natMul n).natAdd (rawEntry z a snd)
  have v := ((z.comp (fst.comp (snd.comp fst))).pair t).comp (rawGet (0, 0))
  have rows : PolyRaw (fun z : Plan => indices z.1) := fst.comp rawIndices
  have row := listMap (f := fun (p : Plan × ℕ) b => pr (price p.1 p.2 b))
    (fst.comp rows) (v.comp hp)
  exact (listMap (f := fun (z : Plan) a => ((indices z.1).map fun b => pr (price z a b)).sum)
    rows (row.comp rawSum)).comp rawSum

private theorem rawCheck : PolyRaw check := by
  have i : PolyRaw (fun z : Plan => z.1) := fst
  have n := i.comp fst
  have l := i.comp (snd.comp fst)
  have wf := boolOp (· && ·) (((const 0).pair n).comp natLt)
    (((l.comp length).pair ((n.natMul n).natMul n)).comp natEq)
  have d : PolyRaw fun p : ((Plan × ℕ) × ℕ) × ℕ =>
      distinct p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    have ab : PolyRaw fun p : ((Plan × ℕ) × ℕ) × ℕ => p.1 := fst
    have z := ab.comp (fst.comp fst)
    have a := ab.comp (fst.comp snd)
    have b := ab.comp snd
    have r := ((rawEntry z a b).pair (rawEntry z a snd)).comp natEq
    have c := ((rawEntry z b a).pair (rawEntry z snd a)).comp natEq
    exact boolOp (· || ·) ((b.pair snd).comp natEq) (boolOp (fun x y => !x && !y) r c)
  have rows := i.comp rawIndices
  have cells := rawAll (p := fun p c => distinct p.1.1 p.1.2 p.2 c)
    ((fst.comp fst).comp rows) d
  have ok := ((rawEntry (fst.comp fst) (fst.comp snd) snd).pair
    ((fst.comp fst).comp n)).comp natLt
  have row := rawAll (p := fun p b => decide (entry p.1 p.2 b < p.1.1.1) &&
    (indices p.1.1).all (distinct p.1 p.2 b)) (fst.comp rows) (boolOp (· && ·) ok cells)
  have latin := rawAll (p := fun z a => (indices z.1).all fun b =>
    decide (entry z a b < z.1.1) && (indices z.1).all (distinct z a b)) rows row
  have budget := i.comp (snd.comp snd)
  have over := (((rawTotal snd).natAdd (budget.comp fst)).pair
    ((rawTotal fst).natAdd (budget.comp snd))).comp natLt
  exact boolOp (fun x y => x && !y) (boolOp (· && ·) wf latin) over

private theorem size_le {i : Input} (h : WellFormed i) :
    i.1 ≤ i.1 * i.1 ∧ i.1 * i.1 ≤ i.2.1.length := by
  rw [h.2, pow_succ, sq]
  exact ⟨Nat.le_mul_of_pos_right _ h.1, Nat.le_mul_of_pos_right _ h.1⟩

private theorem indices_eq {i : Input} (h : WellFormed i) : indices i = List.range i.1 := by
  rw [indices, min_eq_left ((size_le h).1.trans (size_le h).2)]

private theorem total_eq {i : Input} (h : WellFormed i) (w : List ℕ) (pr : ℕ × ℕ → ℕ) :
    total pr (i, w) = ∑ a : Fin i.1, ∑ b : Fin i.1, pr (price (i, w) a.val b.val) := by
  have eq (f : ℕ → ℕ) : ((indices i).map f).sum = ∑ a : Fin i.1, f a.val := by
    rw [indices_eq h, ← List.sum_toFinset f List.nodup_range, List.toFinset_range,
      Finset.sum_range]
  simp only [total, eq]

private theorem budget_iff {i : Input} (h : WellFormed i) {w : List ℕ}
    (L : Fin i.1 → Fin i.1 → Fin i.1)
    (he : ∀ a b, entry (i, w) a.val b.val = (L a b).val) :
    total Prod.fst (i, w) + i.2.2.2 ≤ total Prod.snd (i, w) + i.2.2.1 ↔
      ∑ a, ∑ b, cost i a b (L a b) ≤ (i.2.2.1 : ℤ) - i.2.2.2 := by
  have eq : ∑ a, ∑ b, cost i a b (L a b) =
      (total Prod.fst (i, w) : ℤ) - total Prod.snd (i, w) := by
    simp only [total_eq h, Nat.cast_sum, ← Finset.sum_sub_distrib, price, he, cost]
  rw [eq]
  omega

private theorem check_iff (i : Input) (w : List ℕ) : check (i, w) = true ↔
    WellFormed i ∧
    (∀ a b : Fin i.1, entry (i, w) a b < i.1 ∧ ∀ c : Fin i.1, b = c ∨
      (entry (i, w) a b ≠ entry (i, w) a c ∧ entry (i, w) b a ≠ entry (i, w) c a)) ∧
    total Prod.fst (i, w) + i.2.2.2 ≤ total Prod.snd (i, w) + i.2.2.1 := by
  have hw : (0 < i.1 ∧ i.2.1.length = i.1 * i.1 * i.1) ↔ WellFormed i := by
    simp [WellFormed, pow_succ]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hw, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, and_assoc]
  by_cases h : WellFormed i
  · have all (p : ℕ → Bool) : (indices i).all p = true ↔ ∀ a : Fin i.1, p a = true := by
      simp only [indices_eq h, List.all_eq_true, List.mem_range, Fin.forall_iff]
    simp only [h, true_and, all, distinct, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Fin.val_inj, ne_eq]
  · simp [h]

private theorem sound (i : Input) (w : List ℕ) (h : check (i, w) = true) :
    WellFormed i ∧ PlanarThreeIndexAssignmentFeasible i := by
  obtain ⟨hw, hd, hb⟩ := (check_iff i w).mp h
  let L (a b : Fin i.1) : Fin i.1 := ⟨entry (i, w) a b, (hd a b).1⟩
  refine ⟨hw, L, ?_, ?_, (budget_iff hw L (fun _ _ => rfl)).mp hb⟩
  · intro a b c e
    exact ((hd a b).2 c).resolve_right fun hne => hne.1 (congrArg Fin.val e)
  · intro a b c e
    exact ((hd a b).2 c).resolve_right fun hne => hne.2 (congrArg Fin.val e)

private theorem readTable {α : Type} {n : ℕ} (f : Fin n → α) (a : Fin n) (d : α) :
    (List.ofFn f).getD a d = f a := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem membership : planarThreeIndexAssignmentDec ∈ NP := by
  have pd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have pc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have di : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list pd) pd)
  have ci : PolyCanonical Input := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list pc) pc)
  have dw := polyDecodable_list polyDecodable_nat
  let d : Input := (0, [], 0, 0)
  let R (x w : List Bool) := check ((bitDecode x).elim d id, (bitDecode w).elim [] id)
  let X : Polynomial ℕ := Polynomial.X
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ PlanarThreeIndexAssignmentFeasible i)
    (check := fun i w => check (i, w)) (R := R) ?_ ?_ di dw ?_
    (X * (2 * X + 1)) sound ?_
  · intro x
    unfold planarThreeIndexAssignmentDec
    cases bitDecode (α := Input) x <;> simp
  · intro x w i c hx hw
    simp [R, hx, hw]
  · intro f g hf hg
    have hi := hf.comp (decodeElim ci di PolyRaw.id d)
    have hw := hg.comp (decodeElim (polyCanonical_list polyCanonical_nat) dw PolyRaw.id [])
    exact ((of_bits hi).pair (of_bits hw) |>.comp rawCheck).isPolyTime
  · rintro x i hx ⟨hw, L, hr, hc, hb⟩
    let w := List.ofFn fun j : Fin (i.1 * i.1) =>
      (L (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val
    have he (a b : Fin i.1) : entry (i, w) a b = (L a b).val := by
      change w.getD (a.val * i.1 + b.val) 0 = _
      unfold w
      rw [← pack_val a b, readTable, Equiv.symm_apply_apply]
    refine ⟨w, (check_iff i w).mpr ⟨hw, ?_, (budget_iff hw L he).mpr hb⟩, ?_⟩
    · intro a b
      refine ⟨by rw [he]; exact (L a b).isLt, fun c => or_iff_not_imp_left.mpr fun h => ?_⟩
      simp only [he]
      exact ⟨fun e => h (hr a (Fin.ext e)), fun e => h (hc a (Fin.ext e))⟩
    · have hlen := (size_le hw).2.trans (decoded_middle_list_length_le hx)
      simp only [X, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      apply bounded_nat_list_encode_length_le w x.length (by simpa [w] using hlen)
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact lt_of_lt_of_le (Fin.isLt _) ((size_le hw).1.trans hlen)

/-! ### A Latin square with one row for each variable and a common clause row -/

open Cslib.Logic.LegacyPL

-- Number variables by first occurrence. The declared number may be exponential in the
-- input length. One extra palette makes the construction work even for an empty formula.
private def labels (F : CNF) := F.flatten.map Prod.fst

private abbrev Palette (F : CNF) := Fin ((labels F).length + 1)
private abbrev Slot (F : CNF) := Fin (F.length + 2)
private abbrev Cell (F : CNF) := Palette F × Slot F

private def palette (F : CNF) (x : ℕ) : Palette F :=
  ⟨(labels F).idxOf x, Nat.lt_succ_of_le List.idxOf_le_length⟩

private def bit {m : ℕ} (t : Bool) : Fin (m + 2) := if t then 1 else 0

-- In column (0,j) a variable row (p,0) uses either (p,j) or (p,j+1).
-- Row (0,1) must choose the opposite of a literal's satisfying shift.
private def Rules (F : CNF) (L : Cell F → Cell F → Cell F) : Prop :=
  (∀ p j, L (p, 0) (0, j) = (p, j) ∨ L (p, 0) (0, j) = (p, j + 1)) ∧
    ∀ j : Slot F, j.val < F.length → ∃ l ∈ F.getD j [],
      L (0, 1) (0, j) = (palette F l.1, j + bit (!l.2))

private def Latin {α : Type} (L : α → α → α) : Prop :=
  (∀ a, Function.Injective (L a)) ∧ ∀ b, Function.Injective fun a => L a b

-- Once a shift occurs, the next symbol must shift too, all the way around the cycle.
private theorem uniform {F : CNF} {p : Palette F} (f : Slot F → Cell F)
    (hi : Function.Injective f) (h : ∀ j, f j = (p, j) ∨ f j = (p, j + 1)) :
    ∃ t, ∀ j, f j = (p, j + bit t) := by
  by_cases hs : ∃ i, f i = (p, i + 1)
  · obtain ⟨i, hi'⟩ := hs
    have run (a : Slot F) : f (i + a) = (p, i + a + 1) := by
      induction a using Fin.induction with
      | zero => simpa using hi'
      | succ a ih =>
        have ha : a.succ = a.castSucc + 1 := by
          apply Fin.ext
          rw [Fin.val_add_eq_of_add_lt (by simp; omega), Fin.val_one]
          rfl
        rw [ha, ← add_assoc]
        refine (h _).resolve_left fun e => ?_
        have he := hi (ih.trans e.symm)
        have bad : (0 : Slot F) = 1 := add_left_cancel ((add_zero _).trans he)
        simpa using congrArg Fin.val bad
    refine ⟨true, fun j => ?_⟩
    simpa [bit] using run (j - i)
  · refine ⟨false, fun j => ?_⟩
    simpa [bit] using (h j).resolve_right (fun e => hs ⟨j, e⟩)

private theorem readAssignment {s : MonotoneThreeSat.MonotoneThreeSatInstance}
    (hw : MonotoneThreeSat.WellFormed s) {L : Cell s.2 → Cell s.2 → Cell s.2}
    (hl : Latin L) (hr : Rules s.2 L) : MonotoneThreeSat.MonotoneThreeSatFeasible s := by
  have row (p : Palette s.2) := uniform (fun j => L (p, 0) (0, j))
    (fun _ _ e => congrArg Prod.snd (hl.1 (p, 0) e)) (hr.1 p)
  choose t ht using row
  let w := List.ofFn fun i : Fin s.1 => t (palette s.2 i)
  refine ⟨w, List.length_ofFn, ?_⟩
  intro C hC
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hC
  let j : Slot s.2 := ⟨k, by omega⟩
  obtain ⟨l, hmem, he⟩ := hr.2 j hk
  rw [List.getD_eq_getElem _ _ hk] at hmem
  have hlt := (hw _ hC).2.1 l hmem
  refine ⟨l, hmem, ?_⟩
  change w.getD l.1 false = l.2
  have e : w.getD l.1 false = t (palette s.2 l.1) :=
    readTable _ (⟨l.1, hlt⟩ : Fin s.1) false
  rw [e]
  by_contra hne
  have opp : t (palette s.2 l.1) = !l.2 := by
    revert hne
    cases t (palette s.2 l.1) <;> cases l.2 <;> decide
  have same := ht (palette s.2 l.1) j
  rw [opp] at same
  have bad : (0 : Slot s.2) = 1 := congrArg Prod.snd (hl.2 (0, j) (same.trans he.symm))
  simpa using congrArg Fin.val bad

private def offsets {m : ℕ} (t : Bool) : Equiv.Perm (Fin (m + 2)) :=
  if t then Equiv.swap 0 1 else Equiv.refl _

-- Given a row and a symbol, recover j from the symbol's second component, then c from
-- its first. Given a column and a symbol, recover b by inverting the offset permutation,
-- then a. Thus the clause row can choose its palette independently in every column.
private def square {F : CNF} (t : Palette F → Bool) (pick : Slot F → Palette F)
    (r col : Cell F) : Cell F :=
  let p := r.1 + col.1 + if r.2 = 1 then pick col.2 else 0
  (p, col.2 + offsets (t p) r.2)

private theorem square_latin {F : CNF} (t : Palette F → Bool) (pick : Slot F → Palette F) :
    Latin (square t pick) := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, j⟩ ⟨c', j'⟩ e
    simp only [square, Prod.mk.injEq] at e
    obtain ⟨ep, es⟩ := e
    rw [ep] at es
    have hj := add_right_cancel es
    subst j'
    exact Prod.ext (add_left_cancel (add_right_cancel ep)) rfl
  · rintro ⟨c, j⟩ ⟨a, b⟩ ⟨a', b'⟩ e
    simp only [square, Prod.mk.injEq] at e
    obtain ⟨ep, es⟩ := e
    rw [ep] at es
    have hb := (offsets _).injective (add_left_cancel es)
    subst b'
    exact Prod.ext (add_right_cancel (add_right_cancel ep)) rfl

private theorem writeAssignment {s : MonotoneThreeSat.MonotoneThreeSatInstance}
    (hs : MonotoneThreeSat.MonotoneThreeSatFeasible s) :
    ∃ L : Cell s.2 → Cell s.2 → Cell s.2, Latin L ∧ Rules s.2 L := by
  obtain ⟨w, _, hw⟩ := hs
  let t (p : Palette s.2) := w.getD ((labels s.2).getD p 0) false
  have choosePalette (j : Slot s.2) : ∃ p : Palette s.2, j.val < s.2.length →
      ∃ l ∈ s.2.getD j [], p = palette s.2 l.1 ∧ t p = l.2 := by
    by_cases h : j.val < s.2.length
    · rw [List.getD_eq_getElem _ _ h]
      obtain ⟨l, hl, ht⟩ := hw _ (List.getElem_mem h)
      have hm : l.1 ∈ labels s.2 := List.mem_map.mpr
        ⟨l, List.mem_flatten.mpr ⟨_, List.getElem_mem h, hl⟩, rfl⟩
      refine ⟨palette s.2 l.1, fun _ => ⟨l, hl, rfl, ?_⟩⟩
      simp only [t, palette, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hm),
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)]
      exact ht
    · exact ⟨0, fun hj => (h hj).elim⟩
  choose pick hp using choosePalette
  refine ⟨square t pick, square_latin t pick, ?_, ?_⟩
  · intro p j
    have h : (0 : Slot s.2) ≠ 1 := by intro e; simpa using congrArg Fin.val e
    cases e : t p <;> simp [square, h, e, offsets]
  · intro j hj
    obtain ⟨l, hl, he, ht⟩ := hp j hj
    refine ⟨l, hl, ?_⟩
    rw [← he, ← ht]
    cases e : t (pick j) <;> simp [square, offsets, e, bit]

/-! ### Realizing the two restrictions by zero-one costs -/

private abbrev order (F : CNF) := ((labels F).length + 1) * (F.length + 2)

private def pack (F : CNF) : Cell F ≃ Fin (order F) := finProdFinEquiv

private def tag (q p j : ℕ) (t : Bool) := p * q + (j + if t then 1 else 0) % q

private def allowed (F : CNF) (a b k : ℕ) : Bool :=
  let q := F.length + 2
  let j := b % q
  (!(decide (a % q = 0) && decide (b / q = 0)) ||
    (decide (k = tag q (a / q) j false) || decide (k = tag q (a / q) j true))) &&
  (!(decide (a = 1) && decide (b / q = 0) && decide (j < F.length)) ||
    (F.getD j []).any fun l => decide (k = tag q ((labels F).idxOf l.1) j (!l.2)))

private theorem tag_eq {F : CNF} (p : Palette F) (j : Slot F) (t : Bool) :
    tag (F.length + 2) p j t = (pack F (p, j + bit t)).val := by
  rw [pack, pack_val, Fin.val_add]
  cases t <;> simp [tag, bit]

private theorem allowed_iff (F : CNF) (p : Palette F) (i : Slot F) (c : Palette F) (j : Slot F)
    (k : Cell F) :
    allowed F (pack F (p, i)) (pack F (c, j)) (pack F k) = true ↔
      ((i = 0 ∧ c = 0) → k = (p, j) ∨ k = (p, j + 1)) ∧
      ((p = 0 ∧ i = 1) ∧ c = 0 ∧ j.val < F.length →
        ∃ l ∈ F.getD j [], k = (palette F l.1, j + bit (!l.2))) := by
  have mod (u : Palette F) (v : Slot F) :
      (pack F (u, v)).val % (F.length + 2) = v.val := by
    rw [pack, pack_val, Nat.mul_add_mod_of_lt v.isLt]
  have div (u : Palette F) (v : Slot F) :
      (pack F (u, v)).val / (F.length + 2) = u.val := by
    rw [pack, pack_val, Nat.mul_comm, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have clause : (pack F (p, i)).val = 1 ↔ p = 0 ∧ i = 1 := by
    have one : (pack F (0, 1)).val = 1 := by rw [pack, pack_val]; simp
    have eq : (pack F (p, i)).val = (pack F (0, 1)).val ↔ p = 0 ∧ i = 1 := by
      rw [Fin.val_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    rwa [one] at eq
  have imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
    cases x <;> cases y <;> decide
  have lit (l : ℕ × Bool) : tag (F.length + 2) ((labels F).idxOf l.1) j (!l.2) =
      (pack F (palette F l.1, j + bit (!l.2))).val := tag_eq (palette F l.1) j _
  simp only [allowed, imp, Bool.and_eq_true, mod, div, decide_eq_true_eq, clause,
    Bool.or_eq_true, List.any_eq_true, tag_eq p j, lit, Fin.val_inj, Equiv.apply_eq_iff_eq,
    Fin.val_eq_zero_iff, and_assoc]
  simp [bit]

private theorem rules_iff {F : CNF} (L : Cell F → Cell F → Cell F) :
    (∀ a b, allowed F (pack F a) (pack F b) (pack F (L a b)) = true) ↔ Rules F L := by
  constructor
  · intro h
    constructor
    · intro p j
      exact ((allowed_iff _ _ _ _ _ _).mp (h (p, 0) (0, j))).1 ⟨rfl, rfl⟩
    · intro j hj
      exact ((allowed_iff _ _ _ _ _ _).mp (h (0, 1) (0, j))).2 ⟨⟨rfl, rfl⟩, rfl, hj⟩
  · rintro ⟨hv, hc⟩ ⟨p, i⟩ ⟨c, j⟩
    apply (allowed_iff _ _ _ _ _ _).mpr
    constructor
    · rintro ⟨rfl, rfl⟩
      exact hv p j
    · rintro ⟨⟨rfl, rfl⟩, rfl, hj⟩
      exact hc j hj

private abbrev cube (F : CNF) : Input :=
  let n := order F
  let costs := (List.range (n * n * n)).map fun x =>
    if allowed F (x / n / n) (x / n % n) (x % n) then (0, 0) else (1, 0)
  (n, costs, 0, 0)

private theorem cube_wf (F : CNF) : WellFormed (cube F) := by
  simp [WellFormed, order, pow_succ]

private theorem cube_cost (F : CNF) (a b k : Fin (order F)) :
    cost (cube F) a b k = if allowed F a b k then 0 else 1 := by
  have pos : 0 < order F := (cube_wf F).1
  have div (x y : ℕ) (hy : y < order F) : (x * order F + y) / order F = x := by
    rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hy, Nat.add_zero]
  have lt : (a.val * order F + b.val) * order F + k.val < order F * order F * order F := by
    simpa only [pack_val] using (finProdFinEquiv (finProdFinEquiv (a, b), k)).isLt
  simp only [cost, cube]
  rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range,
    div _ _ k.isLt, div _ _ b.isLt, Nat.mul_add_mod_of_lt b.isLt,
    Nat.mul_add_mod_of_lt k.isLt]
  split <;> simp

private theorem cube_budget (F : CNF) (L : Fin (order F) → Fin (order F) → Fin (order F)) :
    ∑ a, ∑ b, cost (cube F) a b (L a b) ≤ (cube F).2.2.1 - ((cube F).2.2.2 : ℤ) ↔
      ∀ a b : Fin (order F), allowed F a b (L a b) = true := by
  have nn (a b : Fin (order F)) : 0 ≤ cost (cube F) a b (L a b) := by
    rw [cube_cost]; split <;> decide
  have row (a) : 0 ≤ ∑ b, cost (cube F) a b (L a b) := Finset.sum_nonneg fun b _ => nn a b
  have zero (x : ℤ) (h : 0 ≤ x) : x ≤ 0 ↔ x = 0 := by omega
  change _ ≤ (0 : ℤ) - 0 ↔ _
  rw [sub_zero, zero _ (Finset.sum_nonneg (fun a _ => row a)),
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ => row a)]
  simp only [Finset.mem_univ, forall_const,
    Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nn _ b)]
  simp [cube_cost]

private theorem transport {α β : Type} (e : α ≃ β) {L : β → β → β} (hl : Latin L) :
    Latin (fun a b => e.symm (L (e a) (e b))) := by
  exact ⟨fun a => e.symm.injective.comp ((hl.1 (e a)).comp e.injective),
    fun b => e.symm.injective.comp ((hl.2 (e b)).comp e.injective)⟩

private theorem cube_iff (s : MonotoneThreeSat.MonotoneThreeSatInstance)
    (hw : MonotoneThreeSat.WellFormed s) :
    PlanarThreeIndexAssignmentFeasible (cube s.2) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible s := by
  constructor
  · rintro ⟨L, hr, hc, hb⟩
    apply readAssignment hw (transport (pack s.2) (L := L) ⟨hr, hc⟩)
    apply (rules_iff _).mp
    intro a b
    rw [Equiv.apply_symm_apply]
    exact (cube_budget _ L).mp hb _ _
  · intro h
    obtain ⟨L, hl, hr⟩ := writeAssignment h
    have ht := transport (pack s.2).symm hl
    refine ⟨_, ht.1, ht.2, (cube_budget _ _).mpr ?_⟩
    intro a b
    simpa only [Equiv.apply_symm_apply, Equiv.symm_symm] using
      (rules_iff L).mpr hr ((pack s.2).symm a) ((pack s.2).symm b)

/-! ### Computing the cost array in polynomial time -/

private theorem rawIndex : PolyRaw fun p : List ℕ × ℕ => p.1.idxOf p.2 := by
  -- Emit every matching position, followed by the list length. Read the first one.
  let emit (x : ℕ) (p : ℕ × ℕ) := if decide (p.1 = x) then [p.2] else []
  have first (xs : List ℕ) (x n : ℕ) :
      (((xs.zipIdx n).flatMap (emit x)) ++ [n + xs.length]).getD 0 0 = n + xs.idxOf x := by
    induction xs generalizing n with
    | nil => simp [List.getD_eq_getElem?_getD]
    | cons y ys ih =>
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_cons]
      by_cases h : y = x
      · subst y
        simp [emit, List.getD_eq_getElem?_getD]
      · rw [show emit x (y, n) = [] by simp [emit, h], List.nil_append,
          List.idxOf_cons_ne _ h, show n + (ys.length + 1) = n + 1 + ys.length by omega, ih]
        omega
  have l : PolyRaw (fun p : List ℕ × ℕ => p.1) := fst
  have hits := listFlatMapIdx (f := fun p q => emit p.2 q) l
    ((((snd.comp fst).pair (fst.comp snd)).comp natEq).ite (snd.comp snd).singleton nil)
  have hl := hits.append (l.comp length).singleton
  refine ((hl.pair (const 0)).comp (rawGet 0)).congr fun p => ?_
  simpa using first p.1 p.2 0

private theorem rawLabels : PolyRaw labels :=
  listMap (h := fun F : CNF => F.flatten) (f := fun _ l => l.1) flatten (snd.comp fst)

private theorem rawMod : PolyRaw fun p : ℕ × ℕ => p.1 % p.2 := BinaryNatArith.natMod_raw

private theorem rawTag {α : Type} [BitstringEncoding α] {q p j : α → ℕ} {t : α → Bool}
    (hq : PolyRaw q) (hp : PolyRaw p) (hj : PolyRaw j) (ht : PolyRaw t) :
    PolyRaw fun x => tag (q x) (p x) (j x) (t x) :=
  (hp.natMul hq).natAdd (((hj.natAdd (ht.ite (const 1) (const 0))).pair hq).comp rawMod)

private theorem rawAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).any (p a) := by
  have h := rawAll (p := fun a b => !p a b) hl (boolOp (fun x _ => !x) hp (const false))
  exact (boolOp (fun x _ => !x) h (const false)).congr fun _ => List.any_eq_not_all_not.symm

private abbrev Position := CNF × ℕ × ℕ × ℕ

private theorem rawAllowed : PolyRaw fun z : Position => allowed z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have f : PolyRaw (fun z : Position => z.1) := fst
  have a : PolyRaw (fun z : Position => z.2.1) := snd.comp fst
  have b : PolyRaw (fun z : Position => z.2.2.1) := snd.comp (snd.comp fst)
  have k : PolyRaw (fun z : Position => z.2.2.2) := snd.comp (snd.comp snd)
  have m := f.comp length
  have q := m.natAdd (const 2)
  have j := (b.pair q).comp rawMod
  have col := ((b.natDiv q).pair (const 0)).comp natEq
  have row := (((a.pair q).comp rawMod).pair (const 0)).comp natEq
  have test (t : Bool) := (k.pair (rawTag q (a.natDiv q) j (const t))).comp natEq
  have hv := boolOp (fun x y => !x || y) (boolOp (· && ·) row col)
    (boolOp (· || ·) (test false) (test true))
  have clause := boolOp (· && ·) (boolOp (· && ·) ((a.pair (const 1)).comp natEq) col)
    ((j.pair m).comp natLt)
  have l : PolyRaw (fun p : Position × (ℕ × Bool) => p.2) := snd
  have v := ((fst.comp (f.comp rawLabels)).pair (l.comp fst)).comp rawIndex
  have t := boolOp (fun x _ => !x) (l.comp snd) (const false)
  have hit := rawAny (p := fun z l => decide (z.2.2.2 = tag (z.1.length + 2)
      ((labels z.1).idxOf l.1) (z.2.2.1 % (z.1.length + 2)) (!l.2)))
    ((f.pair j).comp (rawGet []))
    (((fst.comp k).pair (rawTag (fst.comp q) v (fst.comp j) t)).comp natEq)
  exact boolOp (· && ·) hv (boolOp (fun x y => !x || y) clause hit)

private theorem label_bound (F : CNF) : (labels F).length ≤ (bitEncode F).length := by
  rw [labels, List.length_map]
  induction F with
  | nil => simp
  | cons C F ih =>
    rw [List.flatten_cons, List.length_append, encode_cons, List.length_append, length_delimit]
    have := length_le_encode_list C
    omega

private theorem rawCube : PolyRaw cube := by
  have n : PolyRaw order := ((rawLabels.comp length).natAdd (const 1)).natMul
    (length.natAdd (const 2))
  let X : Polynomial ℕ := Polynomial.X
  let r := (X + 1) * (X + 2)
  have positions := PolyRaw.range ((n.natMul n).natMul n) (r * r * r) fun F => by
    simp only [r, X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    have hn : order F ≤ ((bitEncode F).length + 1) * ((bitEncode F).length + 2) :=
      Nat.mul_le_mul (Nat.add_le_add_right (label_bound F) _)
        (Nat.add_le_add_right (length_le_encode_list F) _)
    exact Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn
  have x : PolyRaw (fun z : CNF × ℕ => z.2) := snd
  have d : PolyRaw (fun z : CNF × ℕ => order z.1) := fst.comp n
  have y := x.natDiv d
  have xyz := (y.natDiv d).pair (((y.pair d).comp rawMod).pair ((x.pair d).comp rawMod))
  have ok := (fst.pair xyz).comp rawAllowed
  have costs := listMap (f := fun F x =>
    if allowed F (x / order F / order F) (x / order F % order F) (x % order F) then
      (0, 0) else (1, 0)) positions (ok.ite (const (0, 0)) (const (1, 0)))
  exact n.pair (costs.pair (const (0, 0)))

/-! ### Reduction on all bitstrings -/

private abbrev Formula := MonotoneThreeSat.MonotoneThreeSatInstance

private def valid (s : Formula) : Bool :=
  s.2.all fun C => decide (C.length = 3) && ((C.all fun l => decide (l.1 < s.1)) &&
    ((C.all fun l => l.2) || (C.all fun l => !l.2)))

private theorem valid_iff (s : Formula) : valid s = true ↔ MonotoneThreeSat.WellFormed s := by
  simp [valid, MonotoneThreeSat.WellFormed]

private theorem rawValid : PolyRaw valid := by
  have c : PolyRaw (fun z : Formula × CNFClause => z.2) := snd
  have pos := rawAll (p := fun _ l => l.2) c (snd.comp snd)
  have neg := rawAll (p := fun _ l => !l.2) c
    (boolOp (fun x _ => !x) (snd.comp snd) (const false))
  have bound := rawAll (p := fun z l => decide (l.1 < z.1.1)) c
    (((snd.comp fst).pair (fst.comp (fst.comp fst))).comp natLt)
  have size := ((c.comp length).pair (const 3)).comp natEq
  exact rawAll (l := fun s : Formula => s.2) (p := fun s C => decide (C.length = 3) &&
    ((C.all fun l => decide (l.1 < s.1)) && ((C.all fun l => l.2) || (C.all fun l => !l.2))))
    snd (boolOp (· && ·) size (boolOp (· && ·) bound (boolOp (· || ·) pos neg)))

private theorem reduction : Cslib.CookLevin.PolyManyOneRed
    MonotoneThreeSat.monotoneThreeSatDec planarThreeIndexAssignmentDec := by
  let no : Input := (0, [], 0, 0)
  let build (s : Formula) := if valid s then cube s.2 else no
  refine ⟨fun x => bitEncode ((bitDecode x).elim no build), ?_, ?_⟩
  · have hc : PolyCanonical Formula := polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_bool)))
    have hd : PolyDecodable Formula := polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool)))
    have hb : PolyRaw build := rawValid.ite (snd.comp rawCube) (const no)
    exact (decodeElim hc hd hb no).comp Complexity.KeyTheorems.PHCollapse.polyEncode
  · intro x
    have hn : ¬ WellFormed no := by simp [no, WellFormed]
    have encoded (i : Input) : planarThreeIndexAssignmentDec (bitEncode i) = true ↔
        WellFormed i ∧ PlanarThreeIndexAssignmentFeasible i := by
      simp [planarThreeIndexAssignmentDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, encoded]
    unfold MonotoneThreeSat.monotoneThreeSatDec
    cases bitDecode (α := Formula) x with
    | none => simp [hn]
    | some s =>
      by_cases h : MonotoneThreeSat.WellFormed s
      · simp [build, valid_iff, h, cube_wf, cube_iff s h]
      · simp [build, valid_iff, h, hn]

/-- **PLANAR 3-INDEX ASSIGNMENT is NP-complete.** Source: Frieze (1983); Ćustić, Klinz and
Woeginger (2014). -/
public theorem planarThreeIndexAssignment_npComplete :
    planarThreeIndexAssignmentDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L planarThreeIndexAssignmentDec :=
  ⟨membership, fun L h => (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L h).trans reduction⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarThreeIndexAssignment
