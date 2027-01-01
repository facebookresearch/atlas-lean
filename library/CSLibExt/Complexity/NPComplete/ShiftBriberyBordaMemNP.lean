/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ShiftBriberyBordaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Online.ListUpdate
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# SHIFT BRIBERY for Borda belongs to NP

Besides the shifts, the certificate supplies the prices paid and a table of points by candidate
and voter. Each entry can be checked locally against the original ranking. A candidate passed
by the preferred candidate loses one point; the preferred candidate gains the shift distance.

The verifier loops over certified lists of indices, not up to an arbitrary binary input.
With no voters it needs no table at all. For a nonempty electorate even one valid vote bounds
its width. To sum binary entries, read the target produced by the PARTITION reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Decoded.Readable (get len add)
open BordaManipulationTwoManipulators (IsVote bordaVector bordaScore)
open CoalitionalManipulationBorda (points score)
open Decoded.Test (le)

private abbrev Bits := List Bool

/-! ### Local tests on the proposed prices and scores -/

private abbrev Row := List ℕ × List ℕ
private abbrev Certificate := List ℕ × List ℕ × List ℕ × List ℕ × List (List ℕ)

-- Repetitions and order do not matter: the verifier only quantifies over this list.
private def covers (l : List ℕ) (n : ℕ) : Prop :=
  (n = 0 ∨ 0 ∈ l) ∧ ∀ i ∈ l, i < n ∧ (i + 1 = n ∨ i + 1 ∈ l)

private def rowOK (m p : ℕ) (cs : List ℕ) (w : Row) (k cost : ℕ) : Prop :=
  w.1.length = m ∧ (∀ d ∈ cs, d ∈ w.1) ∧ w.2.length < m ∧ w.1.getD w.2.length 0 = p ∧
    (∀ i ∈ cs, ∀ j ∈ cs, i < j → j < w.2.length → w.2.getD i 0 ≤ w.2.getD j 0) ∧
    k ≤ w.2.length ∧ cost = price w.2 k

private def pointsOK (m p : ℕ) (cs : List ℕ) (w : Row) (k d a : ℕ) : Prop :=
  ∀ r ∈ cs, w.1.getD r 0 = d →
    if d = p then a + r + 1 = m + k
    else if r < w.2.length ∧ w.2.length ≤ r + k then a + r + 2 = m
    else a + r + 1 = m

private def check (x : ShiftBriberyBordaInstance) (c : Certificate) : Prop :=
  let v := x.2.2.1
  let ks := c.2.2.1
  let costs := c.2.2.2.1
  let table := c.2.2.2.2
  x.2.1 < x.1 ∧ (v.length = 0 ∨
    covers c.1 v.length ∧ covers c.2.1 x.1 ∧ costs.length = v.length ∧
    (∀ i ∈ c.1, rowOK x.1 x.2.1 c.2.1 (v.getD i ([], [])) (ks.getD i 0) (costs.getD i 0)) ∧
    costs.sum ≤ x.2.2.2 ∧
    ∀ d ∈ c.2.1, (table.getD d []).length = v.length ∧
      (table.getD d []).sum ≤ (table.getD x.2.1 []).sum ∧
      ∀ i ∈ c.1, pointsOK x.1 x.2.1 c.2.1 (v.getD i ([], [])) (ks.getD i 0) d
        ((table.getD d []).getD i 0))

section

variable {α : Type} [BitstringEncoding α] {m p k d a : α → ℕ} {cs : α → List ℕ} {w : α → Row}

private theorem testsCovers (hc : Reads cs) (hm : Reads m) :
    Checks (fun x => covers (cs x) (m x)) := by
  refine Checks.and ((Checks.eq hm (Reads.const 0)).or (Checks.mem (Reads.const 0) hc)) ?_
  apply Checks.all hc
  have i := (Reads.self (α := α × ℕ)).snd
  have nxt := add i (Reads.const 1)
  exact (Checks.lt i hm.lift).and ((Checks.eq nxt hm.lift).or (Checks.mem nxt hc.lift))

private theorem testsRow (hm : Reads m) (hp : Reads p) (hc : Reads cs) (hw : Reads w)
    (hk : Reads k) (ha : Reads a) :
    Checks (fun x => rowOK (m x) (p x) (cs x) (w x) (k x) (a x)) := by
  have paid := Checks.eq ha (get (Decoded.Reads.cons (Reads.const 0) hw.snd) hk 0)
  have pos := len hw.snd
  refine (Checks.lengthEq hw.fst hm).and (Checks.and ?_ ((Checks.lt pos hm).and
    ((Checks.eq (get hw.fst pos 0) hp).and (Checks.and ?_ (Checks.and (le hk pos) paid)))))
  · apply Checks.all hc
    exact Checks.mem Reads.self.snd hw.fst.lift
  · apply Checks.all hc
    apply Checks.all hc.lift
    have ij := Reads.self (α := (α × ℕ) × ℕ)
    have prices := hw.snd.lift (γ := ℕ) |>.lift (γ := ℕ)
    exact (Checks.lt ij.fst.snd ij.snd).imp ((Checks.lt ij.snd (len prices)).imp
      (le (get prices ij.fst.snd 0) (get prices ij.snd 0)))

private theorem testsPoints (hm : Reads m) (hp : Reads p) (hc : Reads cs) (hw : Reads w)
    (hk : Reads k) (hd : Reads d) (ha : Reads a) :
    Checks (fun x => pointsOK (m x) (p x) (cs x) (w x) (k x) (d x) (a x)) := by
  unfold pointsOK
  apply Checks.all hc
  have r := (Reads.self (α := α × ℕ)).snd
  have t := add ha.lift r
  have j := len (hw.snd.lift (γ := ℕ))
  have passed := (Checks.lt r j).and (le j (add r hk.lift))
  have pref := Checks.eq (hd.lift (γ := ℕ)) hp.lift
  refine (Checks.eq (get hw.fst.lift r 0) hd.lift).imp ?_
  simp only [ite_prop_iff_and]
  exact (pref.imp (Checks.eq (add t (Reads.const 1)) (add hm.lift hk.lift))).and
    (pref.not.imp ((passed.imp (Checks.eq (add t (Reads.const 2)) hm.lift)).and
      (passed.not.imp (Checks.eq (add t (Reads.const 1)) hm.lift))))

end

private theorem testsCheck : Checks (fun q : ShiftBriberyBordaInstance × Certificate =>
    check q.1 q.2) := by
  have q := Reads.self (α := ShiftBriberyBordaInstance × Certificate)
  have m := q.fst.fst
  have p := q.fst.snd.fst
  have v := q.fst.snd.snd.fst
  have is := q.snd.fst
  have cs := q.snd.snd.fst
  have ks := q.snd.snd.snd.fst
  have costs := q.snd.snd.snd.snd.fst
  have table := q.snd.snd.snd.snd.snd
  refine (Checks.lt p m).and ((Checks.lengthEq v (Reads.const 0)).or ((testsCovers is (len v)).and
    ((testsCovers cs m).and ((Checks.lengthEq costs (len v)).and (Checks.and ?_ (Checks.and
      (le (Decoded.Readable.sum costs) q.fst.snd.snd.snd) ?_))))))
  · apply Checks.all is
    have i := (Reads.self (α := (ShiftBriberyBordaInstance × Certificate) × ℕ)).snd
    exact testsRow m.lift p.lift cs.lift (get v.lift i ([], [])) (get ks.lift i 0)
      (get costs.lift i 0)
  · apply Checks.all cs
    have d := (Reads.self (α := (ShiftBriberyBordaInstance × Certificate) × ℕ)).snd
    have col := get table.lift d []
    refine (Checks.lengthEq col (len v.lift)).and (Checks.and
      (le (Decoded.Readable.sum col) (Decoded.Readable.sum (get table.lift p.lift []))) ?_)
    apply Checks.all is.lift
    have i := (Reads.self (α := ((ShiftBriberyBordaInstance × Certificate) × ℕ) × ℕ)).snd
    exact testsPoints m.lift.lift p.lift.lift cs.lift.lift (get v.lift.lift i ([], []))
      (get ks.lift.lift i 0) d.lift (get (Decoded.Readable.lift col) i 0)

/-! ### Correctness of the local checks -/

private theorem covers_iff {l : List ℕ} {n : ℕ} : covers l n ↔ ∀ i, i ∈ l ↔ i < n := by
  constructor
  · intro h i
    refine ⟨fun hi => (h.2 i hi).1, ?_⟩
    induction i with
    | zero => exact fun h0 => h.1.resolve_left (by omega)
    | succ i ih =>
      intro hi
      exact (h.2 i (ih (by omega))).2.resolve_left (by omega)
  · intro h
    exact ⟨or_iff_not_imp_left.mpr fun hn => (h 0).2 (by omega), fun i hi =>
      ⟨(h i).1 hi, or_iff_not_imp_left.mpr fun he => (h _).2 (by have := (h i).1 hi; omega)⟩⟩

private theorem rowOK_iff {m p k cost : ℕ} {w : Row} {cs : List ℕ}
    (hc : ∀ i, i ∈ cs ↔ i < m) (hp : p < m) :
    rowOK m p cs w k cost ↔
      (IsVote m w.1 ∧ w.2.length = w.1.idxOf p ∧ w.2.Pairwise (· ≤ ·)) ∧
      k ≤ w.1.idxOf p ∧ cost = price w.2 k := by
  constructor
  · rintro ⟨hl, hin, hj, he, hmono, hk, ha⟩
    have hv : w.1.Perm (List.range m) :=
      ((List.subperm_of_subset List.nodup_range (show List.range m ⊆ w.1 from
        fun d hd => hin d ((hc d).2 (List.mem_range.mp hd)))).perm_of_length_le (by simp [hl])).symm
    have hn := hv.nodup_iff.mpr List.nodup_range
    rw [List.getD_eq_getElem _ _ (hj.trans_eq hl.symm)] at he
    have e : w.1.idxOf p = w.2.length := by rw [← he, hn.idxOf_getElem]
    refine ⟨⟨hv, e.symm, List.pairwise_iff_getElem.mpr ?_⟩, e.symm ▸ hk, ha⟩
    intro i j hi hj' hij
    simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj'] using
      hmono i ((hc i).2 (hi.trans hj)) j ((hc j).2 (hj'.trans hj)) hij hj'
  · rintro ⟨⟨hv, he, hs⟩, hk, ha⟩
    unfold IsVote at hv
    have hl : w.1.length = m := hv.length_eq.trans List.length_range
    have hj := List.idxOf_lt_length_iff.mpr (hv.mem_iff.mpr (List.mem_range.mpr hp))
    refine ⟨hl, fun d hd => hv.mem_iff.mpr (List.mem_range.mpr ((hc d).1 hd)), by omega,
      ?_, ?_, by omega, ha⟩
    · rw [he, List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
    · intro i _ j _ hij hj'
      rw [List.getD_eq_getElem _ _ (hij.trans hj'), List.getD_eq_getElem _ _ hj']
      exact List.pairwise_iff_getElem.mp hs i j _ _ hij

-- Inserting p leaves the prefix alone and increases all suffix indices by one.
private theorem insert_idx {u : List ℕ} {d p q : ℕ} (hd : d ∈ u) (hne : d ≠ p) :
    (u.take q ++ p :: u.drop q).idxOf d =
      if u.idxOf d < q then u.idxOf d else u.idxOf d + 1 := by
  have e := congrArg (List.idxOf d) (List.take_append_drop q u)
  by_cases h : d ∈ u.take q
  · rw [List.idxOf_append_of_mem h] at e ⊢
    simp [e, (List.mem_take_iff_idxOf_lt hd).mp h]
  · rw [List.idxOf_append_of_notMem h] at e ⊢
    rw [List.idxOf_cons_ne _ hne.symm]
    have := mt (List.mem_take_iff_idxOf_lt hd).mpr h
    simp only [this, ↓reduceIte, Nat.add_succ, e]

private theorem shifted_idx {v : List ℕ} {p d k : ℕ} (hn : v.Nodup) (hp : p ∈ v)
    (hd : d ∈ v) :
    (shift v p k).idxOf d = if d = p then v.idxOf p - k
      else if v.idxOf d < v.idxOf p ∧ v.idxOf p ≤ v.idxOf d + k then v.idxOf d + 1
      else v.idxOf d := by
  unfold shift
  by_cases h : d = p
  · subst d
    have hnot : p ∉ (v.erase p).take (v.idxOf p - k) :=
      fun he => hn.not_mem_erase (List.mem_of_mem_take he)
    have := List.idxOf_lt_length_iff.mpr hp
    rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, List.length_take,
      List.length_erase_of_mem hp]
    simp only [↓reduceIte]
    omega
  · rw [insert_idx ((List.mem_erase_of_ne h).mpr hd) h,
      Cslib.Algorithms.Lean.Online.ListUpdate.idxOf_erase hn h hd hp]
    have : v.idxOf d ≠ v.idxOf p := mt (List.idxOf_inj hd).mp h
    simp only [h, ↓reduceIte]
    split_ifs <;> omega

private theorem borda_points (m v d) :
    points (bordaVector m) v d = m - 1 - v.idxOf d := by
  unfold points bordaVector
  by_cases h : v.idxOf d < (List.range m).reverse.length
  · rw [List.getD_eq_getElem _ _ h, List.getElem_reverse, List.getElem_range, List.length_range]
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    simp only [List.length_reverse, List.length_range] at h
    omega

private theorem pointsOK_iff {m p k d a : ℕ} {cs : List ℕ} {w : Row}
    (hc : ∀ i, i ∈ cs ↔ i < m) (hp : p < m) (hd : d < m) (hv : IsVote m w.1)
    (he : w.2.length = w.1.idxOf p) (hk : k ≤ w.1.idxOf p) :
    pointsOK m p cs w k d a ↔ a = points (bordaVector m) (shift w.1 p k) d := by
  unfold IsVote at hv
  have hn := hv.nodup_iff.mpr List.nodup_range
  have hp' := hv.mem_iff.mpr (List.mem_range.mpr hp)
  have hd' := hv.mem_iff.mpr (List.mem_range.mpr hd)
  have hl := hv.length_eq.trans List.length_range
  have hj := List.idxOf_lt_length_iff.mpr hp'
  have hr := List.idxOf_lt_length_iff.mpr hd'
  rw [borda_points, shifted_idx hn hp' hd']
  unfold pointsOK
  rw [he]
  constructor
  · intro h
    specialize h (w.1.idxOf d) ((hc _).2 (by omega)) (by
      rw [List.getD_eq_getElem _ _ hr, List.getElem_idxOf])
    split_ifs at h ⊢ <;> subst_vars <;> omega
  · intro h r hrc e
    have hr' := (hc r).1 hrc
    rw [List.getD_eq_getElem _ _ (hr'.trans_eq hl.symm)] at e
    have er : w.1.idxOf d = r := by rw [← e, hn.idxOf_getElem]
    subst r
    split_ifs at h ⊢ <;> subst_vars <;> omega

/-! ### Equivalence with the election problem -/

private def charges (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) : List ℕ :=
  List.ofFn fun i => price (x.2.2.1.get i).2 (k i)

private def column (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) (d : ℕ) : List ℕ :=
  List.ofFn fun i => points (bordaVector x.1) (shift (x.2.2.1.get i).1 x.2.1 (k i)) d

private theorem score_eq (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) (d : ℕ) :
    bordaScore x.1 (List.ofFn fun i => shift (x.2.2.1.get i).1 x.2.1 (k i)) d =
      (column x k d).sum := by
  simp [bordaScore, score, List.map_ofFn, Function.comp_def, column]

private theorem eq_ofFn {l : List ℕ} {n : ℕ} {f : Fin n → ℕ} (hl : l.length = n)
    (h : ∀ i : Fin n, l.getD i.val 0 = f i) : l = List.ofFn f := by
  apply List.ext_getElem (by simp [hl])
  intro i hi _
  simpa only [List.getD_eq_getElem _ _ hi, List.getElem_ofFn] using h ⟨i, hl ▸ hi⟩

private theorem sound {x : ShiftBriberyBordaInstance} {c : Certificate} (h : check x c) :
    WellFormed x ∧ ShiftBriberyBordaFeasible x := by
  rcases h with ⟨hp, h0 | ⟨hi, hc, hl, rows, budget, win⟩⟩
  · have he : x.2.2.1 = [] := List.length_eq_zero_iff.mp h0
    refine ⟨⟨hp, by simp [he]⟩, fun _ => 0, fun _ => Nat.zero_le _, ?_, ?_⟩
    · have : IsEmpty (Voter x) := ⟨fun i => by have := i.isLt; omega⟩
      simp
    · intro d _
      rw [List.ofFn_eq_nil_iff.mpr h0]
      simp [bordaScore, score]
  have indices := covers_iff.mp hi
  have candidates := covers_iff.mp hc
  let k : Voter x → ℕ := fun i => c.2.2.1.getD i.val 0
  have valid (i : Voter x) := (rowOK_iff candidates hp).mp
    (rows i.val ((indices _).2 i.isLt))
  have hv (i : Voter x) := List.getD_eq_getElem x.2.2.1 ([], []) i.isLt
  simp only [hv] at valid
  have prices : c.2.2.2.1 = charges x k := eq_ofFn hl fun i => (valid i).2.2
  have scores (d : ℕ) (hd : d < x.1) : c.2.2.2.2.getD d [] = column x k d := by
    obtain ⟨len, _, pts⟩ := win d ((candidates d).2 hd)
    apply eq_ofFn len
    intro i
    have hh := pts i.val ((indices _).2 i.isLt)
    rw [List.getD_eq_getElem _ _ i.isLt] at hh
    exact (pointsOK_iff candidates hp hd (valid i).1.1 (valid i).1.2.1 (valid i).2.1).mp hh
  refine ⟨⟨hp, ?_⟩, k, fun i => (valid i).2.1, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
    exact (valid i).1
  · rw [prices, charges, List.sum_ofFn] at budget
    exact budget
  · intro d hd
    rw [score_eq, score_eq, ← scores d hd, ← scores _ hp]
    exact (win d ((candidates d).2 hd)).2.1

private def certificate (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) : Certificate :=
  (List.range x.2.2.1.length, List.range x.1, List.ofFn k, charges x k,
    List.ofFn fun d : Fin x.1 => column x k d.val)

private theorem complete {x : ShiftBriberyBordaInstance} (hw : WellFormed x)
    {k : Voter x → ℕ} (hk : ∀ i, k i ≤ (x.2.2.1.get i).1.idxOf x.2.1)
    (hb : (charges x k).sum ≤ x.2.2.2)
    (hwin : ∀ d < x.1, (column x k d).sum ≤ (column x k x.2.1).sum) :
    check x (certificate x k) := by
  have cov (n : ℕ) := covers_iff.mpr (fun i => List.mem_range (m := i) (n := n))
  have valid (i : Voter x) := hw.2 _ (List.get_mem x.2.2.1 i)
  have tab (d : ℕ) (hd : d < x.1) :
      (List.ofFn fun d : Fin x.1 => column x k d.val).getD d [] = column x k d := by
    simp [List.getD_eq_getElem?_getD, hd]
  refine ⟨hw.1, Or.inr ⟨cov _, cov _, List.length_ofFn, ?_, hb, ?_⟩⟩
  · intro i hi
    let j : Voter x := ⟨i, List.mem_range.mp hi⟩
    have h := (rowOK_iff (covers_iff.mp (cov _)) hw.1).mpr
      ⟨valid j, hk j, (rfl : price (x.2.2.1.get j).2 (k j) = _)⟩
    simpa [certificate, charges, List.getD_eq_getElem?_getD, j, j.isLt] using h
  · intro d hd
    have hd' : d < x.1 := List.mem_range.mp hd
    dsimp only [certificate]
    rw [tab d hd', tab _ hw.1]
    refine ⟨List.length_ofFn, hwin d hd', ?_⟩
    intro i hi
    let j : Voter x := ⟨i, List.mem_range.mp hi⟩
    have h := (pointsOK_iff (covers_iff.mp (cov _)) hw.1 hd' (valid j).1 (valid j).2.1
      (hk j) (a := points (bordaVector x.1) (shift (x.2.2.1.get j).1 x.2.1 (k j)) d)).mpr rfl
    simpa [column, List.getD_eq_getElem?_getD, j, j.isLt] using h

/-! ### Size of a certificate for a nonempty electorate -/

private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X + 1
  let u := n * (Polynomial.C 2 * n + 1)
  Polynomial.C 8 * u + Polynomial.C 4 + n * (Polynomial.C 2 * u + 1)

private theorem certificate_bound {s : Bits} {x : ShiftBriberyBordaInstance}
    (hx : bitDecode s = some x) (hw : WellFormed x) (hne : x.2.2.1.length ≠ 0)
    {k : Voter x → ℕ} (hk : ∀ i, k i ≤ (x.2.2.1.get i).1.idxOf x.2.1)
    (hb : (charges x k).sum ≤ x.2.2.2) :
    (bitEncode (certificate x k)).length ≤ bound.eval s.length := by
  let n := s.length + 1
  let u := n * (2 * n + 1)
  have rest := (decode_pair_fields (decode_pair_fields hx).2).2
  have hraw := (decode_pair_fields rest).1
  have hlen := length_frames (afterFrame (afterFrame s))
  have h1 := length_afterFrame_le s
  have h2 := length_afterFrame_le (afterFrame s)
  have hn : x.2.2.1.length < n := by
    have : x.2.2.1.length ≤ (firstFrame (afterFrame (afterFrame s))).length :=
      decoded_list_length_le hraw
    omega
  have hv (i : Voter x) := (hw.2 _ (List.get_mem x.2.2.1 i)).1
  have hm : x.1 < n := by
    let i : Voter x := ⟨0, by omega⟩
    have htotal := sum_le_of_decode (fun w : Row => w.1.length)
      (fun _ _ h => decoded_fst_list_length_le h) hraw
    have hi : (x.2.2.1.get i).1.length ≤ (firstFrame (afterFrame (afterFrame s))).length :=
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun w : Row => w.1.length)
        (List.get_mem x.2.2.1 i))).trans htotal
    have he := (show (x.2.2.1.get i).1.Perm (List.range x.1) from hv i).length_eq
    rw [List.length_range] at he
    rw [he] at hi
    omega
  have hbudget : x.2.2.2.size ≤ n := by
    have e : decodeNat (afterFrame (afterFrame (afterFrame s))) = x.2.2.2 :=
      Option.some.inj (decode_pair_fields rest).2
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (afterFrame (afterFrame (afterFrame s)))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, e] at h
    omega
  have hr (j : ℕ) (hj : j < n) : (bitEncode (List.range j)).length ≤ u :=
    bounded_nat_list_encode_length_le _ n (by simpa using hj.le)
      (fun _ h => (List.mem_range.mp h).trans hj)
  have hks : (bitEncode (List.ofFn k)).length ≤ u := by
    apply bounded_nat_list_encode_length_le _ n (by simpa using hn.le)
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hl := (show (x.2.2.1.get i).1.Perm (List.range x.1) from hv i).length_eq
    rw [List.length_range] at hl
    exact (hk i).trans_lt (List.idxOf_le_length.trans_lt (hl.trans_lt hm))
  have hcost : (bitEncode (charges x k)).length ≤ u := by
    refine (list_nat_encode_length_le _ n (fun _ ha =>
      (Nat.size_le_size ((List.le_sum_of_mem ha).trans hb)).trans hbudget)).trans ?_
    exact Nat.mul_le_mul_right _ (by simpa [charges] using hn.le)
  let cols := List.ofFn fun d : Fin x.1 => column x k d.val
  have hcols : (bitEncode cols).length ≤ n * (2 * u + 1) := by
    refine (Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le (l := cols) (m := u) ?_).trans ?_
    · intro col hcol
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hcol
      apply bounded_nat_list_encode_length_le _ n (by simpa [column] using hn.le)
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      rw [borda_points]
      omega
    · simpa [cols] using Nat.mul_le_mul_right (2 * u + 1) hm.le
  change (delimit (bitEncode (List.range x.2.2.1.length)) ++
    (delimit (bitEncode (List.range x.1)) ++ (delimit (bitEncode (List.ofFn k)) ++
    (delimit (bitEncode (charges x k)) ++ bitEncode cols)))).length ≤ _
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 8 * u + 4 + n * (2 * u + 1)
  have hrn := hr _ hn
  have hrm := hr _ hm
  omega

/-- **SHIFT BRIBERY for Borda belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shiftBriberyBorda_mem_NP :
    shiftBriberyBordaDec ∈ Cslib.Complexity.NP := by
  classical
  have ns := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable ShiftBriberyBordaInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod ns ns)) polyDecodable_nat))
  have cert : PolyDecodable Certificate := polyDecodable_prod ns (polyDecodable_prod ns
    (polyDecodable_prod ns (polyDecodable_prod ns (polyDecodable_list ns))))
  refine mem_NP_of_checks (good := fun x => WellFormed x ∧ ShiftBriberyBordaFeasible x)
    (check := check) inst cert bound (fun s => ?_) testsCheck (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := ShiftBriberyBordaInstance) s <;> simp [shiftBriberyBordaDec, hx]
  · rintro s x hx ⟨hw, k, hk, hb, hwin⟩
    by_cases h0 : x.2.2.1.length = 0
    · refine ⟨([], [], [], [], []), ⟨hw.1, .inl h0⟩, ?_⟩
      change 4 ≤ _
      simp only [bound, Polynomial.eval_add, Polynomial.eval_C]
      omega
    have budget : (charges x k).sum ≤ x.2.2.2 := by rwa [charges, List.sum_ofFn]
    simp only [score_eq] at hwin
    exact ⟨_, complete hw hk budget hwin, certificate_bound hx hw h0 hk budget⟩

end MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda
