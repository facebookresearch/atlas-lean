/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopDelaysWeightedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# NP membership for the two-machine unit open shop with delays and weights

A certificate lists one row per job, in input order. Adjacent rows carry decreasing labels
and suffix costs. Each row has its own table of partial products, checked by doubling and
adding according to the bits of the weight. This costs one line per bit, not per unit of
weight. The verifier need only schedule positive-weight jobs: zero-weight jobs can run later.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open UnitFlowShopDelaysWeighted (UnitFlowShopDelaysWeightedInstance WellFormed)

private abbrev Word := List Bool

/-! ### Adjacent frames, with an implicit zero row after the last one -/

private def rows (rs : List Word) : Word := (rs.map delimit).flatten

private theorem rows_cons (r : Word) (rs : List Word) :
    rows (r :: rs) = delimit r ++ rows rs := rfl

private def adjacent (P : Word → Word → Word → Bool) (c w : Word) : Bool :=
  all2 P c w (afterFrame (w ++ delimit []))

private theorem adjacent_rows {P : Word → Word → Word → Bool} {c w : Word}
    (h : adjacent P c w = true) : ∃ rs, w = rows rs := by
  unfold adjacent all2 at h
  split at h
  · exact ⟨_, blocks_decode_sound (by assumption)⟩
  · contradiction

private theorem adjacent_cons (P : Word → Word → Word → Bool) (c r : Word) (rs : List Word) :
    adjacent P c (rows (r :: rs)) = true ↔
      P c r (firstFrame (rows rs)) = true ∧ adjacent P c (rows rs) = true := by
  have step (p q : Word) (ps qs : List Word) :
      all2 P c (rows (p :: ps)) (rows (q :: qs)) = true ↔
        P c p q = true ∧ all2 P c (rows ps) (rows qs) = true := by
    unfold rows
    rw [all2_frames, all2_frames]
    simp [and_left_comm]
  have app (ts : List Word) : rows ts ++ delimit [] = rows (ts ++ [[]]) := by
    simp [rows]
  unfold adjacent
  rw [rows_cons, List.append_assoc, afterFrame_delimit, ← rows_cons]
  cases rs with
  | nil => exact step r [] [] []
  | cons s ss =>
    rw [rows_cons s ss, List.append_assoc, firstFrame_delimit, afterFrame_delimit,
      app ss, ← rows_cons, ← rows_cons]
    exact step _ _ _ _

private theorem adjacent_poly {P : Word → Word → Word → Bool}
    (h : IsPolyTime fun z => P (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z))) {c w : Word → Word} (hc : IsPolyTime c) (hw : IsPolyTime w) :
    IsPolyTime fun z => adjacent P (c z) (w z) :=
  polyAll2 h hc hw ((polyAppend hw (polyConst (delimit []))).comp polyAfterFrame)

/-! ### Binary product tables -/

-- Three summands let one check both a double plus an optional digit and a suffix cost
-- plus the two contributions from the last start time and the final unit of processing.
private def triple (a b c d : ℕ) : Bool :=
  decide (a + b + c = d)

private theorem triple_iff (a b c d : ℕ) : triple a b c d = true ↔ a + b + c = d := by
  simp [triple]

private theorem triple_poly {a b c d : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun z => triple (decodeNat (a z)) (decodeNat (b z)) (decodeNat (c z))
      (decodeNat (d z)) := by
  have norm {f : Word → Word} (hf : IsPolyTime f) :
      IsPolyTime fun z => encodeNat (decodeNat (f z)) := by
    simp_rw [← FramedCNF.normalizeNat_eq_encode_decode]
    exact hf.comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have args := polyPack (norm hd) (polyPack (norm ha) (polyPack (norm hb)
    (polyPack (norm hc) (polyConst []))))
  have chk : IsPolyTime fun z => Karp.SSVerify.ssCheck
      (Karp.encodeSS [decodeNat (a z), decodeNat (b z), decodeNat (c z)] (decodeNat (d z)))
      [true, true, true] :=
    (polyPair args (polyConst [true, true, true])).comp Karp.isPolyTime_ssCheck
  convert chk using 2 with z
  rw [Bool.eq_iff_iff, triple_iff, Karp.SSVerify.ssCheck_encode]
  simp [Karp.SSVerify.pick, Nat.add_assoc]

-- A line (n, q) above (k, p) satisfies n = 2k + b and q = 2p + b * m for the same
-- bit b. The implicit last line is (0, 0), so every line satisfies q = n * m.
private def digit (m u v : Word) : Bool :=
  let k := decodeNat (firstFrame v)
  let p := decodeNat (afterFrame v)
  let n := decodeNat (firstFrame u)
  let q := decodeNat (afterFrame u)
  (triple k k 0 n && triple p p 0 q) || (triple k k 1 n && triple p p (decodeNat m) q)

private theorem digit_poly : IsPolyTime fun z => digit (firstFrame z)
    (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have u := polyAfterFrame.comp polyFirstFrame
  have v := polyAfterFrame.comp polyAfterFrame
  have k := v.comp polyFirstFrame
  have p := v.comp polyAfterFrame
  have n := u.comp polyFirstFrame
  have q := u.comp polyAfterFrame
  exact combine Bool.or (combine Bool.and (triple_poly k k (polyConst []) n)
    (triple_poly p p (polyConst []) q)) (combine Bool.and (triple_poly k k (polyConst [true]) n)
    (triple_poly p p polyFirstFrame q))

private def factor (w : Word) := decodeNat (firstFrame (firstFrame w))
private def value (w : Word) := decodeNat (afterFrame (firstFrame w))

private theorem product_sound {m w : Word} (h : adjacent digit m w = true) :
    value w = factor w * decodeNat m := by
  obtain ⟨rs, rfl⟩ := adjacent_rows h
  induction rs with
  | nil => exact (Nat.zero_mul _).symm
  | cons a rs ih =>
    obtain ⟨ha, ht⟩ := (adjacent_cons ..).mp h
    have eq := ih ht
    simp only [digit, Bool.or_eq_true, Bool.and_eq_true, triple_iff] at ha
    simp only [value, factor, rows_cons, firstFrame_delimit] at eq ⊢
    rcases ha with ⟨hn, hp⟩ | ⟨hn, hp⟩ <;> rw [← hp, ← hn, eq]
    all_goals simp [Nat.add_mul]

private theorem product_short (m : Word) (B n : ℕ) (hn : n.size ≤ B)
    (hp : (n * decodeNat m).size ≤ B) :
    ∃ w, adjacent digit m w = true ∧ factor w = n ∧ value w = n * decodeNat m ∧
      w.length ≤ n.size * (6 * B + 3) := by
  induction n using Nat.binaryRec with
  | zero => exact ⟨[], rfl, rfl, (Nat.zero_mul _).symm, Nat.zero_le _⟩
  | bit b n ih =>
    by_cases hz : Nat.bit b n = 0
    · rw [hz]
      exact ⟨[], rfl, rfl, (Nat.zero_mul _).symm, Nat.zero_le _⟩
    rw [Nat.size_bit hz] at hn ⊢
    have hle : n ≤ Nat.bit b n := by cases b <;> simp [Nat.bit] <;> omega
    have hprod := Nat.size_le_size (Nat.mul_le_mul_right (decodeNat m) hle)
    obtain ⟨w, hw, hf, hv, hl⟩ := ih (by omega) (hprod.trans hp)
    let a := delimit (encodeNat (Nat.bit b n)) ++ encodeNat (Nat.bit b n * decodeNat m)
    refine ⟨delimit a ++ w, ?_, ?_, ?_, ?_⟩
    · obtain ⟨rs, rfl⟩ := adjacent_rows hw
      rw [← rows_cons, adjacent_cons]
      refine ⟨?_, hw⟩
      unfold factor at hf
      unfold value at hv
      simp only [digit, a, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hf, hv,
        Bool.or_eq_true, Bool.and_eq_true, triple_iff]
      cases b
      · left; simp [Nat.bit, two_mul, Nat.add_mul]
      · right; simp [Nat.bit, two_mul, Nat.add_mul]
    · simp [factor, a]
    · simp [value, a]
    · simp only [a, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
        Nat.size_bit hz]
      rw [Nat.succ_mul n.size]
      omega

/-! ### The verifier -/

-- The five initial fields are a label, two starts, separation slack and a suffix cost.
-- A charged job needs positive slack beyond its delay. The remaining frames form the
-- product table for weight times the later start.
private def label (r : Word) := decodeNat (firstFrame r)
private def left (r : Word) := firstFrame (afterFrame r)
private def right (r : Word) := firstFrame (afterFrame (afterFrame r))
private def slack (r : Word) := decodeNat (firstFrame (afterFrame (afterFrame (afterFrame r))))
private def budget (r : Word) := afterFrame (afterFrame (afterFrame (afterFrame r)))
private def total (r : Word) := decodeNat (firstFrame (budget r))
private def tape (r : Word) := afterFrame (budget r)
private def later (r : Word) : Word :=
  if decide (decodeNat (left r) < decodeNat (right r)) then right r else left r

private def job (d w : ℕ) (r : Word) : Bool :=
  let x := decodeNat (left r)
  let y := decodeNat (right r)
  decide (factor (tape r) = w) && adjacent digit (later r) (tape r) &&
    (decide (w = 0) || (decide (0 < slack r) &&
      (triple x d (slack r) y || triple y d (slack r) x)))

private def matchJob (_ p r : Word) := job (decodeNat (firstFrame p)) (decodeNat (afterFrame p)) r

private def link (_ r s : Word) : Bool :=
  decide (label s < label r) && triple (total s) (factor (tape r)) (value (tape r)) (total r)

private def separate (r s : Word) : Bool :=
  decide (label r = label s) || decide (factor (tape r) = 0) || decide (factor (tape s) = 0) ||
    (!decide (decodeNat (left r) = decodeNat (left s)) &&
      !decide (decodeNat (right r) = decodeNat (right s)))

private def verify (q : Word × Word) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := UnitFlowShopDelaysWeightedInstance) x).isSome &&
    all2 matchJob [] (firstFrame x) w && adjacent link [] w &&
    allF (fun ws r => allF separate r ws) w w &&
    !decide (decodeNat (afterFrame x) < total (firstFrame w))

private theorem job_poly : IsPolyTime fun z => matchJob (firstFrame z)
    (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have p := polyAfterFrame.comp polyFirstFrame
  have r := polyAfterFrame.comp polyAfterFrame
  have a := r.comp polyAfterFrame
  have b := a.comp polyAfterFrame
  have c := b.comp polyAfterFrame
  have x := a.comp polyFirstFrame
  have y := b.comp polyFirstFrame
  have t := c.comp polyFirstFrame
  have f := ((c.comp polyAfterFrame).comp polyAfterFrame)
  have d := p.comp polyFirstFrame
  have w := p.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and
    (polyNatEq ((f.comp polyFirstFrame).comp polyFirstFrame) w)
    (adjacent_poly digit_poly (polyIte (polyNatLt x y) y x) f))
    (combine Bool.or (polyNatEq w (polyConst [])) (combine Bool.and (polyNatLt (polyConst []) t)
      (combine Bool.or (triple_poly x d t y) (triple_poly y d t x))))

private theorem link_poly : IsPolyTime fun z => link (firstFrame z)
    (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have r := polyAfterFrame.comp polyFirstFrame
  have s := polyAfterFrame.comp polyAfterFrame
  have cost {f : Word → Word} (h : IsPolyTime f) : IsPolyTime fun z => budget (f z) :=
    (((h.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have t := ((cost r).comp polyAfterFrame).comp polyFirstFrame
  exact combine Bool.and (polyNatLt (s.comp polyFirstFrame) (r.comp polyFirstFrame))
    (triple_poly ((cost s).comp polyFirstFrame) (t.comp polyFirstFrame) (t.comp polyAfterFrame)
      ((cost r).comp polyFirstFrame))

private theorem separate_poly : IsPolyTime fun z => separate (firstFrame z) (afterFrame z) := by
  have zero {f : Word → Word} (h : IsPolyTime f) :
      IsPolyTime fun z => decide (factor (tape (f z)) = 0) := by
    have t := (((h.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
      polyAfterFrame
    exact polyNatEq (((t.comp polyAfterFrame).comp polyFirstFrame).comp polyFirstFrame)
      (polyConst [])
  have diff {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    polyNotB (polyNatEq (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
  have r := polyFirstFrame.comp polyAfterFrame
  have s := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.or (combine Bool.or (combine Bool.or
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (zero polyFirstFrame)) (zero polyAfterFrame))
    (combine Bool.and (diff r s) (diff (r.comp polyAfterFrame) (s.comp polyAfterFrame)))

private theorem verify_poly : IsPolyTime verify := by
  have split : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp split
  have w := polyAfterFrame.comp split
  have dec : PolyDecodable UnitFlowShopDelaysWeightedInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat
  have h := ((w.comp polyFirstFrame).comp polyAfterFrame).comp polyAfterFrame
  have checks := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (dec _ x) (polyAll2 job_poly (polyConst []) (x.comp polyFirstFrame) w))
    (adjacent_poly link_poly (polyConst []) w))
    (polyAllF (P := fun ws r => allF separate r ws)
      (polyAllF separate_poly polyAfterFrame polyFirstFrame) w w))
    (polyNotB (polyNatLt (x.comp polyAfterFrame)
      (((h.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)))
  refine polyFromRaw checks ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Reading the rows in input order -/

private def sheet {n : ℕ} (r : Fin n → Word) := rows (List.ofFn r)

private theorem match_sheet {x : Word} {js : List (ℕ × ℕ)} (hx : bitDecode x = some js)
    (r : Fin js.length → Word) : all2 matchJob [] x (sheet r) = true ↔
      ∀ j, job (js.get j).1 (js.get j).2 (r j) = true := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some js at hx
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hx
  have hs := List.mapM_eq_some_iff_forall₂.mp hd
  rw [blocks_decode_sound hb]
  unfold sheet rows
  rw [all2_frames, Bool.and_eq_true, decide_eq_true_eq, hs.length_eq, List.length_ofFn,
    and_iff_right rfl]
  clear hx hb hd
  induction hs with
  | nil => simp
  | @cons b a bs js ha _ ih =>
    obtain ⟨hd, hw⟩ := decode_pair_fields ha
    change some (decodeNat (firstFrame b)) = some a.1 at hd
    change some (decodeNat (afterFrame b)) = some a.2 at hw
    rw [List.ofFn_succ, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    erw [Fin.forall_fin_succ]
    refine and_congr ?_ (ih (fun j => r j.succ))
    simp only [matchJob, Option.some.inj hd, Option.some.inj hw, List.get_cons_zero]

private theorem unpack_sheet {x w : Word} {js : List (ℕ × ℕ)} (hx : bitDecode x = some js)
    (h : all2 matchJob [] x w = true) : ∃ r : Fin js.length → Word, w = sheet r := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some js at hx
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hx
  have hs := (List.mapM_eq_some_iff_forall₂.mp hd).length_eq
  unfold all2 at h
  rw [hb] at h
  cases hw : undelimitBlocks w with
  | none => simp [hw] at h
  | some rs =>
    simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at h
    have he := hs.symm.trans h.1
    suffices ∀ n : ℕ, n = rs.length → ∃ r : Fin n → Word, w = sheet r from this _ he
    rintro _ rfl
    exact ⟨rs.get, by rw [sheet, List.ofFn_get]; exact blocks_decode_sound hw⟩

private theorem verify_sheet {x : Word} {i : UnitFlowShopDelaysWeightedInstance}
    (hx : bitDecode x = some i) (r : Fin i.1.length → Word) :
    verify (x, sheet r) = true ↔
      (∀ j, job (i.1.get j).1 (i.1.get j).2 (r j) = true) ∧
      adjacent link [] (sheet r) = true ∧ (∀ j k, separate (r j) (r k) = true) ∧
      total (firstFrame (sheet r)) ≤ i.2 := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  change some (decodeNat (afterFrame x)) = some i.2 at hk
  have eq : undelimitBlocks (sheet r) = some (List.ofFn r) := undelimitBlocks_flatten_delimit _
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, match_sheet hj,
    allF, eq, List.all_eq_true, List.forall_mem_ofFn_iff, Option.some.inj hk, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, and_assoc]

private def cost (r : Word) := factor (tape r) + value (tape r)

private theorem read_links {n : ℕ} (r : Fin n → Word) (h : adjacent link [] (sheet r) = true) :
    total (firstFrame (sheet r)) = ∑ j, cost (r j) ∧
    (∀ j, label (r j) ≤ label (firstFrame (sheet r))) ∧
    Function.Injective (fun j => label (r j)) := by
  induction n with
  | zero =>
    refine ⟨?_, fun j => j.elim0, fun j => j.elim0⟩
    rw [Fin.sum_univ_zero]; rfl
  | succ n ih =>
    let t := fun j : Fin n => r j.succ
    have hs : sheet r = rows (r 0 :: List.ofFn t) := by rw [sheet, List.ofFn_succ]
    rw [hs, adjacent_cons] at h
    obtain ⟨he, hl, hi⟩ := ih t h.2
    have hlink : label (firstFrame (sheet t)) < label (r 0) ∧
        total (firstFrame (sheet t)) + factor (tape (r 0)) + value (tape (r 0)) = total (r 0) := by
      simpa only [sheet, link, Bool.and_eq_true, decide_eq_true_eq, triple_iff] using h.1
    have less (j : Fin n) : label (r j.succ) < label (r 0) := lt_of_le_of_lt (hl j) hlink.1
    rw [hs, rows_cons, firstFrame_delimit, Fin.sum_univ_succ, ← hlink.2, he]
    refine ⟨by rw [Nat.add_assoc, Nat.add_comm]; rfl, ?_, ?_⟩
    · exact Fin.cases le_rfl fun j => (less j).le
    · intro j k
      cases j using Fin.cases <;> cases k using Fin.cases
      · exact fun _ => rfl
      · exact fun e => ((less _).ne e.symm).elim
      · exact fun e => ((less _).ne e).elim
      · exact fun e => congrArg Fin.succ (hi e)

/-! ### Soundness, including arbitrary delays on the jobs of weight zero -/

private theorem later_eq (r : Word) :
    decodeNat (later r) = max (decodeNat (left r)) (decodeNat (right r)) := by
  unfold later
  split <;> simp_all
  omega

private theorem fill_zero {n : ℕ} (d w x y : Fin n → ℕ)
    (hd : ∀ j, w j ≠ 0 → x j + 1 + d j ≤ y j ∨ y j + 1 + d j ≤ x j)
    (hs : ∀ j k, j ≠ k → w j ≠ 0 → w k ≠ 0 → x j ≠ x k ∧ y j ≠ y k) :
    ∃ σ : Fin 2 → Fin n → ℕ,
      UnitOpenShopTransportationDelays.IsUnitOpenShopScheduleWithDelays d σ ∧
      ∀ j, w j * (max (σ 0 j) (σ 1 j) + 1) = w j * (max (x j) (y j) + 1) := by
  -- A exceeds every start and delay. Put the uncharged jobs at A + j and 2A + j.
  let A := (∑ j, (x j + y j + d j)) + 1
  have bound (j : Fin n) : x j + y j + d j < A := Nat.lt_succ_of_le
    (Finset.single_le_sum (f := fun i => x i + y i + d i) (by intros; omega) (Finset.mem_univ j))
  let σ := fun (m : Fin 2) (j : Fin n) => if w j = 0 then A + m.val * A + j.val
    else if m = 0 then x j else y j
  have delay (j : Fin n) : σ 0 j + 1 + d j ≤ σ 1 j ∨ σ 1 j + 1 + d j ≤ σ 0 j := by
    by_cases h : w j = 0
    · have := bound j
      simp [σ, h]; omega
    · simpa [σ, h] using hd j h
  refine ⟨σ, ⟨⟨?_, ?_, ?_⟩, delay⟩, ?_⟩
  · intro m j k e
    have bj := bound j
    have bk := bound k
    by_contra hne
    by_cases hj : w j = 0 <;> by_cases hk : w k = 0
    · apply hne
      apply Fin.ext
      simpa [σ, hj, hk] using e
    · simp [σ, hj, hk] at e; split at e <;> omega
    · simp [σ, hj, hk] at e; split at e <;> omega
    · obtain ⟨hx, hy⟩ := hs j k hne hj hk
      simp [σ, hj, hk] at e
      split at e <;> contradiction
  · intro j a b e
    have := delay j
    change σ a j = σ b j at e
    have two (m : Fin 2) : m = 0 ∨ m = 1 := by omega
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> first | rfl | omega
  · intro j k h
    exact False.elim (List.not_mem_nil h)
  · intro j
    by_cases h : w j = 0 <;> simp [σ, h]

private theorem sound {x w : Word} {i : UnitFlowShopDelaysWeightedInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    UnitOpenShopDelaysWeightedFeasible i := by
  have hm : all2 matchJob [] (firstFrame x) w = true := by
    simp only [verify, Bool.and_eq_true] at hv
    exact hv.1.1.1.2
  obtain ⟨r, rfl⟩ := unpack_sheet (decode_pair_fields hx).1 hm
  obtain ⟨jobs, links, pairs, cap⟩ := (verify_sheet hx r).mp hv
  obtain ⟨sum, _, inj⟩ := read_links r links
  let d := fun j => (i.1.get j).1
  let wt := fun j => (i.1.get j).2
  let a := fun j => decodeNat (left (r j))
  let b := fun j => decodeNat (right (r j))
  simp only [job, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, triple_iff] at jobs
  have hd (j) (h : wt j ≠ 0) : a j + 1 + d j ≤ b j ∨ b j + 1 + d j ≤ a j := by
    obtain ⟨hs, he⟩ := (jobs j).2.resolve_left h
    unfold a b d
    omega
  have hs (j k) (ne : j ≠ k) (hj : wt j ≠ 0) (hk : wt k ≠ 0) :
      a j ≠ a k ∧ b j ≠ b k := by
    have hne : label (r j) ≠ label (r k) := fun h => ne (inj h)
    have e := pairs j k
    simp only [separate, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, (jobs j).1.1, (jobs k).1.1] at e
    exact e.resolve_left fun h => hk (h.resolve_left fun h => hj (h.resolve_left hne))
  obtain ⟨σ, hσ, hw⟩ := fill_zero d wt a b hd hs
  refine ⟨σ, hσ, ?_⟩
  rw [sum] at cap
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) cap
  rw [hw j, cost, product_sound (jobs j).1.2, later_eq, (jobs j).1.1, Nat.mul_add, Nat.mul_one,
    Nat.add_comm]

/-! ### Constructing short certificates -/

private def put (k : ℕ) (r : Word) := delimit (encodeNat k) ++ r

-- Five framed numbers, then at most B lines with a framed factor and an unframed product.
private def rowBound (B : ℕ) := 10 * B + 5 + B * (6 * B + 3)

private def records (d w x y : ℕ) (r : Word) : Prop :=
  job d w r = true ∧ (w ≠ 0 → decodeNat (left r) = x ∧ decodeNat (right r) = y)

private theorem short_row (d w x y l T B : ℕ) (hl : l ≤ B)
    (hd : x + 1 + d ≤ y ∨ y + 1 + d ≤ x) (hT : (T + w * (max x y + 1)).size ≤ B) :
    ∃ r, records d w x y r ∧ label r = l ∧ total r = T + w * (max x y + 1) ∧
      T + factor (tape r) + value (tape r) = total r ∧ r.length ≤ rowBound B := by
  -- Suppress both times and the slack of every zero-weight job.
  obtain ⟨a, b, s, ha, hb, hs, he, hgap, hp⟩ : ∃ a b s : ℕ,
      a ≤ w * (max x y + 1) ∧ b ≤ w * (max x y + 1) ∧ s ≤ w * (max x y + 1) ∧
      (w ≠ 0 → a = x ∧ b = y) ∧ (w = 0 ∨ (0 < s ∧ (a + d + s = b ∨ b + d + s = a))) ∧
      w * max a b = w * max x y := by
    by_cases hw : w = 0
    · exact ⟨0, 0, 0, by simp [hw]⟩
    have hm := Nat.le_mul_of_pos_left (max x y + 1) (Nat.pos_of_ne_zero hw)
    refine ⟨x, y, max x y - min x y - d, by omega, by omega, by omega,
      fun _ => ⟨rfl, rfl⟩, Or.inr ?_, rfl⟩
    omega
  let m := if a < b then encodeNat b else encodeNat a
  have hm : decodeNat m = max a b := by
    unfold m
    split <;> rw [decode_encodeNat] <;> omega
  have small (k : ℕ) (h : k ≤ w * (max x y + 1)) : k.size ≤ B :=
    (Nat.size_le_size (h.trans (Nat.le_add_left _ T))).trans hT
  have hw : w.size ≤ B := small w (by rw [Nat.mul_add, Nat.mul_one]; omega)
  have hv : (w * decodeNat m).size ≤ B := by
    rw [hm, hp]
    exact small _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  obtain ⟨p, hcheck, hf, hvp, hlen⟩ := product_short m B w hw hv
  let S := T + w * (max x y + 1)
  let r := put l (put a (put b (put s (put S p))))
  have fields : label r = l ∧ left r = encodeNat a ∧ right r = encodeNat b ∧ slack r = s ∧
      total r = S ∧ tape r = p := by
    simp [label, left, right, slack, total, tape, budget, r, put]
  obtain ⟨hr, hx, hy, hsl, ht, htape⟩ := fields
  refine ⟨r, ⟨?_, ?_⟩, hr, ht, ?_, ?_⟩
  · simp only [job, htape, hf, later, hx, hy, decode_encodeNat, hsl, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, triple_iff]
    exact ⟨⟨trivial, hcheck⟩, hgap⟩
  · simpa only [hx, hy, decode_encodeNat] using he
  · rw [htape, hf, hvp, hm, hp, ht]
    unfold S
    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm w]
  · have hl' := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hl
    have ha' := small a ha
    have hb' := small b hb
    have hs' := small s hs
    have hp' := hlen.trans (Nat.mul_le_mul_right _ hw)
    simp only [rowBound, r, S, put, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    omega

private theorem short_sheet {n : ℕ} (B : ℕ) (d w x y : Fin n → ℕ) (hn : n ≤ B)
    (hd : ∀ j, x j + 1 + d j ≤ y j ∨ y j + 1 + d j ≤ x j)
    (hs : (∑ j, w j * (max (x j) (y j) + 1)).size ≤ B) :
    ∃ r : Fin n → Word, (∀ j, records (d j) (w j) (x j) (y j) (r j)) ∧
      adjacent link [] (sheet r) = true ∧ label (firstFrame (sheet r)) = n ∧
      total (firstFrame (sheet r)) = ∑ j, w j * (max (x j) (y j) + 1) ∧
      (sheet r).length ≤ n * (2 * rowBound B + 1) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, rfl, rfl, ?_, Nat.zero_le _⟩
    rw [Fin.sum_univ_zero]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, Nat.add_comm (w 0 * _)] at hs ⊢
    obtain ⟨t, ht, hlink, hl, he, hlen⟩ := ih (fun j => d j.succ) (fun j => w j.succ)
      (fun j => x j.succ) (fun j => y j.succ) (by omega) (fun j => hd j.succ)
      ((Nat.size_le_size (Nat.le_add_right _ _)).trans hs)
    rw [← he] at hs ⊢
    obtain ⟨p, hj, hp, hpt, hsum, hsize⟩ := short_row _ _ _ _ _ _ _ hn (hd 0) hs
    refine ⟨Fin.cons p t, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ] using And.intro hj ht
    have hsheet : sheet (Fin.cons p t) = rows (p :: List.ofFn t) := by
      rw [sheet, List.ofFn_cons]
    rw [hsheet, adjacent_cons, rows_cons, firstFrame_delimit]
    refine ⟨⟨?_, hlink⟩, hp, hpt, ?_⟩
    · change link [] p (firstFrame (sheet t)) = true
      simp only [link, Bool.and_eq_true, decide_eq_true_eq, triple_iff, hl, hp, hsum,
        Nat.lt_succ_self, and_self]
    · rw [List.length_append, length_delimit, Nat.succ_mul n]
      unfold sheet at hlen
      omega

private theorem complete {x : Word} {i : UnitFlowShopDelaysWeightedInstance}
    (hx : bitDecode x = some i) (h : UnitOpenShopDelaysWeightedFeasible i) :
    ∃ w, w.length ≤ (x.length + 1) * (2 * rowBound (x.length + 1) + 1) ∧
      verify (x, w) = true := by
  obtain ⟨σ, hσ, hcost⟩ := h
  have hn : i.1.length ≤ x.length + 1 := (decoded_fst_list_length_le hx).trans (Nat.le_succ _)
  have hk : i.2.size ≤ x.length + 1 := by
    obtain ⟨p, q, he, _, hq⟩ := decoded_pair_parts hx
    change some (decodeNat q) = some i.2 at hq
    rw [← Option.some.inj hq, ← BinaryNatEncoding.length_encodeNat,
      ← FramedCNF.normalizeNat_eq_encode_decode, he, List.length_append]
    exact (FramedCNF.length_normalizeNat_le q).trans (by omega)
  obtain ⟨r, hr, hl, _, he, hlen⟩ := short_sheet (x.length + 1) (fun j => (i.1.get j).1)
    (fun j => (i.1.get j).2) (σ 0) (σ 1) hn hσ.2 ((Nat.size_le_size hcost).trans hk)
  refine ⟨sheet r, hlen.trans (Nat.mul_le_mul_right _ hn), (verify_sheet hx r).mpr
    ⟨fun j => (hr j).1, hl, ?_, he.trans_le hcost⟩⟩
  intro j k
  have hw (a) : factor (tape (r a)) = (i.1.get a).2 := by
    have ha := (hr a).1
    simp only [job, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1.1
  simp only [separate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, hw]
  by_cases hj : (i.1.get j).2 = 0
  · exact Or.inl (Or.inl (Or.inr hj))
  by_cases hk : (i.1.get k).2 = 0
  · exact Or.inl (Or.inr hk)
  by_cases hjk : j = k
  · exact Or.inl (Or.inl (Or.inl (congrArg (fun a => label (r a)) hjk)))
  obtain ⟨xj, yj⟩ := (hr j).2 hj
  obtain ⟨xk, yk⟩ := (hr k).2 hk
  rw [xj, xk, yj, yk]
  exact Or.inr ⟨fun e => hjk (hσ.1.1 0 e), fun e => hjk (hσ.1.1 1 e)⟩

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|∑ w_i C_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopDelaysWeighted_mem_NP :
    unitOpenShopDelaysWeightedDec ∈ Cslib.Complexity.NP := by
  classical
  let B : Polynomial ℕ := Polynomial.X + 1
  let R := Polynomial.C 10 * B + Polynomial.C 5 + B * (Polynomial.C 6 * B + Polynomial.C 3)
  refine ⟨B * (Polynomial.C 2 * R + 1), verify, verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := UnitFlowShopDelaysWeightedInstance) x with
  | none => simp [unitOpenShopDelaysWeightedDec, hx, verify]
  | some i =>
    simp only [unitOpenShopDelaysWeightedDec, hx, decide_eq_true_eq, WellFormed, true_and]
    constructor
    · intro h
      simpa [B, R, rowBound] using complete hx h
    · rintro ⟨w, _, hw⟩
      exact sound hx hw

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted
