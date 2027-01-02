/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Expected retrieval cost with a fixed number of sectors belongs to NP

The certificate assigns one sector to each record. For each sector, a scan accumulates
`A / D = 1 + p` where `p` is its mass so far and `D` is the product of all denominators
seen, including those from other sectors. Starting at one ensures `D ≤ A`: when adding
`c / d`, the new numerator `A * d + D * c` grows by at most the width of the new record
plus a constant. This pays for exact arithmetic without a bound on the values of the
binary denominators. A separate bit records occupancy even for zero-probability records.
The final check expands the products `(Aᵢ - D) * (Aⱼ - D)` and compares natural numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open ExpectedRetrievalCost (toRat sectorProb retrievalCost latency)

private abbrev Bits := List Bool
private abbrev Records := List (ℕ × ℕ)

private def raw (x : Bits) : ℕ × ℕ := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private theorem raw_eq {x : Bits} {q : ℕ × ℕ} (h : bitDecode x = some q) : raw x = q := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

/-! ### Accumulating the selected probabilities -/

private def pack (xs w : Bits) (hit : Bool) (a b : ℕ) : Bits :=
  delimit xs ++ (delimit w ++ (hit :: (delimit (encodeNat a) ++ encodeNat b)))

private def rest (s : Bits) := afterFrame (afterFrame s)
private def seen (s : Bits) := (rest s).headD false
private def acc (s : Bits) := raw (rest s).tail

private def step (select : Bits → Bool) (s : Bits) : Bits :=
  let xs := firstFrame s
  let w := firstFrame (afterFrame s)
  let (a, b) := acc s
  let (c, d) := raw (firstFrame xs)
  if xs.isEmpty || decide (a < b) then s else
    pack (afterFrame xs) (afterFrame w) (seen s || select w)
      (a * d + b * (if select w then c else 0)) (b * d)

private theorem polyRest : IsPolyTime rest := polyAfterFrame.comp polyAfterFrame

private theorem polyStep {select : Bits → Bool} (hp : IsPolyTime select) :
    IsPolyTime (step select) := by
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hw := polyAfterFrame.comp polyFirstFrame
  have hq := polyFirstFrame.comp polyFirstFrame
  have hc := hq.comp polyFirstFrame
  have hd := hq.comp polyAfterFrame
  have ha := (polyRest.comp polyTail).comp polyFirstFrame
  have hb := (polyRest.comp polyTail).comp polyAfterFrame
  have hs := hw.comp hp
  have hn := polyEncodeAdd (polyEncodeMul ha hd)
    (polyEncodeMul hb (polyIte hs hc (polyConst (encodeNat 0))))
  have hf := (combine Bool.or (polyHead polyRest) hs).comp polyEncode
  have h := polyIte (combine Bool.or (polyFirstFrame.comp polyIsEmpty) (polyNatLt ha hb)) hi
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack (hw.comp polyAfterFrame)
      (polyAppend hf (polyPack hn (polyEncodeMul hb hd)))))
  convert h using 2 with s
  simp only [Function.comp_apply, decode_encodeNat, apply_ite decodeNat]
  rfl

private theorem width (w : Bits) : (decodeNat w).size ≤ w.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le w

private theorem mulWidth (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

private theorem addWidth (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  have h₁ : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left _ _)
  have h₂ : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right _ _)
  rw [Nat.size_le, pow_succ]
  omega

private theorem step_bound (select : Bits → Bool) (s : Bits) :
    (bitEncode (step select s)).length ≤ (bitEncode s).length + 48 := by
  let xs := firstFrame s
  let w := firstFrame (afterFrame s)
  let q := firstFrame xs
  let a := (acc s).1
  let b := (acc s).2
  let c := if select w then (raw q).1 else 0
  let d := (raw q).2
  have hs : 2 * xs.length + (afterFrame s).length ≤ s.length := length_frames _
  have hw : 2 * w.length + (rest s).length ≤ (afterFrame s).length := length_frames _
  have hx : 2 * q.length + (afterFrame xs).length ≤ xs.length := length_frames _
  have hq := length_frames q
  have ht := length_frames (rest s).tail
  have hr := length_afterFrame_le w
  have ha : a.size ≤ (firstFrame (rest s).tail).length + 1 := width _
  have hb : b.size ≤ (afterFrame (rest s).tail).length + 1 := width _
  have hc : c.size ≤ (firstFrame q).length + 1 :=
    (Nat.size_le_size (show c ≤ decodeNat (firstFrame q) by unfold c raw; split <;> simp)).trans
      (width _)
  have hd : d.size ≤ (afterFrame q).length + 1 := width _
  rw [length_bitEncode_bits, length_bitEncode_bits]
  change 3 * (if xs.isEmpty || decide (a < b) then s else
    pack (afterFrame xs) (afterFrame w) (seen s || select w) (a * d + b * c) (b * d)).length ≤ _
  split
  · omega
  next h =>
    have hab : b ≤ a := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
      exact h.2
    have := Nat.size_le_size hab
    have h₁ := mulWidth a d
    have h₂ := mulWidth b c
    have h₃ := mulWidth b d
    have h₄ := addWidth (a * d) (b * c)
    rw [List.length_tail] at ht
    simp only [pack, List.length_append, length_delimit, List.length_cons,
      BinaryNatEncoding.length_encodeNat]
    omega

private def scanMass (select : Bits → Bool) (xs w : Bits) : Bits :=
  let s := pack xs w false 1 1
  (step select)^[(bitEncode s).length + 1] s

private theorem polyScanMass {select : Bits → Bool} (hp : IsPolyTime select)
    {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => scanMass select (x s) (w s) :=
  (polyPack hx (polyPack hw (polyConst (false :: (delimit (encodeNat 1) ++ encodeNat 1))))).comp
    ((polyStep hp).iterate 48 (step_bound select))

private def denom (rs : Records) := (rs.map Prod.snd).prod

private theorem denom_pos {rs : Records} (h : ∀ q ∈ rs, 0 < q.2) : 0 < denom rs := by
  apply List.prod_pos
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  exact h q hq

private theorem scan_run (sel : Bits → Bool) {ps : List Bits} {rs : Records}
    (hp : List.Forall₂ (fun p q => bitDecode p = some q) ps rs)
    (hd : ∀ q ∈ rs, 0 < q.2) (w : Bits) (hit : Bool) (a b t : ℕ)
    (hb : 0 < b) (hab : b ≤ a) (ht : rs.length ≤ t) :
    let z := (step sel)^[t] (pack (ps.map delimit).flatten w hit a b)
    (acc z).2 = b * denom rs ∧
      toRat (acc z) = (a : ℚ) / b + ∑ i : Fin rs.length,
        (if sel (afterFrame^[i.val] w) then toRat rs[i] else 0) ∧
      (seen z = true ↔ hit = true ∨ ∃ i : Fin rs.length, sel (afterFrame^[i.val] w) = true) := by
  induction hp generalizing w hit a b t with
  | nil =>
    have hf : step sel (pack [] w hit a b) = pack [] w hit a b := by simp [step, pack]
    simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed hf]
    simp [acc, seen, rest, raw, pack, denom, toRat]
  | @cons p q ps rs h _ ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let c := if sel w then q.1 else 0
      let a' := a * q.2 + b * c
      let b' := b * q.2
      have hq := hd q (by simp)
      have hn : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by cases p <;> rfl
      have he : step sel (pack (delimit p ++ (ps.map delimit).flatten) w hit a b) =
          pack (ps.map delimit).flatten (afterFrame w) (hit || sel w) a' b' := by
        have ha : acc (pack (delimit p ++ (ps.map delimit).flatten) w hit a b) = (a, b) := by
          simp [acc, raw, rest, pack]
        simp only [step, ha]
        simp [pack, seen, rest, raw_eq h, hn, not_lt.mpr hab, a', b', c]
      have hrec := ih (fun r hr => hd r (by simp [hr])) (afterFrame w) (hit || sel w) a' b' t
        (Nat.mul_pos hb hq) ((Nat.mul_le_mul_right q.2 hab).trans (Nat.le_add_right _ _))
        (by simpa using ht)
      have hfrac : (a' : ℚ) / b' = (a : ℚ) / b + if sel w then toRat q else 0 := by
        have h₁ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
        have h₂ : (q.2 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
        simp only [a', b', c, toRat, Nat.cast_add, Nat.cast_mul]
        split <;> field_simp
        ring
      simp only [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, he]
      dsimp only at hrec ⊢
      refine ⟨hrec.1.trans (by simp [b', denom, mul_assoc]), ?_, ?_⟩
      · rw [hrec.2.1, hfrac, add_assoc]
        congr 1
        change _ = ∑ i : Fin (rs.length + 1),
          if sel (afterFrame^[i.val] w) then toRat ((q :: rs).get i) else 0
        rw [Fin.sum_univ_succ]
        simp [Function.iterate_succ_apply]
        rfl
      · rw [hrec.2.2, Bool.or_eq_true, or_assoc, List.length_cons, Fin.exists_fin_succ]
        simp [Function.iterate_succ_apply]

private theorem scan_spec (sel : Bits → Bool) {xs : Bits} {rs : Records}
    (hx : bitDecode xs = some rs) (hd : ∀ q ∈ rs, 0 < q.2) (w : Bits) :
    let z := scanMass sel xs w
    (acc z).2 = denom rs ∧
      ((acc z).1 : ℚ) = (1 + ∑ i : Fin rs.length,
        if sel (afterFrame^[i.val] w) then toRat rs[i] else 0) * denom rs ∧
      (seen z = true ↔ ∃ i : Fin rs.length, sel (afterFrame^[i.val] w) = true) := by
  have hl := decoded_list_length_le hx
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some rs at hx
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hps] at hl ⊢
  have h := scan_run sel (List.mapM_eq_some_iff_forall₂.mp hm) hd w false 1 1
    ((bitEncode (pack (ps.map delimit).flatten w false 1 1)).length + 1) Nat.one_pos le_rfl (by
      simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]; omega)
  simp only [one_mul, Nat.cast_one, div_one, Bool.false_eq_true, false_or] at h
  refine ⟨h.1, ?_, h.2.2⟩
  have he := h.2.1
  rw [toRat, h.1] at he
  exact (div_eq_iff (by exact_mod_cast (denom_pos hd).ne' : (denom rs : ℚ) ≠ 0)).mp he

/-! ### Natural-number comparison for the cost -/

variable {m : ℕ}

private def posTerms (a : Fin m → ℕ) (d : ℕ) :=
  ∑ i, ∑ j, (a i * a j + d * d) * latency m i j

private def negTerms (a : Fin m → ℕ) (d : ℕ) :=
  ∑ i, ∑ j, (a i + a j) * d * latency m i j

private def within (a : Fin m → ℕ) (d : ℕ) (k : ℕ × ℕ) : Bool :=
  decide (posTerms a d * k.2 ≤ negTerms a d * k.2 + k.1 * (d * d))

private theorem within_iff {rs : Records} (f : Fin rs.length → Fin m)
    (a : Fin m → ℕ) (d : ℕ) (k : ℕ × ℕ) (hd : 0 < d) (hk : 0 < k.2)
    (ha : ∀ i, (a i : ℚ) = (1 + sectorProb (rs, m, 0) f i) * d) :
    within a d k = true ↔ retrievalCost (rs, m, 0) f ≤ toRat k := by
  have he : (posTerms a d : ℚ) = (negTerms a d : ℚ) +
      retrievalCost (rs, m, 0) f * ((d : ℚ) * d) := by
    simp only [posTerms, negTerms, retrievalCost, Nat.cast_sum, Nat.cast_mul, Nat.cast_add,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha, ha]
    ring
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hk' : (0 : ℚ) < k.2 := by exact_mod_cast hk
  rw [within, decide_eq_true_eq, ← Nat.cast_le (α := ℚ), Nat.cast_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, he, add_mul, add_le_add_iff_left,
    mul_right_comm, mul_le_mul_iff_left₀ (mul_pos hd' hd'), toRat, le_div_iff₀ hk']

-- Only a fixed number of additions and multiplications remain after the scans.
private def Binary (f : Bits → ℕ) := IsPolyTime fun s => encodeNat (f s)

private theorem Binary.read {x : Bits → Bits} (hx : IsPolyTime x) :
    Binary fun s => decodeNat (x s) := by
  simpa only [Binary, Function.comp_def, normalizeNat_eq_encode_decode] using
    hx.comp NormalizeMachine.isPolyTime_normalizeNat

private theorem Binary.const (n : ℕ) : Binary (fun _ => n) := polyConst _

private theorem Binary.add {x y : Bits → ℕ} (hx : Binary x) (hy : Binary y) :
    Binary fun s => x s + y s := by
  simpa only [Binary, decode_encodeNat] using polyEncodeAdd hx hy

private theorem Binary.mul {x y : Bits → ℕ} (hx : Binary x) (hy : Binary y) :
    Binary fun s => x s * y s := by
  simpa only [Binary, decode_encodeNat] using polyEncodeMul hx hy

private theorem Binary.sum {f : Bits → Fin m → ℕ} (hf : ∀ i, Binary fun s => f s i) :
    Binary fun s => ∑ i, f s i := by
  generalize (Finset.univ : Finset (Fin m)) = I
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Binary.const 0
  | @insert i I hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

private theorem polyWithin {a : Bits → Fin m → ℕ} {d : Bits → ℕ} {k : Bits → Bits}
    (ha : ∀ i, Binary fun s => a s i) (hd : Binary d) (hk : IsPolyTime k) :
    IsPolyTime fun s => within (a s) (d s) (raw (k s)) := by
  have hp : Binary fun s => posTerms (a s) (d s) := by
    apply Binary.sum; intro i; apply Binary.sum; intro j
    exact (((ha i).mul (ha j)).add (hd.mul hd)).mul (Binary.const (latency m i j))
  have hn : Binary fun s => negTerms (a s) (d s) := by
    apply Binary.sum; intro i; apply Binary.sum; intro j
    exact (((ha i).add (ha j)).mul hd).mul (Binary.const (latency m i j))
  have h₁ := Binary.read (hk.comp polyFirstFrame)
  have h₂ := Binary.read (hk.comp polyAfterFrame)
  have hl := hp.mul h₂
  have hr := (hn.mul h₂).add (h₁.mul (hd.mul hd))
  convert polyNotB (polyNatLt hr hl) using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, decode_encodeNat, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_lt]
  exact decide_eq_true_iff

/-! ### Reading the assignment -/

-- Any string describes an allocation. An absent or out-of-range label means sector zero.
private def sector (hm : 0 < m) (w : Bits) : Fin m :=
  if h : decodeNat (firstFrame w) < m then ⟨_, h⟩ else ⟨0, hm⟩

private def allocation (hm : 0 < m) (w : Bits) (n : ℕ) (i : Fin n) : Fin m :=
  sector hm (afterFrame^[i.val] w)

private def chooses (hm : 0 < m) (j : Fin m) (w : Bits) := decide (sector hm w = j)

private theorem polyChooses (hm : 0 < m) (j : Fin m) : IsPolyTime (chooses hm j) := by
  have h := polyIte (polyNatLt polyFirstFrame (polyConst (encodeNat m))) polyFirstFrame
    (polyConst (encodeNat 0))
  convert polyNatEq h (polyConst (encodeNat j.val)) using 2 with w
  simp only [chooses, sector, decode_encodeNat, decide_eq_true_eq]
  split <;> simp [Fin.ext_iff]

private theorem allocation_encode (hm : 0 < m) {n : ℕ} (f : Fin n → Fin m) :
    allocation hm (bitEncode (List.ofFn fun i => (f i).val)) n = f := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change sector hm (delimit (encodeNat (f 0).val) ++ _) = f 0
      simp [sector, (f 0).isLt]
    · change sector hm (afterFrame^[j.val + 1] (delimit (encodeNat (f 0).val) ++
        bitEncode (List.ofFn fun k : Fin n => (f k.succ).val))) = _
      rw [Function.iterate_succ_apply, afterFrame_delimit]
      exact congrFun (ih fun k => f k.succ) j

/-! ### Verifying the bit strings -/

private def validProb (q : ℕ × ℕ) : Bool := decide (0 < q.2) && !decide (q.2 < q.1)

private def check (hm : 0 < m) (xs w k : Bits) : Bool :=
  let total := acc (scanMass (fun _ => true) xs w)
  let z := fun i => scanMass (chooses hm i) xs w
  decide (total.1 = total.2 + total.2) &&
    ((List.finRange m).all fun i => seen (z i)) &&
    within (fun i => (acc (z i)).1) total.2 (raw k)

private def verify (hm : 0 < m) (xw : Bits × Bits) : Bool :=
  let xs := firstFrame xw.1
  let k := afterFrame xw.1
  (bitDecode (α := ExpectedRetrievalCostFixedSectorsInstance) xw.1).isSome &&
    allF (fun _ q => validProb (raw q)) [] xs &&
    decide (0 < (raw k).2) && decide (0 < (raw k).1) && check hm xs xw.2 k

private theorem polyOccupancy {z : Bits → Fin m → Bits} (h : ∀ i, IsPolyTime fun s => z s i)
    (is : List (Fin m)) : IsPolyTime fun s => is.all fun i => seen (z s i) := by
  induction is with
  | nil => exact polyHead (polyConst [true])
  | cons i is ih =>
    simp only [List.all_cons]
    exact combine Bool.and (polyHead ((h i).comp polyRest)) ih

private theorem polyCheck (hm : 0 < m) {x w k : Bits → Bits} (hx : IsPolyTime x)
    (hw : IsPolyTime w) (hk : IsPolyTime k) : IsPolyTime fun s => check hm (x s) (w s) (k s) := by
  have ht : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])
  have h := ((polyScanMass ht hx hw).comp polyRest).comp polyTail
  have hd := h.comp polyAfterFrame
  have he := polyNatEq (h.comp polyFirstFrame) (polyEncodeAdd hd hd)
  simp only [decode_encodeNat] at he
  let z := fun s i => scanMass (chooses hm i) (x s) (w s)
  have hz (i : Fin m) : IsPolyTime fun s => z s i := polyScanMass (polyChooses hm i) hx hw
  have ha (i : Fin m) : Binary fun s => (acc (z s i)).1 :=
    Binary.read ((((hz i).comp polyRest).comp polyTail).comp polyFirstFrame)
  exact combine Bool.and (combine Bool.and he (polyOccupancy (z := z) hz (List.finRange m)))
    (polyWithin (a := fun s i => (acc (z s i)).1) ha (Binary.read hd) hk)

private theorem polyPositive {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => decide (0 < decodeNat (x s)) := by
  simpa only [decode_encodeNat] using polyNatLt (polyConst (encodeNat 0)) hx

private theorem polyVerify (hm : 0 < m) : IsPolyTime (verify hm) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hs := hx.comp polyFirstFrame
  have hk := hx.comp polyAfterFrame
  have hq := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hdec := polyDecodable_prod (polyDecodable_list hq) hq _ hx
  have hd := polyAfterFrame.comp polyAfterFrame
  have hp := polyAllF (P := fun _ q => validProb (raw q))
    (combine Bool.and (polyPositive hd)
      (polyNotB (polyNatLt hd (polyAfterFrame.comp polyFirstFrame))))
    (polyConst []) hs
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hdec hp)
    (polyPositive (hk.comp polyAfterFrame))) (polyPositive (hk.comp polyFirstFrame)))
    (polyCheck hm hs hw hk)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem check_iff (hm : 0 < m) {xs k : Bits} {rs : Records} {q : ℕ × ℕ}
    (hx : bitDecode xs = some rs) (hk : bitDecode k = some q)
    (hd : ∀ r ∈ rs, 0 < r.2) (hq : 0 < q.2) (w : Bits) :
    check hm xs w k = true ↔ (rs.map toRat).sum = 1 ∧
      Function.Surjective (allocation hm w rs.length) ∧
      retrievalCost (rs, m, 0) (allocation hm w rs.length) ≤ toRat q := by
  let z := fun i => scanMass (chooses hm i) xs w
  let f := allocation hm w rs.length
  have ht := scan_spec (fun _ => true) hx hd w
  have hh := denom_pos hd
  have htotal : (acc (scanMass (fun _ => true) xs w)).1 = denom rs + denom rs ↔
      (rs.map toRat).sum = 1 := by
    rw [← Nat.cast_inj (R := ℚ), ht.2.1, Nat.cast_add, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    have hn : (denom rs : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
    simp only [ite_true, add_mul, one_mul, add_right_inj]
    exact mul_eq_right₀ hn
  have hs (i : Fin m) := scan_spec (chooses hm i) hx hd w
  have hseen (i : Fin m) : seen (z i) = true ↔ ∃ j, f j = i := by
    simp only [z, (hs i).2.2, chooses, decide_eq_true_eq, f, allocation]
  have ha (i : Fin m) : ((acc (z i)).1 : ℚ) = (1 + sectorProb (rs, m, 0) f i) * denom rs := by
    simpa only [chooses, decide_eq_true_eq, sectorProb, f, allocation] using (hs i).2.1
  have hc := within_iff f (fun i => (acc (z i)).1) _ q hh hq ha
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ht.1, htotal, List.all_eq_true,
    List.mem_finRange, true_implies, raw_eq hk, and_assoc]
  exact and_congr_right fun _ => and_congr (forall_congr' hseen) hc

private theorem verify_iff (hm : 0 < m) {x : Bits} {rs : Records} {q : ℕ × ℕ}
    (hx : bitDecode x = some (rs, q)) (w : Bits) :
    verify hm (x, w) = true ↔ WellFormed (rs, q) ∧
      Function.Surjective (allocation hm w rs.length) ∧
      retrievalCost (rs, m, 0) (allocation hm w rs.length) ≤ toRat q := by
  obtain ⟨hs, hk⟩ := decode_pair_fields hx
  have hp := allF_decode (P := fun _ b => validProb (raw b)) (Q := validProb) (c := []) hs
    (fun _ _ h => congrArg validProb (raw_eq h))
  simp only [verify, hx, Option.isSome_some, true_and, hp, List.all_eq_true, Bool.and_eq_true]
  simp only [validProb, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, raw_eq hk, WellFormed, and_assoc]
  refine and_congr_right fun h => ?_
  by_cases hq : 0 < q.2
  · rw [check_iff hm hs hk (fun r hr => (h r hr).1) hq w]
    tauto
  · simp [hq]

/-- **EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem expectedRetrievalCostFixedSectors_mem_NP (m : ℕ) (_hm : 2 ≤ m) :
    expectedRetrievalCostFixedSectorsDec m ∈ Cslib.Complexity.NP := by
  classical
  have hm : 0 < m := by omega
  refine ⟨Polynomial.X * Polynomial.C (2 * m.size + 1), verify hm, polyVerify hm, fun x => ?_⟩
  cases hx : bitDecode (α := ExpectedRetrievalCostFixedSectorsInstance) x with
  | none => simp [expectedRetrievalCostFixedSectorsDec, hx, verify]
  | some i =>
    obtain ⟨rs, q⟩ := i
    simp only [expectedRetrievalCostFixedSectorsDec, hx, decide_eq_true_eq, verify_iff hm hx]
    constructor
    · rintro ⟨hw, f, hf, hc⟩
      change Fin rs.length → Fin m at f
      let labels := List.ofFn fun i => (f i).val
      refine ⟨bitEncode labels, ?_, hw, ?_⟩
      · have hl := list_nat_encode_length_le labels m.size (by
          intro j hj
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
          exact Nat.size_le_size (f i).isLt.le)
        have hn : labels.length ≤ x.length := by
          simpa only [labels, List.length_ofFn] using decoded_fst_list_length_le hx
        simpa using hl.trans (Nat.mul_le_mul_right _ hn)
      · unfold labels
        rw [allocation_encode hm f]
        exact ⟨hf, hc⟩
    · rintro ⟨w, -, hw, hs, hc⟩
      exact ⟨hw, allocation hm w rs.length, hs, hc⟩

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors
