/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine unit open shop with chains and weighted completion

The certificate lists job indices, two columns of start times and a column of prefix costs.
Closure of the index list under taking the next job forces coverage. Only this list needs
parsing: even a malformed time or cost column gives a total function by framed lookup.
The verifier checks each prefix increment and bounds the new total by the input budget.
Strict increase along arcs excludes cycles. Ranking the occupied slots gives short witnesses
also when zero weights leave some completion times unrestricted.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopChainsWeightedCompletion (weight)
open TwoProcessorUnitFlowShopChainsTardiness (TwoProcessorUnitFlowShopChainsTardinessInstance
  WellFormed Arc)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)

private abbrev Bits := List Bool
private abbrev Instance := TwoProcessorUnitFlowShopChainsTardinessInstance

/-! ### Checks on the input and certificate -/

private def jobs (P : Bits → ℕ → Bool) (c l : Bits) :=
  allF (fun s b => P s (decodeNat b)) c l

private def arcs (P : Bits → ℕ → ℕ → Bool) (c l : Bits) :=
  allF (fun s b => P s (decodeNat (firstFrame b)) (decodeNat (afterFrame b))) c l

private def value (l : Bits) (i : ℕ) := decodeNat (frameAt (encodeNat i) l)

-- The context consists of the framed input followed by the four certificate columns.
private def weights (q : Bits) := firstFrame (firstFrame q)
private def edges (q : Bits) := firstFrame (afterFrame (firstFrame q))
private def cap (q : Bits) := afterFrame (afterFrame (firstFrame q))
private def ids (q : Bits) := firstFrame (afterFrame q)
private def left (q : Bits) := firstFrame (afterFrame (afterFrame q))
private def right (q : Bits) := firstFrame (afterFrame (afterFrame (afterFrame q)))
private def totals (q : Bits) := afterFrame (afterFrame (afterFrame (afterFrame q)))

private def present (q : Bits) (i : ℕ) :=
  !frameLt (encodeNat i) (weights q) || natMemRaw (ids q) (encodeNat i)

private def apart (s : Bits) (j : ℕ) :=
  let i := decodeNat (firstFrame s)
  let q := afterFrame s
  decide (i = j) || (!decide (value (left q) i = value (left q) j) &&
    !decide (value (right q) i = value (right q) j))

private def job (q : Bits) (i : ℕ) :=
  let a := value (left q) i
  let b := value (right q) i
  let next := value (totals q) (i + 1)
  frameLt (encodeNat i) (weights q) && (present q (i + 1) &&
    (!decide (a = b) && (jobs apart (delimit (encodeNat i) ++ q) (ids q) &&
    (decide (value (totals q) i + value (weights q) i * (max a b + 1) = next) &&
      decide (next ≤ decodeNat (cap q))))))

private def sameEnds (s : Bits) (u v : ℕ) :=
  decide (decodeNat (firstFrame s) = u) == decide (decodeNat (afterFrame s) = v)

private def arc (q : Bits) (i j : ℕ) :=
  let last := max (value (left q) i) (value (right q) i)
  frameLt (encodeNat i) (weights q) && (frameLt (encodeNat j) (weights q) &&
    (arcs sameEnds (delimit (encodeNat i) ++ encodeNat j) (edges q) &&
    (decide (last < value (left q) j) && decide (last < value (right q) j))))

private def check (q : Bits) :=
  (bitDecode (α := Instance) (firstFrame q)).isSome &&
    ((bitDecode (α := List ℕ) (ids q)).isSome && (present q 0 &&
      (jobs job q (ids q) && arcs arc q (edges q))))

private def verify (p : Bits × Bits) := check (delimit p.1 ++ p.2)

/-! ### Polynomial running time -/

private theorem polyJobs {P : Bits → ℕ → Bool} {c l : Bits → Bits}
    (hp : IsPolyTime fun s => P (firstFrame s) (decodeNat (afterFrame s)))
    (hc : IsPolyTime c) (hl : IsPolyTime l) : IsPolyTime fun s => jobs P (c s) (l s) :=
  polyAllF (P := fun s b => P s (decodeNat b)) hp hc hl

private theorem polyArcs {P : Bits → ℕ → ℕ → Bool} {c l : Bits → Bits}
    (hp : IsPolyTime fun s => P (firstFrame s) (decodeNat (firstFrame (afterFrame s)))
      (decodeNat (afterFrame (afterFrame s))))
    (hc : IsPolyTime c) (hl : IsPolyTime l) : IsPolyTime fun s => arcs P (c s) (l s) :=
  polyAllF (P := fun s b => P s (decodeNat (firstFrame b)) (decodeNat (afterFrame b))) hp hc hl

private theorem canonical {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => encodeNat (decodeNat (x s)) := by
  simpa only [decode_encodeNat, Nat.add_zero] using polyEncodeAdd hx (polyConst (encodeNat 0))

private theorem larger {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => encodeNat (max (decodeNat (a s)) (decodeNat (b s))) := by
  convert polyIte (polyNatLt ha hb) (canonical hb) (canonical ha) using 2 with s
  simp only [decide_eq_true_eq]
  split <;> simp_all only [max_eq_left, max_eq_right, not_lt, le_of_lt]

private theorem polyApart :
    IsPolyTime fun s => apart (firstFrame s) (decodeNat (afterFrame s)) := by
  have a := polyAfterFrame
  have f := polyFirstFrame
  have i := f.comp f
  have l := ((f.comp a).comp a).comp a
  have x := l.comp f
  have y := (l.comp a).comp f
  have diff := fun {z : Bits → Bits} (hz : IsPolyTime z) =>
    polyNotB (polyNatEq (polyFrameAt (canonical i) hz) (polyFrameAt (canonical a) hz))
  exact combine Bool.or (polyNatEq i a) (combine Bool.and (diff x) (diff y))

private theorem polyJob : IsPolyTime fun s => job (firstFrame s) (decodeNat (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have d := (f.comp f).comp f
  have k := ((f.comp f).comp a).comp a
  have js := (f.comp a).comp f
  have t := (f.comp a).comp a
  have r := (t.comp a).comp a
  have i := canonical a
  have one := polyConst (encodeNat 1)
  have ni : IsPolyTime fun s => encodeNat (decodeNat (afterFrame s) + 1) := by
    simpa only [decode_encodeNat] using polyEncodeAdd a one
  have x := polyFrameAt i (t.comp f)
  have y := polyFrameAt i ((t.comp a).comp f)
  have finish := polyEncodeAdd (larger x y) one
  have cost := polyEncodeMul (polyFrameAt i d) finish
  have step := polyNatEq (polyEncodeAdd (polyFrameAt i r) cost) (polyFrameAt ni r)
  have bound := polyNatMulLe (polyFrameAt ni r) one k one
  have h := combine Bool.and (polyFrameLt i d) (combine Bool.and
    (combine Bool.or (polyNotB (polyFrameLt ni d)) (polyNatMemRaw js ni))
    (combine Bool.and (polyNotB (polyNatEq x y)) (combine Bool.and
      (polyJobs (P := apart) polyApart (polyPack i f) js) (combine Bool.and step bound))))
  simp only [Function.comp_def, decode_encodeNat, Nat.mul_one] at h
  exact h

private theorem polyArc : IsPolyTime fun s => arc (firstFrame s)
    (decodeNat (firstFrame (afterFrame s))) (decodeNat (afterFrame (afterFrame s))) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have i := canonical (a.comp f)
  have j := canonical (a.comp a)
  have d := (f.comp f).comp f
  have e := ((f.comp f).comp a).comp f
  have t := (f.comp a).comp a
  have x := t.comp f
  have y := (t.comp a).comp f
  have last := larger (polyFrameAt i x) (polyFrameAt i y)
  have pairs := polyArcs (P := sameEnds) (combine (· == ·)
    (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))) (polyPack i j) e
  have h := combine Bool.and (polyFrameLt i d) (combine Bool.and (polyFrameLt j d)
    (combine Bool.and pairs (combine Bool.and (polyNatLt last (polyFrameAt j x))
      (polyNatLt last (polyFrameAt j y)))))
  simp only [Function.comp_def, decode_encodeNat] at h
  exact h

private theorem polyCheck {q : Bits → Bits} (hq : IsPolyTime q) :
    IsPolyTime fun s => check (q s) := by
  have x := hq.comp polyFirstFrame
  have l := polyDecodable_list polyDecodable_nat
  have e := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input : PolyDecodable Instance :=
    polyDecodable_prod l (polyDecodable_prod e polyDecodable_nat)
  have js := (hq.comp polyAfterFrame).comp polyFirstFrame
  have zero := polyConst (encodeNat 0)
  exact combine Bool.and (input _ x) (combine Bool.and (l _ js) (combine Bool.and
    (combine Bool.or (polyNotB (polyFrameLt zero (x.comp polyFirstFrame))) (polyNatMemRaw js zero))
    (combine Bool.and (polyJobs (P := job) polyJob hq js)
      (polyArcs (P := arc) polyArc hq ((x.comp polyAfterFrame).comp polyFirstFrame)))))

private theorem polyVerify : IsPolyTime verify := by
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyFromRaw (polyCheck (polyPack (polyFirstFrame.comp readBits)
    (polyAfterFrame.comp readBits))) ?_
  rintro ⟨x, w⟩
  change check (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = check (delimit x ++ w)
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-! ### Reading the checks -/

private theorem jobs_iff {l : Bits} {js : List ℕ} (hl : bitDecode l = some js)
    (P : Bits → ℕ → Bool) (c : Bits) : jobs P c l = true ↔ ∀ i ∈ js, P c i = true := by
  rw [jobs, allF_decode hl (Q := P c), List.all_eq_true]
  exact fun b i h => congrArg (P c) (Option.some.inj h : decodeNat b = i)

private theorem arcs_iff {l : Bits} {es : List (ℕ × ℕ)} (hl : bitDecode l = some es)
    (P : Bits → ℕ → ℕ → Bool) (c : Bits) :
    arcs P c l = true ↔ ∀ p ∈ es, P c p.1 p.2 = true := by
  rw [arcs, allF_decode hl (Q := fun p => P c p.1 p.2), List.all_eq_true]
  rintro b ⟨i, j⟩ hb
  obtain ⟨hi, hj⟩ := decode_pair_fields hb
  rw [show decodeNat (firstFrame b) = i from Option.some.inj hi,
    show decodeNat (afterFrame b) = j from Option.some.inj hj]

private theorem value_eq {l : Bits} {xs : List ℕ} (h : bitDecode l = some xs)
    {i : ℕ} (hi : i < xs.length) : value l i = xs[i] := by
  have e := frameAt_decode h (j := encodeNat i) (by simpa using hi)
  simpa only [value, decode_encodeNat] using (Option.some.inj e :
    decodeNat (frameAt (encodeNat i) l) = xs[decodeNat (encodeNat i)]'(by simpa using hi))

private def charge (d : Bits) (a b : ℕ → ℕ) (i : ℕ) :=
  value d i * (max (a i) (b i) + 1)

private def Valid (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (js : List ℕ) (d : Bits)
    (a b r : ℕ → ℕ) : Prop :=
  (0 < n → 0 ∈ js) ∧
    (∀ i ∈ js, i < n ∧ (i + 1 < n → i + 1 ∈ js) ∧ a i ≠ b i ∧
      (∀ j ∈ js, i ≠ j → a i ≠ a j ∧ b i ≠ b j) ∧
      r i + charge d a b i = r (i + 1) ∧ r (i + 1) ≤ k) ∧
    ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ (∀ t ∈ es, p.1 = t.1 ↔ p.2 = t.2) ∧
      max (a p.1) (b p.1) < a p.2 ∧ max (a p.1) (b p.1) < b p.2

private theorem check_iff {q : Bits} {d js : List ℕ} {e : List (ℕ × ℕ)} {k : ℕ}
    (hx : bitDecode (firstFrame q) = some (d, e, k)) (hj : bitDecode (ids q) = some js) :
    check q = true ↔ Valid d.length e k js (weights q)
      (value (left q)) (value (right q)) (value (totals q)) := by
  obtain ⟨hd, he⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields he
  change bitDecode (weights q) = some d at hd
  change bitDecode (edges q) = some e at he
  have hc : decodeNat (cap q) = k := Option.some.inj hk
  have same (i j u v : ℕ) : sameEnds (delimit (encodeNat i) ++ encodeNat j) u v = true ↔
      (i = u ↔ j = v) := by
    rw [sameEnds, beq_iff_eq, Bool.eq_iff_iff]
    simp
  simp only [check, hx, hj, Option.isSome_some, Bool.true_and, Bool.and_eq_true, jobs_iff hj,
    arcs_iff he, job, arc, present, apart, same, frameLt_decode hd, natMemRaw_eq hj,
    firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hc, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.contains_iff_mem,
    or_iff_not_imp_left, not_not, Valid, charge, ne_eq]

private theorem total_eq {d : List ℕ} {D : Bits} (hd : bitDecode D = some d)
    (e : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ → ℕ) :
    (∑ i ∈ Finset.range d.length, charge D a b i) =
      ∑ j : Fin d.length, weight (d, e, k) j * (max (a j) (b j) + 1) := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [charge, value_eq hd j.isLt]
  rfl

private theorem sound {d js : List ℕ} {e : List (ℕ × ℕ)} {k : ℕ} {D : Bits}
    {a b r : ℕ → ℕ} (hd : bitDecode D = some d) (h : Valid d.length e k js D a b r) :
    WellFormed (d, e, k) ∧ UnitOpenShopChainsWeightedCompletionFeasible (d, e, k) := by
  obtain ⟨hz, hjob, harc⟩ := h
  have cover : ∀ i < d.length, i ∈ js := by
    intro i hi
    induction i with
    | zero => exact hz hi
    | succ i ih => exact (hjob i (ih (by omega))).2.1 hi
  have step (i : ℕ) (hi : i < d.length) := hjob i (cover i hi)
  have increasing : ∀ {i j}, Relation.TransGen (Arc (d, e, k)) i j → a i < a j := by
    intro i j hij
    induction hij with
    | single h => exact lt_of_le_of_lt (le_max_left _ _) (harc _ h).2.2.2.1
    | tail _ h ih => exact ih.trans (lt_of_le_of_lt (le_max_left _ _) (harc _ h).2.2.2.1)
  let σ : Fin 2 → Fin d.length → ℕ := fun m j => if m = 0 then a j else b j
  refine ⟨⟨fun p hp => ⟨(harc p hp).1, (harc p hp).2.1⟩,
    fun p hp t ht hpt => Prod.ext hpt (((harc p hp).2.2.1 t ht).mp hpt),
    fun p hp t ht hpt => Prod.ext (((harc p hp).2.2.1 t ht).mpr hpt) hpt,
    fun _ hc => lt_irrefl _ (increasing hc)⟩, σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m i j hij
    apply Fin.ext
    by_contra hne
    obtain ⟨ha, hb⟩ := (step i i.isLt).2.2.2.1 j (cover j j.isLt) hne
    unfold σ at hij
    split at hij
    · exact ha hij
    · exact hb hij
  · intro j u v huv
    have hne := (step j j.isLt).2.2.1
    fin_cases u <;> fin_cases v
    · rfl
    · exact (hne huv).elim
    · exact (hne huv.symm).elim
    · rfl
  · intro i j hij u v
    have hp := (harc (i, j) hij).2.2.2
    have bound : σ u i ≤ max (a i) (b i) := by
      unfold σ
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt bound
    unfold σ
    split
    · exact hp.1
    · exact hp.2
  · have pref (m : ℕ) (hm : m ≤ d.length) :
        (∑ i ∈ Finset.range m, charge D a b i) ≤ r m ∧ (0 < m → r m ≤ k) := by
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨hstep, hcap⟩ := (step m hm).2.2.2.2
        rw [Finset.sum_range_succ, ← hstep]
        exact ⟨Nat.add_le_add_right (ih (by omega)).1 _, fun _ => hstep.trans_le hcap⟩
    change (∑ j : Fin d.length, weight (d, e, k) j * (max (a j) (b j) + 1)) ≤ k
    rw [← total_eq hd]
    obtain ⟨hcost, hcap⟩ := pref d.length le_rfl
    rcases Nat.eq_zero_or_pos d.length with h | h
    · simp [h]
    · exact hcost.trans (hcap h)

/-! ### Short accepting certificates -/

-- Count only distinct occupied slots strictly before a given operation. This preserves
-- simultaneous starts, and the rank never exceeds the original start time.
private theorem bounded {i : Instance} (h : UnitOpenShopChainsWeightedCompletionFeasible i) :
    ∃ σ : Fin 2 → Fin i.1.length → ℕ, IsUnitOpenShopSchedule 2 i.1.length i.2.1 σ ∧
      (∑ j, weight i j * (max (σ 0 j) (σ 1 j) + 1)) ≤ i.2.2 ∧
      ∀ m j, σ m j ≤ 2 * i.1.length := by
  obtain ⟨σ, ⟨hm, hj, hp⟩, hk⟩ := h
  let slots := Finset.univ.image (fun p : Fin 2 × Fin i.1.length => σ p.1 p.2)
  let rank (t : ℕ) := (slots.filter (· < t)).card
  have mem (m j) : σ m j ∈ slots := Finset.mem_image_of_mem
    (fun p : Fin 2 × Fin i.1.length => σ p.1 p.2) (Finset.mem_univ (m, j))
  have strict : StrictMonoOn rank (slots : Set ℕ) := by
    intro s hs t _ hst
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · obtain ⟨hx, hxs⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, hxs.trans hst⟩
    · exact lt_irrefl s (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hs, hst⟩))).2
  have le (t : ℕ) : rank t ≤ t := by
    calc
      rank t ≤ (Finset.range t).card := Finset.card_le_card fun _ h =>
        Finset.mem_range.mpr (Finset.mem_filter.mp h).2
      _ = t := Finset.card_range t
  refine ⟨fun m j => rank (σ m j), ⟨fun m _ _ he => hm m (strict.injOn (mem _ _) (mem _ _) he),
    fun j _ _ he => hj j (strict.injOn (mem _ _) (mem _ _) he),
    fun u v huv m m' => strict (mem m u) (mem m' v) (hp u v huv m m')⟩, ?_, ?_⟩
  · exact le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
      (Nat.add_le_add_right (max_le_max (le (σ 0 j)) (le (σ 1 j))) 1)) hk
  · intro m j
    apply (Finset.card_filter_le slots (· < σ m j)).trans
    exact Finset.card_image_le.trans (by simp)

private def column (n : ℕ) (f : ℕ → ℕ) := bitEncode ((List.range n).map f)

private theorem column_eq {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) :
    value (column n f) i = f i := by
  unfold column
  rw [value_eq (bitDecode_bitEncode _) (by simpa using hi), List.getElem_map, List.getElem_range]

private theorem column_length {n m : ℕ} {f : ℕ → ℕ} (hn : n ≤ m + 1)
    (hf : ∀ i < n, (f i).size ≤ 2 * m + 1) :
    (column n f).length ≤ (m + 1) * (4 * m + 3) := by
  apply (list_nat_encode_length_le _ (2 * m + 1) ?_).trans
  · rw [List.length_map, List.length_range]
    exact Nat.mul_le_mul hn (by omega)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hf i (List.mem_range.mp hi)

private theorem cap_size {x : Bits} {d : List ℕ} {e : List (ℕ × ℕ)} {k : ℕ}
    (hx : bitDecode x = some (d, e, k)) : k.size ≤ x.length + 1 := by
  have hk : decodeNat (afterFrame (afterFrame x)) = k :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hk,
    BinaryNatEncoding.length_encodeNat] at h
  exact h.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le _)) 1)

private def witness (n : ℕ) (a b r : ℕ → ℕ) :=
  delimit (bitEncode (List.range n)) ++ (delimit (column n a) ++
    (delimit (column n b) ++ column (n + 1) r))

private theorem witness_length {n m : ℕ} {a b r : ℕ → ℕ} (hn : n ≤ m)
    (ha : ∀ i < n, a i ≤ 2 * n) (hb : ∀ i < n, b i ≤ 2 * n)
    (hr : ∀ i ≤ n, (r i).size ≤ m + 1) :
    (witness n a b r).length ≤ 32 * (m + 1) ^ 2 := by
  have time {f : ℕ → ℕ} (hf : ∀ i < n, f i ≤ 2 * n) :=
    column_length (m := m) (n := n) (f := f) (by omega) fun i hi => Nat.size_le.mpr
      (lt_of_le_of_lt (show f i ≤ 2 * m + 1 by have := hf i hi; omega) Nat.lt_two_pow_self)
  have h₁ := time ha
  have h₂ := time hb
  have h₃ := column_length (m := m) (n := n + 1) (f := r) (by omega) fun i hi =>
    (hr i (by omega)).trans (by omega)
  have h₀ := bounded_nat_list_encode_length_le (List.range n) m (by simpa using hn)
    (fun _ h => (List.mem_range.mp h).trans_le hn)
  simp only [witness, List.length_append, length_delimit]
  nlinarith

private theorem complete {x : Bits} {d : List ℕ} {e : List (ℕ × ℕ)} {k : ℕ}
    (hx : bitDecode x = some (d, e, k)) (hw : WellFormed (d, e, k))
    (hf : UnitOpenShopChainsWeightedCompletionFeasible (d, e, k)) :
    ∃ w : Bits, w.length ≤ 32 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨σ, hs, hk, hb⟩ := bounded hf
  let time (m : Fin 2) (i : ℕ) := if hi : i < d.length then σ m ⟨i, hi⟩ else 0
  let a := value (column d.length (time 0))
  let b := value (column d.length (time 1))
  have atTime (m : Fin 2) (i : ℕ) (hi : i < d.length) :
      value (column d.length (time m)) i = σ m ⟨i, hi⟩ := by
    rw [column_eq _ hi, show time m i = σ m ⟨i, hi⟩ from dite_eq_left hi]
  let r (j : ℕ) := ∑ i ∈ Finset.range j, charge (firstFrame x) a b i
  have full : r d.length ≤ k := by
    unfold r
    rw [total_eq (decode_pair_fields hx).1 e k]
    exact le_trans (Finset.sum_le_sum fun j _ => by
      unfold a b
      rw [atTime 0 j j.isLt, atTime 1 j j.isLt]) hk
  have budget (j : ℕ) (hj : j ≤ d.length) : r j ≤ k :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono hj)).trans full
  let w := witness d.length (time 0) (time 1) r
  refine ⟨w, ?_, ?_⟩
  · have small (m : Fin 2) (i : ℕ) (hi : i < d.length) : time m i ≤ 2 * d.length := by
      simpa only [time, dite_eq_left hi] using hb m ⟨i, hi⟩
    exact witness_length (decoded_fst_list_length_le hx) (small 0) (small 1)
      (fun i hi => (Nat.size_le_size (budget i hi)).trans (cap_size hx))
  · let q := delimit x ++ w
    have hi : bitDecode (ids q) = some (List.range d.length) := by
      simp only [ids, q, w, witness, afterFrame_delimit, firstFrame_delimit, bitDecode_bitEncode]
    have hq : bitDecode (firstFrame q) = some (d, e, k) := by simpa [q] using hx
    apply (check_iff hq hi).mpr
    simp only [left, right, totals, weights, q, w, witness, firstFrame_delimit, afterFrame_delimit]
    refine ⟨fun h => List.mem_range.mpr h, ?_, ?_⟩
    · intro i him
      have h := List.mem_range.mp him
      refine ⟨h, fun hnext => List.mem_range.mpr hnext, ?_, ?_, ?_, ?_⟩
      · rw [atTime 0 i h, atTime 1 i h]
        exact fun he => absurd (hs.2.1 ⟨i, h⟩ he) (by decide)
      · intro j hjm hij
        have hj := List.mem_range.mp hjm
        rw [atTime 0 i h, atTime 1 i h, atTime 0 j hj, atTime 1 j hj]
        exact ⟨fun he => hij (congrArg Fin.val (hs.1 0 he)),
          fun he => hij (congrArg Fin.val (hs.1 1 he))⟩
      · rw [column_eq r (by omega), column_eq r (by omega)]
        exact (Finset.sum_range_succ _ i).symm
      · rw [column_eq r (by omega)]
        exact budget _ h
    · intro p hp
      obtain ⟨hu, hv⟩ := hw.1 p hp
      refine ⟨hu, hv, fun t ht => ⟨fun he => congrArg Prod.snd (hw.2.1 p hp t ht he),
        fun he => congrArg Prod.fst (hw.2.2.1 p hp t ht he)⟩, ?_⟩
      rw [atTime 0 p.1 hu, atTime 1 p.1 hu, atTime 0 p.2 hv, atTime 1 p.2 hv]
      have before := hs.2.2 ⟨p.1, hu⟩ ⟨p.2, hv⟩ hp
      exact ⟨max_lt (before 0 0) (before 1 0), max_lt (before 0 1) (before 1 1)⟩

/-- **OPEN SHOP `O2|p_ij=1;chains|∑ w_i C_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopChainsWeightedCompletion_mem_NP :
    unitOpenShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [unitOpenShopChainsWeightedCompletionDec, hx, verify, check]
  | some i =>
    obtain ⟨d, e, k⟩ := i
    simp only [unitOpenShopChainsWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
    · rintro ⟨w, -, h⟩
      let q := delimit x ++ w
      change check q = true at h
      have hq : bitDecode (firstFrame q) = some (d, e, k) := by simpa [q] using hx
      obtain ⟨js, hj⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp h).2).1
      exact sound (decode_pair_fields hq).1 ((check_iff hq hj).mp h)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion
