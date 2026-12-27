/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import Mathlib.Tactic.FieldSimp

/-!
# Two-state, two-sample deconvolution

`twoStateTwoSampleDec_mem_NP` uses parent pointers ranked by subtree size and integer
frequencies scaled by a common denominator. The character count codes the root.
-/


namespace MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution

open Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
open Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (frames_of_decode length_encode_list_le size_decodeNat_le)

section Helpers

private abbrev Word := List Bool
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)

private def num (f : Word → ℕ) := IsPolyTime fun s => encodeNat (f s)

open Classical in
private noncomputable def flag (p : Prop) : Bool := decide p

@[simp] private lemma flag_true (p : Prop) : flag p = true ↔ p := by simp [flag]

private def test (p : Word → Prop) := IsPolyTime fun s => flag (p s)

variable {a b : List Bool → ℕ} {p q : List Bool → Prop} {u : List Bool → List Bool}

private lemma num.const (k : ℕ) : num fun _ => k := polyConst _

private lemma num.read (h : IsPolyTime u) : num fun s => decodeNat (u s) := by
  unfold num
  simp only [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact h.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private lemma num.len (h : IsPolyTime u) : num fun s => (u s).length := by
  have k := (h.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  unfold num
  convert k using 2 with s
  simpa using (firstFrame_delimit (encodeNat (u s).length) []).symm

private lemma num.mul (h : num a) (k : num b) : num fun s => a s * b s := by
  simpa [num] using polyEncodeMul h k

private lemma num.lt (h : num a) (k : num b) : test fun s => a s < b s := by
  unfold test
  convert polyNatLt h k using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp

private lemma num.eq (h : num a) (k : num b) : test fun s => a s = b s := by
  unfold test
  convert polyNatEq h k using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp

private lemma num.le (h : num a) (k : num b) : test fun s => a s ≤ b s := by
  unfold test
  convert polyNotB (k.lt h) using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [flag]

private lemma test.and (h : test p) (k : test q) : test fun s => p s ∧ q s := by
  unfold test
  convert IsPolyTime.combine Bool.and h k using 2 with s
  exact Bool.eq_iff_iff.mpr (by simp)

private lemma test.or (h : test p) (k : test q) : test fun s => p s ∨ q s := by
  unfold test
  convert IsPolyTime.combine Bool.or h k using 2 with s
  exact Bool.eq_iff_iff.mpr (by simp)

private lemma test.branch (h : test p) (k : num a) (l : num b) :
    num fun s => if flag (p s) then a s else b s := by
  unfold num
  convert polyIte h k l using 2 with s
  simp only [apply_ite encodeNat]

private lemma ident : IsPolyTime (fun s : Word => s) := ⟨Turing.idComputableInPolyTime _⟩

private lemma num.total (h : IsPolyTime u) {f : Word → ℕ → ℕ}
    (k : num fun s => f (afterFrame s) (firstFrame s).length) :
    num fun s => ∑ j : Fin (u s).length, f s j := by
  have ht := polyTabulate h ident (f := fun i s => delimit (encodeNat (f s i.length)))
    (IsPolyTime.comp k polyDelimit)
  unfold num
  convert (ht.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame using 2 with s
  have he : (List.range (u s).length).flatMap
      (fun i => delimit (encodeNat (f s (List.replicate i false).length))) =
      bitEncode (List.ofFn fun j : Fin (u s).length => f s j) := by
    change _ = (((List.ofFn _).map bitEncode).map delimit).flatten
    rw [List.flatMap_def, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range]
    simp only [List.length_replicate, List.map_coe_finRange_eq_range, List.map_map]
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  simp only [Function.comp_apply, he]
  simp [Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS,
    List.sum_ofFn]

private lemma test.each (h : IsPolyTime u) {P : Word → ℕ → Prop}
    (k : test fun s => P (afterFrame s) (firstFrame s).length) :
    test fun s => ∀ j : Fin (u s).length, P s j := by
  have ht := num.total h (f := fun s j => if flag (P s j) then 0 else 1)
    (k.branch (num.const 0) (num.const 1))
  have he := ht.eq (num.const 0)
  unfold test at he ⊢
  convert he using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [Finset.sum_eq_zero_iff]

private def readPair (s : Word) : ℕ × ℕ := (decodeNat (firstFrame s), decodeNat (afterFrame s))

private def entry (s : Word) (j : ℕ) := frameAt (encodeNat j) s

private def rows (w : Word) (j : ℕ) : Row :=
  let r := entry (afterFrame w) j
  (readPair (firstFrame r), readPair (afterFrame r))

private def sample {A : Type} (p : Fin 2) (v : A × A) := if p = 0 then v.1 else v.2

private def loadAt (n : ℕ) (r : ℕ → Row) (p : Fin 2) (v : ℕ) :=
  ∑ j : Fin n, if (r j).1.1 = v then sample p (r j).2 else 0

private def ranked (n : ℕ) (r : ℕ → Row) :=
  ∀ j : Fin n, (r j).1.1 = n ∨
    (r j).1.1 < n ∧ (r (r j).1.1).1.2 < (r j).1.2

private def fits (n d : ℕ) (r : ℕ → Row) (p : Fin 2) (q : ℕ → ℕ × ℕ) :=
  loadAt n r p n ≤ d ∧ ∀ j : Fin n,
    0 < (q j).2 ∧ (q j).1 ≤ (q j).2 ∧
    sample p (r j).2 * (q j).2 = d * (q j).1 ∧
    loadAt n r p j ≤ sample p (r j).2

private def good (i : Instance) (d : ℕ) (r : ℕ → Row) :=
  i.2.length = i.numChars ∧ 0 < d ∧ ranked i.numChars r ∧
    ∀ p : Fin 2, fits i.numChars d r p (fun j => (sample p i).getD j (0, 1))

private def raw (x w : Word) : Prop :=
  let m := (frameMarks (firstFrame x)).length
  let d := decodeNat (firstFrame w)
  let check := fun p => fits m d (rows w) p
    (fun j => readPair (entry (sample p (firstFrame x, afterFrame x)) j))
  (frameMarks (afterFrame x)).length = m ∧ 0 < d ∧ ranked m (rows w) ∧ check 0 ∧ check 1

private lemma pair_read {s : Word} {v : ℕ × ℕ} (h : bitDecode s = some v) :
    readPair s = v := by
  obtain ⟨a, b⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj a) (Option.some.inj b)

private lemma entry_read {A : Type} [BitstringEncoding A] {s : Word} {l : List A}
    (h : bitDecode s = some l) (j : ℕ) (hj : j < l.length) :
    bitDecode (entry s j) = some l[j] := by
  have k := frameAt_decode h (j := encodeNat j) (by simpa)
  simpa [entry, List.getD_eq_getElem?_getD, hj] using k

private lemma marks_len {s : Word} {l : List (ℕ × ℕ)} (h : bitDecode s = some l) :
    (frameMarks s).length = l.length := by
  obtain ⟨bs, rfl, hs⟩ := frames_of_decode h
  simp [frameMarks_frames, hs.length_eq]

private lemma raw_iff {x : Word} {i : Instance} (h : bitDecode x = some i) (w : Word) :
    raw x w ↔ good i (decodeNat (firstFrame w)) (rows w) := by
  obtain ⟨a, b⟩ := decode_pair_fields h
  simp only [raw, good, marks_len a, marks_len b, Instance.numChars]
  refine and_congr_right fun hl => and_congr_right fun _ => and_congr_right fun _ => ?_
  have e (p : Fin 2) (j : Fin i.numChars) :
      readPair (entry (sample p (firstFrame x, afterFrame x)) j) =
        (sample p i).getD j (0, 1) := by
    have hd : bitDecode (sample p (firstFrame x, afterFrame x)) = some (sample p i) := by
      unfold sample
      split <;> assumption
    have hj : j.val < (sample p i).length := by
      unfold sample
      split <;> simp [hl]
    simpa [List.getD_eq_getElem?_getD, hj] using pair_read (entry_read hd j hj)
  simp only [fits, e, Fin.forall_fin_two]

private lemma parentNum {w : Word → Word} (hw : IsPolyTime w) (ha : num a) :
    num fun s => (rows (w s) (a s)).1.1 :=
  num.read (((polyFrameAt ha (hw.comp polyAfterFrame)).comp polyFirstFrame).comp polyFirstFrame)

private lemma rankNum {w : Word → Word} (hw : IsPolyTime w) (ha : num a) :
    num fun s => (rows (w s) (a s)).1.2 :=
  num.read (((polyFrameAt ha (hw.comp polyAfterFrame)).comp polyFirstFrame).comp polyAfterFrame)

private lemma weightNum {w : Word → Word} (hw : IsPolyTime w) (ha : num a) (p : Fin 2) :
    num fun s => sample p (rows (w s) (a s)).2 := by
  have h := (polyFrameAt ha (hw.comp polyAfterFrame)).comp polyAfterFrame
  unfold sample
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]
    exact num.read (h.comp polyFirstFrame)
  · simp only [hp, ↓reduceIte]
    exact num.read (h.comp polyAfterFrame)

private lemma loadNum {w : Word → Word} (hw : IsPolyTime w) (hu : IsPolyTime u)
    (ha : num a) (p : Fin 2) : num fun s => loadAt (u s).length (rows (w s)) p (a s) := by
  have h := polyAfterFrame.comp hw
  have j := num.len polyFirstFrame
  have v : num fun s => a (afterFrame s) := polyAfterFrame.comp ha
  have e := (parentNum h j).eq v
  unfold loadAt
  apply num.total hu (f := fun s i =>
    if (rows (w s) i).1.1 = a s then sample p (rows (w s) i).2 else 0)
  simpa only [flag_true, Function.comp_apply] using
    e.branch (weightNum h j p) (num.const 0)

private lemma fitsTest {w y : Word → Word} (hw : IsPolyTime w) (hy : IsPolyTime y)
    (hu : IsPolyTime u) (p : Fin 2) :
    test fun s => fits (u s).length (decodeNat (firstFrame (w s))) (rows (w s)) p
      (fun j => readPair (entry (y s) j)) := by
  refine test.and ((loadNum hw hu (num.len hu) p).le (num.read (hw.comp polyFirstFrame))) ?_
  have j := num.len polyFirstFrame
  have h := polyAfterFrame.comp hw
  have q := polyFrameAt j (polyAfterFrame.comp hy)
  have x := num.read (q.comp polyFirstFrame)
  have z := num.read (q.comp polyAfterFrame)
  have t := weightNum h j p
  exact test.each hu (P := fun s i =>
    let v := readPair (entry (y s) i)
    0 < v.2 ∧ v.1 ≤ v.2 ∧ sample p (rows (w s) i).2 * v.2 = decodeNat (firstFrame (w s)) * v.1 ∧
    loadAt (u s).length (rows (w s)) p i ≤ sample p (rows (w s) i).2)
    (((num.const 0).lt z).and ((x.le z).and (((t.mul z).eq
      ((num.read (h.comp polyFirstFrame)).mul x)).and
        ((loadNum h (polyAfterFrame.comp hu) j p).le t))))

private lemma rawTest {x w : Word → Word} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    test fun s => raw (x s) (w s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have u := (hx.comp polyFirstFrame).comp hm
  have h := polyAfterFrame.comp hw
  have j := num.len polyFirstFrame
  have c := parentNum h j
  have n := num.len (polyAfterFrame.comp u)
  have hr := test.each u (P := fun s i =>
    (rows (w s) i).1.1 = ((frameMarks (firstFrame (x s))).length) ∨
    (rows (w s) i).1.1 < (frameMarks (firstFrame (x s))).length ∧
    (rows (w s) (rows (w s) i).1.1).1.2 < (rows (w s) i).1.2)
    ((c.eq n).or ((c.lt n).and ((rankNum h c).lt (rankNum h j))))
  exact ((num.len ((hx.comp polyAfterFrame).comp hm)).eq (num.len u)).and
    (((num.const 0).lt (num.read (hw.comp polyFirstFrame))).and
      (hr.and ((fitsTest hw (hx.comp polyFirstFrame) u 0).and
        (fitsTest hw (hx.comp polyAfterFrame) u 1))))

private noncomputable def verify (z : Word × Word) :=
  (bitDecode (α := Instance) z.1).isSome && flag (raw z.1 z.2)

private lemma verify_poly : IsPolyTime verify := by
  have h := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have y := polyAfterFrame.comp un
  apply polyFromRaw (IsPolyTime.combine Bool.and (polyDecodable_prod h h _ x) (rawTest x y))
  rintro ⟨a, b⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)),
    unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = _
  simp [unframeBits_encode]

/-! ### Trees on the labels `(c, 1)` -/

private def lab {n : ℕ} (j : Fin n) : Label (Fin n) 2 := ⟨(j, 1), one_ne_zero⟩

private def vOf (n m : ℕ) : Vertex (Fin n) 2 := if h : m < n then some (lab ⟨m, h⟩) else none

private def pc {n : ℕ} : Vertex (Fin n) 2 → ℕ
  | none => n
  | some y => y.1.1

private lemma pc_vOf {n m : ℕ} (hm : m ≤ n) : pc (vOf n m) = m := by
  unfold vOf
  split_ifs with h
  · rfl
  · exact (le_antisymm hm (not_lt.1 h)).symm

private lemma vOf_inj {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : vOf n a = vOf n b ↔ a = b :=
  ⟨fun h => by rw [← pc_vOf ha, h, pc_vOf hb], fun h => h ▸ rfl⟩

@[simp] private lemma vOf_self (n : ℕ) : vOf n n = none := by simp [vOf]

private lemma label_eq {n : ℕ} (x : Label (Fin n) 2) : lab x.1.1 = x := by
  obtain ⟨⟨c, b⟩, hb⟩ := x
  have key : ∀ b : Fin 2, b ≠ 0 → b = 1 := by decide
  cases key b hb
  rfl

private lemma vOf_val {n : ℕ} (x : Label (Fin n) 2) : vOf n x.1.1 = some x := by
  simp [vOf, label_eq]

private def labEquiv (n : ℕ) : Fin n ≃ Label (Fin n) 2 where
  toFun := lab
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv := label_eq

private lemma sum_children {n : ℕ} (T : CompleteTree (Fin n) 2) (v : Vertex (Fin n) 2)
    (g : Fin n → ℝ) :
    ∑ x ∈ T.children v, g x.1.1 = ∑ j : Fin n, if T.parent (lab j) = v then g j else 0 := by
  rw [CompleteTree.children, Finset.sum_filter]
  exact (Equiv.sum_comp (labEquiv n) fun x => if T.parent x = v then g x.1.1 else 0).symm

private lemma tensor_one (i : Instance) (p : Fin 2) (j : Fin i.numChars) :
    tensor i p j 1 =
      (((sample p i).getD j (0, 1)).1 : ℝ) / ((sample p i).getD j (0, 1)).2 := by
  simp only [tensor, stateOneFreq, sample, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    ↓reduceIte]

private lemma children_load {i : Instance} {d : ℕ} {r : ℕ → Row}
    (T : CompleteTree (Fin i.numChars) 2) (hle : ∀ j : Fin i.numChars, (r j).1.1 ≤ i.numChars)
    (hpar : ∀ j : Fin i.numChars, T.parent (lab j) = vOf i.numChars (r j).1.1)
    (hw : ∀ (p : Fin 2) (j : Fin i.numChars), tensor i p j 1 = ((sample p (r j).2 : ℕ) : ℝ) / d)
    (p : Fin 2) {m : ℕ} (hm : m ≤ i.numChars) :
    ∑ x ∈ T.children (vOf i.numChars m), tensor i p x.1.1 1 =
      (loadAt i.numChars r p m : ℝ) / d := by
  rw [sum_children T _ fun c => tensor i p c 1, loadAt, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hpar, vOf_inj (hle j) hm, hw]
  split_ifs <;> simp

/-! ### Soundness -/

private lemma good_sound {i : Instance} {d : ℕ} {r : ℕ → Row} (h : good i d r) :
    WellFormed i ∧ ∃ T : CompleteTree (Fin i.numChars) 2, T.Generates (tensor i) := by
  obtain ⟨hl, hd, hr, hf⟩ := h
  have hle : ∀ j : Fin i.numChars, (r j).1.1 ≤ i.numChars :=
    fun j => (hr j).elim le_of_eq fun h => h.1.le
  have hq : ∀ p : Fin 2, ∀ q ∈ sample p i, 0 < q.2 ∧ q.1 ≤ q.2 := by
    intro p q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hjn : j < i.numChars := by
      fin_cases p
      · exact hj
      · simpa [sample, hl] using hj
    have := ((hf p).2 ⟨j, hjn⟩)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some] at this
    exact ⟨this.1, this.2.1⟩
  have wf : WellFormed i := ⟨hl, fun q hq' => (List.mem_append.1 hq').elim (hq 0 q) (hq 1 q)⟩
  let par : Label (Fin i.numChars) 2 → Vertex (Fin i.numChars) 2 :=
    fun x => vOf i.numChars (r x.1.1).1.1
  have reach : ∀ k, ∀ j : Fin i.numChars, (r j).1.2 = k →
      ∃ m, (fun v : Vertex (Fin i.numChars) 2 => v.bind par)^[m] (some (lab j)) = none := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk
      rcases hr j with h | ⟨h₁, h₂⟩
      · exact ⟨1, by simp [par, lab, h]⟩
      · obtain ⟨m, hm⟩ := ih _ (hk ▸ h₂) ⟨_, h₁⟩ rfl
        have e : (some (lab j)).bind par = some (lab ⟨_, h₁⟩) := by simp [par, vOf, lab, h₁]
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, e]; exact hm⟩
  let T : CompleteTree (Fin i.numChars) 2 :=
    { parent := par
      reachesRoot := fun x => by
        rw [← label_eq x]
        exact reach _ _ rfl }
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hw : ∀ (p : Fin 2) (j : Fin i.numChars),
      tensor i p j 1 = ((sample p (r j).2 : ℕ) : ℝ) / d := by
    intro p j
    obtain ⟨h0, -, he, -⟩ := (hf p).2 j
    rw [tensor_one, div_eq_div_iff (Nat.cast_pos.2 h0).ne' hd'.ne']
    have := congrArg (Nat.cast (R := ℝ)) he
    push_cast at this
    linarith
  have hF := (isFrequencyTensor_tensor wf).2
  refine ⟨wf, T, (T.generates_iff_mssc hF).2 ((T.mssc_iff_of_two _).2 fun p => ⟨?_, fun y => ?_⟩)⟩
  · have e := children_load T hle (fun _ => rfl) hw p le_rfl
    rw [vOf_self] at e
    rw [e, div_le_one hd']
    exact_mod_cast (hf p).1
  · have e := children_load T hle (fun _ => rfl) hw p y.1.1.2.le
    rw [vOf_val] at e
    rw [e, hw]
    gcongr
    exact_mod_cast ((hf p).2 y.1.1).2.2.2

/-! ### Completeness -/

private def den (i : Instance) : ℕ := (i.1.map Prod.snd).prod * (i.2.map Prod.snd).prod

private def wt (i : Instance) (p : Fin 2) (j : ℕ) : ℕ :=
  ((sample p i).getD j (0, 1)).1 * (den i / ((sample p i).getD j (0, 1)).2)

private lemma vOf_pc {n : ℕ} (v : Vertex (Fin n) 2) : vOf n (pc v) = v := by
  cases v with
  | none => exact vOf_self n
  | some y => exact vOf_val y

private lemma pc_le {n : ℕ} (v : Vertex (Fin n) 2) : pc v ≤ n := by
  cases v with
  | none => exact le_rfl
  | some y => exact y.1.1.2.le

private def depth {n : ℕ} (T : CompleteTree (Fin n) 2) (v : Vertex (Fin n) 2) : ℕ :=
  Nat.find (T.reach v)

private lemma depth_lt {n : ℕ} (T : CompleteTree (Fin n) 2) (x : Label (Fin n) 2) :
    depth T (T.parent x) < depth T (some x) := by
  unfold depth
  have h := Nat.find_spec (T.reach (some x))
  obtain ⟨m, hm⟩ : ∃ m, Nat.find (T.reach (some x)) = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0] at h
      cases h
  rw [hm] at h ⊢
  rw [Function.iterate_succ_apply, CompleteTree.up_some] at h
  exact Nat.lt_succ_of_le (Nat.find_min' (T.reach (T.parent x)) h)

private lemma depth_le {n : ℕ} (T : CompleteTree (Fin n) 2) (v : Vertex (Fin n) 2) :
    depth T v ≤ n + 1 := by
  unfold depth
  have h := Nat.find_min' (T.reach v) (T.up_iterate_card v)
  rw [Fintype.card_option, ← Fintype.card_congr (labEquiv n), Fintype.card_fin] at h
  convert h

private noncomputable def rowOf {i : Instance} (T : CompleteTree (Fin i.numChars) 2)
    (j : Fin i.numChars) : Row :=
  ((pc (T.parent (lab j)), depth T (some (lab j))), (wt i 0 j, wt i 1 j))

private lemma sample_row {i : Instance} (T : CompleteTree (Fin i.numChars) 2)
    (j : Fin i.numChars) (p : Fin 2) : sample p (rowOf T j).2 = wt i p j := by
  fin_cases p <;> rfl

private lemma mem_of_wf {i : Instance} (wf : WellFormed i) (p : Fin 2) (j : Fin i.numChars) :
    (sample p i).getD j (0, 1) ∈ sample p i := by
  have hj : j.val < (sample p i).length := by
    fin_cases p
    · exact j.2
    · simp [sample, wf.1]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

private lemma entry_wf {i : Instance} (wf : WellFormed i) (p : Fin 2) {q : ℕ × ℕ}
    (hq : q ∈ sample p i) : 0 < q.2 ∧ q.1 ≤ q.2 ∧ q.2 ∣ den i := by
  have hpos : ∀ q ∈ i.1 ++ i.2, 0 < q.2 ∧ q.1 ≤ q.2 := wf.2
  have h₁ : ∀ q ∈ i.1, q.2 ∣ den i := fun q hq =>
    Dvd.dvd.mul_right (List.dvd_prod (List.mem_map_of_mem hq)) _
  have h₂ : ∀ q ∈ i.2, q.2 ∣ den i := fun q hq =>
    Dvd.dvd.mul_left (List.dvd_prod (List.mem_map_of_mem hq)) _
  fin_cases p
  · exact ⟨(hpos q (List.mem_append_left _ hq)).1, (hpos q (List.mem_append_left _ hq)).2,
      h₁ q hq⟩
  · exact ⟨(hpos q (List.mem_append_right _ hq)).1, (hpos q (List.mem_append_right _ hq)).2,
      h₂ q hq⟩

private lemma den_pos {i : Instance} (wf : WellFormed i) : 0 < den i := by
  have hpos : ∀ q ∈ i.1 ++ i.2, 0 < q.2 := fun q hq => (wf.2 q hq).1
  refine Nat.mul_pos (List.prod_pos fun a ha => ?_) (List.prod_pos fun a ha => ?_)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    exact hpos q (List.mem_append_left _ hq)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    exact hpos q (List.mem_append_right _ hq)

private lemma wt_fits {i : Instance} (wf : WellFormed i) (p : Fin 2) (j : Fin i.numChars) :
    let q := (sample p i).getD j (0, 1)
    0 < q.2 ∧ q.1 ≤ q.2 ∧ wt i p j * q.2 = den i * q.1 ∧ wt i p j ≤ den i := by
  intro q
  obtain ⟨h0, h1, h2⟩ := entry_wf wf p (mem_of_wf wf p j)
  refine ⟨h0, h1, ?_, ?_⟩
  · change q.1 * (den i / q.2) * q.2 = _
    rw [Nat.mul_assoc, Nat.div_mul_cancel h2, Nat.mul_comm]
  · change q.1 * (den i / q.2) ≤ _
    calc q.1 * (den i / q.2) ≤ q.2 * (den i / q.2) := Nat.mul_le_mul_right _ h1
      _ = den i := Nat.mul_div_cancel' h2

private lemma good_complete {i : Instance} (wf : WellFormed i)
    (T : CompleteTree (Fin i.numChars) 2) (hT : T.Generates (tensor i)) {r : ℕ → Row}
    (hr : ∀ j : Fin i.numChars, r j = rowOf T j) : good i (den i) r := by
  have hd := den_pos wf
  have hd' : (0 : ℝ) < den i := Nat.cast_pos.2 hd
  have hle : ∀ j : Fin i.numChars, (r j).1.1 ≤ i.numChars := fun j => by
    rw [hr]
    exact pc_le _
  have hpar : ∀ j : Fin i.numChars, T.parent (lab j) = vOf i.numChars (r j).1.1 := fun j => by
    rw [hr]
    exact (vOf_pc _).symm
  have hw : ∀ (p : Fin 2) (j : Fin i.numChars),
      tensor i p j 1 = ((sample p (r j).2 : ℕ) : ℝ) / den i := by
    intro p j
    obtain ⟨h0, -, he, -⟩ := wt_fits wf p j
    rw [hr, sample_row, tensor_one, div_eq_div_iff (Nat.cast_pos.2 h0).ne' hd'.ne']
    have := congrArg (Nat.cast (R := ℝ)) he
    push_cast at this
    linarith
  have hF := (isFrequencyTensor_tensor wf).2
  have hM := (T.mssc_iff_of_two _).1 ((T.generates_iff_mssc hF).1 hT)
  refine ⟨wf.1, hd, fun j => ?_, fun p => ⟨?_, fun j => ?_⟩⟩
  · rw [hr j]
    rcases hv : T.parent (lab j) with _ | y
    · exact Or.inl (by simp [rowOf, hv, pc])
    · refine Or.inr ⟨by simp [rowOf, hv, pc], ?_⟩
      have e : rowOf T j = ((y.1.1.1, depth T (some (lab j))), (wt i 0 j, wt i 1 j)) := by
        simp [rowOf, hv, pc]
      rw [e, hr ⟨_, y.1.1.2⟩]
      have := depth_lt T (lab j)
      rw [hv] at this
      simpa [rowOf, label_eq] using this
  · have e := children_load T hle hpar hw p le_rfl
    rw [vOf_self] at e
    have h := (hM p).1
    rw [e, div_le_one hd'] at h
    exact_mod_cast h
  · obtain ⟨h0, h1, he, -⟩ := wt_fits wf p j
    refine ⟨h0, h1, by rw [hr, sample_row]; exact he, ?_⟩
    have e := children_load T hle hpar hw p j.2.le
    rw [show vOf i.numChars j = some (lab j) by simp [vOf]] at e
    have h := (hM p).2 (lab j)
    rw [e] at h
    change _ ≤ tensor i p j 1 at h
    rw [hw] at h
    by_contra hlt
    have : ((sample p (r j).2 : ℕ) : ℝ) / den i < loadAt i.numChars r p j / den i := by
      gcongr
      exact_mod_cast not_le.1 hlt
    linarith

/-! ### The certificate -/

private noncomputable def cert {i : Instance} (T : CompleteTree (Fin i.numChars) 2) : Word :=
  bitEncode (den i, List.ofFn (rowOf T))

private lemma rows_encode (d : ℕ) (L : List Row) (j : ℕ) (hj : j < L.length) :
    rows (bitEncode (d, L)) j = L[j] := by
  have h := decode_pair_fields (bitDecode_bitEncode (d, L))
  have e := entry_read h.2 j hj
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := L[j].1) (b := L[j].2) e
  change (readPair (firstFrame (entry _ j)), readPair (afterFrame (entry _ j))) = _
  rw [pair_read h₁, pair_read h₂]

private lemma den_encode (d : ℕ) (L : List Row) : decodeNat (firstFrame (bitEncode (d, L))) = d :=
  Option.some.inj (decode_pair_fields (bitDecode_bitEncode (d, L))).1

private lemma verify_cert {x : Word} {i : Instance} (hx : bitDecode x = some i)
    (wf : WellFormed i) (T : CompleteTree (Fin i.numChars) 2) (hT : T.Generates (tensor i)) :
    verify (x, cert T) = true := by
  have hraw : raw x (cert T) := by
    rw [raw_iff hx, cert, den_encode]
    refine good_complete wf T hT fun j => ?_
    rw [rows_encode _ _ _ (by simp), List.getElem_ofFn]
  simp [verify, hx, hraw]

/-! ### The certificate is short -/

private lemma prod_le_pow (l : List (ℕ × ℕ)) :
    (l.map Prod.snd).prod ≤ 2 ^ (l.map fun q => q.2.size).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self _).le ih

private lemma sizes_le {s : Word} {l : List (ℕ × ℕ)} (h : bitDecode s = some l) :
    (l.map fun q => q.2.size).sum ≤ s.length := by
  refine sum_le_of_decode _ (fun b q hq => ?_) h
  obtain ⟨p, t, rfl, -, ht⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hq
  have := size_decodeNat_le t
  rw [Option.some.inj ht] at this
  simp only [List.length_append, length_delimit]
  omega

private lemma size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b :=
  Nat.size_le.2 (h.trans_lt Nat.lt_two_pow_self)

private lemma cert_length {x : Word} {i : Instance} (hx : bitDecode x = some i)
    (wf : WellFormed i) (T : CompleteTree (Fin i.numChars) 2) :
    (cert T).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hx
  have hfr := length_frames x
  have hn : i.numChars ≤ x.length := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le ha
    simp only [Instance.numChars]
    omega
  have hds : (den i).size ≤ x.length + 1 := by
    have h₁ := sizes_le ha
    have h₂ := sizes_le hb
    have hp : den i ≤ 2 ^ x.length := by
      calc den i ≤ 2 ^ (i.1.map fun q => q.2.size).sum * 2 ^ (i.2.map fun q => q.2.size).sum :=
            Nat.mul_le_mul (prod_le_pow _) (prod_le_pow _)
        _ ≤ 2 ^ x.length := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.size_le.2 (hp.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hrow : ∀ e ∈ List.ofFn (rowOf T), (bitEncode e).length ≤ 9 * x.length + 9 := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
    have h₁ : (pc (T.parent (lab j))).size ≤ x.length := (size_le_of_le (pc_le _)).trans hn
    have h₂ : (depth T (some (lab j))).size ≤ x.length + 1 :=
      (size_le_of_le (depth_le T _)).trans (by omega)
    have h₃ : (wt i 0 j).size ≤ x.length + 1 := (Nat.size_le_size (wt_fits wf 0 j).2.2.2).trans hds
    have h₄ : (wt i 1 j).size ≤ x.length + 1 := (Nat.size_le_size (wt_fits wf 1 j).2.2.2).trans hds
    change (delimit (bitEncode (pc (T.parent (lab j)), depth T (some (lab j)))) ++
      bitEncode (wt i 0 j, wt i 1 j)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hL := length_encode_list_le _ _ hrow
  rw [List.length_ofFn] at hL
  change (delimit (bitEncode (den i)) ++ bitEncode (List.ofFn (rowOf T))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := Nat.mul_le_mul_right (2 * (9 * x.length + 9) + 1) hn
  nlinarith

end Helpers

/-- **Two-state, two-sample PPMDP belongs to NP.** The language `twoStateTwoSampleDec` of
well-formed instances (two samples, two states) whose frequency tensor some complete perfect
phylogeny tree generates is in `Cslib.Complexity.NP`: a yes-instance has a certificate of
polynomially bounded length checkable in polynomial time.

Source: arXiv:1604.02605, Theorem 3 (membership: Supplementary Section A.4). -/
public theorem twoStateTwoSampleDec_mem_NP :
    twoStateTwoSampleDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, verify_poly, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := Instance) x with
    | none => simp [twoStateTwoSampleDec, hx]
    | some i =>
      simp only [twoStateTwoSampleDec, hx, decide_eq_true_eq]
      rintro ⟨wf, T, hT⟩
      exact ⟨cert T, by simpa using cert_length hx wf T, verify_cert hx wf T hT⟩
  · rintro ⟨w, -, hv⟩
    simp only [verify, Bool.and_eq_true, flag_true] at hv
    obtain ⟨hs, hraw⟩ := hv
    obtain ⟨i, hx⟩ := Option.isSome_iff_exists.1 hs
    simp only [twoStateTwoSampleDec, hx, decide_eq_true_eq]
    exact good_sound ((raw_iff hx w).1 hraw)

end MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution
