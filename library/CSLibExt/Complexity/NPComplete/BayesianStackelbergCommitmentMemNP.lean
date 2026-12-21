/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BayesianStackelbergCommitmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedRelation
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Analysis.Convex.LinearProgrammingSmallWitness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Bayesian Stackelberg commitment belongs to NP

Fixing one response per type gives a linear program as described in
`BayesianStackelbergCommitmentDefs`. We include the threshold among the constraints, clear
the denominators, and homogenise using the sum of the leader weights. This leaves a small
nonzero vector of natural weights as the only certificate besides the responses. All loops
in the verifier are over explicit lists, never unchecked binary dimensions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding DecodedRelation FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Game := BayesianStackelbergCommitmentInstance
private abbrev Cert := List ℕ × List ℕ

/-! ### Evaluating expressions on decoded inputs

`R` relates the raw input to the data it represents. This allows the decoder to accept
noncanonical binary numbers and lets a loop extend the context by one bounded index.
-/

section Expressions

variable {X A : Type} {R : Bits → X → Prop} {n : X → ℕ}

private def Clock (R : Bits → X → Prop) (n : X → ℕ) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, R s x → (g s).length = n x

private abbrev Ix (n : X → ℕ) := Σ x, Fin (n x)

private def extend (R : Bits → X → Prop) (n : X → ℕ) (s : Bits) (y : Ix n) : Prop :=
  R (firstFrame s) y.1 ∧ (afterFrame s).length = y.2.val

private theorem _root_.Cslib.Complexity.PolynomialEncoding.DecodedRelation.Reads.lift
    [BitstringEncoding A] {f : X → A} (h : Reads R f) (n : X → ℕ) :
    Reads (extend R n) (fun y => f y.1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hy => he _ _ hy.1⟩

private theorem Clock.lift {m : X → ℕ} (h : Clock R m) (n : X → ℕ) :
    Clock (extend R n) (fun y => m y.1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hy => he _ _ hy.1⟩

private theorem _root_.Cslib.Complexity.PolynomialEncoding.DecodedRelation.Reads.clock
    [BitstringEncoding A] {l : X → List A} (h : Reads R l) :
    Clock R (fun x => (l x).length) := by
  obtain ⟨g, hg, he⟩ := h
  have hp : IsPolyTime frameMarks := polyScan _ _ _
  refine ⟨_, hg.comp hp, fun s x hs => ?_⟩
  have hl := he s x hs
  change (undelimitBlocks (g s)).bind (List.mapM bitDecode) = some (l x) at hl
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hl
  simp only [Function.comp_apply, blocks_decode_sound hb, frameMarks_frames,
    List.length_replicate, (List.mapM_eq_some_iff_forall₂.mp hm).length_eq]

private theorem _root_.Cslib.Complexity.PolynomialEncoding.DecodedRelation.Reads.nat
    {f : X → ℕ} (h : Reads R f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, R s x → decodeNat (g s) = f x := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun s x hs => Option.some.inj (he s x hs)⟩

private theorem _root_.Cslib.Complexity.PolynomialEncoding.DecodedRelation.Reads.add
    {a b : X → ℕ} (ha : Reads R a) (hb : Reads R b) :
    Reads R (fun x => a x + b x) := by
  obtain ⟨_, hu, eu⟩ := ha.nat
  obtain ⟨_, hv, ev⟩ := hb.nat
  refine ⟨_, polyEncodeAdd hu hv, fun s x hs => ?_⟩
  rw [eu s x hs, ev s x hs]
  exact bitDecode_bitEncode _

private theorem _root_.Cslib.Complexity.PolynomialEncoding.DecodedRelation.Reads.mul
    {a b : X → ℕ} (ha : Reads R a) (hb : Reads R b) :
    Reads R (fun x => a x * b x) := by
  obtain ⟨_, hu, eu⟩ := ha.nat
  obtain ⟨_, hv, ev⟩ := hb.nat
  refine ⟨_, polyEncodeMul hu hv, fun s x hs => ?_⟩
  rw [eu s x hs, ev s x hs]
  exact bitDecode_bitEncode _

private def withIndex (s : Bits) (j : ℕ) := delimit s ++ List.replicate j false

private theorem polyIndex : IsPolyTime fun s => withIndex (afterFrame s) (firstFrame s).length :=
  polyPack polyAfterFrame (PolyCount.length polyFirstFrame)

private theorem extend_index {s : Bits} {x : X} (hs : R s x) (j : Fin (n x)) :
    extend R n (withIndex s j.val) ⟨x, j⟩ := by simp [extend, withIndex, hs]

private theorem Clock.all (hn : Clock R n) {P : ∀ x, Fin (n x) → Prop}
    (h : Tests (extend R n) (fun y => P y.1 y.2)) : Tests R (fun x => ∀ j, P x j) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨u, hu, eu⟩ := hn
  let emit := fun s j => if g (withIndex s j) then ([] : Bits) else [false]
  have hp := FrameLoop.polyFlatMapRange (n := fun s => (u s).length) (f := emit)
    (PolyCount.length hu) (polyIte (polyIndex.comp hg) (polyConst []) (polyConst [false]))
  refine ⟨_, hp.comp polyIsEmpty, fun s x hs => ?_⟩
  simp only [Function.comp_apply, List.isEmpty_iff, List.flatMap_eq_nil_iff, List.mem_range,
    eu s x hs, emit, ite_eq_left_iff, List.cons_ne_self, imp_false, Decidable.not_not]
  exact ⟨fun h j => (he _ _ (extend_index hs j)).mp (h j j.isLt),
    fun h j hj => (he _ _ (extend_index hs ⟨j, hj⟩)).mpr (h ⟨j, hj⟩)⟩

-- Feed one framed summand per index to the PARTITION reduction, which returns their sum
-- in its first field. Only decoding, not canonicality, is needed of the summands.
private theorem Clock.sum (hn : Clock R n) {a : ∀ x, Fin (n x) → ℕ}
    (h : Reads (extend R n) (fun y => a y.1 y.2)) : Reads R (fun x => ∑ j, a x j) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨u, hu, eu⟩ := hn
  let emit := fun s j => delimit (g (withIndex s j))
  have hp := FrameLoop.polyFlatMapRange (n := fun s => (u s).length) (f := emit)
    (PolyCount.length hu) ((polyIndex.comp hg).comp polyDelimit)
  refine ⟨_, (hp.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, fun s x hs => ?_⟩
  let bs := List.ofFn fun j : Fin (n x) => g (withIndex s j)
  have hm : bs.mapM bitDecode = some (List.ofFn (a x)) := by
    apply List.mapM_eq_some_iff_forall₂.mpr
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [bs], fun j hj _ => ?_⟩
    simp only [bs, List.get_ofFn]
    exact he _ _ (extend_index hs ⟨j, by simpa [bs] using hj⟩)
  have hbs : (List.range (u s).length).map (emit s) = bs.map delimit := by
    apply List.ext_getElem
    · simp [bs, eu s x hs]
    · intro j hj hj'
      simp [bs, emit]
  have hd : bitDecode ((List.range (u s).length).flatMap (emit s)) = some (List.ofFn (a x)) := by
    rw [List.flatMap_def, hbs]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact hm
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, List.sum_ofFn]
  exact bitDecode_bitEncode _

private theorem Clock.read (hn : Clock R n) : Reads R n := by
  simpa using hn.sum (a := fun _ _ => 1) (Reads.const 1)

private theorem readIndex (R : Bits → X → Prop) (n : X → ℕ) :
    Reads (extend R n) (fun y => y.2.val) :=
  Clock.read ⟨_, polyAfterFrame, fun _ _ h => h.2⟩

private theorem _root_.Cslib.Complexity.PolynomialEncoding.DecodedRelation.Reads.sum
    {l : X → List ℕ} (h : Reads R l) :
    Reads R (fun x => (l x).sum) := by
  have h' := h.clock.sum (a := fun x j => (l x).getD j 0)
    ((h.lift _).getD (readIndex _ _) 0)
  have eq (x : X) : (∑ j : Fin (l x).length, (l x).getD j 0) = (l x).sum := by
    rw [← List.sum_ofFn]
    have e : (fun j : Fin (l x).length => (l x).getD j 0) = (l x).get := by
      funext j
      exact List.getD_eq_getElem _ _ j.isLt
    rw [e, List.ofFn_get]
  simpa only [eq] using h'

private theorem _root_.Cslib.Complexity.PolynomialEncoding.DecodedRelation.Reads.all
    [BitstringEncoding A] [Inhabited A] {l : X → List A}
    (h : Reads R l) {P : X → A → Prop}
    (ht : Tests (extend R (fun x => (l x).length))
      (fun y => P y.1 ((l y.1).getD y.2 default))) : Tests R (fun x => ∀ v ∈ l x, P x v) := by
  have h' := h.clock.all (P := fun x j => P x ((l x).getD j default)) ht
  have eq (x : X) (j : Fin (l x).length) : (l x).getD j default = (l x).get j :=
    List.getD_eq_getElem _ _ j.isLt
  simpa only [List.forall_mem_iff_get, eq] using h'

-- Integer-valued real expressions are evaluated without subtraction on the machine.
-- The two natural parts need not be reduced.
private def Signed (R : Bits → X → Prop) (f : X → ℝ) : Prop :=
  ∃ a b : X → ℕ, Reads R a ∧ Reads R b ∧ ∀ x, f x = (a x : ℝ) - b x

private theorem _root_.Cslib.Complexity.PolynomialEncoding.DecodedRelation.Reads.signed
    {a : X → ℕ × ℕ} (h : Reads R a) :
    Signed R (fun x => intVal (a x)) := ⟨_, _, h.fst, h.snd, fun _ => rfl⟩

private theorem Signed.sub {a b : X → ℝ} (ha : Signed R a) (hb : Signed R b) :
    Signed R (fun x => a x - b x) := by
  obtain ⟨_, _, hp, hn, e⟩ := ha
  obtain ⟨_, _, hq, hm, f⟩ := hb
  refine ⟨_, _, hp.add hm, hn.add hq, fun x => ?_⟩
  simp only [e, f, Nat.cast_add]
  ring

private theorem Signed.scale {a : X → ℝ} (ha : Signed R a) {b : X → ℕ} (hb : Reads R b) :
    Signed R (fun x => (b x : ℝ) * a x) := by
  obtain ⟨_, _, hp, hn, e⟩ := ha
  exact ⟨_, _, hb.mul hp, hb.mul hn, fun x => by simp [e, mul_sub]⟩

private theorem Clock.sumSigned (hn : Clock R n) {a : ∀ x, Fin (n x) → ℝ}
    (h : Signed (extend R n) (fun y => a y.1 y.2)) : Signed R (fun x => ∑ j, a x j) := by
  obtain ⟨p, q, hp, hq, he⟩ := h
  refine ⟨_, _, hn.sum (a := fun x j => p ⟨x, j⟩) hp,
    hn.sum (a := fun x j => q ⟨x, j⟩) hq, fun x => ?_⟩
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => he ⟨x, j⟩)

private theorem Signed.nonneg {a : X → ℝ} (h : Signed R a) : Tests R (fun x => 0 ≤ a x) := by
  obtain ⟨_, _, hp, hn, e⟩ := h
  obtain ⟨g, hg, he⟩ := hp.lt hn
  refine ⟨_, polyNotB hg, fun s x hs => ?_⟩
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, he s x hs, e, sub_nonneg, Nat.cast_le, not_lt]

end Expressions

/-! ### The homogeneous system for a fixed response -/

private abbrev Types (i : Game) := Fin i.2.2.1.length
private abbrev Row (i : Game) := Option (Types i × Fin i.2.1)

private def val (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) - z.2

private def payoff (u : List (List (ℕ × ℕ))) (s t : ℕ) : ℤ :=
  val ((u.getD s []).getD t (0, 0))

-- `none` is the threshold row. Each other row compares the chosen action to a deviation.
private def coeff (i : Game) (t : Types i → ℕ) (r : Row i) (s : Fin i.1) : ℤ :=
  match r with
  | none => (i.2.2.2.2.2.2 : ℤ) * (∑ θ : Types i,
      (i.2.2.1.getD θ 0 : ℤ) * payoff i.2.2.2.1 s (t θ)) -
      (i.2.2.1.sum : ℤ) * val i.2.2.2.2.2.1
  | some (θ, j) => payoff (i.2.2.2.2.1.getD θ []) s (t θ) -
      payoff (i.2.2.2.2.1.getD θ []) s j

private def meets (i : Game) (t : Types i → ℕ) (p : Fin i.1 → ℝ) : Prop :=
  ∀ r, 0 ≤ ∑ s, p s * (coeff i t r s : ℝ)

private theorem meets_iff {i : Game} (hw : WellFormed i) (t : Types i → Fin i.2.1)
    (p : Fin i.1 → ℝ) (hp : ∑ s, p s = 1) :
    meets i (fun θ => (t θ).val) p ↔
      (∀ θ j, ∑ s, p s * followerUtility i θ s j ≤
        ∑ s, p s * followerUtility i θ s (t θ)) ∧
      threshold i ≤ ∑ θ, prior i θ * ∑ s, p s * leaderUtility i s (t θ) := by
  rw [meets, Option.forall, Prod.forall, and_comm]
  apply and_congr
  · simp only [coeff, payoff, val, Int.cast_sub, Int.cast_natCast, mul_sub,
      Finset.sum_sub_distrib, sub_nonneg, followerUtility, intVal]
  · have hw' : (0 : ℝ) < i.2.2.1.sum := by exact_mod_cast hw.2.2.1
    have hd : (0 : ℝ) < i.2.2.2.2.2.2 := by exact_mod_cast hw.2.2.2.2.2.2
    let w := fun θ : Types i => (i.2.2.1.getD θ 0 : ℝ)
    let u := fun s θ => leaderUtility i s (t θ)
    let b := intVal i.2.2.2.2.2.1
    let d := (i.2.2.2.2.2.2 : ℝ)
    let W := (i.2.2.1.sum : ℝ)
    have ec (s : Fin i.1) : (coeff i (fun θ => (t θ).val) none s : ℝ) =
        d * (∑ θ, w θ * u s θ) - W * b := by
      simp only [coeff, val, payoff, w, u, b, d, W, leaderUtility, intVal, Int.cast_sub,
        Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    have e : (∑ s, p s * (d * (∑ θ, w θ * u s θ))) =
        (∑ θ, w θ * (∑ s, p s * u s θ)) * d := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [ec, mul_sub, Finset.sum_sub_distrib, e, ← Finset.sum_mul, hp, one_mul,
      sub_nonneg]
    change W * b ≤ _ ↔ b / d ≤ ∑ θ, w θ / W * ∑ s, p s * u s θ
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, mul_comm W b]
    exact (div_le_div_iff₀ hd hw').symm

private def valid (i : Game) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.length = i.1 ∧ 0 < c.1.sum ∧
    (∀ θ : Types i, c.2.getD θ 0 < i.2.1) ∧
    meets i (fun θ => c.2.getD θ 0) (fun s => c.1.getD s 0)

private theorem sum_getD {l : List ℕ} {m : ℕ} (hl : l.length = m) :
    (∑ j : Fin m, (l.getD j 0 : ℝ)) = l.sum := by
  subst m
  have e : (fun j : Fin l.length => l.getD j 0) = l.get := by
    funext j
    exact List.getD_eq_getElem _ _ j.isLt
  rw [← Nat.cast_sum, ← List.sum_ofFn, e, List.ofFn_get]

private theorem sound {i : Game} {c : Cert} (h : valid i c) :
    WellFormed i ∧ BayesianStackelbergCommitmentFeasible i := by
  obtain ⟨hw, hl, hp, ht, hrows⟩ := h
  let t := fun θ : Types i => (⟨c.2.getD θ 0, ht θ⟩ : Fin i.2.1)
  let p := fun s : Fin i.1 => (c.1.getD s 0 : ℝ) / c.1.sum
  have hd : (0 : ℝ) < c.1.sum := by exact_mod_cast hp
  have hsum : ∑ s, p s = 1 := by
    unfold p
    rw [← Finset.sum_div, sum_getD hl, div_self hd.ne']
  refine ⟨hw, p, fun s => div_nonneg (Nat.cast_nonneg _) hd.le, hsum, t,
    (meets_iff hw t p hsum).mp (fun r => ?_)⟩
  simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_nonneg (hrows r) hd.le

/-! ### Size on the raw encoding -/

section Bounds

variable {N : ℕ} {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

-- The spare bit also covers the default pair (0,0), represented by one delimiter.
private def Fits (N : ℕ) (a : A) : Prop :=
  ∃ x : Bits, bitDecode x = some a ∧ x.length ≤ N + 1

private theorem Fits.fst {p : A × B} (h : Fits N p) : Fits N p.1 := by
  obtain ⟨x, hx, hl⟩ := h
  have := length_frames x
  exact ⟨_, (decode_pair_fields hx).1, by omega⟩

private theorem Fits.snd {p : A × B} (h : Fits N p) : Fits N p.2 := by
  obtain ⟨x, hx, hl⟩ := h
  exact ⟨_, (decode_pair_fields hx).2, (length_afterFrame_le x).trans hl⟩

private theorem Fits.length {l : List A} (h : Fits N l) : l.length ≤ N + 1 := by
  obtain ⟨_, hx, hl⟩ := h
  exact (decoded_list_length_le hx).trans hl

private theorem Fits.get {l : List A} (h : Fits N l) (j : ℕ) (d : A) (hd : Fits N d) :
    Fits N (l.getD j d) := by
  obtain ⟨x, hx, hl⟩ := h
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb] at hl
  clear hb hx
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  induction hm generalizing j with
  | nil => simpa using hd
  | @cons b a bs l ha _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit] at hl
    cases j with
    | zero => exact ⟨b, ha, by omega⟩
    | succ j => exact ih j (by omega)

private theorem Fits.nil : Fits N ([] : List A) := ⟨[], rfl, by simp⟩

private theorem Fits.nat {a : ℕ} (h : Fits N a) : (a : ℝ) ≤ 2 ^ (N + 2) := by
  obtain ⟨x, hx, hl⟩ := h
  have e : decodeNat x = a := Option.some.inj hx
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le x
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, e,
    BinaryNatEncoding.length_encodeNat] at hs
  exact_mod_cast (Nat.size_le.mp (show a.size ≤ N + 2 by omega)).le

private theorem Fits.signed {a : ℕ × ℕ} (h : Fits N a) : |(val a : ℝ)| ≤ 2 ^ (N + 2) := by
  simp only [val, Int.cast_sub, Int.cast_natCast]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans h.fst.nat,
    (sub_le_self _ (Nat.cast_nonneg _)).trans h.snd.nat⟩

private theorem Fits.payoff {u : List (List (ℕ × ℕ))} (h : Fits N u) (s t : ℕ) :
    |(payoff u s t : ℝ)| ≤ 2 ^ (N + 2) :=
  ((h.get s [] .nil).get t (0, 0) ⟨[false], rfl, by simp⟩).signed

private theorem dims {i : Game} (h : Fits N i) (hw : WellFormed i) :
    i.1 ≤ N + 1 ∧ i.2.1 ≤ N + 1 ∧ i.2.2.1.length ≤ N + 1 := by
  have hl := h.snd.snd.snd.fst
  obtain ⟨hm, hr⟩ := hw.2.2.2.1
  have h0 : 0 < i.2.2.2.1.length := hm.symm ▸ hw.1
  have he : (i.2.2.2.1.getD 0 []).length = i.2.1 := by
    rw [List.getD_eq_getElem _ _ h0]
    exact hr _ (List.getElem_mem h0)
  exact ⟨hm ▸ hl.length, he ▸ (hl.get 0 [] .nil).length, h.snd.snd.fst.length⟩

private theorem coeff_bound {i : Game} (h : Fits N i) (t : Types i → ℕ)
    (r : Row i) (s : Fin i.1) : |(coeff i t r s : ℝ)| ≤ 2 ^ (4 * (N + 2) + 1) := by
  let M : ℝ := 2 ^ (N + 2)
  have hm : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have hlen : (i.2.2.1.length : ℝ) ≤ M := by
    unfold M
    exact_mod_cast (h.snd.snd.fst.length.trans (Nat.le_succ _)).trans Nat.lt_two_pow_self.le
  have hw (θ : Types i) : (i.2.2.1.getD θ 0 : ℝ) ≤ M :=
    (h.snd.snd.fst.get θ 0 ⟨[], rfl, by simp⟩).nat
  have hW : (i.2.2.1.sum : ℝ) ≤ M * M := by
    rw [← sum_getD rfl]
    refine (Finset.sum_le_sum fun θ _ => hw θ).trans ?_
    simpa [Types] using mul_le_mul_of_nonneg_right hlen hm0
  rw [pow_succ, Nat.mul_comm 4, pow_mul, mul_two]
  cases r with
  | some p =>
    have hf := h.snd.snd.snd.snd.fst.get p.1 [] .nil
    have hm4 : M ≤ M ^ 4 := le_self_pow₀ hm (by decide)
    rw [coeff, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add ((hf.payoff _ _).trans hm4)
      ((hf.payoff _ _).trans hm4))
  | none =>
    have hl := h.snd.snd.snd.fst
    have ht := h.snd.snd.snd.snd.snd
    simp only [coeff, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hpart : |∑ θ : Types i, (i.2.2.1.getD θ 0 : ℝ) *
          (payoff i.2.2.2.1 s (t θ) : ℝ)| ≤ M * M * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [abs_mul, Nat.abs_cast]
        refine (Finset.sum_le_sum (fun θ _ => mul_le_mul_of_nonneg_left
          (hl.payoff s (t θ)) (Nat.cast_nonneg (i.2.2.1.getD θ 0)))).trans ?_
        rw [← Finset.sum_mul, sum_getD rfl]
        exact mul_le_mul_of_nonneg_right hW hm0
      refine (mul_le_mul ht.snd.nat hpart (abs_nonneg _) hm0).trans ?_
      change M * (M * M * M) ≤ M ^ 4
      exact le_of_eq (by ring)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_mul hW ht.fst.signed (abs_nonneg _) (mul_nonneg hm0 hm0)).trans ?_
      change M * M * M ≤ M ^ 4
      rw [← sq, ← pow_succ]
      exact pow_le_pow_right₀ hm (by decide)

private noncomputable def certBound : Polynomial ℕ :=
  let n := Polynomial.X + 1
  let r := n * n + 1
  let k := Polynomial.C 4 * (n + 1) + 1
  let width := (r + 1 + (n + r) + Polynomial.C 2 * k) * (n + r) + 1
  Polynomial.C 2 * (n * (Polynomial.C 2 * width + 1)) + 1 + n * (Polynomial.C 2 * n + 1)

private theorem cert_length {i : Game} (hi : Fits N i) (hw : WellFormed i)
    (q : Fin i.1 → ℕ) (t : Types i → Fin i.2.1)
    (hq : ∀ s, (q s).size ≤ (Fintype.card (Row i) + 1 + (i.1 + Fintype.card (Row i)) +
      2 * (4 * (N + 2) + 1)) * (i.1 + Fintype.card (Row i)) + 1) :
    (bitEncode (List.ofFn q, List.ofFn fun θ => (t θ).val)).length ≤ certBound.eval N := by
  obtain ⟨hm, hn, ht⟩ := dims hi hw
  let r := (N + 1) * (N + 1) + 1
  have hr : Fintype.card (Row i) ≤ r := by
    simp only [Row, Types, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, r]
    exact Nat.add_le_add_right (Nat.mul_le_mul ht hn) _
  let width := (r + 1 + (N + 1 + r) + 2 * (4 * (N + 2) + 1)) * (N + 1 + r) + 1
  have hq' : (bitEncode (List.ofFn q)).length ≤ (N + 1) * (2 * width + 1) := by
    refine (list_nat_encode_length_le _ width ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hm))
    intro a ha
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
    refine (hq s).trans ?_
    unfold width
    gcongr
  have ht' := bounded_nat_list_encode_length_le (List.ofFn fun θ => (t θ).val) (N + 1)
    (by simpa [Types] using ht) (by
      intro a ha
      obtain ⟨θ, rfl⟩ := List.mem_ofFn.mp ha
      exact (t θ).isLt.trans_le hn)
  change (delimit (bitEncode (List.ofFn q)) ++ bitEncode (List.ofFn fun θ => (t θ).val)).length ≤ _
  simp only [List.length_append, length_delimit, certBound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq') _) ht'

private theorem get_ofFn {m : ℕ} (a : Fin m → ℕ) (s : Fin m) :
    (List.ofFn a).getD s 0 = a s := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem complete {x : Bits} {i : Game} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : BayesianStackelbergCommitmentFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ certBound.eval x.length := by
  obtain ⟨p, hp, hs, t, ht⟩ := hf
  have hi : Fits x.length i := ⟨x, hx, Nat.le_succ _⟩
  have hrows := (meets_iff hw t p hs).mpr ht
  obtain ⟨q, hq, ha, hb⟩ := MathlibExt.Analysis.Convex.LPBasic.exists_small_nat_weights
    _ _ (coeff_bound hi (fun θ => (t θ).val)) p hp hs hrows
  refine ⟨(List.ofFn q, List.ofFn fun θ => (t θ).val), ?_,
    cert_length hi hw q t (by simpa only [Fintype.card_fin] using hb)⟩
  refine ⟨hw, List.length_ofFn, by simpa only [List.sum_ofFn] using hq, ?_, ?_⟩
  · intro θ
    simpa only [get_ofFn] using (t θ).isLt
  · simpa only [meets, get_ofFn] using ha

end Bounds

/-! ### Testing the LP rows and table dimensions -/

section Check

variable {X : Type} {R : Bits → X → Prop} {i : X → Game} {c : X → Cert}

private theorem testTable {u : X → List (List (ℕ × ℕ))} {m n : X → ℕ}
    (hu : Reads R u) (hm : Reads R m) (hn : Reads R n) :
    Tests R (fun x => (u x).length = m x ∧ ∀ row ∈ u x, row.length = n x) := by
  refine (hu.clock.read.eq hm).and (hu.all (P := fun x row => row.length = n x) ?_)
  exact ((hu.lift _).getD (readIndex _ _) []).clock.read.eq (hn.lift _)

private theorem testWellFormed (hi : Reads R i) : Tests R (fun x => WellFormed (i x)) := by
  have hw := hi.snd.snd.fst
  have hu := hi.snd.snd.snd.fst
  have hv := hi.snd.snd.snd.snd.fst
  have h₀ : Reads R (fun _ => (0 : ℕ)) := Reads.const _
  have htab := hv.all (P := fun x tab => tab.length = (i x).1 ∧
    ∀ row ∈ tab, row.length = (i x).2.1)
    (testTable ((hv.lift _).getD (readIndex _ _) []) (hi.fst.lift _) (hi.snd.fst.lift _))
  exact (h₀.lt hi.fst).and ((h₀.lt hi.snd.fst).and ((h₀.lt hw.sum).and
    ((testTable hu hi.fst hi.snd.fst).and ((hv.clock.read.eq hw.clock.read).and
      (htab.and (h₀.lt hi.snd.snd.snd.snd.snd.snd))))))

private theorem signedThreshold (hi : Reads R i) (hc : Reads R c)
    {s : ∀ x, Fin (i x).1} (hs : Reads R (fun x => (s x).val)) :
    Signed R fun x => (coeff (i x) (fun θ => (c x).2.getD θ 0) none (s x) : ℝ) := by
  have hw := hi.snd.snd.fst
  have hl := hi.snd.snd.snd.fst
  have hk := hi.snd.snd.snd.snd.snd
  let len := fun x => (i x).2.2.1.length
  have hj := readIndex R len
  have hrow := (hl.lift len).getD (hs.lift len) []
  have ht := (hc.snd.lift len).getD hj 0
  have hpay := ((hrow.getD ht (0, 0)).signed).scale ((hw.lift len).getD hj 0)
  have hsum := hw.clock.sumSigned (a := fun x θ => ((i x).2.2.1.getD θ 0 : ℝ) *
    intVal ((((i x).2.2.2.1.getD (s x) []).getD ((c x).2.getD θ 0) (0, 0)))) hpay
  simp only [coeff, payoff, val, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_sub]
  exact (hsum.scale hk.snd).sub (hk.fst.signed.scale hw.sum)

private theorem signedResponse (hi : Reads R i) (hc : Reads R c)
    {θ : ∀ x, Types (i x)} {j : ∀ x, Fin (i x).2.1} {s : ∀ x, Fin (i x).1}
    (hθ : Reads R (fun x => (θ x).val)) (hj : Reads R (fun x => (j x).val))
    (hs : Reads R (fun x => (s x).val)) :
    Signed R fun x => (coeff (i x) (fun k => (c x).2.getD k 0) (some (θ x, j x)) (s x) : ℝ) := by
  have hr := ((hi.snd.snd.snd.snd.fst.getD hθ []).getD hs [])
  simp only [coeff, payoff, val, Int.cast_sub, Int.cast_natCast]
  exact (hr.getD (hc.snd.getD hθ 0) (0, 0)).signed.sub (hr.getD hj (0, 0)).signed

private theorem testRow (hc : Reads R c) (hm : Clock R (fun x => (i x).1))
    (r : ∀ x, Row (i x))
    (hr : Signed (extend R (fun x => (i x).1)) (fun y =>
      (coeff (i y.1) (fun θ => (c y.1).2.getD θ 0) (r y.1) y.2 : ℝ))) :
    Tests R fun x => 0 ≤ ∑ s : Fin (i x).1, ((c x).1.getD s 0 : ℝ) *
      (coeff (i x) (fun θ => (c x).2.getD θ 0) (r x) s : ℝ) := by
  exact (hm.sumSigned (a := fun x s => ((c x).1.getD s 0 : ℝ) *
    (coeff (i x) (fun θ => (c x).2.getD θ 0) (r x) s : ℝ))
    (hr.scale ((hc.fst.lift _).getD (readIndex _ _) 0))).nonneg

private theorem testRows (hi : Reads R i) (hc : Reads R c) (hm : Clock R (fun x => (i x).1))
    (hn : Clock R (fun x => (i x).2.1)) :
    Tests R fun x => meets (i x) (fun θ => (c x).2.getD θ 0) (fun s => (c x).1.getD s 0) := by
  let l := fun x => (i x).2.2.1.length
  let n := fun y : Ix l => (i y.1).2.1
  let m := fun z : Ix n => (i z.1.1).1
  let m₀ := fun x => (i x).1
  have ht := signedThreshold (hi.lift m₀) (hc.lift m₀) (s := fun y => y.2) (readIndex R m₀)
  have hr := signedResponse (((hi.lift l).lift n).lift m) (((hc.lift l).lift n).lift m)
    (θ := fun u => u.1.1.2) (j := fun u => u.1.2) (s := fun u => u.2)
    (((readIndex R l).lift n).lift m) ((readIndex (extend R l) n).lift m)
    (readIndex (extend (extend R l) n) m)
  have h₀ := testRow (i := i) hc hm (fun _ => none) ht
  have h₁ := testRow (i := fun z : Ix n => i z.1.1) ((hc.lift l).lift n)
    ((hm.lift l).lift n) (fun z => some (z.1.2, z.2)) hr
  let P := fun x (θ : Types (i x)) (j : Fin (i x).2.1) =>
    0 ≤ ∑ s : Fin (i x).1, ((c x).1.getD s 0 : ℝ) *
      (coeff (i x) (fun k => (c x).2.getD k 0) (some (θ, j)) s : ℝ)
  have h₂ := (hn.lift l).all (P := fun y j => P y.1 y.2 j) h₁
  have h₃ := hi.snd.snd.fst.clock.all (P := fun x θ => ∀ j, P x θ j) h₂
  simp only [meets, Option.forall, Prod.forall]
  exact h₀.and h₃

private theorem testValid (hi : Reads R i) (hc : Reads R c) :
    Tests R (fun x => valid (i x) (c x)) := by
  let T := fun s x => R s x ∧ WellFormed (i x)
  obtain ⟨g, hg, eg⟩ := testWellFormed hi
  obtain ⟨u, hu, eu⟩ := hi
  obtain ⟨v, hv, ev⟩ := hc
  have hi' : Reads T i := ⟨_, hu, fun s x h => eu s x h.1⟩
  have hc' : Reads T c := ⟨_, hv, fun s x h => ev s x h.1⟩
  have hl := hi'.snd.snd.snd.fst
  have hm : Clock T (fun x => (i x).1) := by
    obtain ⟨_, h, e⟩ := hl.clock
    exact ⟨_, h, fun s x hx => (e s x hx).trans hx.2.2.2.2.1.1⟩
  have hn : Clock T (fun x => (i x).2.1) := by
    obtain ⟨_, h, e⟩ := (hl.getD (Reads.const 0) []).clock
    refine ⟨_, h, fun s x hx => (e s x hx).trans ?_⟩
    obtain ⟨hm', hr⟩ := hx.2.2.2.2.1
    have h0 : 0 < (i x).2.2.2.1.length := hm'.symm ▸ hx.2.1
    dsimp only
    rw [List.getD_eq_getElem _ _ h0]
    exact hr _ (List.getElem_mem h0)
  have ht := hi'.snd.snd.fst.clock.all (P := fun x θ => (c x).2.getD θ 0 < (i x).2.1)
    (((hc'.snd.lift _).getD (readIndex _ _) 0).lt (hi'.snd.fst.lift _))
  obtain ⟨f, hf, ef⟩ := (hc'.fst.clock.read.eq hi'.fst).and
    (((Reads.const 0).lt hc'.fst.sum).and (ht.and (testRows hi' hc' hm hn)))
  refine ⟨_, combine Bool.and hg hf, fun s x hs => ?_⟩
  rw [Bool.and_eq_true, eg s x hs]
  exact and_congr_right fun hw => ef s x ⟨hs, hw⟩

end Check

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  let a := unframeBits ∘ firstFrame
  let b := unframeBits ∘ afterFrame
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have ha : IsPolyTime a := polyFirstFrame.comp hu
  have hb : IsPolyTime b := polyAfterFrame.comp hu
  let R := fun s (z : Game × Cert) => bitDecode (a s) = some z.1 ∧ bitDecode (b s) = some z.2
  have hi : Reads R Prod.fst := ⟨_, ha, fun _ _ h => h.1⟩
  have hc : Reads R Prod.snd := ⟨_, hb, fun _ _ h => h.2⟩
  obtain ⟨f, hf, ef⟩ := testValid hi hc
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have htab := polyDecodable_list (polyDecodable_list hpair)
  have hl := polyDecodable_list polyDecodable_nat
  have hgame : PolyDecodable Game := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl (polyDecodable_prod htab
      (polyDecodable_prod (polyDecodable_list htab) (polyDecodable_prod hpair polyDecodable_nat)))))
  have hp := combine Bool.and (hgame _ ha) (combine Bool.and
    (polyDecodable_prod hl hl _ hb) hf)
  refine ⟨fun z => (bitDecode (α := Game) z.1).isSome &&
      ((bitDecode (α := Cert) z.2).isSome && f (bitEncode z)),
    polyFromRaw hp ?_, fun x w => ?_⟩
  · rintro ⟨x, w⟩
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
    simp only [a, b, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · dsimp only
    cases hx : bitDecode (α := Game) x with
    | none => simp
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp
      | some c =>
        have h : R (bitEncode (x, w)) (i, c) := by
          rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
          simp [R, a, b, unframeBits_encode, hx, hw]
        simpa using ef _ _ h

/-- **The threshold decision version of OPTIMAL MIXED STRATEGY TO COMMIT TO in two-player Bayesian
games belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time: one linear program per guessed pure follower strategy, adapted from Conitzer and
Sandholm (2006), Theorems 2 and 8 (see the module docstring). -/
public theorem bayesianStackelbergCommitment_mem_NP :
    bayesianStackelbergCommitmentDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, e⟩ := verifier
  refine ⟨certBound, V, hV, fun x => ?_⟩
  simp only [bayesianStackelbergCommitmentDec, e]
  cases hx : bitDecode (α := Game) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, hl, i, c, rfl, bitDecode_bitEncode c, hc⟩
    · rintro ⟨_, _, _, c, rfl, _, hc⟩
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment
