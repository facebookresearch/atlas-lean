/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProductsDefs

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to optimal left-deep join trees with cross products

`satDec_polyManyOneRed_optimalLeftDeepJoinTreeCrossProducts` uses a CLIQUE instance.
The base-two logarithm of the prefix size is a quadratic with its maximum at the
requested clique size, plus a penalty for each absent edge in the prefix.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts

section Helpers

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private abbrev Inst := OptimalLeftDeepJoinTreeCrossProductsInstance
private abbrev Entry := ℕ × ℕ × ℕ × ℕ

-- With m relations, the exponent before penalties is scale n * m * (2k - m).
-- Each absent edge adds n + 1. The scale dominates all such penalties together.
private def scale (n : ℕ) := (n + 1) * (n * n + 1)
private def weight (n k : ℕ) := scale n * (2 * k - 1)
private def peak (n k : ℕ) := scale n * k * k
private def loss (n : ℕ) (edge : Bool) := if edge then 0 else n + 1

private def entry (n : ℕ) (b : List Bool) (p : ℕ × ℕ) : Entry :=
  (p.1, p.2, 2 ^ loss n (adjBits n b p.1 p.2), 2 ^ (2 * scale n))

private def build (n k : ℕ) (b : List Bool) : Inst :=
  (List.replicate n (2 ^ weight n k), (pairs n).map (entry n b), 2 ^ (peak n k + n))

private theorem valid {n : ℕ} (hn : 0 < n) (k : ℕ) (b : List Bool) :
    WellFormed (build n k b) := by
  refine ⟨by simp [build, hn.ne'], ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc
    exact pow_pos (by decide) _
  · intro e he
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨h, h'⟩ := mem_pairs.mp hp
    refine ⟨h, by simpa [build, entry] using h', pow_pos (by decide) _, ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    have hl : n + 1 ≤ scale n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [loss]
    split <;> omega
  · simpa [build, List.map_map, Function.comp_def, entry] using pairs_nodup n

private theorem lookup_entry (n : ℕ) (b : List Bool) (p : ℕ × ℕ) (l : List (ℕ × ℕ))
    (hp : p ∈ l) :
    (l.map (entry n b)).find? (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) =
      some (entry n b p) := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    by_cases h : a = p
    · simp [h, entry]
    have ha : ¬ (a.1 = p.1 ∧ a.2 = p.2) := fun e => h (Prod.ext e.1 e.2)
    simpa only [List.map_cons, List.find?_cons, entry, decide_eq_false ha] using
      ih ((List.mem_cons.mp hp).resolve_left (Ne.symm h))

private def posPairs {n : ℕ} (t : Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 ≤ t)

private theorem countPairs {n : ℕ} (t : Fin n) :
    2 * (posPairs t).card = (t.val + 1) * t.val := by
  have h : (posPairs t).card = (pairs (t.val + 1)).toFinset.card := by
    apply Finset.card_bij (fun p _ => (p.1.val, p.2.val))
    · intro p hp
      obtain ⟨_, h, h'⟩ := Finset.mem_filter.mp hp
      exact List.mem_toFinset.mpr (mem_pairs.mpr ⟨h, Nat.lt_succ_of_le h'⟩)
    · intro p _ q _ e
      exact Prod.ext (Fin.ext (Prod.mk.inj e).1) (Fin.ext (Prod.mk.inj e).2)
    · rintro ⟨a, c⟩ hp
      obtain ⟨h, h'⟩ := mem_pairs.mp (List.mem_toFinset.mp hp)
      exact ⟨(⟨a, by omega⟩, ⟨c, by omega⟩), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h, Nat.le_of_lt_succ h'⟩, rfl⟩
  rw [h, List.toFinset_card_of_nodup (pairs_nodup _), two_mul_length_pairs, Nat.add_sub_cancel]

private def penalty {n : ℕ} (b : List Bool) (π : Equiv.Perm (Fin n)) (t : Fin n) :=
  ∑ p ∈ posPairs t, loss n (adjBits n b (π p.1) (π p.2))

private theorem penalty_le {n : ℕ} (b : List Bool) (π : Equiv.Perm (Fin n)) (t : Fin n) :
    penalty b π t ≤ scale n := by
  have h : (posPairs t).card ≤ n * n := by
    simpa using Finset.card_le_univ (posPairs t)
  calc
    _ ≤ ∑ _p ∈ posPairs t, (n + 1) := Finset.sum_le_sum fun _ _ => by
      unfold loss
      split <;> omega
    _ = (n + 1) * (posPairs t).card := by simp [mul_comm]
    _ ≤ scale n := Nat.mul_le_mul_left _ (by omega)

private theorem size_formula (i : Inst) (k : ℕ) (b : List Bool)
    (hi : i = build i.1.length k b) (π : Equiv.Perm (Relation i)) (t : Relation i) :
    prefixCardinality i π t =
      (2 : ℚ) ^ (weight i.1.length k * (t.val + 1) + penalty b π t) /
        2 ^ (scale i.1.length * ((t.val + 1) * t.val)) := by
  let n := i.1.length
  have hc (a : Relation i) : cardinality i a = 2 ^ weight n k := by
    have hm : cardinality i a ∈ i.1 := List.get_mem i.1 a
    have hm' : cardinality i a ∈ List.replicate n (2 ^ weight n k) :=
      (congrArg (fun l => cardinality i a ∈ l) (congrArg Prod.fst hi)).mp hm
    exact (List.mem_replicate.mp hm').2
  have hs (p : Relation i × Relation i) (hp : p ∈ posPairs t) :
      selectivity i (π p.1) (π p.2) =
      (2 : ℚ) ^ loss n (adjBits n b (π p.1) (π p.2)) / 2 ^ (2 * scale n) := by
    have hne := π.injective.ne (Finset.mem_filter.mp hp).2.1.ne
    let a := (π p.1).val
    let c := (π p.2).val
    have h : a ≠ c := fun e => hne (Fin.ext e)
    have hm : (min a c, max a c) ∈ pairs n := mem_pairs.mpr
      ⟨by omega, max_lt (π p.1).isLt (π p.2).isLt⟩
    have he : adjBits n b (min a c) (max a c) = adjBits n b a c := by
      rcases le_total a c with h' | h'
      · rw [min_eq_left h', max_eq_right h']
      · rw [min_eq_right h', max_eq_left h', adjBits_comm]
    unfold selectivity
    rw [show i.2.1 = (pairs n).map (entry n b) from congrArg (fun u => u.2.1) hi,
      lookup_entry n b _ _ hm]
    simp only [entry, he, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have ht : (Finset.univ.filter (· ≤ t)).card = t.val + 1 := by
    rw [show Finset.univ.filter (· ≤ t) = Finset.Iic t by ext; simp, Fin.card_Iic]
  change (∏ a ∈ Finset.univ.filter (· ≤ t), (cardinality i (π a) : ℚ)) *
    (∏ p ∈ posPairs t, selectivity i (π p.1) (π p.2)) = _
  rw [Finset.prod_congr (s₁ := posPairs t) rfl hs]
  simp only [hc, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const, ht,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul, ← mul_div_assoc,
    ← pow_add]
  rw [show 2 * scale n * (posPairs t).card = scale n * ((t.val + 1) * t.val) by
    rw [← countPairs]; ring]
  rfl

private theorem quadratic {k j : ℕ} (hk : 0 < k) :
    (2 * k - 1) * (j + 1) + (if j + 1 = k then 0 else 1) ≤
      k * k + (j + 1) * j := by
  have e : 2 * k - 1 + 1 = 2 * k := by omega
  have h := congrArg (· * (j + 1)) e
  split
  · next he => subst k; nlinarith
  · next he =>
    rcases lt_or_gt_of_ne he with h' | h'
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h'
      nlinarith [congrArg (fun z => z * z) hd, congrArg (· * (j + 1)) hd]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h'
      nlinarith [congrArg (fun z => z * z) hd, congrArg (· * k) hd]

private theorem prefix_le (i : Inst) (k : ℕ) (b : List Bool) (hi : i = build i.1.length k b)
    (hk : 0 < k) (π : Equiv.Perm (Relation i)) (t : Relation i)
    (hz : t.val + 1 = k → penalty b π t = 0) :
    prefixCardinality i π t ≤ (2 : ℚ) ^ peak i.1.length k := by
  rw [size_formula i k b hi, div_le_iff₀ (by positivity), ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h := Nat.mul_le_mul_left (scale i.1.length) (quadratic (j := t.val) hk)
  rw [mul_add (scale _), mul_add (scale _) (k * k), ← mul_assoc, ← mul_assoc (scale _) k] at h
  refine le_trans (Nat.add_le_add_left ?_ _) h
  split
  · next he => simp [hz he]
  · simpa using penalty_le b π t

-- A single missing edge at the peak costs more than the budget. Conversely,
-- put a clique first and bound each of the at most n summands by the peak.
private theorem feasible_iff (i : Inst) (k : ℕ) (b : List Bool) (hi : i = build i.1.length k b)
    (hk : 2 ≤ k) (hn : k ≤ i.1.length) :
    OptimalLeftDeepJoinTreeCrossProductsFeasible i ↔
      ∃ s, (toGraph i.1.length b).IsNClique k s := by
  let t : Relation i := ⟨k - 1, by omega⟩
  have ht : t.val + 1 = k := by simp [t]; omega
  have hb : (i.2.2 : ℚ) = 2 ^ (peak i.1.length k + i.1.length) := by
    have e : i.2.2 = 2 ^ (peak i.1.length k + i.1.length) := congrArg (fun u => u.2.2) hi
    exact_mod_cast e
  have hc : (Finset.Iic t).card = k := (Fin.card_Iic t).trans ht
  constructor
  · rintro ⟨π, hπ⟩
    have hle : prefixCardinality i π t ≤ cOut i π := by
      apply Finset.single_le_sum
      · intro a _
        rw [size_formula i k b hi]
        positivity
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have h := hle.trans hπ
    rw [hb, size_formula i k b hi, div_le_iff₀ (by positivity), ← pow_add,
      pow_le_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)] at h
    have he : weight i.1.length k * (t.val + 1) =
        peak i.1.length k + scale i.1.length * ((t.val + 1) * t.val) := by
      unfold weight peak
      rw [← ht, show 2 * (t.val + 1) - 1 = 2 * t.val + 1 by omega]
      ring
    have hadj (a c : Relation i) (hac : a < c) (hct : c ≤ t) :
        adjBits i.1.length b (π a) (π c) = true := by
      have hl : loss i.1.length (adjBits i.1.length b (π a) (π c)) ≤ penalty b π t :=
        Finset.single_le_sum (f := fun p : Relation i × Relation i =>
          loss i.1.length (adjBits i.1.length b (π p.1) (π p.2))) (fun _ _ => Nat.zero_le _)
          (show (a, c) ∈ posPairs t from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hct⟩)
      by_contra hne
      simp only [loss, ite_eq_right hne] at hl
      omega
    refine ⟨(Finset.Iic t).image π, ?_, (Finset.card_image_of_injective _ π.injective).trans hc⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hy
    refine ⟨hxy, ?_⟩
    rcases lt_or_gt_of_ne (fun e : a = c => hxy (congrArg π e)) with h' | h'
    · exact hadj a c h' (Finset.mem_Iic.mp hc')
    · rw [adjBits_comm]
      exact hadj c a h' (Finset.mem_Iic.mp ha)
  · rintro ⟨s, hs⟩
    let e : ↥(Finset.Iic t) ≃ ↥s :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc, hs.card_eq])
    let π := e.extendSubtype
    refine ⟨π, ?_⟩
    have hu (a : Relation i) : prefixCardinality i π a ≤ (2 : ℚ) ^ peak i.1.length k := by
      apply prefix_le i k b hi (by omega)
      intro ha
      have hat : a = t := Fin.ext (by omega)
      subst a
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hp
      have hmem (x : Relation i) (hx : x ≤ t) : π x ∈ s :=
        e.extendSubtype_mem x (Finset.mem_Iic.mpr hx)
      have hadj := hs.isClique (hmem _ (h₁.le.trans h₂)) (hmem _ h₂) (π.injective.ne h₁.ne)
      exact ite_eq_left hadj.2
    rw [hb, pow_add, mul_comm]
    unfold cOut
    refine (Finset.sum_le_sum (fun a _ => hu a)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcard := Finset.card_le_univ (Finset.univ.filter (fun a : Relation i => 0 < a.val))
    simp only [Relation, Fintype.card_fin] at hcard
    exact_mod_cast hcard.trans (Nat.lt_two_pow_self (n := i.1.length)).le

section Emit

open ComplexityTheory Computability Turing Function TM2Program
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

-- A unary representation lets the machine compute the exponents before
-- writing each power of two as zero bits followed by one high bit.
private def PN (f : Bits → ℕ) := IsPolyTime (fun x => unary (f x))

private theorem pnLen {f : Bits → Bits} (hf : IsPolyTime f) : PN (fun x => (f x).length) := by
  have h : IsPolyTime (fun s : Bits => unary s.length) := by
    simpa [unary] using polySize Polynomial.X
  exact hf.comp h

private theorem pnConst (m : ℕ) : PN (fun _ => m) := polyConst _

private theorem pnAdd {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    PN (fun s => f s + g s) := by
  unfold PN unary at *
  simpa only [List.replicate_append_replicate] using polyAppend hf hg

private theorem pnSub {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    PN (fun s => f s - g s) := by
  unfold PN unary at *
  simpa only [List.length_replicate, List.drop_replicate] using polyDrop hg hf

private theorem pnLe {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    IsPolyTime (fun s => decide (f s ≤ g s)) := by
  unfold PN unary at *
  simpa only [comp_def, List.length_replicate] using (polyPair hg hf).comp polyLengthLe

private theorem pnNum {f : Bits → ℕ} (hf : PN f) :
    IsPolyTime (fun s => bitEncode (f s)) := by
  unfold PN unary at *
  simpa only [comp_def, List.length_replicate] using hf.comp polyNumber

private theorem pnPow {f : Bits → ℕ} (hf : PN f) :
    IsPolyTime (fun s => bitEncode (2 ^ f s : ℕ)) := by
  simp only [BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow]
  exact polyAppend hf (polyConst _)

private theorem polyFor {n : Bits → ℕ} {f : ℕ → Bits → Bits}
    (hn : PN n) (hf : IsPolyTime (fun t => f (firstFrame t).length (afterFrame t))) :
    IsPolyTime (fun s => (List.range (n s)).flatMap (fun j => f j s)) := by
  unfold PN at hn
  simpa only [comp_def, collect, firstFrame_delimit, afterFrame_delimit, unary,
    List.length_replicate] using (polyPack hn polyId).comp (polyCollect hf)

private theorem pnMul {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    PN (fun s => f s * g s) := by
  have h := polyFor (f := fun _ s => unary (g s)) hf (polyAfterFrame.comp hg)
  unfold PN
  convert h using 2 with s
  change unary (f s * g s) = _
  induction f s with
  | zero => simp [unary]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, Nat.succ_mul]
    simp [unary]

private theorem pnScale {f : Bits → ℕ} (hf : PN f) : PN (fun s => scale (f s)) :=
  pnMul (pnAdd hf (pnConst 1)) (pnAdd (pnMul hf hf) (pnConst 1))

private theorem encodeList {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap (fun a => delimit (bitEncode a)) := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map, List.flatMap_def]
  rfl

private theorem rangeRev (n : ℕ) :
    (List.range n).reverse = (List.range n).map (fun j => n - (j + 1)) := by
  apply List.ext_getElem
  · simp
  intro j h h'
  simp [List.getElem_reverse, Nat.sub_sub, Nat.add_comm]

private def pairCell (i j : ℕ) :=
  if decide (i + 1 ≤ j) then delimit (bitEncode (i, j)) else []

private theorem pairStream (n : ℕ) :
    bitEncode (pairs n) = (List.range n).flatMap fun i =>
      (List.range n).flatMap fun j => pairCell i (n - (j + 1)) := by
  rw [encodeList, pairs, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  rw [List.flatMap_map, rangeRev]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : i < n - (a + 1)
    · simp [h, pairCell, ih]
    · simp [h, pairCell, ih]

private theorem polyPairs {n : Bits → ℕ} (hn : PN n) :
    IsPolyTime (fun s => bitEncode (pairs (n s))) := by
  simp only [pairStream]
  apply polyFor hn
  have hn' : PN (fun t => n (afterFrame t)) := polyAfterFrame.comp hn
  apply polyFor hn'
  have hi := pnLen (polyAfterFrame.comp polyFirstFrame)
  have hn'' : PN (fun t => n (afterFrame (afterFrame t))) := polyAfterFrame.comp hn'
  have hj := pnSub hn'' (pnAdd (pnLen polyFirstFrame) (pnConst 1))
  exact polyIte (pnLe (pnAdd hi (pnConst 1)) hj)
    ((polyPack (pnNum hi) (pnNum hj)).comp polyDelimit) (polyConst [])

-- Pair frames and adjacency bits use the same index in the CLIQUE encoding.
private def emitCell (n : ℕ) (b : Bits) (j : ℕ) : Bits :=
  let p := frameAt (bitEncode j) (bitEncode (pairs n))
  delimit (delimit (firstFrame p) ++ (delimit (afterFrame p) ++
    (delimit (bitEncode (2 ^ loss n ((b.drop j).headD false) : ℕ)) ++
      bitEncode (2 ^ (2 * scale n) : ℕ))))

private theorem polyCell {n j : Bits → ℕ} {b : Bits → Bits} (hn : PN n)
    (hb : IsPolyTime b) (hj : PN j) :
    IsPolyTime (fun s => emitCell (n s) (b s) (j s)) := by
  have hp := polyFrameAt (pnNum hj) (polyPairs hn)
  have hd : IsPolyTime (fun s => (b s).drop (j s)) := by
    unfold PN unary at hj
    simpa only [List.length_replicate] using polyDrop hj hb
  have hl : PN (fun s => loss (n s) (((b s).drop (j s)).headD false)) := by
    unfold PN loss
    simp only [apply_ite unary]
    exact polyIte (polyHead hd) (pnConst 0) (pnAdd hn (pnConst 1))
  exact (polyPack (hp.comp polyFirstFrame) (polyPack (hp.comp polyAfterFrame)
    (polyPack (pnPow hl) (pnPow (pnMul (pnConst 2) (pnScale hn)))))).comp polyDelimit

private theorem flatRange {α : Type} (l : List α) (d : α) (f : α → Bits) :
    (List.range l.length).flatMap (fun j => f (l.getD j d)) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih, List.flatMap_cons]

private theorem entries_eq (n : ℕ) (b : Bits) (hb : b.length = (pairs n).length) :
    bitEncode ((pairs n).map (entry n b)) =
      (List.range b.length).flatMap (emitCell n b) := by
  rw [encodeList, List.flatMap_map, ← flatRange _ (0, 0), hb]
  apply List.flatMap_congr
  intro j hj
  have h := List.mem_range.mp hj
  have h' : j < b.length := by omega
  have hp := List.getElem_mem (l := pairs n) h
  obtain ⟨a, c⟩ := mem_pairs.mp (show ((pairs n)[j].1, (pairs n)[j].2) ∈ pairs n from hp)
  have he : adjBits n b (pairs n)[j].1 (pairs n)[j].2 = b[j] := by
    rw [adjBits_eq_getElem hb a c]
    simp [(pairs_nodup n).idxOf_getElem]
  have hf : frameAt (bitEncode j) (bitEncode (pairs n)) = bitEncode (pairs n)[j] := by
    change frameAt (bitEncode j) ((((pairs n).map bitEncode).map delimit).flatten) = _
    rw [frameAt, undelimitBlocks_flatten_delimit]
    simp [decode_encodeNat, h]
  have hd : (b.drop j).headD false = b[j] := by simp [List.headD_eq_head?_getD, List.head?_drop, h']
  simp only [emitCell, hf, hd, List.getD, List.getElem?_eq_getElem h, Option.getD_some,
    entry, he]
  generalize (pairs n)[j] = p
  change _ = delimit (delimit (firstFrame (delimit (bitEncode p.1) ++ bitEncode p.2)) ++
    (delimit (afterFrame (delimit (bitEncode p.1) ++ bitEncode p.2)) ++ _))
  rw [firstFrame_delimit, afterFrame_delimit]
  rfl

private def emit (n k : ℕ) (b : Bits) : Bits :=
  delimit ((List.range n).flatMap fun _ => delimit (bitEncode (2 ^ weight n k : ℕ))) ++
    (delimit ((List.range b.length).flatMap (emitCell n b)) ++ bitEncode (2 ^ (peak n k + n) : ℕ))

private theorem emit_eq (n k : ℕ) (b : Bits) (hb : b.length = (pairs n).length) :
    emit n k b = bitEncode (build n k b) := by
  have hc (a : ℕ) : bitEncode (List.replicate n a) =
      (List.range n).flatMap (fun _ => delimit (bitEncode a)) := by
    rw [encodeList, List.flatMap_def, List.flatMap_def]
    simp
  change _ = delimit (bitEncode (List.replicate n (2 ^ weight n k : ℕ))) ++
    (delimit (bitEncode ((pairs n).map (entry n b))) ++ bitEncode (2 ^ (peak n k + n) : ℕ))
  rw [hc, entries_eq n b hb]
  rfl

private theorem polyEmit {n k : Bits → ℕ} {b : Bits → Bits} (hn : PN n) (hk : PN k)
    (hb : IsPolyTime b) : IsPolyTime (fun s => emit (n s) (k s) (b s)) := by
  have hw : PN (fun s => weight (n s) (k s)) :=
    pnMul (pnScale hn) (pnSub (pnMul (pnConst 2) hk) (pnConst 1))
  have hp : PN (fun s => peak (n s) (k s)) := pnMul (pnMul (pnScale hn) hk) hk
  unfold emit
  apply polyPack
  · apply polyFor hn
    exact polyAfterFrame.comp ((pnPow hw).comp polyDelimit)
  · refine polyPack ?_ (pnPow (pnAdd hp hn))
    apply polyFor (pnLen hb)
    have hn' : PN (fun t => n (afterFrame t)) := polyAfterFrame.comp hn
    exact polyCell hn' (polyAfterFrame.comp hb) (pnLen polyFirstFrame)

-- Scan up to the first zero, returning either the unary field or its suffix.
private def fieldStep (suffix : Bool) : Bool → Bool → Bool × Bits
  | true, b => (true, if suffix then [b] else [])
  | false, true => (false, if suffix then [] else [true])
  | false, false => (true, [])

private def field (suffix : Bool) := scan (fieldStep suffix) (fun _ => []) false

private theorem field_eq (suffix : Bool) (n : ℕ) (b : Bits) :
    field suffix (List.replicate n true ++ false :: b) =
      if suffix then b else List.replicate n true := by
  have h : scan (fieldStep suffix) (fun _ => []) true b = if suffix then b else [] := by
    induction b with
    | nil => simp [scan]
    | cons x xs ih => cases suffix <;> simp_all [scan, fieldStep]
  unfold field
  induction n with
  | zero => simpa [scan, fieldStep] using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    cases suffix <;> simp_all [fieldStep]

private def small (accept : Bool) : Bits :=
  bitEncode ((if accept then [1] else [], [], 0) : Inst)

private theorem small_eq (accept : Bool) :
    optimalLeftDeepJoinTreeCrossProductsDec (small accept) = accept := by
  classical
  cases accept
  · simp [small, optimalLeftDeepJoinTreeCrossProductsDec, WellFormed]
  · have h : OptimalLeftDeepJoinTreeCrossProductsFeasible ([1], [], 0) := by
      refine ⟨Equiv.refl _, ?_⟩
      have he : Finset.univ.filter (fun a : Relation ([1], [], 0) => 0 < a.val) = ∅ := by
        ext a
        simp
      rw [cOut, he, Finset.sum_empty]
      exact le_rfl
    simp [small, optimalLeftDeepJoinTreeCrossProductsDec, WellFormed, h]

private def translate (n k : ℕ) (b : Bits) : Bits :=
  if decide (k ≤ n) then
    if decide (k ≤ 1) then small true else emit n k b
  else small false

private def transform (s : Bits) : Bits :=
  translate (field false (field true s)).length (field false s).length (field true (field true s))

private theorem polyTransform : IsPolyTime transform := by
  have hf (a : Bool) : IsPolyTime (field a) := polyScan _ _ _
  have hn := pnLen ((hf true).comp (hf false))
  have hk := pnLen (hf false)
  exact polyIte (pnLe hk hn) (polyIte (pnLe hk (pnConst 1)) (polyConst _)
    (polyEmit hn hk ((hf true).comp (hf true)))) (polyConst _)

private theorem correct (k n : ℕ) (b : Bits) (hb : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) =
      optimalLeftDeepJoinTreeCrossProductsDec (transform (encodeKG k n b)) := by
  classical
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [transform, encodeKG, field_eq, Bool.false_eq_true, ↓reduceIte,
    List.length_replicate, translate, decide_eq_true_eq]
  by_cases hn : k ≤ n
  · rw [ite_eq_left hn]
    by_cases hk : k ≤ 1
    · rw [ite_eq_left hk, small_eq, eq_self, iff_true]
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
      · exact ⟨∅, SimpleGraph.isNClique_empty.mpr rfl⟩
      · exact ⟨{⟨0, hn⟩}, SimpleGraph.isNClique_singleton.mpr rfl⟩
    rw [ite_eq_right hk, emit_eq n k b hb]
    have hv := valid (show 0 < n by omega) k b
    simp only [optimalLeftDeepJoinTreeCrossProductsDec, bitDecode_bitEncode, decide_eq_true_eq,
      hv, true_and]
    have hl : (build n k b).1.length = n := List.length_replicate
    have h := feasible_iff (build n k b) k b (by rw [hl]) (by omega) (by omega)
    rw [hl] at h
    exact h.symm
  · rw [ite_eq_right hn, small_eq]
    constructor
    · rintro ⟨s, hs⟩
      have h := Finset.card_le_univ s
      rw [Fintype.card_fin, hs.card_eq] at h
      exact False.elim (hn h)
    · simp

end Emit

end Helpers

/-- **SAT reduces to OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cluet and Moerkotte (1995); Moerkotte, *Building Query
Compilers*, Sections 3.1 and 3.1.6. -/
public theorem satDec_polyManyOneRed_optimalLeftDeepJoinTreeCrossProducts :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec optimalLeftDeepJoinTreeCrossProductsDec
    := by
  refine ⟨transform ∘ Cslib.Complexity.Karp.reduceClique,
    Cslib.Complexity.Karp.isPolyTime_reduceClique.comp polyTransform, ?_⟩
  intro x
  apply (Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique x).trans
  simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact correct 1 0 [] rfl
  | some φ => exact correct φ.length _ _ (List.length_map _)

end MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts
