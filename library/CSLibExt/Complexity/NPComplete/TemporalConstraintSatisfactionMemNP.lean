/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Real.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# TEMPORAL CONSTRAINT SATISFACTION belongs to NP

A certificate gives a positive common denominator, an origin, and a table of natural-number
coordinates for the variables occurring in the constraints. Each entry represents its coordinate
minus the origin, divided by the common denominator. The verifier checks each disjunction against
the same table, and rejects malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction

@[expose] public section

/-- A rational endpoint `(p, m, d)`, standing for `(p - m) / d`. -/
abbrev Endpoint := ℕ × ℕ × ℕ

/-- The value `(p - m) / d` of an endpoint. -/
def Endpoint.val (e : Endpoint) : ℚ := ((e.1 : ℤ) - e.2.1 : ℚ) / e.2.2

/-- An instance: the number `n` of variables, unary constraints `(i, intervals)`, and binary
constraints `(i, j, intervals)`, each interval a pair of endpoints `(a, b)`. -/
abbrev TemporalConstraintSatisfactionInstance :=
  ℕ × List (ℕ × List (Endpoint × Endpoint)) × List (ℕ × ℕ × List (Endpoint × Endpoint))

/-- An interval `[a, b]` is well formed: positive denominators and `a ≤ b`. -/
def IntervalOK (I : Endpoint × Endpoint) : Prop :=
  0 < I.1.2.2 ∧ 0 < I.2.2.2 ∧ I.1.val ≤ I.2.val

/-- Well-formedness of an instance: every constraint is on variables `< n`, and every interval
is well formed. -/
def WellFormed (i : TemporalConstraintSatisfactionInstance) : Prop :=
  (∀ c ∈ i.2.1, c.1 < i.1 ∧ ∀ I ∈ c.2, IntervalOK I) ∧
    ∀ c ∈ i.2.2, c.1 < i.1 ∧ c.2.1 < i.1 ∧ ∀ I ∈ c.2.2, IntervalOK I

/-- A real value lies in one of the intervals of a constraint. -/
def InSome (x : ℝ) (Is : List (Endpoint × Endpoint)) : Prop :=
  ∃ I ∈ Is, (I.1.val : ℝ) ≤ x ∧ x ≤ (I.2.val : ℝ)

/-- The network is consistent: some real assignment `X` satisfies, for each listed unary entry
`(i, A)`, that `Xᵢ` lies in one of the intervals of `A`, and, for each listed binary entry
`(i, j, B)`, that `Xⱼ - Xᵢ` lies in one of the intervals of `B`. The conditions are quantified
over each listed entry: the intervals of separate entries on one variable or pair are not
pooled. One assignment `X` serves every entry, so an absent entry imposes no direct constraint;
other entries can still restrict the variable or difference. -/
def TemporalConstraintSatisfactionFeasible
    (i : TemporalConstraintSatisfactionInstance) : Prop :=
  ∃ X : ℕ → ℝ, (∀ c ∈ i.2.1, InSome (X c.1) c.2) ∧
    ∀ c ∈ i.2.2, InSome (X c.2.1 - X c.1) c.2.2

open Classical in
/-- TEMPORAL CONSTRAINT SATISFACTION as a decision problem over bitstrings. -/
noncomputable def temporalConstraintSatisfactionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TemporalConstraintSatisfactionInstance) x with
  | some i => decide (WellFormed i ∧ TemporalConstraintSatisfactionFeasible i)
  | none => false

end

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MPMFlowShopTwoMachinesMeanFlowTime (Reads Tests unpackNat decodePack)
open MinimumEquivalentDigraph (size_decodeNat_le length_encode_list_le)

private abbrev Inst := TemporalConstraintSatisfactionInstance
private abbrev Intervals := List (Endpoint × Endpoint)
private abbrev Row := ℕ × ℕ
private abbrev Cert := ℕ × ℕ × List Row

private def covered (x y d : ℕ) (l : Intervals) : Prop :=
  ∃ I ∈ l, IntervalOK (I.1, (y, x, d)) ∧ IntervalOK ((y, x, d), I.2)

private def check (i : Inst) (w : Cert) : Prop :=
  WellFormed i ∧ 0 < w.1 ∧
  (∀ p ∈ w.2.2, ∀ q ∈ w.2.2, p.1 = q.1 → p.2 = q.2) ∧
  (∀ c ∈ i.2.1, ∃ p ∈ w.2.2, p.1 = c.1 ∧ covered w.2.1 p.2 w.1 c.2) ∧
  ∀ c ∈ i.2.2, ∃ p ∈ w.2.2, ∃ q ∈ w.2.2,
    p.1 = c.1 ∧ q.1 = c.2.1 ∧ covered p.2 q.2 w.1 c.2.2

private theorem cast_val (e : Endpoint) :
    (e.val : ℝ) = ((e.1 : ℝ) - e.2.1) / e.2.2 := by
  simp [Endpoint.val]

private theorem covered_iff {x y d : ℕ} {l : Intervals} (hd : 0 < d)
    (hl : ∀ I ∈ l, IntervalOK I) :
    covered x y d l ↔ InSome (((y : ℝ) - x) / d) l := by
  rw [← cast_val (y, x, d)]
  unfold covered InSome
  refine exists_congr fun I => and_congr_right fun hI => ?_
  obtain ⟨ha, hb, -⟩ := hl I hI
  simp only [IntervalOK, ha, hb, hd, true_and, Rat.cast_le]

private theorem sound {i : Inst} {w : Cert} (h : check i w) :
    WellFormed i ∧ TemporalConstraintSatisfactionFeasible i := by
  classical
  obtain ⟨hw, hd, hu, ha, hb⟩ := h
  let f (j : ℕ) := if h : ∃ k, (j, k) ∈ w.2.2 then h.choose else 0
  have hf (p : Row) (hp : p ∈ w.2.2) : f p.1 = p.2 := by
    have ex : ∃ k, (p.1, k) ∈ w.2.2 := ⟨_, hp⟩
    rw [show f p.1 = ex.choose by simp [f, ex]]
    exact hu _ ex.choose_spec p hp rfl
  refine ⟨hw, fun j => ((f j : ℝ) - w.2.1) / w.1, ?_, ?_⟩
  · intro c hc
    obtain ⟨p, hp, he, hi⟩ := ha c hc
    dsimp only
    rw [← he, hf p hp]
    exact (covered_iff hd (hw.1 c hc).2).mp hi
  · intro c hc
    obtain ⟨p, hp, q, hq, he, he', hi⟩ := hb c hc
    dsimp only
    rw [← he, ← he', hf p hp, hf q hq, ← sub_div, sub_sub_sub_cancel_right]
    exact (covered_iff hd (hw.2 c hc).2.2).mp hi

/-! ### Polynomial tests -/

section

variable {A : Type} [BitstringEncoding A]

private theorem readsOp (op : ℕ → ℕ → ℕ)
    (hop : ∀ {f g : List Bool → List Bool}, IsPolyTime f → IsPolyTime g →
      IsPolyTime fun s => encodeNat (op (decodeNat (f s)) (decodeNat (g s))))
    {f g : A → ℕ} (hf : Reads f) (hg : Reads g) : Reads (fun x => op (f x) (g x)) := by
  obtain ⟨_, pf, df⟩ := unpackNat hf
  obtain ⟨_, pg, dg⟩ := unpackNat hg
  refine ⟨_, hop pf pg, fun s a ha => ?_⟩
  rw [df s a ha, dg s a ha]
  exact bitDecode_bitEncode _

private theorem interval_iff (a b : Endpoint) :
    IntervalOK (a, b) ↔ 0 < a.2.2 ∧ 0 < b.2.2 ∧
      a.1 * b.2.2 + b.2.1 * a.2.2 ≤ b.1 * a.2.2 + a.2.1 * b.2.2 := by
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  change a.val ≤ b.val ↔ _
  simp only [Endpoint.val, Int.cast_natCast, div_le_div_iff₀ (by exact_mod_cast ha :
    (0 : ℚ) < a.2.2) (by exact_mod_cast hb : (0 : ℚ) < b.2.2), sub_mul]
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  norm_cast

private theorem testsInterval {p m d q n e : A → ℕ} (hp : Reads p) (hm : Reads m)
    (hd : Reads d) (hq : Reads q) (hn : Reads n) (he : Reads e) :
    Tests (fun a => IntervalOK ((p a, m a, d a), (q a, n a, e a))) := by
  simp only [interval_iff]
  exact ((Reads.const 0).lt hd).and (((Reads.const 0).lt he).and
    ((readsOp (· + ·) polyEncodeAdd (readsOp (· * ·) polyEncodeMul hp he)
      (readsOp (· * ·) polyEncodeMul hn hd)).le
    (readsOp (· + ·) polyEncodeAdd (readsOp (· * ·) polyEncodeMul hq hd)
      (readsOp (· * ·) polyEncodeMul hm he))))

private theorem testsList {l : A → Intervals} (hl : Reads l) :
    Tests (fun a => ∀ I ∈ l a, IntervalOK I) := by
  have i := (Reads.input (X := A × (Endpoint × Endpoint))).snd
  exact Tests.all hl (testsInterval i.fst.fst i.fst.snd.fst i.fst.snd.snd
    i.snd.fst i.snd.snd.fst i.snd.snd.snd)

private theorem testsCovered {x y d : A → ℕ} {l : A → Intervals}
    (hx : Reads x) (hy : Reads y) (hd : Reads d) (hl : Reads l) :
    Tests fun a => covered (x a) (y a) (d a) (l a) := by
  have i := (Reads.input (X := A × (Endpoint × Endpoint))).snd
  unfold covered
  exact Tests.ex hl ((testsInterval i.fst.fst i.fst.snd.fst i.fst.snd.snd
    hy.lift hx.lift hd.lift).and (testsInterval hy.lift hx.lift hd.lift
      i.snd.fst i.snd.snd.fst i.snd.snd.snd))

end

private theorem testsCheck : Tests (fun p : Inst × Cert => check p.1 p.2) := by
  have i := (Reads.input (X := Inst × Cert)).fst
  have w := (Reads.input (X := Inst × Cert)).snd
  have t := w.snd.snd
  unfold check WellFormed
  refine Tests.and (Tests.and (Tests.all i.snd.fst ?_) (Tests.all i.snd.snd ?_))
    (Tests.and ((Reads.const 0).lt w.fst) (Tests.and (Tests.all t (Tests.all t.lift ?_))
      (Tests.and (Tests.all i.snd.fst (Tests.ex t.lift ?_))
        (Tests.all i.snd.snd (Tests.ex t.lift (Tests.ex t.lift.lift ?_))))))
  · exact (Reads.input.snd.fst.lt i.fst.lift).and (testsList Reads.input.snd.snd)
  · exact (Reads.input.snd.fst.lt i.fst.lift).and
      ((Reads.input.snd.snd.fst.lt i.fst.lift).and (testsList Reads.input.snd.snd.snd))
  · exact (Reads.input.fst.snd.fst.eq Reads.input.snd.fst).imp
      (Reads.input.fst.snd.snd.eq Reads.input.snd.snd)
  · exact (Reads.input.snd.fst.eq Reads.input.fst.snd.fst).and
      (testsCovered w.snd.fst.lift.lift Reads.input.snd.snd w.fst.lift.lift Reads.input.fst.snd.snd)
  · exact (Reads.input.fst.snd.fst.eq Reads.input.fst.fst.snd.fst).and
      ((Reads.input.snd.fst.eq Reads.input.fst.fst.snd.snd.fst).and
        (testsCovered Reads.input.fst.snd.snd Reads.input.snd.snd w.fst.lift.lift.lift
          Reads.input.fst.fst.snd.snd.snd))

/-! ### Clearing denominators -/

-- Count enough bits to bound each of the three fields and a nonzero denominator.
private def width (e : Endpoint) := max 1 (max e.1.size (max e.2.1.size e.2.2.size))

private theorem width_le {s : List Bool} {e : Endpoint} (h : bitDecode s = some e) :
    width e ≤ s.length := by
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  obtain ⟨m, d, rfl, hm, hd⟩ := decoded_pair_parts hr
  have h₁ := size_decodeNat_le p
  have h₂ := size_decodeNat_le m
  have h₃ := size_decodeNat_le d
  rw [show decodeNat p = e.1 from Option.some.inj hp] at h₁
  rw [show decodeNat m = e.2.1 from Option.some.inj hm] at h₂
  rw [show decodeNat d = e.2.2 from Option.some.inj hd] at h₃
  simp only [width, List.length_append, length_delimit]
  omega

private def ends (l : Intervals) := l.flatMap fun I => [I.1, I.2]

private def endpoints (i : Inst) :=
  i.2.1.flatMap (fun c => ends c.2) ++ i.2.2.flatMap (fun c => ends c.2.2)

private theorem ends_le {s : List Bool} {l : Intervals} (h : bitDecode s = some l) :
    ((ends l).map width).sum ≤ s.length := by
  have hh := sum_le_of_decode (fun I : Endpoint × Endpoint => width I.1 + width I.2)
    (fun s I hs => by
      obtain ⟨p, q, rfl, hp, hq⟩ := decoded_pair_parts hs
      have := width_le hp
      have := width_le hq
      simp only [List.length_append, length_delimit]
      omega) h
  simpa [ends, List.flatMap_def, List.map_flatten, List.sum_flatten, Function.comp_def] using hh

private theorem total_width {s : List Bool} {i : Inst} (h : bitDecode s = some i) :
    ((endpoints i).map width).sum ≤ s.length := by
  obtain ⟨a, r, rfl, _, hr⟩ := decoded_pair_parts h
  obtain ⟨u, b, rfl, hu, hb⟩ := decoded_pair_parts hr
  have h₁ := sum_le_of_decode (fun c : ℕ × Intervals => ((ends c.2).map width).sum)
    (fun s _ h => (ends_le (decode_pair_fields h).2).trans (length_afterFrame_le s)) hu
  have h₂ := sum_le_of_decode (fun c : ℕ × ℕ × Intervals => ((ends c.2.2).map width).sum)
    (fun s _ h => (ends_le (decode_pair_fields (decode_pair_fields h).2).2).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le s))) hb
  simp only [endpoints, List.map_append, List.sum_append, List.flatMap_def, List.map_flatten,
    List.sum_flatten, List.map_map, Function.comp_def, List.length_append, length_delimit]
  exact (Nat.add_le_add h₁ h₂).trans (by omega)

private theorem scale_exists (es : List Endpoint) :
    ∃ d : ℕ, 0 < d ∧ d < 2 ^ ((es.map width).sum + 1) ∧
      ∀ e ∈ es, 0 < e.2.2 → e.2.2 ∣ d := by
  induction es with
  | nil => exact ⟨1, by simp⟩
  | cons e es ih =>
    obtain ⟨d, hd, hsize, hdiv⟩ := ih
    have hf : max 1 e.2.2 < 2 ^ width e := Nat.size_le.mp (by
      rcases max_choice 1 e.2.2 with h | h <;> rw [h] <;> simp only [Nat.size_one, width] <;> omega)
    refine ⟨max 1 e.2.2 * d, by positivity, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, add_assoc, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hf hsize
    · intro f h hpos
      rcases List.mem_cons.mp h with rfl | hm
      · rw [max_eq_right hpos]; exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (hdiv f hm hpos) _

-- Integer bounds for the scaled endpoint, including negative endpoints.
private theorem scaled {e : Endpoint} {d N : ℕ} (hp : 0 < e.2.2) (hd : e.2.2 ∣ d)
    (hw : width e ≤ N) :
    ∃ z : ℤ, (e.val : ℝ) * d = z ∧ -(↑(2 ^ N * d : ℕ) : ℤ) ≤ z ∧ z ≤ ↑(2 ^ N * d : ℕ) := by
  obtain ⟨k, rfl⟩ := hd
  have h₁ : e.1 ≤ 2 ^ N := (Nat.size_le.mp (show e.1.size ≤ N by unfold width at hw; omega)).le
  have h₂ : e.2.1 ≤ 2 ^ N := (Nat.size_le.mp (show e.2.1.size ≤ N by unfold width at hw; omega)).le
  have hk := Nat.le_mul_of_pos_left k hp
  have h₃ := Nat.mul_le_mul h₁ hk
  have h₄ := Nat.mul_le_mul h₂ hk
  refine ⟨((e.1 * k : ℕ) : ℤ) - ↑(e.2.1 * k), ?_, by omega, by omega⟩
  rw [cast_val]
  push_cast
  field_simp

/-! ### Compressing the scaled assignment -/

-- Give every occupied point a window of M consecutive integers. Rank in the union of
-- these windows preserves all differences of magnitude at most M between occupied points.
private def windows (t : Finset ℤ) (M : ℕ) := t.biUnion fun a => Finset.Ico a (a + M)

private def coord (s : Finset ℤ) (a : ℤ) := (s.filter (· < a)).card

private theorem coord_le (t : Finset ℤ) (M : ℕ) (a : ℤ) :
    coord (windows t M) a ≤ t.card * M := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
  simp [Int.card_Ico]

private theorem coord_sub_of_le {t : Finset ℤ} {M : ℕ} {a b : ℤ}
    (ha : a ∈ t) (hab : a ≤ b) (hb : b - a ≤ M) :
    (coord (windows t M) b : ℤ) - coord (windows t M) a = b - a := by
  let s := windows t M
  have hs : s.filter (· < a) ⊆ s.filter (· < b) :=
    fun _ h => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.trans_le hab⟩
  have he : s.filter (· < b) \ s.filter (· < a) = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h, hx⟩, hn⟩
      exact ⟨le_of_not_gt fun h' => hn ⟨h, h'⟩, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨⟨Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_Ico.mpr ⟨h, by omega⟩⟩, hx⟩,
        fun h' => h.not_gt h'.2⟩
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [he, Int.card_Ico] at hc
  change ((s.filter (· < b)).card : ℤ) - (s.filter (· < a)).card = _
  omega

private theorem coord_sub {t : Finset ℤ} {M : ℕ} {a b : ℤ} (ha : a ∈ t) (hb : b ∈ t)
    (h₁ : -(M : ℤ) ≤ b - a) (h₂ : b - a ≤ M) :
    (coord (windows t M) b : ℤ) - coord (windows t M) a = b - a := by
  rcases le_total a b with h | h
  · exact coord_sub_of_le ha h h₂
  · have := coord_sub_of_le (M := M) hb h (by omega)
    omega

private theorem rounded {x y : ℝ} {a b : ℤ}
    (ha : (a : ℝ) ≤ y - x) (hb : y - x ≤ (b : ℝ)) :
    a ≤ ⌊y⌋ - ⌊x⌋ ∧ ⌊y⌋ - ⌊x⌋ ≤ b := by
  have h₁ := Int.floor_mono (show x + a ≤ y by linarith)
  have h₂ := Int.floor_mono (show y ≤ x + b by linarith)
  rw [Int.floor_add_intCast] at h₁ h₂
  omega

private theorem compress {x y : ℝ} {l : Intervals} {d N : ℕ} {t : Finset ℤ}
    (hd : 0 < d) (hx : ⌊x * d⌋ ∈ t) (hy : ⌊y * d⌋ ∈ t)
    (hl : ∀ I ∈ l, IntervalOK I)
    (hs : ∀ e ∈ ends l, 0 < e.2.2 → e.2.2 ∣ d ∧ width e ≤ N) (h : InSome (y - x) l) :
    covered (coord (windows t (2 ^ N * d)) ⌊x * d⌋)
      (coord (windows t (2 ^ N * d)) ⌊y * d⌋) d l := by
  apply (covered_iff hd hl).mpr
  obtain ⟨I, hI, ha, hb⟩ := h
  obtain ⟨hp, hq, -⟩ := hl I hI
  obtain ⟨da, wa⟩ := hs I.1 (List.mem_flatMap.mpr ⟨I, hI, by simp⟩) hp
  obtain ⟨db, wb⟩ := hs I.2 (List.mem_flatMap.mpr ⟨I, hI, by simp⟩) hq
  obtain ⟨a, ea, la, -⟩ := scaled hp da wa
  obtain ⟨b, eb, -, ub⟩ := scaled hq db wb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha' := mul_le_mul_of_nonneg_right ha hd'.le
  have hb' := mul_le_mul_of_nonneg_right hb hd'.le
  rw [ea, sub_mul] at ha'
  rw [eb, sub_mul] at hb'
  obtain ⟨h₁, h₂⟩ := rounded ha' hb'
  have he := coord_sub hx hy (la.trans h₁) (h₂.trans ub)
  refine ⟨I, hI, (le_div_iff₀ hd').mpr ?_, (div_le_iff₀ hd').mpr ?_⟩
  · rw [ea]; exact_mod_cast h₁.trans_eq he.symm
  · rw [eb]; exact_mod_cast he.trans_le h₂

/-! ### Short certificates -/

private def keys (i : Inst) :=
  i.2.1.map Prod.fst ++ i.2.2.map Prod.fst ++ i.2.2.map (fun c => c.2.1)

private theorem keys_length {s : List Bool} {i : Inst} (h : bitDecode s = some i) :
    (keys i).length ≤ 3 * s.length := by
  have hu : i.2.1.length ≤ s.length := decoded_middle_list_length_le h
  have hb : i.2.2.length ≤ s.length :=
    (decoded_snd_list_length_le (decode_pair_fields h).2).trans (length_afterFrame_le s)
  simp only [keys, List.length_append, List.length_map]
  exact (Nat.add_le_add (Nat.add_le_add hu hb) hb).trans (by omega)

private theorem key_size {s : List Bool} {i : Inst} (h : bitDecode s = some i)
    (hw : WellFormed i) {j : ℕ} (hj : j ∈ keys i) : j.size ≤ s.length + 1 := by
  have hj' : j < i.1 := by
    simp only [keys, List.mem_append, List.mem_map] at hj
    rcases hj with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · exact (hw.1 _ hc).1
    · exact (hw.2 _ hc).1
    · exact (hw.2 _ hc).2.1
  have hn : decodeNat (firstFrame s) = i.1 := Option.some.inj (decode_pair_fields h).1
  apply (Nat.size_le_size hj'.le).trans
  rw [← hn]
  exact (size_decodeNat_le _).trans (by have := length_frames s; omega)

private theorem coord_size {t : Finset ℤ} {N d : ℕ} (ht : t.card ≤ 3 * N + 1)
    (hd : d < 2 ^ (N + 1)) (a : ℤ) : (coord (windows t (2 ^ N * d)) a).size ≤ 5 * N + 2 := by
  rw [Nat.size_le, show 5 * N + 2 = 3 * N + 1 + (N + (N + 1)) by omega,
    pow_add, pow_add _ N (N + 1)]
  exact (coord_le _ _ _).trans_lt (Nat.mul_lt_mul_of_lt_of_lt (ht.trans_lt Nat.lt_two_pow_self)
    (Nat.mul_lt_mul_of_pos_left hd (by positivity)))

private theorem cert_length {s : List Bool} {i : Inst} (h : bitDecode s = some i)
    (hw : WellFormed i) {d o : ℕ} (hd : d < 2 ^ (s.length + 1)) (ho : o.size ≤ 5 * s.length + 2)
    (f : ℕ → ℕ) (hf : ∀ j, (f j).size ≤ 5 * s.length + 2) :
    (bitEncode (d, o, (keys i).map fun j => (j, f j))).length ≤ 50 * (s.length + 1) ^ 2 := by
  let rows := (keys i).map fun j => (j, f j)
  have hl : rows.length ≤ 3 * s.length := by simpa [rows] using keys_length h
  have hh := length_encode_list_le rows (7 * s.length + 5) (by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := key_size h hw hj
    have := hf j
    dsimp only
    omega)
  have hr := hh.trans (Nat.mul_le_mul_right _ hl)
  change (delimit (bitEncode d) ++ (delimit (bitEncode o) ++ bitEncode rows)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith only [hr, ho, Nat.size_le.mpr hd, Nat.zero_le s.length]

private theorem complete {s : List Bool} {i : Inst} (h : bitDecode s = some i)
    (hw : WellFormed i) (hf : TemporalConstraintSatisfactionFeasible i) :
    ∃ w : Cert, check i w ∧ (bitEncode w).length ≤ 50 * (s.length + 1) ^ 2 := by
  obtain ⟨X, hu, hb⟩ := hf
  obtain ⟨d, hd, hd', hdiv⟩ := scale_exists (endpoints i)
  have he := total_width h
  have hsize := hd'.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ he))
  have hs (e) (hm : e ∈ endpoints i) (hp : 0 < e.2.2) :
      e.2.2 ∣ d ∧ width e ≤ s.length :=
    ⟨hdiv e hm hp, (List.le_sum_of_mem (List.mem_map_of_mem (f := width) hm)).trans he⟩
  let z (j : ℕ) := ⌊X j * d⌋
  let t := insert (0 : ℤ) ((keys i).toFinset.image z)
  let g := coord (windows t (2 ^ s.length * d))
  let f (j : ℕ) := g (z j)
  have ht : t.card ≤ 3 * s.length + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans ((List.toFinset_card_le _).trans (keys_length h))) _)
  have hz (j) (hj : j ∈ keys i) : z j ∈ t :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (List.mem_toFinset.mpr hj))
  let rows := (keys i).map fun j => (j, f j)
  have hr (j) (hj : j ∈ keys i) : (j, f j) ∈ rows := List.mem_map_of_mem hj
  refine ⟨(d, g 0, rows), ⟨hw, hd, ?_, ?_, ?_⟩,
    cert_length h hw hsize (coord_size ht hsize _) f (fun _ => coord_size ht hsize _)⟩
  · intro p hp q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    exact congrArg f
  · intro c hc
    have hj : c.1 ∈ keys i := List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem hc))
    refine ⟨_, hr _ hj, rfl, ?_⟩
    have h₀ : ⌊(0 : ℝ) * d⌋ ∈ t := by simp [t]
    have hc' := compress (N := s.length) hd h₀ (hz _ hj) (hw.1 c hc).2
      (fun e he => hs e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, he⟩)))
      (by simpa using hu c hc)
    simpa [f, g, z] using hc'
  · intro c hc
    have hj : c.1 ∈ keys i := List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem hc))
    have hk : c.2.1 ∈ keys i := List.mem_append_right _ (List.mem_map_of_mem hc)
    refine ⟨_, hr _ hj, _, hr _ hk, rfl, rfl, ?_⟩
    exact compress hd (hz _ hj) (hz _ hk) (hw.2 c hc).2.2
      (fun e he => hs e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, he⟩))) (hb c hc)

/-! ### Verification on bitstrings -/

private instance instDecidableCheck (i : Inst) (w : Cert) : Decidable (check i w) := by
  unfold check WellFormed covered IntervalOK
  infer_instance

private def verify (p : List Bool × List Bool) : Bool :=
  match bitDecode (α := Inst) p.1, bitDecode (α := Cert) p.2 with
  | some i, some w => decide (check i w)
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨r, pr, hr⟩ := testsCheck
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have he := polyDecodable_prod hn hp
  have hl := polyDecodable_list (polyDecodable_prod he he)
  have hu := polyDecodable_prod hn hl
  have hi := polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hu)
    (polyDecodable_list (polyDecodable_prod hn hu)))
  have hc := polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hp))
  have h₀ : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp h₀
  have y := polyAfterFrame.comp h₀
  have hv := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ x) (hc _ y))
    ((polyPack x y).comp pr)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hv ?_
  rintro ⟨s, t⟩
  have e : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]
  cases hs : bitDecode (α := Inst) s <;> cases ht : bitDecode (α := Cert) t <;>
    simp only [Option.isSome_some, Option.isSome_none, Bool.true_and, Bool.false_and]
  exact Bool.eq_iff_iff.mpr ((hr _ _ (decodePack hs ht)).trans decide_eq_true_iff.symm)

/-- **TEMPORAL CONSTRAINT SATISFACTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem temporalConstraintSatisfaction_mem_NP :
    temporalConstraintSatisfactionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [temporalConstraintSatisfactionDec, hx, verify]
  | some i =>
    simp only [temporalConstraintSatisfactionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode w, by simpa using hl, by simp [verify, hx, hc]⟩
    · rintro ⟨y, -, hy⟩
      cases h : bitDecode (α := Cert) y with
      | none => simp [verify, hx, h] at hy
      | some w => exact sound (w := w) (by simpa [verify, hx, h] using hy)

end MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction
