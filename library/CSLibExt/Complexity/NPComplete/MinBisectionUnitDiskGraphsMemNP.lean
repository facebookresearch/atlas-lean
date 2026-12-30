/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MINIMUM BISECTION on unit disk graphs belongs to NP

The certificate lists just the smaller side of the bisection. The input contains a center for
each vertex, so this list is short even for an edgeless graph. The verifier checks all pairs
of centers by binary arithmetic and counts the crossing edges by filtering the edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PlanarKMeans (RatCode point)
open MaxCutUnitDiskGraphs (MaxCutUnitDiskGraphsInstance toMaxCut WellFormed)
open MinBisection (MinBisectionFeasible)
open MultipleDepotVehicleScheduling (Calc Test decodePair)
open DominatingSetGirthNineHX85K14Free (Link Reads testSimple)

private abbrev Center := RatCode × RatCode
private abbrev Edge := ℕ × ℕ
private abbrev Input := MaxCutUnitDiskGraphsInstance × List ℕ

/-! ### Comparing centers without rounding -/

-- Keep the positive and negative terms separate when squaring a difference.
private def sqDiff (a b : RatCode) : RatCode :=
  let u := a.1.1 * b.2 + b.1.2 * a.2
  let v := a.1.2 * b.2 + b.1.1 * a.2
  ((u * u + v * v, 2 * u * v), (a.2 * b.2) ^ 2)

private def sqDist (p q : Center) : RatCode :=
  let x := sqDiff p.1 q.1
  let y := sqDiff p.2 q.2
  ((x.1.1 * y.2 + y.1.1 * x.2, x.1.2 * y.2 + y.1.2 * x.2), x.2 * y.2)

private theorem sqDiff_val {a b : RatCode} (ha : 0 < a.2) (hb : 0 < b.2) :
    ((sqDiff a b).val : ℝ) = ((a.val : ℝ) - b.val) ^ 2 := by
  simp only [sqDiff, RatCode.val]
  push_cast
  field_simp
  ring

private def Positive (p : Center) : Prop := 0 < p.1.2 ∧ 0 < p.2.2

private theorem sqDist_val {p q : Center} (hp : Positive p) (hq : Positive q) :
    0 < (sqDist p q).2 ∧ ((sqDist p q).val : ℝ) = dist (point p) (point q) ^ 2 := by
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨hq₁, hq₂⟩ := hq
  have hx : 0 < (sqDiff p.1 q.1).2 := by unfold sqDiff; positivity
  have hy : 0 < (sqDiff p.2 q.2).2 := by unfold sqDiff; positivity
  refine ⟨Nat.mul_pos hx hy, ?_⟩
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  rw [← sqDiff_val hp₁ hq₁, ← sqDiff_val hp₂ hq₂]
  simp only [sqDist, RatCode.val]
  push_cast
  field_simp
  ring

-- For distinct indices require a positive squared distance, and an edge exactly up to distance 1.
private def PairOK (E : List Edge) (a b : ℕ) (p q : Center) : Prop :=
  let d := sqDist p q
  a ≠ b → d.1.2 < d.1.1 ∧ (Link E a b ↔ d.1.1 ≤ d.1.2 + d.2)

private theorem pairOK_iff {E : List Edge} {a b : ℕ} {p q : Center}
    (hp : Positive p) (hq : Positive q) :
    PairOK E a b p q ↔ (a ≠ b → (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) ∧
      (Link E a b ↔ dist (point p) (point q) ≤ 1)) := by
  obtain ⟨hd, he⟩ := sqDist_val hp hq
  have hd' : (0 : ℝ) < (sqDist p q).2 := by exact_mod_cast hd
  have hn : (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) ↔ point p ≠ point q := by simp [point]
  rw [hn, ← dist_ne_zero (x := point p), ← sq_pos_iff, ← sq_le_one_iff₀ dist_nonneg, ← he]
  simp only [PairOK, RatCode.val]
  push_cast
  rw [lt_div_iff₀ hd', div_le_one hd', zero_mul, sub_pos, sub_le_iff_le_add',
    Nat.cast_lt, ← Nat.cast_add, Nat.cast_le]

private def Geometry (P : List Center) (E : List Edge) : Prop :=
  ∀ a < P.length, ∀ b < P.length, PairOK E a b (P.getD a default) (P.getD b default)

private theorem geometry_iff {P : List Center} {E : List Edge} (hp : ∀ p ∈ P, Positive p) :
    Geometry P E ↔ (P.map fun p => (p.1.val, p.2.val)).Nodup ∧
      Cslib.Complexity.Karp.edgeGraph P.length E = UnitDiskDominatingSet.unitDiskGraph P := by
  have pair {a b : ℕ} (ha : a < P.length) (hb : b < P.length) :
      PairOK E a b (P.getD a default) (P.getD b default) ↔ (a ≠ b →
        (P[a].1.val, P[a].2.val) ≠ (P[b].1.val, P[b].2.val) ∧
        (Link E a b ↔ dist (point P[a]) (point P[b]) ≤ 1)) := by
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact pairOK_iff (hp _ (List.getElem_mem ha)) (hp _ (List.getElem_mem hb))
  have graph : Cslib.Complexity.Karp.edgeGraph P.length E = UnitDiskDominatingSet.unitDiskGraph P ↔
      ∀ (a : ℕ) (ha : a < P.length) (b : ℕ) (hb : b < P.length), a ≠ b →
        (Link E a b ↔ dist (point P[a]) (point P[b]) ≤ 1) := by
    simp only [SimpleGraph.ext_iff, funext_iff, Fin.forall_iff, eq_iff_iff,
      Cslib.Complexity.Karp.edgeGraph, UnitDiskDominatingSet.unitDiskGraph, SimpleGraph.fromRel_adj,
      Fin.getElem_fin, ne_eq, Fin.mk.injEq, Link]
    refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun b =>
      forall_congr' fun hb => ?_
    rw [dist_comm (point P[b]) (point P[a]), or_self]
    tauto
  rw [graph, List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
  constructor
  · intro h
    exact ⟨fun a b ha hb hab => ((pair ha hb).mp (h a ha b hb) hab.ne).1,
      fun a ha b hb hab => ((pair ha hb).mp (h a ha b hb) hab).2⟩
  · rintro ⟨hn, hg⟩ a ha b hb
    apply (pair ha hb).mpr
    intro hab
    refine ⟨?_, hg a ha b hb hab⟩
    rcases hab.lt_or_gt with h | h
    · exact hn a b ha hb h
    · exact (hn b a hb ha h).symm

/-! ### From a list of vertices to a bisection -/

private def crosses (S : List ℕ) (e : Edge) : Bool :=
  decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

private def Valid (i : MaxCutUnitDiskGraphsInstance) (S : List ℕ) : Prop :=
  WellFormed i ∧ S.Nodup ∧ (∀ v ∈ S, v < i.1.length) ∧ S.length = i.1.length / 2 ∧
    (i.2.1.filter (crosses S)).length ≤ i.2.2

/-- For a list of vertices `S`, at most `K` entries of the edge list have exactly one endpoint
in `S` if and only if no sublist of `K + 1` entries consists entirely of such edges. -/
public theorem cut_iff (S : List ℕ) (E : List (ℕ × ℕ)) (K : ℕ) :
    (E.filter fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).length ≤ K ↔
      ¬ ∃ cut : List (ℕ × ℕ), cut.Sublist E ∧ cut.length = K + 1 ∧
        ∀ e ∈ cut, (e.1 ∈ S.toFinset ∧ e.2 ∉ S.toFinset) ∨
          (e.1 ∉ S.toFinset ∧ e.2 ∈ S.toFinset) := by
  change (E.filter (crosses S)).length ≤ K ↔ _
  have h (e : Edge) : crosses S e = true ↔ (e.1 ∈ S.toFinset ∧ e.2 ∉ S.toFinset) ∨
      (e.1 ∉ S.toFinset ∧ e.2 ∈ S.toFinset) := by simp [crosses]
  constructor
  · rintro hk ⟨cut, hs, hl, hc⟩
    have he := List.filter_eq_self.mpr (fun e he => (h e).mpr (hc e he))
    have := (hs.filter (crosses S)).length_le
    rw [he, hl] at this
    omega
  · intro hc
    by_contra! hk
    refine hc ⟨(E.filter (crosses S)).take (K + 1),
      (List.take_sublist _ _).trans List.filter_sublist, by rw [List.length_take, min_eq_left hk],
      fun e he => (h e).mp (List.mem_filter.mp (List.mem_of_mem_take he)).2⟩

/-! ### Polynomial-time tests on decoded inputs -/

-- Both verifier APIs test predicates on every successful decoding, not just canonical inputs.
open DominatingSetGirthNineHX85K14Free.Test (neg either)

section

variable {A : Type} [BitstringEncoding A]

-- Use the binary arithmetic operations directly; `MultipleDepotVehicleScheduling.Calc.add`
-- is private to its verifier.
private theorem calcAdd {f g : A → ℕ} (hf : Calc f) (hg : Calc g) : Calc fun a => f a + g a := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, k⟩ := hg
  refine ⟨_, polyEncodeAdd hp hq, fun hx => ?_⟩
  rw [Option.some.inj (h hx), Option.some.inj (k hx)]
  exact bitDecode_bitEncode _

private theorem calcMul {f g : A → ℕ} (hf : Calc f) (hg : Calc g) : Calc fun a => f a * g a := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, k⟩ := hg
  refine ⟨_, polyEncodeMul hp hq, fun hx => ?_⟩
  rw [Option.some.inj (h hx), Option.some.inj (k hx)]
  exact bitDecode_bitEncode _

private theorem calcSqDiff {f g : A → RatCode} (hf : Calc f) (hg : Calc g) :
    Calc fun a => sqDiff (f a) (g a) := by
  have u := calcAdd (calcMul hf.fst.fst hg.snd) (calcMul hg.fst.snd hf.snd)
  have v := calcAdd (calcMul hf.fst.snd hg.snd) (calcMul hg.fst.fst hf.snd)
  have w := calcMul hf.snd hg.snd
  simp only [sqDiff, sq]
  exact ((calcAdd (calcMul u u) (calcMul v v)).pair (calcMul (calcMul (Calc.const 2) u) v)).pair
    (calcMul w w)

private theorem calcSqDist {f g : A → Center} (hf : Calc f) (hg : Calc g) :
    Calc fun a => sqDist (f a) (g a) := by
  have x := calcSqDiff hf.fst hg.fst
  have y := calcSqDiff hf.snd hg.snd
  exact ((calcAdd (calcMul x.fst.fst y.snd) (calcMul y.fst.fst x.snd)).pair
    (calcAdd (calcMul x.fst.snd y.snd) (calcMul y.fst.snd x.snd))).pair (calcMul x.snd y.snd)

private theorem testMem {v : A → ℕ} {S : A → List ℕ} (hv : Calc v) (hs : Calc S) :
    Test fun a => v a ∈ S a := by
  have q := Calc.ident (A := A × ℕ)
  have h : Test fun a => ∃ b ∈ S a, b = v a :=
    Reads.someEntry hs (R := fun a b => b = v a) (q.snd.eq (q.fst.comp hv))
  simpa using h

end

private theorem testGeometry : Test fun q : Input => Geometry q.1.1 q.1.2.1 := by
  have q := Calc.ident (A := Input)
  have r := Calc.ident (A := Input × ℕ)
  have t := Calc.ident (A := (Input × ℕ) × ℕ)
  have p := t.fst.fst.fst.fst
  have a := t.fst.snd
  have b := t.snd
  have d := calcSqDist (p.getD a default) (p.getD b default)
  have edge : Test fun z : (Input × ℕ) × ℕ => Link z.1.1.1.2.1 z.1.2 z.2 :=
    Reads.link t.fst.fst.fst.snd.fst a b
  have near := neg ((calcAdd d.fst.snd d.snd).lt d.fst.fst)
  have same := either (edge.and near) (Test.and (neg edge) (neg near))
  unfold Geometry
  refine q.fst.fst.forIndices (r.fst.fst.fst.forIndices ?_)
  refine Test.congr (either (a.eq b) ((d.fst.snd.lt d.fst.fst).and same)) fun z => ?_
  simp only [PairOK, not_lt]
  tauto

private theorem calcCut : Calc fun q : Input => q.1.2.1.filter (crosses q.2) := by
  have q := Calc.ident (A := Input × Edge)
  have u := testMem q.snd.fst q.fst.snd
  have v := testMem q.snd.snd q.fst.snd
  have h : Test fun z : Input × Edge => crosses z.1.2 z.2 = true :=
    Test.congr (either (u.and (neg v)) (Test.and (neg u) v)) fun _ => by simp [crosses]
  have hf := (Calc.ident (A := Input)).fst.snd.fst.flatMap
    (g := fun z e => if crosses z.2 e then [e] else []) (h.branch q.snd.single (Calc.const []))
  have he (S : List ℕ) (E : List Edge) :
      (E.flatMap fun e => if crosses S e then [e] else []) = E.filter (crosses S) := by
    induction E with
    | nil => rfl
    | cons e E ih => cases h : crosses S e <;> simp [h, ih]
  simpa only [he] using hf

private theorem testValid : Test fun q : Input => Valid q.1 q.2 := by
  have q := Calc.ident (A := Input)
  have p := (Calc.ident (A := Input × Center)).snd
  have v := Calc.ident (A := Input × ℕ)
  have n := q.fst.fst.length
  have k := q.fst.snd.snd
  have pos : Test fun z : Input => ∀ p ∈ z.1.1, Positive p :=
    q.fst.fst.all (((Calc.const 0).lt p.fst.snd).and ((Calc.const 0).lt p.snd.snd))
  have simple : Test fun z : Input => MaxCut.WellFormed (toMaxCut z.1) :=
    testSimple n q.fst.snd.fst
  have wf : Test fun z : Input => WellFormed z.1 := by
    refine (pos.and (simple.and (testGeometry.and ((Calc.const 0).lt k)))).congr fun z => ?_
    refine and_congr_right fun hp => ?_
    rw [geometry_iff hp]
    tauto
  have nd : Test fun z : Input => z.2.Nodup := by
    obtain ⟨_, hr, hs⟩ := q.snd
    exact ⟨_, BanksWinner.polyNodupRaw true hr, fun hx => by
      rw [BanksWinner.nodupRaw_nat (hs hx), decide_eq_true_eq]⟩
  have twice := calcAdd q.snd.length q.snd.length
  have half : Test fun z : Input => z.2.length = z.1.1.length / 2 :=
    Test.congr (either (n.eq twice) (n.eq (calcAdd twice (Calc.const 1)))) fun _ => by omega
  exact wf.and (nd.and ((q.snd.all (v.snd.lt v.fst.fst.fst.length)).and (half.and
    (Test.congr (neg (k.lt calcCut.length)) fun _ => not_lt))))

/-- **MINIMUM BISECTION on unit disk graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minBisectionUnitDiskGraphs_mem_NP :
    minBisectionUnitDiskGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨r, hr, h⟩ := testValid
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have rat := polyDecodable_prod pair polyDecodable_nat
  have hi : PolyDecodable MaxCutUnitDiskGraphsInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod rat rat))
      (polyDecodable_prod (polyDecodable_list pair) polyDecodable_nat)
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ MinBisectionFeasible (toMaxCut i)) ?_
    (check := fun i S => decide (Valid i S)) (R := fun x w => r (delimit x ++ w)) ?_
    hi (polyDecodable_list polyDecodable_nat) (fun hx hw => (polyPack hx hw).comp hr)
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_ ?_
  · intro x
    cases hx : bitDecode (α := MaxCutUnitDiskGraphsInstance) x <;>
      simp [minBisectionUnitDiskGraphsDec, hx]
  · intro x w i S hx hw
    exact Bool.eq_iff_iff.mpr ((h (decodePair hx hw)).trans decide_eq_true_iff.symm)
  · intro i S hs
    obtain ⟨hw, hn, hb, hl, hc⟩ := of_decide_eq_true hs
    exact ⟨hw, S.toFinset, fun v hv => hb v (List.mem_toFinset.mp hv),
      (List.toFinset_card_of_nodup hn).trans hl, (cut_iff S _ _).mp hc⟩
  · rintro x i hx ⟨hw, S, hb, hl, hc⟩
    change S.card = i.1.length / 2 at hl
    refine ⟨S.toList, decide_eq_true ?_, ?_⟩
    · refine ⟨hw, S.nodup_toList, fun v hv => hb v (Finset.mem_toList.mp hv),
        S.length_toList.trans hl, (cut_iff _ _ _).mpr ?_⟩
      rwa [Finset.toList_toFinset]
    · have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      apply bounded_nat_list_encode_length_le
      · rw [Finset.length_toList, hl]
        omega
      · exact fun v hv => (hb v (Finset.mem_toList.mp hv)).trans_le hn

end MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs
