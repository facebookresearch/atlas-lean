/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGapDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Analysis.Convex.RationalLPOptimality
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Path-constrained network flow without an integrality gap

The certificate consists of integral amounts for the listed paths and scaled dual prices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGap

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity PolynomialEncoding FrameLoop PolyRaw
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open PathConstrainedNetworkFlow (capacity pathFlow arcs)
open scoped Matrix

private abbrev Input := PathConstrainedFlowIntegralityGapInstance
private abbrev Edge := ℕ × ℕ
private abbrev Bits := List Bool
private abbrev paths (i : Input) := i.2.2.2.2
private abbrev source (i : Input) := i.2.2.1
private abbrev sink (i : Input) := i.2.2.2.1
private abbrev steps (p : List ℕ) := p.zip p.tail

/-! ### Sparse flow conditions -/

private theorem zip_eq (p : List ℕ) : steps p = p.dropLast.zip p.tail := by
  apply List.ext_getElem
  · simp [steps]
  · intro j hj hk
    simp [steps, List.getElem_zip, List.getElem_dropLast]

private theorem chain_iff (p : List ℕ) (E : List Edge) :
    (p.IsChain fun u v => (u, v) ∈ E) ↔ ∀ a ∈ steps p, a ∈ E := by
  rw [List.isChain_iff_forall₂, List.forall₂_iff_zip, zip_eq]
  simp [Prod.forall]

private theorem path_iff (p : List ℕ) (E : List Edge) :
    (∃ a b, DirectedTwoDisjointConnectingPaths.IsDirectedPath E a b p) ↔
      0 < p.length ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ E := by
  simp only [DirectedTwoDisjointConnectingPaths.IsDirectedPath, chain_iff]
  cases p with
  | nil => simp
  | cons a p =>
    have h := List.getLast?_eq_some_getLast (l := a :: p) (by simp)
    simp [h]

private theorem path_props {i : Input} (hi : WellFormed i) {j : ℕ} (hj : j < (paths i).length) :
    let p := (paths i).getD j []
    (∀ v ∈ p, v < i.1) ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ arcs (toParent i) := by
  have hp := hi.2.2.2.2.2.1 _ (List.getElem_mem hj)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact ⟨hp.1, ((path_iff _ _).mp hp.2).2⟩

private def total (i : Input) (g : ℕ → ℚ) (f : List ℕ → List ℕ) (v : ℕ) :=
  ∑ j ∈ Finset.range (paths i).length, if v ∈ f ((paths i).getD j []) then g j else 0

private abbrev incoming (i : Input) (g : ℕ → ℚ) := total i g List.tail
private abbrev outgoing (i : Input) (g : ℕ → ℚ) := total i g List.dropLast

private theorem step_sum {n : ℕ} {E : List Edge} (k : Edge → ℕ) (l : Edge → ℕ)
    (pair : ℕ → ℕ → Edge) (hk : ∀ e ∈ E, k e < n)
    (hl : (E.map l).Nodup) (hp : ∀ a b, k (pair a b) = a ∧ l (pair a b) = b)
    (he : ∀ e, pair (k e) (l e) = e) (v : ℕ) (w : ℚ) :
    (∑ u : Fin n, if pair u v ∈ E then w else 0) = if v ∈ E.map l then w else 0 := by
  split_ifs with hv
  · obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hv
    let t : Fin n := ⟨k e, hk e hm⟩
    rw [Finset.sum_eq_single t]
    · exact ite_eq_left (by simpa only [t, he] using hm)
    · intro u _ hu
      refine ite_eq_right fun h => hu (Fin.ext ?_)
      have eq := List.inj_on_of_nodup_map hl h hm (hp u (l e)).2
      exact (hp u (l e)).1.symm.trans (congrArg k eq)
    · simp
  · exact Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hv (List.mem_map.mpr
      ⟨_, h, (hp u v).2⟩)

private theorem totals {i : Input} (hi : WellFormed i) (g : ℕ → ℚ) (v : Fin i.1) :
    (∑ u : Fin i.1, pathFlow (toParent i) g u v) = incoming i g v ∧
    (∑ u : Fin i.1, pathFlow (toParent i) g v u) = outgoing i g v := by
  unfold toParent
  simp only [pathFlow, Finset.sum_filter, incoming, outgoing, total, paths]
  constructor <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun j hj => ?_
  · obtain ⟨hb, hn, _⟩ := path_props hi (Finset.mem_range.mp hj)
    let p := (paths i).getD j []
    have h : (steps p).map Prod.snd = p.tail := List.map_snd_zip (by simp)
    conv_rhs => rw [← h]
    exact step_sum (E := steps p) Prod.fst Prod.snd Prod.mk
      (fun _ he => hb _ (List.of_mem_zip he).1) (by rw [h]; exact hn.tail)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) _ _
  · obtain ⟨hb, hn, _⟩ := path_props hi (Finset.mem_range.mp hj)
    let p := (paths i).getD j []
    have h : (steps p).map Prod.fst = p.dropLast := by
      rw [zip_eq, List.map_fst_zip (by simp)]
    conv_rhs => rw [← h]
    exact step_sum (E := steps p) Prod.snd Prod.fst (fun a b => (b, a))
      (fun _ he => hb _ (List.mem_of_mem_tail (List.of_mem_zip he).2))
      (by rw [h]; exact hn.sublist (List.dropLast_sublist _))
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) _ _

private def balanced (i : Input) (g : ℕ → ℚ) (v : ℕ) :=
  v ≠ source i → v ≠ sink i → incoming i g v = outgoing i g v

private theorem capacities {i : Input} (hi : WellFormed i) (g : ℕ → ℚ) :
    (∀ u v : Fin i.1, pathFlow (toParent i) g u v ≤ capacity (toParent i) u v) ↔
      ∀ a ∈ i.2.1, pathFlow (toParent i) g a.1 a.2.1 ≤ a.2.2 := by
  have read {a : ℕ × ℕ × ℕ} (ha : a ∈ i.2.1) : capacity (toParent i) a.1 a.2.1 = a.2.2 := by
    unfold capacity
    generalize h : List.find? _ _ = b
    cases b with
    | none => exact ((List.find?_eq_none.mp h a ha) (by simp)).elim
    | some b =>
      have eq := List.find?_some h
      simp only [decide_eq_true_eq] at eq
      have : b = a := List.inj_on_of_nodup_map hi.1.1 (List.mem_of_find?_eq_some h) ha
        (Prod.ext eq.1 eq.2)
      subst b
      rfl
  constructor
  · intro h a ha
    have hv := hi.1.2 (a.1, a.2.1) (List.mem_map_of_mem ha)
    exact (h ⟨_, hv.1⟩ ⟨_, hv.2.1⟩).trans_eq (congrArg (Nat.cast : ℕ → ℚ) (read ha))
  · intro h u v
    by_cases he : (u.val, v.val) ∈ arcs (toParent i)
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp he
      change (a.1, a.2.1) = _ at eq
      rw [← show a.1 = u.val from congrArg Prod.fst eq,
        ← show a.2.1 = v.val from congrArg Prod.snd eq, read ha]
      exact h a ha
    · have : pathFlow (toParent i) g u v = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
        exact (he ((path_props hi (Finset.mem_range.mp hj)).2.2 _ hj')).elim
      rw [this]
      exact Nat.cast_nonneg _

private theorem balances {i : Input} (hi : WellFormed i) (g : ℕ → ℚ) :
    (∀ v : Fin i.1, balanced i g v) ↔ ∀ p ∈ paths i, ∀ v ∈ p, balanced i g v := by
  constructor
  · exact fun h p hp v hv => h ⟨v, (hi.2.2.2.2.2.1 p hp).1 v hv⟩
  · intro h v
    by_cases hv : ∃ p ∈ paths i, v.val ∈ p
    · obtain ⟨p, hp, hm⟩ := hv
      exact h p hp v hm
    intro _ _
    refine Finset.sum_congr rfl fun j hj => ?_
    have hm : v.val ∉ (paths i).getD j [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Finset.mem_range.mp hj)]
      exact fun he => hv ⟨_, List.getElem_mem _, he⟩
    rw [ite_eq_right (fun he => hm (List.mem_of_mem_tail he)),
      ite_eq_right (fun he => hm (List.dropLast_subset _ he))]

private def valid (i : Input) (g : ℕ → ℚ) :=
  (∀ a ∈ i.2.1, pathFlow (toParent i) g a.1 a.2.1 ≤ a.2.2) ∧
  ∀ p ∈ paths i, ∀ v ∈ p, balanced i g v

private def value (i : Input) (g : ℕ → ℚ) := incoming i g (sink i) - outgoing i g (sink i)

private abbrev rat (g : ℕ → ℕ) (j : ℕ) : ℚ := g j

private theorem valid_iff {i : Input} (hi : WellFormed i) (q : ℕ → ℚ) (hq : ∀ j, 0 ≤ q j) :
    IsFeasibleFlow (fun u v : Fin i.1 => (capacity (toParent i) u v : ℝ)) ⟨_, hi.2.2.1⟩
      ⟨_, hi.2.2.2.1⟩ (fun u v => ((pathFlow (toParent i) q u v : ℚ) : ℝ)) ↔ valid i q := by
  have hn (u v : ℕ) : 0 ≤ pathFlow (toParent i) q u v := Finset.sum_nonneg fun _ _ => hq _
  unfold valid
  rw [← capacities hi, ← balances hi]
  simp only [IsFeasibleFlow, Rat.cast_nonneg, hn, implies_true, true_and, ← Rat.cast_sum,
    Rat.cast_inj, (totals hi _ _).1, (totals hi _ _).2, balanced, source, sink, Fin.ext_iff, ne_eq]
  exact and_congr (forall_congr' fun u => forall_congr' fun v => by norm_cast) Iff.rfl

private theorem gap_iff {i : Input} (hi : WellFormed i) :
    NoIntegralityGapFeasible i ↔ ∃ g : ℕ → ℕ, valid i (rat g) ∧
      ∀ q : ℕ → ℚ, (∀ j, 0 ≤ q j) → valid i q → value i q ≤ value i (rat g) := by
  have hc (g : ℕ → ℕ) (u v : ℕ) : ((pathFlow (toParent i) g u v : ℕ) : ℝ) =
      ((pathFlow (toParent i) (rat g) u v : ℚ) : ℝ) := by simp [pathFlow, rat]
  have ht (q : ℕ → ℚ) :
      (∑ u : Fin i.1, ((pathFlow (toParent i) q u (sink i) : ℚ) : ℝ)) -
        ∑ v : Fin i.1, ((pathFlow (toParent i) q (sink i) v : ℚ) : ℝ) = (value i q : ℝ) := by
    have h := totals hi q ⟨sink i, hi.2.2.2.1⟩
    simp only [value, ← Rat.cast_sum, Rat.cast_sub]
    rw [h.1, h.2]
  unfold sink at ht
  have hs : i.2.2.1 < i.1 := hi.2.2.1
  have ht' : i.2.2.2.1 < i.1 := hi.2.2.2.1
  simp only [NoIntegralityGapFeasible, hc, ht, Rat.cast_le]
  constructor
  · rintro ⟨_, _, g, hg, h⟩
    exact ⟨g, (valid_iff hi (rat g) (fun j => Nat.cast_nonneg (g j))).mp hg,
      fun q hq hv => h q hq ((valid_iff hi q hq).mpr hv)⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨hs, ht', g, (valid_iff hi (rat g) (fun j => Nat.cast_nonneg (g j))).mpr hg,
      fun q hq hv => h q hq ((valid_iff hi q hq).mp hv)⟩


/-! ### A sparse linear program with coefficients in {-1, 0, 1} -/

private abbrev Row := List ℕ × List ℕ × ℕ
private abbrev cols (i : Input) := List.range (paths i).length
private abbrev pathAt (i : Input) (j : ℕ) := (paths i).getD j []

private def capRow (i : Input) (a : ℕ × ℕ × ℕ) : Row :=
  ((cols i).filter fun j => decide ((a.1, a.2.1) ∈ steps (pathAt i j)), [], a.2.2)

private def netRow (i : Input) (v : ℕ) : Row :=
  ((cols i).filter fun j => decide (v ∈ (pathAt i j).tail),
   (cols i).filter fun j => decide (v ∈ (pathAt i j).dropLast), 0)

private def vertexRows (i : Input) (v : ℕ) : List Row :=
  if v = source i then [] else if v = sink i then [] else
    [netRow i v, ((netRow i v).2.1, (netRow i v).1, 0)]

private def rows (i : Input) :=
  i.2.1.map (capRow i) ++ (paths i).flatten.flatMap (vertexRows i)

private abbrev rowAt (i : Input) (k : ℕ) : Row := (rows i).getD k ([], [], 0)
private abbrev obj (i : Input) := netRow i (sink i)
private def coeff (r : Row) (j : ℕ) : ℤ :=
  (if j ∈ r.1 then 1 else 0) - (if j ∈ r.2.1 then 1 else 0)

private def linear (i : Input) (q : ℕ → ℚ) (r : Row) : ℚ :=
  ∑ j ∈ Finset.range (paths i).length, (coeff r j : ℚ) * q j

private theorem linear_cap (i : Input) (q : ℕ → ℚ) (a : ℕ × ℕ × ℕ) :
    linear i q (capRow i a) = pathFlow (toParent i) q a.1 a.2.1 := by
  unfold toParent
  rw [pathFlow, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ∈ cols i := List.mem_range.mpr (Finset.mem_range.mp hj)
  simp [coeff, capRow, h, steps, pathAt, paths, ite_mul, apply_ite (Int.cast : ℤ → ℚ)]

private theorem linear_net (i : Input) (q : ℕ → ℚ) (v : ℕ) :
    linear i q (netRow i v) = incoming i q v - outgoing i q v := by
  unfold incoming outgoing total
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ∈ cols i := List.mem_range.mpr (Finset.mem_range.mp hj)
  simp [coeff, netRow, h, pathAt, sub_mul, ite_mul, apply_ite (Int.cast : ℤ → ℚ)]

private theorem linear_vertex (i : Input) (q : ℕ → ℚ) (v : ℕ) :
    (∀ r ∈ vertexRows i v, linear i q r ≤ r.2.2) ↔ balanced i q v := by
  unfold vertexRows balanced
  split_ifs with hs ht
  · simp [hs]
  · simp [ht]
  have he : linear i q ((netRow i v).2.1, (netRow i v).1, 0) = -linear i q (netRow i v) := by
    unfold linear
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff, Int.cast_sub, ← neg_mul, neg_sub]
  have hz : (netRow i v).2.2 = 0 := rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    he, hz, Nat.cast_zero, linear_net, hs, ht, ne_eq, not_false_eq_true, forall_const]
  constructor
  · rintro ⟨ha, hb⟩; linarith
  · intro h; simp [h]

private theorem valid_rows (i : Input) (q : ℕ → ℚ) :
    valid i q ↔ ∀ r ∈ rows i, linear i q r ≤ r.2.2 := by
  unfold rows
  rw [List.forall_mem_append]
  refine and_congr ?_ ?_
  · simp only [List.forall_mem_map, linear_cap]; rfl
  · simp only [List.mem_flatMap, List.mem_flatten, forall_exists_index, and_imp]
    constructor
    · rintro h r v p hp hv hm
      exact (linear_vertex i q v).mpr (h p hp v hv) r hm
    · intro h p hp v hv
      exact (linear_vertex i q v).mp fun r hm => h r v p hp hv hm

private theorem valid_at (i : Input) (q : ℕ → ℚ) :
    valid i q ↔ ∀ k < (rows i).length, linear i q (rowAt i k) ≤ (rowAt i k).2.2 := by
  rw [valid_rows]
  constructor
  · intro h k hk
    apply h
    simp [rowAt, List.getD_eq_getElem?_getD, hk]
  · intro h r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    simpa [rowAt, List.getD_eq_getElem?_getD, hk] using h k hk

/-! ### Polynomial-time tests on canonical encodings -/

section
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private def Check (P : A → Prop) : Prop :=
  ∃ f : A → Bool, PolyRaw f ∧ ∀ a, f a = true ↔ P a

private theorem Check.congr {P Q : A → Prop} (h : Check P) (e : ∀ a, P a ↔ Q a) : Check Q :=
  (funext fun a => propext (e a) : P = Q) ▸ h

private theorem Check.and {P Q : A → Prop} (hp : Check P) (hq : Check Q) :
    Check fun a => P a ∧ Q a := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, k, d⟩ := hq
  exact ⟨_, boolOp Bool.and h k, fun a => by rw [Bool.and_eq_true, e, d]⟩

private theorem Check.not {P : A → Prop} (hp : Check P) : Check fun a => ¬P a := by
  obtain ⟨_, h, e⟩ := hp
  exact ⟨_, h.ite (const false) (const true), fun a => by simp [← e a]⟩

private theorem Check.imp {P Q : A → Prop} (hp : Check P) (hq : Check Q) :
    Check fun a => P a → Q a :=
  (hp.and hq.not).not.congr fun _ => by tauto

private theorem Check.branch {P : A → Prop} [DecidablePred P] {f g : A → B}
    (hp : Check P) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if P a then f a else g a := by
  obtain ⟨_, h, e⟩ := hp
  exact (h.ite hf hg).congr fun a => by simp only [e]

private theorem eqTest {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a = g a :=
  ⟨_, (hf.pair hg).comp natEq, fun _ => by simp⟩

private theorem ltTest {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a < g a :=
  ⟨_, (hf.pair hg).comp natLt, fun _ => by simp⟩

private theorem leTest {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a ≤ g a := (ltTest hg hf).not.congr fun _ => not_lt

private theorem addRaw : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 :=
  ⟨_, polyEncodeAdd polyFirstFrame polyAfterFrame, fun p => by simp [encode_prod]⟩

private theorem sumRaw : PolyRaw fun l : List ℕ => l.sum := by
  refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame, ?_⟩
  intro l
  simp [Partition.reduceToSubsetSum, Karp.encodeSS]

private theorem allTest {L : A → List B} {P : A → B → Prop} (hl : PolyRaw L)
    (hp : Check fun z : A × B => P z.1 z.2) : Check fun a => ∀ b ∈ L a, P a b := by
  classical
  have h := hl.listFlatMap (f := fun a b => if P a b then [] else [(0 : ℕ)])
    (hp.branch nil (const [0]))
  refine (eqTest (h.comp PolyRaw.length) (const 0)).congr fun a => ?_
  rw [List.length_eq_zero_iff]
  simp [List.flatMap_eq_nil_iff]

private theorem tailRaw : PolyRaw fun l : List B => l.tail := by
  refine ⟨_, polyAfterFrame, fun l => ?_⟩
  cases l <;> simp [encode_cons, encode_nil]

private theorem getRaw (b : B) : PolyRaw fun p : List B × ℕ => p.1.getD p.2 b := by
  have hh : PolyRaw fun l : List B => (l ++ [b]).headD b := by
    obtain ⟨_, h, e⟩ := (PolyRaw.id (α := List B)).append (const [b])
    refine ⟨_, h.comp polyFirstFrame, fun l => ?_⟩
    simp only [Function.comp_apply, e]
    cases l <;> simp [encode_cons]
  refine (dropTakeOne.comp hh).congr fun p => ?_
  have e : (p.1.drop p.2)[0]? = p.1[p.2]? := by simp
  rw [List.getD_eq_getElem?_getD, ← e]
  cases p.1.drop p.2 <;> simp

private theorem stepsRaw : PolyRaw steps := (PolyRaw.id.pair tailRaw).comp zip

private theorem dropLastRaw : PolyRaw (List.dropLast : List ℕ → List ℕ) := by
  refine (stepsRaw.listMap (f := fun _ e => e.1) (snd.comp fst)).congr fun p => ?_
  rw [zip_eq, List.map_fst_zip (by simp)]

private def EqCheck (B : Type) [BitstringEncoding B] := Check fun z : B × B => z.1 = z.2

private theorem natCheck : EqCheck ℕ := eqTest fst snd

private theorem edgeCheck : EqCheck Edge :=
  ((eqTest (fst.comp fst) (snd.comp fst)).and
    (eqTest (fst.comp snd) (snd.comp snd))).congr fun _ => Prod.ext_iff.symm

private theorem EqCheck.test (h : EqCheck B) {f g : A → B} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a = g a := by
  obtain ⟨_, h, e⟩ := h
  exact ⟨_, (hf.pair hg).comp h, fun a => e (f a, g a)⟩

private theorem EqCheck.mem (h : EqCheck B) {L : A → List B} {f : A → B}
    (hf : PolyRaw f) (hl : PolyRaw L) : Check fun a => f a ∈ L a := by
  refine (allTest (P := fun a b => b ≠ f a) hl (h.test snd (fst.comp hf)).not).not.congr ?_
  simp

private theorem EqCheck.nodup (h : EqCheck B) :
    Check fun l : List B => l.Nodup := by
  classical
  have ct : PolyRaw fun z : List B × B => z.1.count z.2 := by
    have hm := (fst (α := List B) (β := B)).listMap
      (f := fun z b => if b = z.2 then (1 : ℕ) else 0)
      ((h.test snd (fst.comp snd)).branch (const 1) (const 0))
    refine (hm.comp sumRaw).congr ?_
    rintro ⟨l, b⟩
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, ih,
        add_comm]
  exact (allTest (P := fun l b => l.count b = 1) PolyRaw.id (eqTest ct (const 1))).congr
    fun _ => List.nodup_iff_count_eq_one.symm

private theorem Check.comp {P : B → Prop} (hp : Check P) {f : A → B} (hf : PolyRaw f) :
    Check fun a => P (f a) := by
  obtain ⟨_, h, e⟩ := hp
  exact ⟨_, hf.comp h, fun _ => e _⟩

private theorem sumRange {L : A → List B} {f : A → ℕ → ℕ} (hl : PolyRaw L)
    (hf : PolyRaw fun z : A × ℕ => f z.1 z.2) :
    PolyRaw fun a => ∑ j ∈ Finset.range (L a).length, f a j := by
  refine (((hl.comp rangeLength).listMap (f := f) hf).comp sumRaw).congr fun a => ?_
  rw [← List.sum_toFinset (f a) List.nodup_range, List.toFinset_range]

end

private abbrev Rec := ℕ × ℕ × ℕ
private theorem pathListRaw : PolyRaw paths :=
  ((snd.comp snd).comp snd).comp snd

private theorem recordRaw : PolyRaw fun i : Input => i.2.1 := snd.comp fst

private theorem arcsRaw : PolyRaw fun i => arcs (toParent i) :=
  recordRaw.listMap (f := fun _ (a : Rec) => (a.1, a.2.1))
    ((snd.comp fst).pair ((snd.comp snd).comp fst))

private theorem wfPaths : Check fun i : Input => ∀ p ∈ paths i,
    (∀ v ∈ p, v < i.1) ∧ 0 < p.length ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ arcs (toParent i) := by
  have hp := snd (α := Input) (β := List ℕ)
  have hv := allTest (P := fun (z : Input × List ℕ) v => v < z.1.1) hp
    (ltTest snd ((fst.comp fst).comp fst))
  have he := allTest (P := fun (z : Input × List ℕ) e => e ∈ arcs (toParent z.1)) (hp.comp stepsRaw)
    (edgeCheck.mem snd ((fst.comp fst).comp arcsRaw))
  exact allTest (P := fun (i : Input) (p : List ℕ) => (∀ v ∈ p, v < i.1) ∧
    0 < p.length ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ arcs (toParent i)) pathListRaw
    (hv.and ((ltTest (const 0) (hp.comp PolyRaw.length)).and ((natCheck.nodup.comp hp).and he)))

private theorem wfTest : Check WellFormed := by
  have he := snd (α := Input) (β := Edge)
  have hs : PolyRaw source := (snd.comp snd).comp fst
  have ht : PolyRaw sink := ((snd.comp snd).comp snd).comp fst
  have hed := allTest (P := fun (i : Input) (e : Edge) =>
    e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) arcsRaw
    ((ltTest (he.comp fst) (fst.comp fst)).and
      ((ltTest (he.comp snd) (fst.comp fst)).and (eqTest (he.comp fst) (he.comp snd)).not))
  have hpos := allTest (P := fun _ (a : Rec) => 0 < a.2.2) recordRaw
    (ltTest (const 0) ((snd.comp snd).comp snd))
  change Check fun i => WellFormed i
  simp only [WellFormed, PathConstrainedNetworkFlow.WellFormed, toParent, path_iff,
    Nat.zero_lt_one, and_true]
  exact ((edgeCheck.nodup.comp arcsRaw).and hed).and (hpos.and
    ((ltTest hs fst).and ((ltTest ht fst).and ((eqTest hs ht).not.and
      wfPaths))))
private theorem canonical : PolyCanonical Input := by
  have hn := polyCanonical_nat
  have h := polyCanonical_prod hn (polyCanonical_prod hn hn)
  exact polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list h) (polyCanonical_prod hn
    (polyCanonical_prod hn (polyCanonical_list (polyCanonical_list hn)))))

private theorem decodable : PolyDecodable Input := by
  have hn := polyDecodable_nat
  have h := polyDecodable_prod hn (polyDecodable_prod hn hn)
  exact polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list h) (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_list (polyDecodable_list hn)))))

private def bound (i : Input) := (i.2.1.map fun a => a.2.2).sum

open MathlibExt.Analysis.Convex RationalLPCertificate
open scoped Matrix

/-! ### Short, scaled dual certificates -/

private def digits (m n B : ℕ) := (m + 1) * (m + n + (n + 1) + B + 2) ^ 2 + 1

private theorem clearDenoms {m K : ℕ} (q : Fin m → ℚ) (hq : 0 ≤ q)
    (hs : ∀ i, (q i).num.natAbs.size ≤ K ∧ (q i).den.size ≤ K) :
    ∃ (d : ℕ) (w : Fin m → ℕ), 0 < d ∧ d.size ≤ (m + 1) * K + 1 ∧
      (∀ i, (w i).size ≤ (m + 1) * K + 1) ∧ ∀ i, (w i : ℚ) = d * q i := by
  let f := fun i => (q i).den
  let d := ∏ i, f i
  let p := fun i => ∏ j ∈ Finset.univ.erase i, f j
  have bound (s : Finset (Fin m)) : ∏ i ∈ s, f i ≤ 2 ^ (m * K) := by
    calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, 2 ^ K :=
            Finset.prod_le_prod fun i _ => (Nat.size_le.mp (hs i).2).le
      _ = 2 ^ (s.card * K) := by rw [Finset.prod_const, ← pow_mul, mul_comm K]
      _ ≤ 2 ^ (m * K) := Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_right _ (by simpa using s.card_le_univ))
  have leSize (u : ℕ) (hu : u ≤ 2 ^ ((m + 1) * K)) : u.size ≤ (m + 1) * K + 1 :=
    Nat.size_le.mpr (hu.trans_lt (Nat.pow_lt_pow_succ (by decide)))
  refine ⟨d, fun i => p i * (q i).num.natAbs, Finset.prod_pos (fun i _ => (q i).den_pos),
    leSize _ ((bound _).trans (Nat.pow_le_pow_right (by decide) (by gcongr; omega))), ?_, ?_⟩
  · intro i
    apply leSize
    rw [Nat.add_mul, one_mul, pow_add]
    exact Nat.mul_le_mul (bound _) (Nat.size_le.mp (hs i).1).le
  · intro i
    have e : d = p i * (q i).den := (Finset.prod_erase_mul _ f (Finset.mem_univ i)).symm
    rw [e, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_comm ((q i).den : ℚ), Rat.mul_den_eq_num]
    have hn := Rat.num_nonneg.mpr (hq i)
    rw [← Int.cast_natCast (R := ℚ) (q i).num.natAbs, Int.natAbs_of_nonneg hn]

private theorem existsDual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : Fin n → ℚ) (t : ℚ) (hb : 0 ≤ b)
    (ho : ∀ x : Fin n → ℚ, 0 ≤ x → A *ᵥ x ≤ b → c ⬝ᵥ x ≤ t) :
    ∃ y : Fin m → ℚ, 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y ≤ t := by
  have hbdd : ∀ x : Fin n → ℝ, 0 ≤ x → (A.map (↑)) *ᵥ x ≤ (fun i => (b i : ℝ)) →
      (fun j => (c j : ℝ)) ⬝ᵥ x ≤ (t : ℝ) := by
    intro x hx hAx
    by_contra! h
    obtain ⟨r, hr, hxr⟩ := exists_rat_btwn h
    let M : Matrix (Option (Fin m)) (Fin n) ℚ := fun i => i.elim (-c) A
    let u : Option (Fin m) → ℚ := fun i => i.elim (-r) b
    have hM : M.map (↑) *ᵥ x ≤ fun i => (u i : ℝ) := by
      rintro (_ | i)
      · simpa [M, u, Matrix.mulVec, Matrix.map, Option.elim, dotProduct] using hxr.le
      · exact hAx i
    obtain ⟨q, hq, hMq⟩ := LPBasic.exists_rat_nonneg_mulVec_le M u hx hM
    have hrq : r ≤ c ⬝ᵥ q := by
      simpa [M, u, Matrix.mulVec, Matrix.map, Option.elim, dotProduct] using hMq none
    have hrt := hrq.trans (ho q hq (fun i => hMq (some i)))
    exact hr.not_ge (by exact_mod_cast hrt)
  have hz : A.map (↑) *ᵥ (0 : Fin n → ℝ) ≤ fun i => (b i : ℝ) := by
    rw [Matrix.mulVec_zero]
    exact fun i => Rat.cast_nonneg.mpr (hb i)
  obtain ⟨q, y, hy⟩ := exists_checksLPGap_zero A b c ⟨0, le_rfl, hz⟩ ⟨_, hbdd⟩
  obtain ⟨hq, hAq, hy, hAy, -, hg⟩ := (checksLPGap_eq_true_iff ..).mp hy
  exact ⟨y, hy, hAy, (sub_nonpos.mp hg).trans (ho q hq hAq)⟩

private theorem shortDual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (c : Fin n → ℤ) (t : ℤ) (B : ℕ)
    (hA : ∀ i j, |A i j| ≤ 2 ^ B) (hb : ∀ i, |b i| ≤ 2 ^ B)
    (hc : ∀ j, |c j| ≤ 2 ^ B) (ht : |t| ≤ 2 ^ B) (hb0 : ∀ i, 0 ≤ b i)
    (ho : ∀ x : Fin n → ℚ, 0 ≤ x → A.map (↑) *ᵥ x ≤ (fun i => (b i : ℚ)) →
      (fun j => (c j : ℚ)) ⬝ᵥ x ≤ (t : ℚ)) :
    ∃ (d : ℕ) (w : Fin m → ℕ), 0 < d ∧ d.size ≤ digits m (n + 1) B ∧
      (∀ i, (w i).size ≤ digits m (n + 1) B) ∧
      (∀ j, (d : ℚ) * c j ≤ ∑ i, (A i j : ℚ) * w i) ∧
      (∑ i, (b i : ℚ) * w i) ≤ (d : ℚ) * t := by
  obtain ⟨y, hy, hc', ht'⟩ := existsDual (A.map (↑)) (fun i => (b i : ℚ))
    (fun j => (c j : ℚ)) t (fun i => by change (0 : ℚ) ≤ (b i : ℚ); exact_mod_cast hb0 i) ho
  let M : Matrix (Option (Fin n)) (Fin m) ℤ := fun j i => j.elim (b i) (fun k => -A i k)
  let u : Option (Fin n) → ℤ := fun j => j.elim t (fun k => -c k)
  have hf : M.map (↑) *ᵥ y ≤ fun j => (u j : ℚ) := by
    rintro (_ | j)
    · exact ht'
    · simpa [M, u, Matrix.mulVec, Matrix.map, Option.elim, dotProduct] using hc' j
  let U := Option (Fin n)
  let N : Matrix U (Fin m ⊕ U) ℤ := fun j => Sum.elim (M j) (fun k => if j = k then 1 else 0)
  have hN : ∀ j i, |N j i| ≤ 2 ^ B := by
    rintro j (i | k)
    · cases j with
      | none => exact hb i
      | some j => simpa [N, M] using hA i j
    · simp only [N, Sum.elim_inr]
      split <;> simp [one_le_pow₀ (show (1 : ℤ) ≤ 2 by decide)]
  have hu : ∀ j, |u j| ≤ 2 ^ B := by
    rintro (_ | j)
    · exact ht
    · simpa [u] using hc j
  let z := Sum.elim y (fun j => (u j : ℚ) - (M.map (↑) *ᵥ y) j)
  have hz : 0 ≤ (fun i => (z i : ℝ)) := by
    rintro (i | j)
    · exact Rat.cast_nonneg.mpr (hy i)
    · exact Rat.cast_nonneg.mpr (sub_nonneg.mpr (hf j))
  have hNz : N.map (↑) *ᵥ (fun i => (z i : ℝ)) = fun j => (u j : ℝ) := by
    funext j
    have e : (N.map (↑) *ᵥ z) j = (u j : ℚ) := by
      simp [N, z, Matrix.mulVec, Matrix.map, dotProduct, Fintype.sum_sum_type, ite_mul,
        apply_ite (Int.cast : ℤ → ℚ)]
    have he := congrArg (Rat.cast : ℚ → ℝ) e
    simpa [Matrix.mulVec, dotProduct] using he
  obtain ⟨q, hq, hNq, hs⟩ := LPBasic.exists_rat_nonneg_mulVec_eq_size_le N u B hN hu hz hNz
  have hMq (j : U) : (∑ i : Fin m, (M j i : ℚ) * q (.inl i)) ≤ (u j : ℚ) := by
    refine (le_add_of_nonneg_right (show 0 ≤ q (.inr j) from hq _)).trans_eq ?_
    simpa [N, Matrix.mulVec, Matrix.map, dotProduct, Fintype.sum_sum_type, ite_mul,
      apply_ite (Int.cast : ℤ → ℚ)] using congrFun hNq j
  have hsize (i : Fin m) := hs (.inl i)
  simp only [U, Fintype.card_sum, Fintype.card_fin, Fintype.card_option] at hsize
  obtain ⟨d, w, hd, hd', hw, he⟩ := clearDenoms (fun i => q (.inl i)) (fun i => hq _) hsize
  have hd0 : (0 : ℚ) ≤ d := by positivity
  refine ⟨d, w, hd, hd'.trans ?_, fun i => (hw i).trans ?_, ?_, ?_⟩
  · unfold digits; gcongr; omega
  · unfold digits; gcongr; omega
  · intro j
    have h := hMq (some j)
    simp [M, u] at h
    simpa only [he, Finset.mul_sum, mul_left_comm (d : ℚ)] using mul_le_mul_of_nonneg_left h hd0
  · have h := hMq none
    change (∑ i, (b i : ℚ) * q (.inl i)) ≤ (t : ℚ) at h
    simpa only [he, Finset.mul_sum, mul_left_comm (d : ℚ)] using mul_le_mul_of_nonneg_left h hd0

section
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private theorem filterRaw {l : A → List B} {p : A → B → Prop} [∀ a, DecidablePred (p a)]
    (hl : PolyRaw l) (hp : Check fun z : A × B => p z.1 z.2) :
    PolyRaw fun a => (l a).filter fun b => decide (p a b) := by
  refine (hl.listFlatMap (f := fun a b => if p a b then [b] else [])
    (hp.branch snd.singleton nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => by_cases h : p a b <;> simp [h, ih]

private theorem mulRaw : PolyRaw fun z : ℕ × ℕ => z.1 * z.2 :=
  ⟨_, polyEncodeMul polyFirstFrame polyAfterFrame, fun z => by simp [encode_prod]⟩

private def Signed (f : A → ℚ) : Prop :=
  ∃ a b : A → ℕ, PolyRaw a ∧ PolyRaw b ∧ ∀ x, f x = (a x : ℚ) - b x

private theorem asRat {f : A → ℕ} (hf : PolyRaw f) : Signed fun a => (f a : ℚ) :=
  ⟨_, _, hf, const 0, fun _ => by simp⟩

private theorem Signed.sub {f g : A → ℚ} (hf : Signed f) (hg : Signed g) :
    Signed fun x => f x - g x := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hk⟩ := hg
  refine ⟨_, _, (ha.pair hd).comp addRaw, (hb.pair hc).comp addRaw, fun x => ?_⟩
  simp only [he, hk, Nat.cast_add]; ring

private theorem Signed.le {f g : A → ℚ} (hf : Signed f) (hg : Signed g) :
    Check fun x => f x ≤ g x := by
  obtain ⟨a,b,ha,hb,he⟩ := hf.sub hg
  refine (leTest ha hb).congr fun x => ?_
  have hx : f x - g x = (a x : ℚ) - b x := he x
  rw [← sub_nonpos (a := f x) (b := g x), hx, sub_nonpos, Nat.cast_le]

private theorem Signed.mul {f : A → ℚ} {g : A → ℕ} (hf : Signed f) (hg : PolyRaw g) :
    Signed fun x => f x * g x := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  exact ⟨_, _, (ha.pair hg).comp mulRaw, (hb.pair hg).comp mulRaw,
    fun x => by simp [he, sub_mul]⟩

private theorem signedSum {l : A → List B} {f : A → ℕ → ℚ} (hl : PolyRaw l)
    (hf : Signed fun z : A × ℕ => f z.1 z.2) :
    Signed fun x => ∑ j ∈ Finset.range (l x).length, f x j := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  refine ⟨_, _, sumRange (f := fun x i => a (x,i)) hl ha,
    sumRange (f := fun x i => b (x,i)) hl hb, fun x => ?_⟩
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => he (x,j)

private theorem coeffSigned {r : A → Row} {j : A → ℕ} (hr : PolyRaw r) (hj : PolyRaw j) :
    Signed fun x => (coeff (r x) (j x) : ℚ) := by
  refine ⟨_, _, (natCheck.mem hj (hr.comp fst)).branch (const 1) (const 0),
    (natCheck.mem hj ((hr.comp snd).comp fst)).branch (const 1) (const 0), fun x => ?_⟩
  by_cases h : j x ∈ (r x).1 <;> by_cases k : j x ∈ (r x).2.1 <;> simp [coeff, h, k]

end

private theorem colsRaw : PolyRaw cols := pathListRaw.comp rangeLength
private theorem pathAtRaw : PolyRaw fun z : Input × ℕ => pathAt z.1 z.2 :=
  ((fst.comp pathListRaw).pair snd).comp (getRaw [])

private theorem capRowRaw : PolyRaw fun z : Input × Rec => capRow z.1 z.2 := by
  have ha := snd (α := Input) (β := Rec)
  have he := (ha.comp fst).pair ((ha.comp snd).comp fst)
  have hx := filterRaw (A := Input × Rec) (B := ℕ)
    (p := fun z j => (z.2.1, z.2.2.1) ∈ steps (pathAt z.1 j))
    (fst.comp colsRaw) (edgeCheck.mem (fst.comp he)
      ((((fst.comp fst).pair snd).comp pathAtRaw).comp stepsRaw))
  exact hx.pair ((const ([] : List ℕ)).pair ((ha.comp snd).comp snd))

private theorem netRowRaw : PolyRaw fun z : Input × ℕ => netRow z.1 z.2 := by
  have hp := (((fst (α := Input × ℕ) (β := ℕ)).comp fst).pair snd).comp pathAtRaw
  have hl := (fst (α := Input) (β := ℕ)).comp colsRaw
  have h₁ := filterRaw (A := Input × ℕ) (B := ℕ) (p := fun z j => z.2 ∈ (pathAt z.1 j).tail) hl
    (natCheck.mem (fst.comp snd) (hp.comp tailRaw))
  have h₂ := filterRaw (A := Input × ℕ) (B := ℕ) (p := fun z j => z.2 ∈ (pathAt z.1 j).dropLast) hl
    (natCheck.mem (fst.comp snd) (hp.comp dropLastRaw))
  exact h₁.pair (h₂.pair (const (0 : ℕ)))

private theorem sourceRaw : PolyRaw source := (snd.comp snd).comp fst
private theorem sinkRaw : PolyRaw sink := ((snd.comp snd).comp snd).comp fst
private theorem objRaw : PolyRaw obj := (PolyRaw.id.pair sinkRaw).comp netRowRaw

private theorem rowsRaw : PolyRaw rows := by
  have hv : PolyRaw fun z : Input × ℕ => vertexRows z.1 z.2 := by
    have hr := netRowRaw
    have hs := (snd (α := Input) (β := ℕ))
    exact (eqTest hs (fst.comp sourceRaw)).branch nil ((eqTest hs (fst.comp sinkRaw)).branch nil
      (hr.cons (((hr.comp snd).comp fst).pair ((hr.comp fst).pair (const 0))).singleton))
  exact (recordRaw.listMap (f := capRow) capRowRaw).append
    ((pathListRaw.comp flatten).listFlatMap (f := vertexRows) hv)

private abbrev Cert := List ℕ × ℕ × List ℕ
private abbrev amount (l : List ℕ) (j : ℕ) := l.getD j 0

private def verify (i : Input) (g : ℕ → ℕ) (d : ℕ) (w : ℕ → ℕ) :=
  valid i (rat g) ∧ 0 < d ∧
    (∀ j < (paths i).length, (coeff (obj i) j : ℚ) * d ≤
      ∑ k ∈ Finset.range (rows i).length, (coeff (rowAt i k) j : ℚ) * w k) ∧
    (∑ k ∈ Finset.range (rows i).length, ((rowAt i k).2.2 : ℚ) * w k) ≤
      linear i (rat g) (obj i) * d

private theorem verifyTest : Check fun z : Input × Cert => WellFormed z.1 ∧
    verify z.1 (amount z.2.1) z.2.2.1 (amount z.2.2.2) := by
  let A := Input × Cert
  have hi := fst (α := Input) (β := Cert)
  have hg := (snd (α := Input) (β := Cert)).comp fst
  have hd := ((snd (α := Input) (β := Cert)).comp snd).comp fst
  have hw := ((snd (α := Input) (β := Cert)).comp snd).comp snd
  have hr := hi.comp rowsRaw
  have hp := hi.comp pathListRaw
  have ht := hi.comp objRaw
  have hl {B : Type} [BitstringEncoding B] {i : B → Input} {g : B → List ℕ} {r : B → Row}
      (h : PolyRaw i) (h' : PolyRaw g) (h'' : PolyRaw r) :
      Signed fun x => linear (i x) (rat (amount (g x))) (r x) := by
    exact signedSum (f := fun x j => (coeff (r x) j : ℚ) * amount (g x) j)
      (h.comp pathListRaw) ((coeffSigned (fst.comp h'') snd).mul
        (((fst.comp h').pair snd).comp (getRaw 0)))
  have ha := allTest (P := fun (z : A) (r : Row) => linear z.1 (rat (amount z.2.1)) r ≤ r.2.2)
    hr ((hl (fst.comp hi) (fst.comp hg) snd).le (asRat ((snd.comp snd).comp snd)))
  have r := (((fst (α := A) (β := ℕ)).comp hr).pair snd).comp (getRaw ([],[],0))
  have w := (((fst (α := A) (β := ℕ)).comp hw).pair snd).comp (getRaw 0)
  have hu := (signedSum (f := fun (z : A) k => ((rowAt z.1 k).2.2 : ℚ) * amount z.2.2.2 k)
    hr ((asRat ((r.comp snd).comp snd)).mul w)).le ((hl hi hg ht).mul hd)
  have r' := ((((fst (α := A × ℕ) (β := ℕ)).comp fst).comp hr).pair snd).comp (getRaw ([],[],0))
  have w' := ((((fst (α := A × ℕ) (β := ℕ)).comp fst).comp hw).pair snd).comp (getRaw 0)
  have hc := allTest (P := fun (z : A) (j : ℕ) => (coeff (obj z.1) j : ℚ) * z.2.2.1 ≤
    ∑ k ∈ Finset.range (rows z.1).length, (coeff (rowAt z.1 k) j : ℚ) * amount z.2.2.2 k)
    (hi.comp colsRaw) (((coeffSigned (fst.comp ht) snd).mul (fst.comp hd)).le
      (signedSum (f := fun (z : A × ℕ) k => (coeff (rowAt z.1.1 k) z.2 : ℚ) * amount z.1.2.2.2 k)
        (fst.comp hr) ((coeffSigned r' (fst.comp snd)).mul w')))
  refine ((wfTest.comp hi).and (ha.and ((ltTest (const 0) hd).and (hc.and hu)))).congr ?_
  intro z
  simp only [verify, valid_rows, cols, List.mem_range]

private theorem verified {i : Input} (hi : WellFormed i) {g : ℕ → ℕ} {d : ℕ} {w : ℕ → ℕ}
    (hv : verify i g d w) : NoIntegralityGapFeasible i := by
  obtain ⟨hg, hd, hc, ht⟩ := hv
  refine (gap_iff hi).mpr ⟨g, hg, fun q hq h => ?_⟩
  change incoming i q (sink i) - outgoing i q (sink i) ≤
    incoming i (rat g) (sink i) - outgoing i (rat g) (sink i)
  rw [← linear_net, ← linear_net]
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < d by exact_mod_cast hd)
  refine le_trans ?_ ht
  unfold linear
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (paths i).length,
        (∑ k ∈ Finset.range (rows i).length, (coeff (rowAt i k) j : ℚ) * w k) * q j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hc j (Finset.mem_range.mp hj)) (hq j)
    _ = ∑ k ∈ Finset.range (rows i).length, linear i q (rowAt i k) * w k := by
      simp only [linear, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm ..
    _ ≤ _ := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      ((valid_at i q).mp h k (Finset.mem_range.mp hk)) (Nat.cast_nonneg _)

private def budget (i : Input) := (paths i).length * bound i + bound i
private def zval (i : Input) (g : ℕ → ℕ) :=
  ∑ j ∈ Finset.range (paths i).length, coeff (obj i) j * (g j : ℤ)

private theorem val_eq (i : Input) (g : ℕ → ℕ) : (zval i g : ℚ) = value i (rat g) := by
  rw [value, ← linear_net]
  simp [zval, linear, rat, obj]

private theorem rowBound {i : Input} {r : Row} (hr : r ∈ rows i) : r.2.2 ≤ bound i := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ha)
  · obtain ⟨v, -, h⟩ := List.mem_flatMap.mp hr
    unfold vertexRows at h
    split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact Nat.zero_le _

private theorem coeffBound (r : Row) (j : ℕ) : |coeff r j| ≤ 1 := by
  unfold coeff; split_ifs <;> decide

private theorem optimalWeights {i : Input} {g : ℕ → ℕ} (hb : ∀ j, g j ≤ bound i)
    (ho : ∀ q : ℕ → ℚ, (∀ j, 0 ≤ q j) → valid i q → value i q ≤ value i (rat g)) :
    let K := digits (rows i).length ((paths i).length + 1) (budget i).size
    ∃ (d : ℕ) (w : Fin (rows i).length → ℕ), 0 < d ∧ d.size ≤ K ∧
      (∀ k, (w k).size ≤ K) ∧
      (∀ j : Fin (paths i).length, (d : ℚ) * coeff (obj i) j ≤
        ∑ k : Fin (rows i).length, (coeff (rowAt i k) j : ℚ) * w k) ∧
      (∑ k : Fin (rows i).length, ((rowAt i k).2.2 : ℚ) * w k) ≤ (d : ℚ) * value i (rat g) := by
  let m := (rows i).length
  let n := (paths i).length
  let A : Matrix (Fin m) (Fin n) ℤ := fun k j => coeff (rowAt i k) j
  let b : Fin m → ℤ := fun k => (rowAt i k).2.2
  let c : Fin n → ℤ := fun j => coeff (obj i) j
  let B := (budget i).size
  have hB : (budget i : ℤ) ≤ 2 ^ B := by exact_mod_cast (Nat.lt_size_self (budget i)).le
  have h1 : (1 : ℤ) ≤ 2 ^ B := one_le_pow₀ (by decide)
  have hu (k : Fin m) : |b k| ≤ 2 ^ B := by
    have hk' : k.val < (rows i).length := k.isLt
    have hk : rowAt i k ∈ rows i := by simp [rowAt, List.getD_eq_getElem?_getD, hk']
    refine le_trans ?_ hB
    rw [abs_of_nonneg (show 0 ≤ b k from Nat.cast_nonneg _)]
    change ((rowAt i k).2.2 : ℤ) ≤ ↑(budget i)
    exact_mod_cast (show (rowAt i k).2.2 ≤ budget i from
      (rowBound hk).trans (Nat.le_add_left (bound i) (n * bound i)))
  have ht : |zval i g| ≤ 2 ^ B := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, |coeff (obj i) j * (g j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, (bound i : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ g j from Nat.cast_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (coeffBound _ _) (Nat.cast_nonneg (g j))).trans
          (by rw [one_mul]; exact_mod_cast hb j)
      _ ≤ (budget i : ℤ) := by simp [budget, n]
      _ ≤ _ := hB
  have hopt (x : Fin n → ℚ) (hx : 0 ≤ x) (hAx : A.map (↑) *ᵥ x ≤ fun k => (b k : ℚ)) :
      (fun j => (c j : ℚ)) ⬝ᵥ x ≤ (zval i g : ℚ) := by
    let q := fun j => if h : j < n then x ⟨j,h⟩ else 0
    have hq (j) : 0 ≤ q j := by
      unfold q
      split
      · exact hx _
      · exact le_rfl
    have lin (r : Row) : linear i q r = ∑ j : Fin n, (coeff r j : ℚ) * x j := by
      unfold linear
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp [q, show j.val < n from j.isLt]
    have hv : valid i q := by
      rw [valid_at]
      intro k hk
      rw [lin]
      simpa [A, b, Matrix.mulVec, Matrix.map, dotProduct] using hAx ⟨k,hk⟩
    rw [val_eq]
    have hv' := ho q hq hv
    rwa [value, ← linear_net, lin] at hv'
  obtain ⟨d, w, hd, hd', hw, hc, he⟩ := shortDual A b c (zval i g) B
    (fun _ _ => (coeffBound _ _).trans h1) hu (fun _ => (coeffBound _ _).trans h1) ht
    (fun _ => Nat.cast_nonneg _) hopt
  exact ⟨d, w, hd, hd', hw, hc, by simpa only [b, Int.cast_natCast, val_eq] using he⟩

private theorem truncateFlow {i : Input} (hi : WellFormed i) {g : ℕ → ℕ}
    (hg : valid i (rat g)) :
    let h := fun j => min (g j) (bound i)
    valid i (rat h) ∧ value i (rat h) = value i (rat g) := by
  let h := fun j => min (g j) (bound i)
  have same (u v : ℕ) : pathFlow (toParent i) (rat h) u v = pathFlow (toParent i) (rat g) u v := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj', he⟩ := Finset.mem_filter.mp hj
    have hm := (path_props hi (Finset.mem_range.mp hj')).2.2 _ he
    obtain ⟨a, ha, hk⟩ := List.mem_map.mp hm
    have h₁ : (g j : ℚ) ≤ pathFlow (toParent i) (rat g) u v :=
      Finset.single_le_sum (fun b _ => Nat.cast_nonneg (g b)) hj
    have h₂ : pathFlow (toParent i) (rat g) u v ≤ a.2.2 := by
      rw [← show a.1 = u from congrArg Prod.fst hk, ← show a.2.1 = v from congrArg Prod.snd hk]
      exact hg.1 a ha
    have h₃ : a.2.2 ≤ bound i := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem ha)
    have le : g j ≤ a.2.2 := by exact_mod_cast h₁.trans h₂
    simp [rat, h, min_eq_left (le.trans h₃)]
  have sameTotals (v : Fin i.1) : incoming i (rat h) v = incoming i (rat g) v ∧
      outgoing i (rat h) v = outgoing i (rat g) v := by
    rw [← (totals hi _ _).1, ← (totals hi _ _).1, ← (totals hi _ _).2, ← (totals hi _ _).2]
    simp only [same, and_self]
  refine ⟨⟨fun a ha => by rw [same]; exact hg.1 a ha, ?_⟩, ?_⟩
  · rw [← balances hi]
    intro v
    unfold balanced
    rw [(sameTotals v).1, (sameTotals v).2]
    exact (balances hi _).mpr hg.2 v
  · have ht := sameTotals ⟨sink i, hi.2.2.2.1⟩
    exact congrArg₂ (· - ·) ht.1 ht.2

private noncomputable def budgetPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  let k := (p + 1) * (p + (p + 1) + (p + 1 + 1) + p + 2) ^ 2 + 1
  2 * (p * (2 * p + 1)) + 1 + (2 * k + 1 + p * (2 * k + 1))

private theorem bounds : ∃ p : Polynomial ℕ, ∀ {x : Bits} {i : Input}, bitDecode x = some i →
    (paths i).length ≤ p.eval x.length ∧ (rows i).length ≤ p.eval x.length ∧
    (bound i).size ≤ p.eval x.length ∧ (budget i).size ≤ p.eval x.length := by
  have hb : PolyRaw bound := (recordRaw.listMap (f := fun _ (a : Rec) => a.2.2)
    ((snd.comp snd).comp snd)).comp sumRaw
  have hu : PolyRaw budget := ((((pathListRaw.comp PolyRaw.length).pair hb).comp mulRaw).pair
    hb).comp addRaw
  obtain ⟨_, hc, ec⟩ := canonical
  obtain ⟨_, hd, ed⟩ := pathListRaw.pair (rowsRaw.pair (hb.pair hu))
  obtain ⟨p, hp⟩ := (hc.comp hd).length_bound
  refine ⟨p, fun {x i} hx => ?_⟩
  have h := hp x
  simp only [Function.comp_apply, ec x i hx, ed, encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode] at h
  have := length_le_encode_list (paths i)
  have := length_le_encode_list (rows i)
  omega

private theorem certificate {i : Input} (hi : WellFormed i) (hf : NoIntegralityGapFeasible i)
    {p : Polynomial ℕ} {l : ℕ} (hn : (paths i).length ≤ p.eval l) (hm : (rows i).length ≤ p.eval l)
    (hb : (bound i).size ≤ p.eval l) (hu : (budget i).size ≤ p.eval l) :
    ∃ c : Cert, (bitEncode c).length ≤ (budgetPoly p).eval l ∧
      verify i (amount c.1) c.2.1 (amount c.2.2) := by
  obtain ⟨g', hg', ho⟩ := (gap_iff hi).mp hf
  let g := fun j => min (g' j) (bound i)
  have hb' (j) : g j ≤ bound i := min_le_right _ _
  obtain ⟨hg, eq⟩ := truncateFlow hi hg'
  obtain ⟨d,w,hd,hd',hw,hc,he⟩ := optimalWeights hb' (fun q hq hv => (ho q hq hv).trans_eq eq.symm)
  let u := (cols i).map g
  let v := List.ofFn w
  let K := digits (rows i).length ((paths i).length + 1) (budget i).size
  have eu (j) (hj : j < (paths i).length) : amount u j = g j := by
    simp [amount, u, cols, List.getD_eq_getElem?_getD, hj]
  have ev (k : Fin (rows i).length) : amount v k = w k := by
    simp [amount, v, List.getD_eq_getElem?_getD, k.isLt]
  have el (r) : linear i (rat (amount u)) r = linear i (rat g) r := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [rat, eu j (Finset.mem_range.mp hj)]
  refine ⟨(u,d,v), ?_, ?_, hd, ?_, ?_⟩
  · have su : (bitEncode u).length ≤ (paths i).length * (2 * (bound i).size + 1) := by
      have h : ∀ a ∈ u, a.size ≤ (bound i).size := by
        intro a ha
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
        exact Nat.size_le_size (hb' j)
      simpa [u, cols] using list_nat_encode_length_le u _ h
    have sv : (bitEncode v).length ≤ (rows i).length * (2 * K + 1) := by
      have h : ∀ a ∈ v, a.size ≤ K := by
        simpa [v, List.mem_ofFn] using hw
      simpa [v] using list_nat_encode_length_le v _ h
    simp only [encode_pair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      budgetPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat, Polynomial.eval_pow]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (su.trans ?_)) _)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hd'.trans ?_)) _) (sv.trans ?_))
    · gcongr
    · unfold digits; gcongr
    · unfold K digits; gcongr
  · rw [valid_rows]
    intro r hr
    rw [el]
    exact (valid_rows _ _).mp hg r hr
  · intro j hj
    rw [mul_comm, ← Fin.sum_univ_eq_sum_range]
    simpa only [ev] using (show (d : ℚ) * coeff (obj i) j ≤
      ∑ k : Fin (rows i).length, (coeff (rowAt i k) j : ℚ) * amount v k by
        simp only [ev]; exact hc ⟨j,hj⟩)
  · rw [el, mul_comm, ← Fin.sum_univ_eq_sum_range]
    simp only [ev]
    rw [show linear i (rat g) (obj i) = value i (rat g) from linear_net ..]
    exact he

private theorem pairDecode (x w : Bits) : bitDecode (α := Input × Cert) (delimit x ++ w) =
    (bitDecode (α := Input) x).bind fun i => (bitDecode (α := Cert) w).map fun c => (i, c) := by
  rw [Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  rfl

private theorem memNP : pathConstrainedFlowIntegralityGapDec ∈ NP := by
  obtain ⟨f, h, e⟩ := verifyTest
  have hc := polyCanonical_list polyCanonical_nat
  have hk := polyDecodable_list polyDecodable_nat
  have hd := h.decodeElim (polyCanonical_prod canonical
    (polyCanonical_prod hc (polyCanonical_prod polyCanonical_nat hc)))
    (polyDecodable_prod decodable
      (polyDecodable_prod hk (polyDecodable_prod polyDecodable_nat hk))) false
  have hp : PolyRaw fun z : Bits × Bits => delimit z.1 ++ z.2 :=
    (fst.comp (of_bits StreamScan.polyDelimit)).append snd
  obtain ⟨p, hb⟩ := bounds
  refine ⟨budgetPoly p, _, hp.isPolyTime.comp hd, fun x => ?_⟩
  simp only [Function.comp_apply, pairDecode, pathConstrainedFlowIntegralityGapDec]
  cases hx : bitDecode (α := Input) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.bind_some]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨hn,hm,hs,hu⟩ := hb hx
      obtain ⟨c, hc, hv⟩ := certificate (p := p) hi hf hn hm hs hu
      exact ⟨bitEncode c, hc, by simpa using (e (i, c)).mpr ⟨hi, hv⟩⟩
    · rintro ⟨w, _, hw⟩
      cases hw' : bitDecode (α := Cert) w with
      | none => simp [hw'] at hw
      | some c =>
        have h' := (e (i, c)).mp (by simpa [hw'] using hw)
        exact ⟨h'.1, verified h'.1 h'.2⟩

/-! ### Reduction from three-colourability -/

open Cslib.Complexity.Karp (ColProper)

private abbrev Edges := List Edge
private abbrev edgeAt (es : Edges) (j : ℕ) := es.getD j (0,0)
private def incident (es : Edges) (v j : ℕ) :=
  v = (edgeAt es j).1 ∨ v = (edgeAt es j).2

private instance instIncident (es : Edges) (v j : ℕ) : Decidable (incident es v j) := by
  unfold incident; infer_instance

-- Each resource is implemented by a unit arc with its own two vertices.
private def keys (n : ℕ) (es : Edges) (v k : ℕ) :=
  v :: (((List.range es.length).filter fun j => decide (incident es v j)).map
    fun j => n + 3 * j + k)
private def block (r : ℕ) := [2 * r + 2, 2 * r + 3]
private def route (rs : List ℕ) := 0 :: (rs.flatMap block ++ [1])
private def choices (n : ℕ) := List.product (List.range n) (List.range 3)
private def triples (N : ℕ) : List Rec :=
  (((List.range N).product (List.range N)).filter fun e => decide (e.1 ≠ e.2)).map
    fun e => (e.1, e.2, 1)
private abbrev order (n : ℕ) (es : Edges) := 2 * (n + 3 * es.length) + 2
private def network (n : ℕ) (es : Edges) : Input :=
  (order n es, triples (order n es), 0, 1,
    (choices n).map fun e => route (keys n es e.1 e.2))

private theorem mem_keys {n v k r : ℕ} {es : Edges} :
    r ∈ keys n es v k ↔ r = v ∨ ∃ j < es.length, incident es v j ∧ n + 3 * j + k = r := by
  simp [keys, and_assoc]

private theorem keys_good {n v k : ℕ} (es : Edges) (hv : v < n) (hk : k < 3) :
    (keys n es v k).Nodup ∧ ∀ r ∈ keys n es v k, r < n + 3 * es.length := by
  constructor
  · rw [keys, List.nodup_cons]
    refine ⟨?_, (List.nodup_range.filter _).map_on ?_⟩
    · intro h; obtain ⟨j, -, e⟩ := List.mem_map.mp h; omega
    · intro a _ b _ he; omega
  · intro r hr
    rcases mem_keys.mp hr with rfl | ⟨j,hj,_,rfl⟩ <;> omega

private theorem in_blocks {u : ℕ} {rs : List ℕ} :
    u ∈ rs.flatMap block ↔ ∃ r ∈ rs, u = 2*r+2 ∨ u = 2*r+3 := by simp [block]

private theorem route_good {N : ℕ} {rs : List ℕ} (hn : rs.Nodup) (hb : ∀ r ∈ rs, r < N) :
    (route rs).Nodup ∧ ∀ u ∈ route rs, u < 2 * N + 2 := by
  have h0 : 0 ∉ rs.flatMap block := by simp [block]
  have h1 : 1 ∉ rs.flatMap block := by
    intro h; obtain ⟨r, _, hr⟩ := in_blocks.mp h; omega
  have h : (rs.flatMap block).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun r _ => by simp [block], hn.imp ?_⟩
    intro r s hrs u hu h'u
    simp [block] at hu h'u; omega
  constructor
  · rw [route, List.nodup_cons, List.nodup_append]
    exact ⟨by rw [List.mem_append]; simp only [h0, false_or]; decide,
      h, by simp, fun a ha b hb e => h1 (by simpa [e, List.mem_singleton.mp hb] using ha)⟩
  · intro u hu
    simp only [route, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | h' | rfl <;> try omega
    obtain ⟨r, hr, e⟩ := in_blocks.mp h'
    have := hb _ hr
    omega

private theorem arc_list (n : ℕ) (es : Edges) :
    arcs (toParent (network n es)) = (((List.range (order n es)).product
      (List.range (order n es))).filter fun e => decide (e.1 ≠ e.2)) := by
  simp [arcs, toParent, network, triples, Function.comp_def]

private theorem arc_mem {n u v : ℕ} {es : Edges} :
    (u, v) ∈ arcs (toParent (network n es)) ↔
      u < order n es ∧ v < order n es ∧ u ≠ v := by
  rw [arc_list]; simp [and_assoc]

private theorem networkWF (n : ℕ) (es : Edges) : WellFormed (network n es) := by
  refine ⟨⟨?_,fun e he => arc_mem.mp he⟩, ?_, by simp [toParent, network, order],
    by simp [toParent, network, order], by change (0 : ℕ) ≠ 1; decide, ?_, Nat.zero_lt_one⟩
  · rw [arc_list]; exact (List.nodup_range.product List.nodup_range).filter _
  · intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact Nat.zero_lt_one
  · intro p hp
    change p ∈ (choices n).map (fun e => route (keys n es e.1 e.2)) at hp
    obtain ⟨⟨v,k⟩, h, rfl⟩ := List.mem_map.mp hp
    have hv := List.mem_product.mp h
    obtain ⟨hn, hb⟩ := keys_good es (List.mem_range.mp hv.1) (List.mem_range.mp hv.2)
    obtain ⟨hp, hu⟩ := route_good hn hb
    refine ⟨hu, (path_iff ..).mpr ⟨by simp [route], hp, (chain_iff ..).mp ?_⟩⟩
    exact (List.Pairwise.imp_of_mem
      (fun ha hb hne => arc_mem.mpr ⟨hu _ ha, hu _ hb, hne⟩) hp).isChain

private theorem route_arc (rs : List ℕ) (r : ℕ) :
    (2*r+2,2*r+3) ∈ steps (route rs) ↔ r ∈ rs := by
  constructor
  · intro h
    have hm := (List.of_mem_zip h).1
    simp only [route, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> try omega
    obtain ⟨j,hj,h⟩ := in_blocks.mp h
    rwa [show r = j by omega]
  · have aux (l : List ℕ) (a : ℕ) (h : r ∈ l) :
        (2*r+2,2*r+3) ∈ steps (a :: (l.flatMap block ++ [1])) := by
      induction l generalizing a with
      | nil => simp at h
      | cons j l ih =>
        change _ ∈ (a,2*j+2) :: (2*j+2,2*j+3) :: steps ((2*j+3) :: (l.flatMap block ++ [1]))
        rcases List.mem_cons.mp h with rfl | h
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih _ h))
    exact aux rs 0

private theorem charge {rs : List ℕ} (hne : rs ≠ []) {u v : ℕ} (he : (u, v) ∈ steps (route rs)) :
    (if 2 ≤ u then (u-2)/2 else (v-2)/2) ∈ rs := by
  have hv := (List.of_mem_zip he).2
  have h' : u ∈ (route rs).dropLast := by rw [zip_eq] at he; exact (List.of_mem_zip he).1
  have dr : (route rs).dropLast = 0 :: rs.flatMap block := by
    change ((0 :: rs.flatMap block) ++ [1]).dropLast = _
    rw [List.dropLast_concat]
  rw [dr, List.mem_cons] at h'
  change v ∈ rs.flatMap block ++ [1] at hv
  rw [List.mem_append, List.mem_singleton] at hv
  split
  · rcases h' with h | h
    · omega
    obtain ⟨r,hr,e⟩ := in_blocks.mp h
    rwa [show (u-2)/2 = r by omega]
  · rcases hv with h | h
    · obtain ⟨r,hr,e⟩ := in_blocks.mp h
      rwa [show (v-2)/2 = r by omega]
    · obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil hne
      change (u, v) ∈ (0,2*r+2) :: steps ((2*r+2) :: (2*r+3) :: (rs.flatMap block ++ [1])) at he
      rcases List.mem_cons.mp he with e | e
      · simp at e; omega
      · have hh := (List.of_mem_zip e).1
        have hu : u ≠ 1 := by
          rcases h' with h' | h'
          · omega
          obtain ⟨j, _, h''⟩ := in_blocks.mp h'; omega
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hh
        rcases hh with hh | hh | hh | hh <;> try omega
        obtain ⟨s, _, hs⟩ := in_blocks.mp hh
        omega

private abbrev pick (n v k : ℕ) := (choices n).idxOf (v,k)

private theorem choice_mem {n v k : ℕ} : (v,k) ∈ choices n ↔ v < n ∧ k < 3 := by
  simp [choices]

private theorem choice_sum (n : ℕ) (es : Edges) (f : List ℕ → ℕ → ℚ) :
    (∑ j ∈ Finset.range (paths (network n es)).length, f (pathAt (network n es) j) j) =
      ∑ v ∈ Finset.range n, ∑ k ∈ Finset.range 3, f (route (keys n es v k)) (pick n v k) := by
  have hn : (choices n).Nodup := List.nodup_range.product List.nodup_range
  have hlen : (paths (network n es)).length = (choices n).length := by simp [paths, network]
  have hm (e : Edge) : e ∈ Finset.range n ×ˢ Finset.range 3 ↔ e ∈ choices n := by
    rcases e with ⟨v,k⟩; simp only [choice_mem, Finset.mem_product, Finset.mem_range]
  rw [hlen]
  let g := fun e : Edge => f (route (keys n es e.1 e.2)) (pick n e.1 e.2)
  refine Eq.trans ?_ (Finset.sum_product (Finset.range n) (Finset.range 3) g)
  symm
  refine Finset.sum_bij (fun e _ => (choices n).idxOf e) ?_ ?_ ?_ ?_
  · exact fun e he => Finset.mem_range.mpr (List.idxOf_lt_length_of_mem ((hm e).mp he))
  · intro a ha b hb he
    have h := List.getElem?_idxOf ((hm a).mp ha)
    rw [he, List.getElem?_idxOf ((hm b).mp hb)] at h
    exact (Option.some.inj h).symm
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨_, (hm _).mpr (List.getElem_mem hj'), hn.idxOf_getElem j hj'⟩
  · intro e he
    simp only [pathAt, paths, network, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_idxOf ((hm e).mp he), Option.map_some, Option.getD_some]
    rfl

private def load (n : ℕ) (es : Edges) (q : ℕ → ℚ) (r : ℕ) :=
  ∑ v ∈ Finset.range n, ∑ k ∈ Finset.range 3,
    if r ∈ keys n es v k then q (pick n v k) else 0

private theorem networkFlow (n : ℕ) (es : Edges) (q : ℕ → ℚ) (u v : ℕ) :
    pathFlow (toParent (network n es)) q u v =
      ∑ a ∈ Finset.range n, ∑ k ∈ Finset.range 3,
        if (u,v) ∈ steps (route (keys n es a k)) then q (pick n a k) else 0 := by
  rw [pathFlow, Finset.sum_filter]
  exact choice_sum n es fun p j => if (u,v) ∈ steps p then q j else 0

private theorem load_le {n : ℕ} {es : Edges} {q : ℕ → ℚ} (hv : valid (network n es) q)
    (r : ℕ) (hr : r < n + 3 * es.length) : load n es q r ≤ 1 := by
  have hm : (2*r+2,2*r+3) ∈ arcs (toParent (network n es)) :=
    arc_mem.mpr (by unfold order; omega)
  obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
  have hf := hv.1 a ha
  have h1 : a.2.2 = 1 := by obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; rfl
  have hu : a.1 = 2*r+2 := congrArg Prod.fst e
  have hw : a.2.1 = 2*r+3 := congrArg Prod.snd e
  simpa only [hu, hw, h1, Nat.cast_one, networkFlow, route_arc, load] using hf

private theorem drop_route (rs : List ℕ) : (route rs).dropLast = 0 :: rs.flatMap block := by
  change ((0 :: rs.flatMap block) ++ [1]).dropLast = _
  rw [List.dropLast_concat]

private theorem valid_load {n : ℕ} {es : Edges} {q : ℕ → ℚ} (hq : ∀ j, 0 ≤ q j)
    (hl : ∀ r, load n es q r ≤ 1) : valid (network n es) q := by
  constructor
  · intro a ha
    obtain ⟨⟨u,v⟩, -, rfl⟩ := List.mem_map.mp ha
    change pathFlow _ _ u v ≤ ((1 : ℕ) : ℚ)
    rw [networkFlow, Nat.cast_one]
    refine le_trans ?_ (hl (if 2 ≤ u then (u-2)/2 else (v-2)/2))
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => ?_
    by_cases he : (u,v) ∈ steps (route (keys n es x k))
    · rw [ite_eq_left he, ite_eq_left (charge (by simp [keys]) he)]
    · rw [ite_eq_right he]
      split_ifs <;> first | exact hq _ | exact le_rfl
  · intro p _ v _ hs ht
    change v ≠ 0 at hs
    change v ≠ 1 at ht
    unfold incoming outgoing total
    rw [choice_sum n es (fun p j => if v ∈ p.tail then q j else 0),
      choice_sum n es (fun p j => if v ∈ p.dropLast then q j else 0)]
    simp only [drop_route, List.mem_cons, hs, false_or]
    simp [route, ht]

private theorem networkValue (n : ℕ) (es : Edges) (q : ℕ → ℚ) :
    value (network n es) q = ∑ v ∈ Finset.range n, ∑ k ∈ Finset.range 3, q (pick n v k) := by
  change total _ q List.tail 1 - total _ q List.dropLast 1 = _
  unfold total
  rw [choice_sum n es (fun p j => if 1 ∈ p.tail then q j else 0),
    choice_sum n es (fun p j => if 1 ∈ p.dropLast then q j else 0)]
  have h (rs : List ℕ) : 1 ∉ (route rs).dropLast := by
    rw [drop_route, List.mem_cons, in_blocks]
    rintro (h | ⟨a, _, h⟩) <;> omega
  have h' (rs : List ℕ) : 1 ∈ (route rs).tail := by simp [route]
  simp only [h, h', ↓reduceIte, Finset.sum_const_zero, sub_zero]

private theorem loadVertex {n v : ℕ} (es : Edges) (q : ℕ → ℚ) (hv : v < n) :
    load n es q v = ∑ k ∈ Finset.range 3, q (pick n v k) := by
  have h (a k : ℕ) : v ∈ keys n es a k ↔ v = a := by
    rw [mem_keys]
    exact or_iff_left (by rintro ⟨j, -, -, e⟩; omega)
  simp only [load, h]
  rw [Finset.sum_comm]
  simp [hv]

private theorem loadEdge {n j k : ℕ} {es : Edges} (q : ℕ → ℚ) (hj : j < es.length)
    (hk : k < 3) (ha : (edgeAt es j).1 < n) (hb : (edgeAt es j).2 < n)
    (hne : (edgeAt es j).1 ≠ (edgeAt es j).2) :
    load n es q (n + 3 * j + k) = q (pick n (edgeAt es j).1 k) + q (pick n (edgeAt es j).2 k) := by
  have h (v : ℕ) (hv : v < n) (c : ℕ) (hc : c < 3) :
      n + 3*j + k ∈ keys n es v c ↔ k = c ∧ incident es v j := by
    rw [mem_keys]
    constructor
    · rintro (e | ⟨j', -, hm, e⟩)
      · omega
      · exact ⟨by omega, by rwa [show j = j' by omega]⟩
    · rintro ⟨rfl, he⟩; exact Or.inr ⟨j, hj, he, rfl⟩
  calc
    _ = ∑ v ∈ Finset.range n, ((if v = (edgeAt es j).1 then q (pick n v k) else 0) +
        if v = (edgeAt es j).2 then q (pick n v k) else 0) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have e : (∑ c ∈ Finset.range 3,
          if n + 3*j+k ∈ keys n es v c then q (pick n v c) else 0) =
          if incident es v j then q (pick n v k) else 0 := by
        rw [Finset.sum_eq_single k]
        · simp only [h v (Finset.mem_range.mp hv) k hk, true_and]
        · intro c hc hne'
          exact ite_eq_right fun hh =>
            hne' ((h v (Finset.mem_range.mp hv) c (Finset.mem_range.mp hc)).mp hh).1.symm
        · simp [hk]
      rw [e]
      unfold incident
      split_ifs <;> simp_all only [add_zero, zero_add] <;> grind
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr ha), ite_eq_left (Finset.mem_range.mpr hb)]

private def good (n : ℕ) (es : Edges) := ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private theorem load_bounds {n : ℕ} {es : Edges} (h : good n es) {q : ℕ → ℚ}
    (hs : ∀ v < n, ∑ k ∈ Finset.range 3, q (pick n v k) ≤ 1)
    (hc : ∀ e ∈ es, ∀ k < 3, q (pick n e.1 k) + q (pick n e.2 k) ≤ 1) :
    ∀ r, load n es q r ≤ 1 := by
  intro r
  by_cases hv : r < n
  · rw [loadVertex es q hv]; exact hs r hv
  by_cases he : r < n + 3 * es.length
  · let j := (r-n)/3
    let k := (r-n)%3
    have hj : j < es.length := by unfold j; omega
    have hk : k < 3 := by unfold k; omega
    have hm : edgeAt es j ∈ es := by simp [edgeAt, List.getD_eq_getElem?_getD, hj]
    obtain ⟨ha,hb,hn⟩ := h _ hm
    rw [show r = n + 3*j+k by unfold j k; omega, loadEdge q hj hk ha hb hn]
    exact hc _ hm k hk
  · refine le_trans (b := (0 : ℚ)) ?_ zero_le_one
    apply le_of_eq
    refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun k hk => ite_eq_right fun hr => ?_
    exact he ((keys_good es (Finset.mem_range.mp hv) (Finset.mem_range.mp hk)).2 r hr)

private theorem unitBound {n : ℕ} {es : Edges} {q : ℕ → ℚ} (hv : valid (network n es) q)
    (v : ℕ) (h : v < n) : ∑ k ∈ Finset.range 3, q (pick n v k) ≤ 1 :=
  (loadVertex es q h).symm.trans_le (load_le hv v (by omega))

private theorem valueBound {n : ℕ} {es : Edges} {q : ℕ → ℚ} (hv : valid (network n es) q) :
    value (network n es) q ≤ n := by
  rw [networkValue]
  calc
    _ ≤ ∑ _v ∈ Finset.range n, (1 : ℚ) :=
      Finset.sum_le_sum fun v h => unitBound hv v (Finset.mem_range.mp h)
    _ = _ := by simp

private theorem colour_iff {n : ℕ} {es : Edges} (h : good n es) :
    NoIntegralityGapFeasible (network n es) ↔ ∃ c : ℕ → Fin 3, ColProper c es := by
  rw [gap_iff (networkWF n es)]
  constructor
  · rintro ⟨g, hg, ho⟩
    let q : ℕ → ℚ := fun _ => 1/3
    have hq : ∀ j, 0 ≤ q j := by intro; norm_num [q]
    have hv : valid (network n es) q := valid_load hq (load_bounds h
      (fun v _ => by norm_num [q]) (fun e _ k _ => by norm_num [q]))
    have hval : value (network n es) q = n := by
      rw [networkValue]; simp [q]
    have ht := (hval.symm.trans_le (ho q hq hv)).antisymm (valueBound hg)
    have hone (v : ℕ) (hv : v < n) : ∑ k ∈ Finset.range 3, rat g (pick n v k) = 1 := by
      apply (Finset.sum_eq_sum_iff_of_le (s := Finset.range n)
        (g := fun _ => (1 : ℚ)) (fun v hv => unitBound hg v (Finset.mem_range.mp hv))).mp
        _ v (Finset.mem_range.mpr hv)
      rw [← networkValue n es, ← ht]; simp
    have chooseC (v : ℕ) : ∃ c : Fin 3, v < n → 1 ≤ rat g (pick n v c) := by
      by_cases hv : v < n
      · obtain ⟨k,hk,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (show (∑ k ∈ Finset.range 3, rat g (pick n v k)) ≠ 0 by rw [hone v hv]; norm_num)
        refine ⟨⟨k,Finset.mem_range.mp hk⟩, fun _ => ?_⟩
        have hg' : g (pick n v k) ≠ 0 := by exact_mod_cast hne
        change (1 : ℚ) ≤ (g (pick n v k) : ℚ)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg'
      · exact ⟨0,fun h => (hv h).elim⟩
    choose c hc using chooseC
    refine ⟨c, fun e he heq => ?_⟩
    obtain ⟨a,b,hn⟩ := h e he
    obtain ⟨j,hj,ej⟩ := List.getElem_of_mem he
    have ee : edgeAt es j = e := by simp [edgeAt, List.getD_eq_getElem?_getD, hj, ej]
    have hw := load_le hg (n + 3*j + (c e.2).val) (by omega)
    rw [loadEdge _ hj (c e.2).isLt (by rwa [ee]) (by rwa [ee]) (by rwa [ee]), ee] at hw
    have ha := hc e.1 a
    rw [heq] at ha
    linarith [hc e.2 b]
  · rintro ⟨c,hc⟩
    let g := fun j => if (edgeAt (choices n) j).2 = (c (edgeAt (choices n) j).1).val then 1 else 0
    have hw (v k : ℕ) (hv : v < n) (hk : k < 3) :
        rat g (pick n v k) = if k = (c v).val then 1 else 0 := by
      have hm := choice_mem.mpr ⟨hv,hk⟩
      simp [rat, g, pick, edgeAt, List.getD_eq_getElem?_getD, List.getElem?_idxOf hm]
    have hs (v : ℕ) (hv : v < n) : ∑ k ∈ Finset.range 3, rat g (pick n v k) = 1 := by
      refine Eq.trans (b := ∑ k ∈ Finset.range 3, if k = (c v).val then (1 : ℚ) else 0)
        (Finset.sum_congr rfl fun k hk => hw v k hv (Finset.mem_range.mp hk)) ?_
      simp [(c v).isLt]
    refine ⟨g, valid_load (fun _ => Nat.cast_nonneg _) (load_bounds h
      (fun v hv => (hs v hv).le) ?_), fun q _ hq => (valueBound hq).trans_eq ?_⟩
    · intro e he k hk
      obtain ⟨ha,hb,_⟩ := h e he
      rw [hw _ _ ha hk, hw _ _ hb hk]
      have hne : (c e.1).val ≠ (c e.2).val := fun hh => hc _ he (Fin.ext hh)
      split_ifs <;> norm_num
      grind
    · rw [networkValue, Finset.sum_eq_card_nsmul (fun v hv => hs v (Finset.mem_range.mp hv))]
      simp

/-! ### Polynomial-time construction of the network -/

private theorem productRaw {A : Type} [BitstringEncoding A] {f g : A → List ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => (f a).product (g a) :=
  hf.listFlatMap (f := fun a i => (g a).map (Prod.mk i))
    ((fst.comp hg).listMap (f := fun z j => (z.2,j)) ((fst.comp snd).pair snd))

private theorem routeRaw : PolyRaw route := by
  have hm : PolyRaw fun z : List ℕ × ℕ => 2 * z.2 := ((const 2).pair snd).comp mulRaw
  have h : PolyRaw fun z : List ℕ × ℕ => block z.2 :=
    ((hm.pair (const 2)).comp addRaw).cons ((hm.pair (const 3)).comp addRaw).singleton
  exact (const 0).cons ((PolyRaw.id.listFlatMap (f := fun _ => block) h).append (const [1]))

private theorem keysRaw : PolyRaw fun z : (ℕ × Edges) × Edge => keys z.1.1 z.1.2 z.2.1 z.2.2 := by
  let A := (ℕ × Edges) × Edge
  have hn := (fst (α := ℕ × Edges) (β := Edge)).comp fst
  have he := (fst (α := ℕ × Edges) (β := Edge)).comp snd
  have hv := (snd (α := ℕ × Edges) (β := Edge)).comp fst
  have hk := (snd (α := ℕ × Edges) (β := Edge)).comp snd
  have hj := snd (α := A) (β := ℕ)
  have ha := ((fst.comp he).pair hj).comp (getRaw (0,0))
  have hf := filterRaw (A := A) (B := ℕ) (p := fun z j => incident z.1.2 z.2.1 j)
    (he.comp rangeLength) (by
      have h := (eqTest (fst.comp hv) (ha.comp fst)).not.and
        (eqTest (fst.comp hv) (ha.comp snd)).not
      exact h.not.congr fun z => by unfold incident; tauto)
  have h3 := ((const 3).pair hj).comp mulRaw
  exact hv.cons (hf.listMap (f := fun z j => z.1.1 + 3*j + z.2.2)
    ((((fst.comp hn).pair h3).comp addRaw).pair (fst.comp hk) |>.comp addRaw))

private def padded (z : Bits × Edges) := 4 * z.1.length
private def make (z : Bits × Edges) := network (padded z) z.2

private theorem makeRaw : PolyRaw make := by
  let A := Bits × Edges
  have he := snd (α := Bits) (β := Edges)
  have hn : PolyRaw padded := ((const 4).pair (fst.comp PolyRaw.length)).comp mulRaw
  have hN : PolyRaw fun z : A => order (padded z) z.2 := by
    have h3 := ((const 3).pair (he.comp PolyRaw.length)).comp mulRaw
    have h := ((const 2).pair ((hn.pair h3).comp addRaw)).comp mulRaw
    exact (h.pair (const 2)).comp addRaw
  have lengths (z : A) : z.1.length ≤ (bitEncode z).length ∧ z.2.length ≤ (bitEncode z).length := by
    rw [encode_prod, List.length_append, length_delimit]
    have := length_le_encode_list z.1
    have := length_le_encode_list z.2
    omega
  have hv := hn.range (4 * Polynomial.X) fun z => by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, padded]
    exact Nat.mul_le_mul_left _ (lengths z).1
  have hw := hN.range (2 * (4 * Polynomial.X + 3 * Polynomial.X) + 2) fun z => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, order, padded]
    obtain ⟨h₁,h₂⟩ := lengths z
    omega
  have hed := filterRaw (A := A) (B := Edge) (p := fun _ e => e.1 ≠ e.2) (productRaw hw hw)
    (eqTest (snd.comp fst) (snd.comp snd)).not
  have ha : PolyRaw fun z : A => triples (order (padded z) z.2) :=
    hed.listMap (f := fun (_ : A) (e : Edge) => (e.1, e.2, (1 : ℕ)))
      ((snd.comp fst).pair ((snd.comp snd).pair (const 1)))
  have hch : PolyRaw fun z : A => choices (padded z) := productRaw hv (const (List.range 3))
  have hp := hch.listMap (f := fun z e => route (keys (padded z) z.2 e.1 e.2))
    ((((fst.comp (hn.pair he)).pair snd).comp keysRaw).comp routeRaw)
  exact hN.pair (ha.pair ((const 0).pair ((const 1).pair hp)))

open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness (target gad convF_encodeE reduceCol_range colorable_target_iff
  wellFormed_target)
open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.Complexity.Karp (encodeE edgeBits encodeE_eq col3Dec col3Dec_encodeE_eq_true
  colorable_iff_exists_colProper isPolyTime_reduceCol reduceCol satDec_eq_col3Dec_reduceCol)

private def readEdges (x : Bits) :=
  (bitDecode (α := GraphColoringInstance) (convF x)).elim ([] : Edges) (fun z => z.2.1)

private def convert (x : Bits) := bitEncode (make (x, readEdges x))

private theorem convertPoly : IsPolyTime convert := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  have hc : PolyCanonical GraphColoringInstance := polyCanonical_prod hn
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn)
  have hi : PolyDecodable GraphColoringInstance := polyDecodable_prod hd
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd)
  have hp : PolyRaw fun z : GraphColoringInstance => z.2.1 := snd.comp fst
  have he : PolyRaw readEdges := of_bits (isPolyTime_convF.comp (hp.decodeElim hc hi []))
  exact ((PolyRaw.id.pair he).comp makeRaw).isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem convert_correct {n : ℕ} {es : Edges} (h : good n es) :
    col3Dec (encodeE n es) = pathConstrainedFlowIntegralityGapDec (convert (encodeE n es)) := by
  have hb (e) (he : e ∈ es) := h e he
  have h0 : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := wellFormed_target h0
  have hg : good (n + 3 * es.length) (gad n es) := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hl : es.length ≤ (edgeBits es).length := by
    clear hw hg h0 hb h
    induction es with
    | nil => simp
    | cons e es ih => simp only [edgeBits, List.flatMap_cons, List.length_append,
        List.length_replicate, List.length_cons] at *; omega
  have hn : n + 3 * es.length ≤ 4 * (encodeE n es).length := by
    rw [encodeE_eq, List.length_append, List.length_cons, List.length_replicate]; omega
  have hp : good (4 * (encodeE n es).length) (gad n es) := by
    intro e he
    obtain ⟨ha,hb,hd⟩ := hg _ he
    exact ⟨ha.trans_le hn, hb.trans_le hn, hd⟩
  have he : readEdges (encodeE n es) = gad n es := by
    rw [readEdges, convF_encodeE, bitDecode_bitEncode]; rfl
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right h0, convert, he]
  simp only [pathConstrainedFlowIntegralityGapDec, bitDecode_bitEncode, decide_eq_true_eq]
  unfold make padded
  rw [and_iff_right (networkWF _ _), colour_iff hp, ← colorable_target_iff h]
  exact colorable_iff_exists_colProper hg

private theorem satDec_polyManyOneRed_gap :
    PolyManyOneRed Cslib.CookLevin.satDec pathConstrainedFlowIntegralityGapDec := by
  refine ⟨convert ∘ reduceCol, isPolyTime_reduceCol.comp convertPoly, fun x => ?_⟩
  rw [Function.comp_apply, satDec_eq_col3Dec_reduceCol]
  obtain ⟨n, es, e, h⟩ := reduceCol_range x
  rw [e]
  exact convert_correct h

/-- **Whether the best rational path-constrained flow fails to exceed the best integral one is
NP-complete.** Source: Garey and Johnson (1979), [ND34], comment (Prömel, 1978). -/
public theorem pathConstrainedFlowIntegralityGap_npComplete :
    pathConstrainedFlowIntegralityGapDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pathConstrainedFlowIntegralityGapDec :=
  ⟨memNP, NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_gap⟩

end MetaMathlibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGap
