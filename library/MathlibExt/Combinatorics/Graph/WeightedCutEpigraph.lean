/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# One-hot epigraphs of weighted multiway cuts

Give each edge an index and list its endpoints in either order. For instance, the indices
of a complete loopless graph can be the pairs `(i,j)` with `i < j`: do not list both orders.
Repeating an index's endpoints at a different index models a parallel edge.

The separation indicator is the least upper bound of the one-sided differences of two
one-hot rows. Thus continuous edge variables suffice, although the rows must remain binary.
The threshold equivalence allows arbitrary additional conditions on the rows; `Quotas`
specializes these to two-sided linear bounds. Contraction preserves both charges and cost
on pullbacks of block labelings, not on arbitrary vertex labelings.

The edge constraints are those of the DataSAIL integer program: R. Joeres, D. B. Blumenthal and
O. V. Kalinina, *Data splitting to avoid information leakage with DataSAIL*, Nature Communications
16 (2025), Eqs. (12)–(18).
-/

@[expose] public section

noncomputable section

namespace WeightedMultiwayCut

open Finset

variable {V K E : Type*}

/-- The indicator row of a labeling `f`: `row f v k = 1` if `k = f v`, and `0` otherwise. -/
def row [DecidableEq K] (f : V → K) (v : V) (k : K) : ℝ := if k = f v then 1 else 0

/-- All entries are binary, and each row sums to one. -/
def OneHot [Fintype K] (x : V → K → ℝ) : Prop :=
  (∀ v k, x v k = 0 ∨ x v k = 1) ∧ ∀ v, ∑ k, x v k = 1

/-- The binary and row-sum constraints characterize the indicator matrices of labelings,
including when the vertex or label type is empty. -/
theorem oneHot_iff [Fintype K] [DecidableEq K] (x : V → K → ℝ) :
    OneHot x ↔ ∃ f : V → K, x = row f := by
  classical
  constructor
  · rintro ⟨hbit, hsum⟩
    have hs (v : V) : ∃ t : K, ∀ k, x v k = if k = t then 1 else 0 := by
      let s := univ.filter fun k => x v k = 1
      have hv (k : K) : x v k = if x v k = 1 then 1 else 0 := by
        rcases hbit v k with h | h <;> simp [h]
      have hc : (s.card : ℝ) = 1 := calc
        _ = ∑ k, (if x v k = 1 then 1 else 0 : ℝ) := by simp [s, sum_boole]
        _ = ∑ k, x v k := sum_congr rfl fun k _ => (hv k).symm
        _ = 1 := hsum v
      obtain ⟨t, ht⟩ := card_eq_one.mp (show s.card = 1 by exact_mod_cast hc)
      refine ⟨t, fun k => ?_⟩
      have hk : x v k = 1 ↔ k = t := calc
        _ ↔ k ∈ s := by simp [s]
        _ ↔ k = t := by rw [ht, mem_singleton]
      simpa only [hk] using hv k
    exact ⟨fun v => (hs v).choose, funext fun v => funext (hs v).choose_spec⟩
  · rintro ⟨f, rfl⟩
    constructor
    · intro v k
      by_cases h : k = f v <;> simp [row, h]
    · intro v
      simp [row]

/-- The charge multiplier for an edge: zero for equal labels, one otherwise. -/
def separation [DecidableEq K] (a b : K) : ℝ := if a = b then 0 else 1

/-- Swapping the two endpoints does not affect their separation. -/
theorem separation_comm [DecidableEq K] (a b : K) : separation a b = separation b a := by
  by_cases h : a = b
  · subst b
    rfl
  · simp [separation, h, Ne.symm h]

/-- Any injective renaming of labels preserves separation. -/
theorem separation_relabel [DecidableEq K] {L : Type*} [DecidableEq L] {g : K → L}
    (hg : Function.Injective g) (a b : K) : separation (g a) (g b) = separation a b := by
  simp only [separation, hg.eq_iff]

/-- The epigraph condition: `x (l e) k - x (r e) k ≤ z e` for every edge `e` and label `k`. No
reverse inequality, integrality, or upper bound on the edge variable is part of the definition. -/
def Epigraph (l r : E → V) (x : V → K → ℝ) (z : E → ℝ) : Prop :=
  ∀ e k, x (l e) k - x (r e) k ≤ z e

/-- On indicator rows the least feasible edge vector is exactly the separation vector.
The coordinate selected at the first endpoint witnesses the required lower bound. -/
theorem epigraph_row_iff [DecidableEq K] (l r : E → V) (f : V → K) (z : E → ℝ) :
    Epigraph l r (row f) z ↔ ∀ e, separation (f (l e)) (f (r e)) ≤ z e := by
  constructor
  · intro hz e
    have h := hz e (f (l e))
    by_cases he : f (l e) = f (r e) <;> simpa [row, separation, he] using h
  · intro hz e k
    by_cases he : f (l e) = f (r e)
    · simpa [row, separation, he] using hz e
    · have h : row f (l e) k - row f (r e) k ≤ 1 := by
        unfold row
        split_ifs <;> norm_num
      exact h.trans (by simpa [separation, he] using hz e)

/-- Reversing endpoints gives the same feasible epigraph for any one-hot matrix. -/
theorem epigraph_swap_iff [Fintype K] (l r : E → V) {x : V → K → ℝ}
    (hx : OneHot x) (z : E → ℝ) : Epigraph l r x z ↔ Epigraph r l x z := by
  classical
  obtain ⟨f, rfl⟩ := (oneHot_iff x).mp hx
  simp only [epigraph_row_iff]
  apply forall_congr'
  intro e
  rw [separation_comm (f (l e)) (f (r e))]

/-- The cut cost of a labeling `f`: `∑ₑ w e · separation (f (l e)) (f (r e))`, where the separation
is `0` for equal labels and `1` otherwise. -/
def cost [Fintype E] [DecidableEq K] (l r : E → V) (w : E → ℝ) (f : V → K) : ℝ :=
  ∑ e, w e * separation (f (l e)) (f (r e))

/-- Nonnegative weights make the cost of a labeling a lower bound for every epigraph
objective above its rows. -/
theorem cost_le [Fintype E] [DecidableEq K] (l r : E → V) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (f : V → K) {z : E → ℝ} (hz : Epigraph l r (row f) z) :
    cost l r w f ≤ ∑ e, w e * z e :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ((epigraph_row_iff l r f z).mp hz e) (hw e)

/-- The same thresholds are achievable by labelings and by the epigraph formulation, for
any side condition on the rows and nonnegative weights. No feasibility hypothesis is needed. -/
theorem threshold_iff [Fintype E] [Fintype K] [DecidableEq K] (l r : E → V) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (P : (V → K → ℝ) → Prop) (t : ℝ) :
    (∃ f, P (row f) ∧ cost l r w f ≤ t) ↔
      ∃ x z, OneHot x ∧ P x ∧ Epigraph l r x z ∧ ∑ e, w e * z e ≤ t := by
  constructor
  · rintro ⟨f, hP, ht⟩
    exact ⟨row f, fun e => separation (f (l e)) (f (r e)), (oneHot_iff _).mpr ⟨f, rfl⟩,
      hP, (epigraph_row_iff ..).mpr (fun _ => le_rfl), ht⟩
  · rintro ⟨x, z, hx, hP, hz, ht⟩
    obtain ⟨f, rfl⟩ := (oneHot_iff x).mp hx
    exact ⟨f, hP, (cost_le l r hw f hz).trans ht⟩

/-- For nonnegative weights `w`, finite vertices and labels, and a condition `P` met by the rows
of some labeling, there is a labeling `f` with `P (row f)` whose cost is at most `∑ₑ w e · z e` for
every one-hot `x` with `P x` and every `z` with `Epigraph l r x z`. -/
theorem exists_minimum [Fintype E] [Finite V] [Fintype K] [DecidableEq K]
    (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (P : (V → K → ℝ) → Prop)
    (hne : ∃ f, P (row f)) : ∃ f, P (row f) ∧ ∀ x z, OneHot x → P x →
      Epigraph l r x z → cost l r w f ≤ ∑ e, w e * z e := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let feasible : Finset (V → K) := univ.filter fun f => P (row f)
  have hm (f : V → K) : f ∈ feasible ↔ P (row f) := by simp [feasible]
  obtain ⟨g, hg⟩ := hne
  have hne' : (feasible.image (cost l r w)).Nonempty :=
    ⟨_, mem_image.mpr ⟨g, (hm g).mpr hg, rfl⟩⟩
  obtain ⟨f, hf, hval⟩ := mem_image.mp (min'_mem _ hne')
  refine ⟨f, (hm f).mp hf, ?_⟩
  intro x z hx hP hz
  obtain ⟨g, rfl⟩ := (oneHot_iff x).mp hx
  refine le_trans ?_ (cost_le l r hw g hz)
  rw [hval]
  exact min'_le _ _ (mem_image.mpr ⟨g, (hm g).mpr hP, rfl⟩)

/-- For nonnegative weights `w`, an edge vector `z` in the epigraph of `row f` that minimizes
`∑ₑ w e · z e` among the edge vectors in that epigraph equals the separation
`separation (f (l i)) (f (r i))` on every edge `i` with `0 < w i`. -/
theorem tight_of_minimizes [Fintype E] [DecidableEq K] (l r : E → V) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (f : V → K) {z : E → ℝ} (hz : Epigraph l r (row f) z)
    (hmin : ∀ y, Epigraph l r (row f) y → ∑ e, w e * z e ≤ ∑ e, w e * y e)
    (i : E) (hi : 0 < w i) : z i = separation (f (l i)) (f (r i)) := by
  let d := fun e => separation (f (l e)) (f (r e))
  have hd : ∀ e, d e ≤ z e := (epigraph_row_iff l r f z).mp hz
  have hmin' := hmin d ((epigraph_row_iff l r f d).mpr fun _ => le_rfl)
  refine le_antisymm (le_of_not_gt fun h => ?_) (hd i)
  exact (not_lt_of_ge hmin') (sum_lt_sum
    (fun e _ => mul_le_mul_of_nonneg_left (hd e) (hw e))
    ⟨i, mem_univ i, mul_lt_mul_of_pos_left h hi⟩)

variable {A B T : Type*}

/-- Push a weight forward by **summing** all entries over each fiber. -/
def fiberWeight [Fintype A] [DecidableEq B] (q : A → B) (w : A → ℝ) (b : B) : ℝ :=
  ∑ a, if q a = b then w a else 0

/-- Sums over fibers preserve nonnegativity. -/
theorem fiberWeight_nonneg [Fintype A] [DecidableEq B] (q : A → B) {w : A → ℝ}
    (hw : ∀ a, 0 ≤ w a) (b : B) : 0 ≤ fiberWeight q w b := by
  apply sum_nonneg
  intro a _
  split_ifs <;> simp [hw]

/-- Pairing pushed-forward weights with a block coefficient equals pairing the original
weights with its pullback. Empty fibers contribute zero. -/
theorem sum_fiberWeight_mul [Fintype A] [Fintype B] [DecidableEq B] (q : A → B)
    (w : A → ℝ) (h : B → ℝ) : (∑ b, fiberWeight q w b * h b) = ∑ a, w a * h (q a) := by
  simp only [fiberWeight, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The quota condition: `lo t k ≤ ∑ᵥ charge t v · x v k ≤ hi t k` for every charge `t` and
label `k`. -/
def Quotas [Fintype V] (charge : T → V → ℝ) (lo hi : T → K → ℝ) (x : V → K → ℝ) : Prop :=
  ∀ t k, (∑ v, charge t v * x v k) ∈ Set.Icc (lo t k) (hi t k)

/-- Summing each charge separately over each block preserves both sides of every quota on
block-constant rows, without requiring consistent bounds or a feasible labeling. -/
theorem quotas_pullback_iff [Fintype V] [Fintype B] [DecidableEq B] (q : V → B)
    (charge : T → V → ℝ) (lo hi : T → K → ℝ) (x : B → K → ℝ) :
    Quotas (fun t => fiberWeight q (charge t)) lo hi x ↔
      Quotas charge lo hi (fun v => x (q v)) := by
  have h (t : T) (k : K) := sum_fiberWeight_mul q (charge t) (fun b => x b k)
  simp only [Quotas, h]

/-- For a surjection, exactly the labelings constant on each fiber descend to the blocks. -/
theorem factors_iff (q : V → B) (hq : Function.Surjective q) (f : V → K) :
    (∃ g : B → K, f = g ∘ q) ↔ ∀ u v, q u = q v → f u = f v := by
  constructor
  · rintro ⟨g, rfl⟩ u v huv
    exact congrArg g huv
  · intro hf
    let s (b : B) := (hq b).choose
    have hs (b : B) : q (s b) = b := (hq b).choose_spec
    exact ⟨fun b => f (s b), funext fun v => hf v (s (q v)) (hs (q v)).symm⟩

/-- The canonical key of a block pair: `blockPair a b = (min a b, max a b)`. -/
def blockPair [LinearOrder B] (a b : B) : B × B := (min a b, max a b)

/-- Contraction preserves the cut cost of each block labeling pulled back to vertices.
The weight at `(a,b)` sums the original edges with that unordered block pair, irrespective
of orientation. Keys below the diagonal have zero weight; a diagonal key may have weight,
but it has zero separation. -/
theorem cost_pullback [Fintype E] [Fintype B] [LinearOrder B] [DecidableEq K]
    (q : V → B) (l r : E → V) (w : E → ℝ) (g : B → K) :
    cost l r w (g ∘ q) = cost Prod.fst Prod.snd
      (fiberWeight (fun e => blockPair (q (l e)) (q (r e))) w) g := by
  unfold cost
  rw [sum_fiberWeight_mul (fun e => blockPair (q (l e)) (q (r e))) w
    (fun p : B × B => separation (g p.1) (g p.2))]
  apply sum_congr rfl
  intro e _
  rcases le_total (q (l e)) (q (r e)) with h | h
  · simp [blockPair, min_eq_left h, max_eq_right h, Function.comp_apply]
  · simp only [blockPair, min_eq_right h, max_eq_left h, Function.comp_apply]
    rw [separation_comm (g (q (l e))) (g (q (r e)))]

end WeightedMultiwayCut
