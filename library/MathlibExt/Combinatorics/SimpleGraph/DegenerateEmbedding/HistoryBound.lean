/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopped choice trees with a bounded number of parents

At a node of the tree a vertex with known parents is assigned a value from a subset of
its pool. The subset and the order of assignment may depend on the entire history.
A terminal obstruction charges one unit to the costs of vertices ready to be assigned.

To run the argument backwards, average each cost over the parents still unassigned.
At each backward step, square the test function and transfer a small fraction of its
weight to the parent. For nonnegative weights and a positive denominator at least
twice each parent count, the total weight at most doubles. This gives a necessary
moment inequality for failure without conditioning on the order of the parents.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

variable {V X : Type*} [DecidableEq V]

/-- A finite tree in which all paths stop with an obstruction. At a node with remaining
vertices `T` and assignment `f`, a vertex is ready when all its parents are outside `T`.
Either a subset of the ready vertices in `T` has weighted cost at least one, or a
ready `j ∈ T` can branch over a nonempty subset of its pool. In a branch the cost of `j`
is at least the pool size divided by twice the number of choices. The subtree must
certify failure for every choice. -/
inductive Blocked (pool : V → Finset X) (P : V → Finset V) (w : V → ℝ)
    (cost : V → (V → X) → ℝ) : Finset V → (V → X) → Prop
  | stop {T f S} (hs : S ⊆ T) (ready : ∀ v ∈ S, Disjoint (P v) T)
      (charge : 1 ≤ ∑ v ∈ S, w v * cost v f) : Blocked pool P w cost T f
  | step {T f j C} (hj : j ∈ T) (ready : Disjoint (P j) T)
      (sub : C ⊆ pool j) (ne : C.Nonempty)
      (size : ((pool j).card : ℝ) ≤ 2 * cost j f * C.card)
      (next : ∀ x ∈ C, Blocked pool P w cost (T.erase j) (update f j x)) :
      Blocked pool P w cost T f

/-- Cauchy's inequality `Finset.expect_mul_sq_le_sq_mul_sq` followed by the scalar
inequality `2xy ≤ x² + y²` transfers the average from the available choices to the pool. -/
private lemma transfer {C B : Finset X} (sub : C ⊆ B) (ne : C.Nonempty)
    {δ a : ℝ} (ha : 0 < a) (size : (B.card : ℝ) ≤ 2 * δ * C.card) (g : X → ℝ) :
    𝔼 x ∈ C, g x ≤ a * (𝔼 x ∈ B, g x ^ 2) + δ / a := by
  have hc : (0 : ℝ) < C.card := by exact_mod_cast card_pos.mpr ne
  have eb : 0 ≤ 𝔼 x ∈ B, g x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left
    (show 0 ≤ δ * (C.card : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) B.card]) hc
  have j : (𝔼 x ∈ C, g x) ^ 2 ≤ 𝔼 x ∈ C, g x ^ 2 := by
    simpa [expect_const ne] using expect_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) g
  have h : (𝔼 x ∈ C, g x) ^ 2 ≤ 2 * δ * (𝔼 x ∈ B, g x ^ 2) := by
    refine j.trans ((mul_le_mul_iff_right₀ hc).mp ?_)
    rw [card_mul_expect]
    apply (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => sq_nonneg (g x))).trans
    rw [← card_mul_expect]
    nlinarith only [mul_le_mul_of_nonneg_right size eb]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h, congrArg (fun t => t * (𝔼 x ∈ B, g x ^ 2)) (mul_div_cancel₀ δ ha.ne'),
    sq_nonneg (a * 𝔼 x ∈ B, g x ^ 2), sq_nonneg (δ / a)]

variable [Fintype V] {pool : V → Finset X}

/-- Resample one coordinate of a uniform product of finite pools. The bijection for
`Finset.expect_nbij'` exchanges the fresh draw with the old coordinate. -/
private lemma resample (j : V) (hb : (pool j).Nonempty) (g : (V → X) → ℝ) :
    (𝔼 x ∈ pool j, 𝔼 u ∈ Fintype.piFinset pool, g (update u j x)) =
      𝔼 u ∈ Fintype.piFinset pool, g u := by
  let t := pool j ×ˢ Fintype.piFinset pool
  let e : X × (V → X) → X × (V → X) := fun p => (p.2 j, update p.2 j p.1)
  have he (p) (hp : p ∈ t) : e p ∈ t := by
    obtain ⟨hx, hu⟩ := mem_product.mp hp
    have h := Fintype.mem_piFinset.mp hu
    refine mem_product.mpr ⟨h j, Fintype.mem_piFinset.mpr fun i => ?_⟩
    by_cases hi : i = j
    · subst i
      simpa [e] using hx
    · simpa [e, hi] using h i
  have inv (p) (_ : p ∈ t) : e (e p) = p := by simp [e]
  calc
    _ = 𝔼 p ∈ t, g (update p.2 j p.1) := (expect_product' _ _ _).symm
    _ = 𝔼 p ∈ t, g p.2 := expect_nbij' e e he he inv inv fun _ _ => rfl
    _ = _ := by simp only [t, expect_product, expect_const hb]

private def moment (pool : V → Finset X) (a : ℝ) (S : Finset V) (f : V → X)
    (F : (V → X) → ℝ) : ℝ :=
  𝔼 u ∈ Fintype.piFinset pool, a ^ (2 ^ S.card - 1) * F (S.piecewise u f) ^ (2 ^ S.card)

private lemma moment_step (hp : ∀ v, (pool v).Nonempty) {S : Finset V} {j : V}
    (hj : j ∈ S) {C : Finset X} (sub : C ⊆ pool j) (ne : C.Nonempty)
    {δ a : ℝ} (ha : 0 < a) (size : ((pool j).card : ℝ) ≤ 2 * δ * C.card)
    (f : V → X) (F : (V → X) → ℝ) :
    (𝔼 x ∈ C, moment pool a (S.erase j) (update f j x) F) ≤ moment pool a S f F + δ / a := by
  let k := 2 ^ (S.erase j).card
  have h : 2 ^ S.card = k * 2 := by
    conv_lhs => rw [← card_erase_add_one hj, pow_succ]
  have hk : 0 < k := by unfold k; positivity
  have he : 2 ^ S.card - 1 = 1 + (k - 1) * 2 := by omega
  unfold moment
  rw [expect_comm, ← expect_const (Fintype.piFinset_nonempty.mpr hp) (δ / a)]
  refine (expect_le_expect (fun u _ => transfer sub ne ha size
    (fun x => a ^ (k - 1) * F ((S.erase j).piecewise u (update f j x)) ^ k))).trans ?_
  simp_rw [expect_add_distrib, mul_expect]
  rw [expect_comm]
  apply le_of_eq
  congr 1
  rw [← resample j (hp j) (fun u => a ^ (2 ^ S.card - 1) * F (S.piecewise u f) ^ (2 ^ S.card))]
  refine expect_congr rfl fun x _ => expect_congr rfl fun u _ => ?_
  have eq : (S.erase j).piecewise u (update f j x) = S.piecewise (update u j x) f := by
    ext i
    by_cases hi : i = j
    · subst i
      simp [hj]
    · simp [Finset.piecewise, hi]
  rw [eq, he, h, pow_add, pow_one, pow_mul, pow_mul, mul_pow, mul_assoc]

variable {P : V → Finset V} {w : V → ℝ} {a : ℝ}

/-- Weights obtained by redistributing a fraction `1 / a` along each parent edge
for at most `n` steps, starting with the terminal weights `w`. -/
def weights (P : V → Finset V) (w : V → ℝ) (a : ℝ) : ℕ → V → ℝ
  | 0 => w
  | n + 1 => fun j => w j + ∑ v, if j ∈ P v then weights P w a n v / a else 0

/-- With nonnegative initial weights and positive transfer denominator `a`,
the redistributed weight at every vertex is nonnegative and increases weakly
from depth `n` to depth `n + 1`. -/
lemma weights_mono (hw : ∀ v, 0 ≤ w v) (ha : 0 < a) (n : ℕ) (j : V) :
    0 ≤ weights P w a n j ∧ weights P w a n j ≤ weights P w a (n + 1) j := by
  induction n generalizing j with
  | zero =>
    refine ⟨hw j, le_add_of_nonneg_right ?_⟩
    refine sum_nonneg fun v _ => ?_
    split
    · exact div_nonneg (hw v) ha.le
    · exact le_rfl
  | succ n ih =>
    refine ⟨(ih j).1.trans (ih j).2, ?_⟩
    change w j + _ ≤ w j + _
    refine add_le_add le_rfl (sum_le_sum fun v _ => ?_)
    split
    · exact div_le_div_of_nonneg_right (ih v).2 ha.le
    · exact le_rfl

/-- The sum of redistributed weights is at most twice the initial sum, at every
depth `n`, for nonnegative initial weights and positive `a` at least twice every
parent count. -/
theorem sum_weights_le (hw : ∀ v, 0 ≤ w v) (ha : 0 < a)
    (hP : ∀ v, 2 * ((P v).card : ℝ) ≤ a) (n : ℕ) :
    ∑ v, weights P w a n v ≤ 2 * ∑ v, w v := by
  induction n with
  | zero =>
    simp only [weights]
    linarith [sum_nonneg (s := univ) (fun v _ => hw v)]
  | succ n ih =>
    simp only [weights, sum_add_distrib]
    rw [sum_comm]
    have h : (∑ v, ∑ j, if j ∈ P v then weights P w a n v / a else 0) ≤
        ∑ v, weights P w a n v / 2 := by
      refine sum_le_sum fun v _ => ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      have hv := (weights_mono (P := P) hw ha n v).1
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right (hP v) hv]
    simp_rw [div_eq_mul_inv, ← sum_mul] at h
    simp_rw [div_eq_mul_inv]
    linarith

private lemma moment_free (hp : ∀ v, (pool v).Nonempty) (a : ℝ)
    {S T : Finset V} (h : Disjoint S T) (f : V → X) (F : (V → X) → ℝ) :
    moment pool a (S ∩ T) f F = F f := by
  rw [disjoint_iff_inter_eq_empty.mp h]
  simp [moment, expect_const (Fintype.piFinset_nonempty.mpr hp)]

private lemma moment_nonneg (ha : 0 < a) (S : Finset V) (f : V → X)
    {F : (V → X) → ℝ} (hF : ∀ u, 0 ≤ F u) : 0 ≤ moment pool a S f F :=
  expect_nonneg fun _ _ => mul_nonneg (by positivity) (pow_nonneg (hF _) _)

private lemma moment_next (hp : ∀ v, (pool v).Nonempty) {T : Finset V} {j : V} (hj : j ∈ T)
    {C : Finset X} (sub : C ⊆ pool j) (ne : C.Nonempty) {δ : ℝ} (ha : 0 < a)
    (size : ((pool j).card : ℝ) ≤ 2 * δ * C.card) (S : Finset V) (f : V → X)
    {F : (V → X) → ℝ} (locality : ∀ g h, (∀ i ∈ S, g i = h i) → F g = F h) :
    (𝔼 x ∈ C, moment pool a (S ∩ T.erase j) (update f j x) F) ≤
      moment pool a (S ∩ T) f F + if j ∈ S then δ / a else 0 := by
  rw [inter_erase]
  split_ifs with h
  · exact moment_step hp (mem_inter.mpr ⟨h, hj⟩) sub ne ha size f F
  rw [add_zero, erase_eq_of_notMem (show j ∉ S ∩ T from fun h' => h (mem_inter.mp h').1)]
  refine expect_le ne fun x _ => le_of_eq (expect_congr rfl fun u _ => ?_)
  apply congrArg (fun y : ℝ => a ^ (2 ^ (S ∩ T).card - 1) * y ^ (2 ^ (S ∩ T).card))
  refine locality _ _ fun i hi => ?_
  have hij : i ≠ j := by rintro rfl; contradiction
  simp [Finset.piecewise, hij]

variable {cost : V → (V → X) → ℝ}

private lemma weight_base (hw : ∀ v, 0 ≤ w v) (ha : 0 < a) (n : ℕ) (j : V) :
    w j ≤ weights P w a n j := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (weights_mono hw ha n j).2

private lemma blocked_bound (hp : ∀ v, (pool v).Nonempty) (hw : ∀ v, 0 ≤ w v)
    (ha : 0 < a) (hc : ∀ v f, 0 ≤ cost v f)
    (hl : ∀ v f g, (∀ i ∈ P v, f i = g i) → cost v f = cost v g)
    {T f} (b : Blocked pool P w cost T f) :
    1 ≤ ∑ v ∈ T, weights P w a T.card v * moment pool a (P v ∩ T) f (cost v) := by
  induction b with
  | @stop T f S hs ready charge =>
    refine charge.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun v _ _ =>
      mul_nonneg (weights_mono hw ha _ _).1 (moment_nonneg ha _ _ (hc v)))))
    refine sum_le_sum fun v hv => ?_
    rw [moment_free hp a (ready v hv)]
    exact mul_le_mul_of_nonneg_right (weight_base hw ha _ _) (hc v _)
  | @step T f j C hj ready sub ne size _ ih =>
    let n := (T.erase j).card
    have hn : T.card = n + 1 := (card_erase_add_one hj).symm
    let W := weights P w a n
    let m (v : V) := moment pool a (P v ∩ T) f (cost v)
    have hm (v) : 0 ≤ m v := moment_nonneg ha _ _ (hc v)
    have hW (v) : 0 ≤ W v := (weights_mono hw ha n v).1
    have h1 : 1 ≤ 𝔼 x ∈ C, ∑ v ∈ T.erase j,
        W v * moment pool a (P v ∩ T.erase j) (update f j x) (cost v) := by
      rw [← expect_const ne (1 : ℝ)]
      exact expect_le_expect ih
    rw [expect_sum_comm] at h1
    simp_rw [← mul_expect] at h1
    have h2 : 1 ≤ ∑ v ∈ T.erase j, (W v * m v +
        (if j ∈ P v then W v / a else 0) * cost j f) := by
      refine h1.trans (sum_le_sum fun v _ => ?_)
      apply (mul_le_mul_of_nonneg_left (moment_next hp hj sub ne ha size (P v) f (hl v))
        (hW v)).trans
      dsimp only [m]
      split <;> exact le_of_eq (by ring)
    rw [sum_add_distrib, ← sum_mul] at h2
    rw [← sum_erase_add _ _ hj, moment_free hp a ready, hn]
    refine h2.trans (add_le_add (sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (weights_mono hw ha n v).2 (hm v))
      (mul_le_mul_of_nonneg_right ?_ (hc j f)))
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => ?_)).trans
      (le_add_of_nonneg_left (hw j))
    split
    · exact div_nonneg (hW v) ha.le
    · exact le_rfl

/-- If all paths from the full set of vertices stop with an obstruction, the initial
weighted moment sum is at least one. Pools must be nonempty, `a` positive, and weights
and costs nonnegative. Each cost may depend only on the values at its parent set `P v`.
The reference average draws independently from the original pools, with exponent
`2 ^ (P v).card`, regardless of how the order of choices depends on the history. -/
theorem Blocked.one_le (hp : ∀ v, (pool v).Nonempty) (hw : ∀ v, 0 ≤ w v)
    (ha : 0 < a) (hc : ∀ v f, 0 ≤ cost v f)
    (hl : ∀ v f g, (∀ i ∈ P v, f i = g i) → cost v f = cost v g)
    {f} (b : Blocked pool P w cost univ f) :
    1 ≤ ∑ v, weights P w a (Fintype.card V) v *
      (𝔼 u ∈ Fintype.piFinset pool,
        a ^ (2 ^ (P v).card - 1) * cost v u ^ (2 ^ (P v).card)) := by
  apply (blocked_bound hp hw ha hc hl b).trans
  rw [card_univ]
  refine le_of_eq (sum_congr rfl fun v _ => ?_)
  rw [inter_univ]
  apply congrArg (_ * ·)
  refine expect_congr rfl fun u _ => ?_
  rw [hl v ((P v).piecewise u f) u (fun i hi => by simp [hi])]

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
