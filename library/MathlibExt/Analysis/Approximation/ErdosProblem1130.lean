/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Analysis.Polynomial.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The minimum interval peak of the Lebesgue function

Sign the cardinal polynomials by their barycentric weights and put them at the leaves of a
binary tree, in node order. To each block associate the square of its polynomial sum. The
sum of all these squares has degree at most twice the interpolation degree. At a node only
the blocks on one branch contribute. At any other point the signed cardinal values change
sign at most once, so the sum of their absolute values is controlled by one branch and its
sibling blocks. More precisely, at depth `d` the square of the Lebesgue function is at most
`d + 1` times the energy, whereas the energy at every node is `d + 1`. If all `n + 1` gaps
had a Lebesgue peak above `d + 2`, the energy would cross the level `d + 2` twice per node,
more times than the degree bound `2 * (n - 1)` allows. Taking `d = ⌊log₂ n⌋ + 1` gives the
absolute constant `4 / log 2` for the natural logarithm.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem1130Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-1130`), CC BY 4.0. -/

/-- Extended nodes with `x₀ = -1` and `x_{n+1} = 1`: `z 0 = -1`,
`z (i+1) = x i` for `i < n`, `z (n+1) = 1`. -/
def extendedNode {n : ℕ} (x : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc (Fin.cons (-1 : ℝ) x) (1 : ℝ)

/-- Erdős Problem: Is `Υ(x₁,…,xₙ) ≪ log n` uniformly?
For `x₁,…,xₙ ∈ [-1,1]` distinct let `l_k` be as above and
`Υ = min_{0 ≤ i ≤ n} max_{x ∈ [x_i,x_{i+1}]} ∑_k |l_k(x)|`
with `x₀ = -1`, `x_{n+1}=1` and intervals formed after sorting.
`≪` is rendered as `∃ absolute C>0 ∀ n≥2 ∀ distinct nodes in [-1,1], Υ ≤ C·log n`.
Formally `Υ ≤ B` is encoded as existence of a strictly monotone
rearrangement `y` with the same range as `x` and an index `i : Fin (n+1)`
such that `∑_k|l_k(t)| ≤ B` for every `t` in the closed interval
`[z_i, z_{i+1}]` where `z = extendedNode y`. This is equivalent to
`min_i max_{[z_i,z_{i+1}]} ≤ B`; the Lebesgue function is
permutation-invariant so it may be evaluated at the original `x`. -/
noncomputable def conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (x : Fin n → ℝ),
        (∀ i, -1 ≤ x i ∧ x i ≤ 1) →
        Function.Injective x →
        ∃ (y : Fin n → ℝ), StrictMono y ∧ Set.range y = Set.range x ∧
          ∃ i : Fin (n + 1),
            ∀ t : ℝ, t ∈ Set.Icc (extendedNode y (Fin.castSucc i)) (extendedNode y (Fin.succ i)) →
              Lagrange.lebesgueFunction x t ≤ C * Real.log (n : ℝ)

-- Carried source audit `UM-00002505-Q001` (see the Moved/ record).

open Finset Polynomial

private noncomputable def energy {n : ℕ} (p : Fin n → ℝ[X]) :
    ℕ → ℕ → Finset (Fin n) → ℝ[X]
  | 0, _, s => (∑ j ∈ s, p j) ^ 2
  | d + 1, a, s => (∑ j ∈ s, p j) ^ 2 +
      energy p d a (s.filter fun j => j.val < a + 2 ^ d) +
      energy p d (a + 2 ^ d) (s.filter fun j => ¬ j.val < a + 2 ^ d)

private theorem energy_nonneg {n : ℕ} (p : Fin n → ℝ[X]) (t : ℝ) (d a : ℕ)
    (s : Finset (Fin n)) : 0 ≤ (energy p d a s).eval t := by
  induction d generalizing a s with
  | zero => simp only [energy, eval_pow]; positivity
  | succ d ih =>
    simp only [energy, eval_add, eval_pow]
    exact add_nonneg (add_nonneg (sq_nonneg _) (ih _ _)) (ih _ _)

private theorem block_le_energy {n : ℕ} (p : Fin n → ℝ[X]) (t : ℝ) (d a : ℕ)
    (s : Finset (Fin n)) : ((∑ j ∈ s, p j).eval t) ^ 2 ≤ (energy p d a s).eval t := by
  cases d with
  | zero => simp [energy]
  | succ d =>
    simp only [energy, eval_add, eval_pow]
    linarith only [energy_nonneg p t d a (s.filter fun j => j.val < a + 2 ^ d),
      energy_nonneg p t d (a + 2 ^ d) (s.filter fun j => ¬ j.val < a + 2 ^ d)]

private theorem energy_degree {n m : ℕ} (p : Fin n → ℝ[X]) (hp : ∀ j, (p j).natDegree ≤ m)
    (d a : ℕ) (s : Finset (Fin n)) : (energy p d a s).natDegree ≤ 2 * m := by
  have hb (u : Finset (Fin n)) : ((∑ j ∈ u, p j) ^ 2).natDegree ≤ 2 * m := by
    have h := natDegree_sum_le_of_forall_le u p (fun j _ => hp j)
    exact natDegree_pow_le.trans (by omega)
  induction d generalizing a s with
  | zero => exact hb s
  | succ d ih =>
    simp only [energy]
    exact (natDegree_add_le_of_le (natDegree_add_le_of_le (hb s) (ih _ _)) (ih _ _)).trans
      (by simp)

private theorem energy_at_node {n : ℕ} (p : Fin n → ℝ[X]) (k : Fin n) (t : ℝ)
    (hp : ((p k).eval t) ^ 2 = 1) (hz : ∀ j ≠ k, (p j).eval t = 0)
    (d a : ℕ) (s : Finset (Fin n)) :
    (energy p d a s).eval t = if k ∈ s then (d : ℝ) + 1 else 0 := by
  classical
  have hb (u : Finset (Fin n)) : ((∑ j ∈ u, p j).eval t) ^ 2 = if k ∈ u then 1 else 0 := by
    rw [eval_finsetSum]
    by_cases hk : k ∈ u
    · rw [ite_eq_left hk, sum_eq_single k (fun j _ hj => hz j hj) (by simp [hk]), hp]
    · rw [ite_eq_right hk, sum_eq_zero (fun j hj => hz j (fun e => hk (e ▸ hj)))]
      norm_num
  induction d generalizing a s with
  | zero => simpa only [energy, eval_pow, Nat.cast_zero, zero_add] using hb s
  | succ d ih =>
    simp only [energy, eval_add, eval_pow, hb, ih, mem_filter, Nat.cast_succ]
    by_cases hk : k ∈ s <;> by_cases hc : k.val < a + 2 ^ d <;> simp [hk, hc] <;> ring

-- Adding one block of constant sign costs one unit in the squared Cauchy bound.
private theorem add_block {A B U V W D : ℝ} (hD : 0 < D) (hA : A ^ 2 ≤ D * U)
    (hB : B ^ 2 ≤ V) (hW : 0 ≤ W) : (A + B) ^ 2 ≤ (D + 1) * (W + U + V) := by
  apply le_of_mul_le_mul_left (a := D) _ hD
  nlinarith only [mul_nonneg (show 0 ≤ D + 1 by linarith) (sub_nonneg.mpr hA),
    mul_nonneg (show 0 ≤ D * (D + 1) by positivity) (sub_nonneg.mpr hB),
    mul_nonneg (show 0 ≤ D * (D + 1) by positivity) hW, sq_nonneg (A - D * B)]

private theorem dyadic_bound {n : ℕ} (p : Fin n → ℝ[X]) (t : ℝ) (k : ℕ)
    (side : ∀ s : Finset (Fin n), ((∀ j ∈ s, j.val < k) ∨ (∀ j ∈ s, k ≤ j.val)) →
      (∑ j ∈ s, |(p j).eval t|) ^ 2 = ((∑ j ∈ s, p j).eval t) ^ 2)
    (d a : ℕ) (s : Finset (Fin n)) (hs : ∀ j ∈ s, a ≤ j.val ∧ j.val < a + 2 ^ d) :
    (∑ j ∈ s, |(p j).eval t|) ^ 2 ≤ ((d : ℝ) + 1) * (energy p d a s).eval t := by
  classical
  induction d generalizing a s with
  | zero =>
    have hside : (∀ j ∈ s, j.val < k) ∨ (∀ j ∈ s, k ≤ j.val) := by
      by_cases ha : k ≤ a
      · exact Or.inr fun j hj => ha.trans (hs j hj).1
      · exact Or.inl fun j hj => by have h := hs j hj; simp only [pow_zero] at h; omega
    simp only [Nat.cast_zero, zero_add, one_mul, energy, eval_pow, side s hside, le_refl]
  | succ d ih =>
    let l := s.filter fun j => j.val < a + 2 ^ d
    let r := s.filter fun j => ¬ j.val < a + 2 ^ d
    let m := a + 2 ^ d
    have hl (j) (hj : j ∈ l) := mem_filter.mp hj
    have hr (j) (hj : j ∈ r) := mem_filter.mp hj
    have hsplit := sum_filter_add_sum_filter_not s (fun j => j.val < a + 2 ^ d)
      (fun j => |(p j).eval t|)
    change (∑ j ∈ l, _) + (∑ j ∈ r, _) = _ at hsplit
    rw [← hsplit]
    simp only [energy, eval_add, eval_pow, Nat.cast_succ]
    change _ ≤ ((d : ℝ) + 1 + 1) *
      (((∑ j ∈ s, p j).eval t) ^ 2 + (energy p d a l).eval t + (energy p d m r).eval t)
    by_cases hc : k ≤ m
    · apply add_block (by positivity) _ _ (sq_nonneg _)
      · exact ih a l fun j hj => ⟨(hs j (hl j hj).1).1, (hl j hj).2⟩
      · rw [side r (.inr fun j hj => hc.trans (le_of_not_gt (hr j hj).2))]
        exact block_le_energy p t d m r
    · rw [add_comm (∑ j ∈ l, _), add_right_comm (((∑ j ∈ s, p j).eval t) ^ 2)]
      apply add_block (by positivity) _ _ (sq_nonneg _)
      · apply ih m r
        intro j hj
        have h := hs j (hr j hj).1
        have h' := (hr j hj).2
        simp only [pow_succ] at h
        dsimp [m]
        omega
      · rw [side l (.inl fun j hj => lt_trans (hl j hj).2 (lt_of_not_ge hc))]
        exact block_le_energy p t d a l

-- Positive values in all the gaps surrounding negative node values give two roots per node.
private theorem count_crossings {n : ℕ} (p : ℝ[X]) (y : Fin n → ℝ) (q : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, q i.castSucc < y i ∧ y i < q i.succ)
    (hq : ∀ i, 0 < p.eval (q i)) (hy : ∀ i, p.eval (y i) < 0) : 2 * n ≤ p.natDegree := by
  classical
  have hm := Fin.strictMono_iff_lt_succ.mpr (fun i => (h i).1.trans (h i).2)
  have ha (i : Fin n) : ∃ a ∈ Set.Ioo (q i.castSucc) (y i), p.eval a = 0 :=
    intermediate_value_Ioo' (h i).1.le p.continuous.continuousOn ⟨hy i, hq _⟩
  have hb (i : Fin n) : ∃ b ∈ Set.Ioo (y i) (q i.succ), p.eval b = 0 :=
    intermediate_value_Ioo (h i).2.le p.continuous.continuousOn ⟨hy i, hq _⟩
  choose a ham ha0 using ha
  choose b hbm hb0 using hb
  have sep {i j : Fin n} (hij : i < j) : b i < a j :=
    (hbm i).2.trans_le ((hm.monotone (show i.succ ≤ j.castSucc from hij)).trans (ham j).1.le)
  have hab (i : Fin n) : a i < b i := (ham i).2.trans (hbm i).1
  have hma : StrictMono a := fun i j hij => (hab i).trans (sep hij)
  have hmb : StrictMono b := fun i j hij => (sep hij).trans (hab j)
  have hdis : Disjoint (univ.image a) (univ.image b) := by
    rw [disjoint_left]
    intro z za zb
    obtain ⟨i, _, rfl⟩ := mem_image.mp za
    obtain ⟨j, _, he⟩ := mem_image.mp zb
    rcases lt_trichotomy i j with hi | rfl | hi
    · exact ((hma hi).trans (hab j)).ne he.symm
    · exact (hab i).ne he.symm
    · exact (sep hi).ne he
  have hnz : p ≠ 0 := by intro he; simpa [he] using hq 0
  have sub : univ.image a ∪ univ.image b ⊆ p.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hnz]
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact ha0 i
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact hb0 i
  have card := (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))
  rw [card_union_of_disjoint hdis, card_image_of_injective _ hma.injective,
    card_image_of_injective _ hmb.injective, card_univ, Fintype.card_fin] at card
  omega

private noncomputable def weightSign (w : ℝ) : ℝ := if 0 ≤ w then 1 else -1

private theorem abs_weightSign (w : ℝ) : |weightSign w| = 1 := by
  unfold weightSign
  split <;> norm_num

private theorem weightSign_mul (w : ℝ) : weightSign w * w = |w| := by
  by_cases h : 0 ≤ w
  · simp [weightSign, h, abs_of_nonneg h]
  · simp [weightSign, h, abs_of_neg (lt_of_not_ge h)]

private noncomputable def signedBasis {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ[X] :=
  C (weightSign (Lagrange.nodalWeight univ x j)) * Lagrange.basis univ x j

private theorem abs_signedBasis {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    |(signedBasis x j).eval t| = |Lagrange.evalBasis x j t| := by
  simp [signedBasis, Lagrange.evalBasis, abs_mul, abs_weightSign]

private theorem eval_signedBasis {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (t : ℝ) (h : t ≠ x j) :
    (signedBasis x j).eval t = (Lagrange.nodal univ x).eval t *
      (|Lagrange.nodalWeight univ x j| * (t - x j)⁻¹) := by
  rw [signedBasis, eval_mul, eval_C, Lagrange.eval_basis_not_at_node (mem_univ j) h,
    ← weightSign_mul]
  ring

private theorem sum_sq_of_one_sign {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : (∀ j ∈ s, 0 ≤ f j) ∨ (∀ j ∈ s, f j ≤ 0)) :
    (∑ j ∈ s, |f j|) ^ 2 = (∑ j ∈ s, f j) ^ 2 := by
  rcases hf with h | h
  · rw [sum_congr rfl (fun j hj => abs_of_nonneg (h j hj))]
  · rw [sum_congr rfl (fun j hj => abs_of_nonpos (h j hj)), sum_neg_distrib, neg_sq]

-- On either side of the evaluation point all signed cardinal values have the same sign.
private theorem signed_block {n : ℕ} (x : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (t : ℝ)
    (hs : (∀ j ∈ s, x (e j) < t) ∨ (∀ j ∈ s, t < x (e j))) :
    (∑ j ∈ s, |(signedBasis x (e j)).eval t|) ^ 2 =
      ((∑ j ∈ s, signedBasis x (e j)).eval t) ^ 2 := by
  rw [eval_finsetSum]
  apply sum_sq_of_one_sign
  rcases le_total 0 ((Lagrange.nodal univ x).eval t) with hv | hv <;> rcases hs with hs | hs
  · left; intro j hj
    rw [eval_signedBasis _ _ _ (hs j hj).ne']
    exact mul_nonneg hv (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr (hs j hj).le)))
  · right; intro j hj
    rw [eval_signedBasis _ _ _ (hs j hj).ne]
    exact mul_nonpos_of_nonneg_of_nonpos hv
      (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (inv_nonpos.mpr (sub_nonpos.mpr (hs j hj).le)))
  · right; intro j hj
    rw [eval_signedBasis _ _ _ (hs j hj).ne']
    exact mul_nonpos_of_nonpos_of_nonneg hv
      (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr (hs j hj).le)))
  · left; intro j hj
    rw [eval_signedBasis _ _ _ (hs j hj).ne]
    exact mul_nonneg_of_nonpos_of_nonpos hv
      (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (inv_nonpos.mpr (sub_nonpos.mpr (hs j hj).le)))

private theorem good_gap {n : ℕ} (x : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (d : ℕ) (hd : n ≤ 2 ^ d) :
    ∃ i : Fin (n + 1), ∀ t ∈ Set.Icc (extendedNode (x ∘ e) i.castSucc)
        (extendedNode (x ∘ e) i.succ), Lagrange.lebesgueFunction x t ≤ (d : ℝ) + 2 := by
  classical
  let y := x ∘ e
  let p (j : Fin n) := signedBasis x (e j)
  let H := energy p d 0 univ
  by_contra! h
  choose q hmem hbig using h
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- No nodes: the Lebesgue function is the empty sum.
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have h' := hbig 0
      simp only [Lagrange.lebesgueFunction, Finset.univ_eq_empty, Finset.sum_empty] at h'
      linarith
    · exact h0
  -- Repeated nodes: some gap collapses to a repeated node, where every cardinal value is `0`.
  by_cases hx : Function.Injective x
  swap
  · have hy (j : Fin n) : extendedNode y j.succ.castSucc = y j := by
      simp only [extendedNode, Fin.snoc_castSucc, Fin.cons_succ]
    have hz : Monotone (extendedNode y) :=
      Fin.monotone_iff_le_succ.mpr fun i => (hmem i).1.trans (hmem i).2
    have hym : Monotone y := fun j k hjk => by
      rw [← hy j, ← hy k]
      exact hz (by simpa using hjk)
    obtain ⟨j, k, hjk, hlt⟩ : ∃ j k : Fin n, y j = y k ∧ j < k := by
      have hyi : ¬ Function.Injective y := fun h => hx fun u v huv => by
        have := @h (e.symm u) (e.symm v) (by simpa [y] using huv)
        simpa using this
      simp only [Function.Injective, not_forall] at hyi
      obtain ⟨u, v, huv, hne⟩ := hyi
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨u, v, huv, h⟩
      · exact ⟨v, u, huv.symm, h⟩
    let k' : Fin n := ⟨j.val + 1, by omega⟩
    have hk' : y k' = y j := le_antisymm (hjk ▸ hym (show k' ≤ k from by
      change j.val + 1 ≤ k.val; omega)) (hym (show j ≤ k' from by
      change j.val ≤ j.val + 1; omega))
    have hidx : (j.succ.succ : Fin (n + 2)) = k'.succ.castSucc := Fin.ext (by simp [k'])
    have hq : q j.succ = x (e j) := by
      have h1 := (hmem j.succ).1
      have h2 := (hmem j.succ).2
      rw [show (j.succ.castSucc : Fin (n + 2)) = j.succ.castSucc from rfl, hy] at h1
      rw [hidx, hy, hk'] at h2
      exact le_antisymm h2 h1
    have hzero : Lagrange.lebesgueFunction x (x (e j)) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      rw [abs_eq_zero, Lagrange.evalBasis, Lagrange.basis, eval_prod]
      obtain ⟨l, hlm, hl⟩ : ∃ l, l ≠ m ∧ x l = x (e j) := by
        by_cases hm : m = e j
        · refine ⟨e k, fun h => hlt.ne (e.injective (h.trans hm)).symm, ?_⟩
          exact hjk.symm
        · exact ⟨e j, Ne.symm hm, rfl⟩
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlm, Finset.mem_univ l⟩)
      rw [← hl]
      exact Lagrange.eval_basisDivisor_right
    have h' := hbig j.succ
    rw [hq, hzero] at h'
    linarith
  have hne (i : Fin (n + 1)) (j : Fin n) : q i ≠ x j := by
    intro he
    have h' := hbig i
    rw [he, Lagrange.lebesgueFunction_at_node x hx] at h'
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hinter (j : Fin n) : q j.castSucc < y j ∧ y j < q j.succ := by
    have h₁ := (hmem j.castSucc).2
    have h₂ := (hmem j.succ).1
    change q j.castSucc ≤ extendedNode y j.succ.castSucc at h₁
    change extendedNode y j.succ.castSucc ≤ q j.succ at h₂
    simp only [extendedNode, Fin.snoc_castSucc, Fin.cons_succ] at h₁ h₂
    exact ⟨lt_of_le_of_ne h₁ (hne _ _), lt_of_le_of_ne h₂ (hne _ _).symm⟩
  have hmono : StrictMono q := Fin.strictMono_iff_lt_succ.mpr fun j =>
    (hinter j).1.trans (hinter j).2
  have hpeak (i : Fin (n + 1)) : (d : ℝ) + 2 < H.eval (q i) := by
    have bound := dyadic_bound p (q i) i.val (fun s hs => signed_block x e s (q i) (by
      rcases hs with hleft | hright
      · exact Or.inl fun j hj => (hinter j).2.trans_le
          (hmono.monotone (show j.succ ≤ i from hleft j hj))
      · exact Or.inr fun j hj => (hmono.monotone (show i ≤ j.castSucc from hright j hj)).trans_lt
          (hinter j).1)) d 0 univ (fun j _ => ⟨Nat.zero_le _, by simpa using j.isLt.trans_le hd⟩)
    have hsum : (∑ j, |(p j).eval (q i)|) = Lagrange.lebesgueFunction x (q i) := by
      simp only [p, abs_signedBasis, Lagrange.lebesgueFunction]
      exact Equiv.sum_comp e (fun j => |Lagrange.evalBasis x j (q i)|)
    rw [hsum] at bound
    change _ ≤ ((d : ℝ) + 1) * H.eval (q i) at bound
    by_contra! hle
    have hstrict := pow_lt_pow_left₀ (hbig i) (by positivity : 0 ≤ (d : ℝ) + 2) two_ne_zero
    nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (d : ℝ) + 1),
      Nat.cast_nonneg (α := ℝ) d]
  have hnode (j : Fin n) : H.eval (y j) = (d : ℝ) + 1 := by
    have hself : |(p j).eval (y j)| = 1 := by
      change |(signedBasis x (e j)).eval (x (e j))| = 1
      rw [abs_signedBasis, Lagrange.evalBasis_self x hx, abs_one]
    have hother (k : Fin n) (hk : k ≠ j) : (p k).eval (y j) = 0 := by
      apply abs_eq_zero.mp
      change |(signedBasis x (e k)).eval (x (e j))| = 0
      rw [abs_signedBasis, Lagrange.evalBasis_of_ne x (e.injective.ne hk), abs_zero]
    simpa only [mem_univ, ite_true] using energy_at_node p j (y j)
      (by rw [← sq_abs, hself, one_pow]) hother d 0 univ
  let R := H - C ((d : ℝ) + 2)
  have hroots := count_crossings R y q hinter
    (fun i => by simpa [R] using sub_pos.mpr (hpeak i))
    (fun i => by simp [R, hnode])
  have hdegree (j : Fin n) : (p j).natDegree ≤ n - 1 := by
    apply (natDegree_C_mul_le _ _).trans
    simp [Lagrange.natDegree_basis hx.injOn (mem_univ (e j))]
  have hdeg : R.natDegree ≤ 2 * (n - 1) := by
    exact (natDegree_sub_le_of_le (energy_degree p hdegree d 0 univ) (natDegree_C _).le).trans
      (by simp)
  omega

/--
Resolved true: de Boor-Pinkus prove Erdos's conjecture: for nodes a=t_0<...<t_n=b, min_i
lambda_i(t) <= lambda* (optimal Lebesgue constant) <= max_i lambda_i(t). Applied on the hull
[x_1,x_n] (Lebesgue function is affine invariant), the min over interior intervals is <=
lambda*_n <= Chebyshev-node Lebesgue constant <= (2/pi) log n + O(1) (erdosproblems 1129).
Upsilon's min also ranges over the end intervals, so it is at most that. erdosproblems.com/1130
states exactly this consequence. Lean: exists C>0, all n>=2, distinct nodes in [-1,1], sorted y
and an i with lebesgueFunction <= C log n on [z_i,z_{i+1}]; log n >= log 2 absorbs O(1).
Polarity holds. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: Erdos Problems #1130 (maintained; status proved),
https://www.erdosproblems.com/1130; C. de Boor and A. Pinkus, J. Approx. Theory 24 (1978)
289-303 (MRC Tech. Summary Report 1756, 1977, read via DTIC),
https://doi.org/10.1016/0021-9045(78)90014-X; Erdos Problems #1129,
https://www.erdosproblems.com/1129. Moved from `OpenConjectures/Combinatorics/ErdosProblem1130`.
-/
public theorem conjecture_holds : conjecture := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 / Real.log 2, by positivity, ?_⟩
  intro n hn x _ hx
  let e := Tuple.sort x
  refine ⟨x ∘ e, (Tuple.monotone_sort x).strictMono_of_injective (hx.comp e.injective),
    e.surjective.range_comp x, ?_⟩
  obtain ⟨i, hi⟩ := good_gap x e (Nat.log 2 n + 1) (Nat.lt_pow_succ_log_self (by decide) n).le
  refine ⟨i, fun t ht => (hi t ht).trans ?_⟩
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h₁ := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h₁
  have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  push_cast
  linarith

end MathlibExt.Combinatorics.ErdosProblem1130Wanted
