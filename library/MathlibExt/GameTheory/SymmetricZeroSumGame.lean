/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumMinimax

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Symmetric zero-sum games and their solutions

For a finite common action set over a linearly ordered field, a matrix game is symmetric when its
payoff matrix `P` satisfies `Pᵀ = -P`. We use Adler's convention that the row player pays the
column player: the row minimizes and the column maximizes `p.weights ⬝ᵥ (P *ᵥ q.weights)`.
A solution is a mixed strategy `z` with `P *ᵥ z.weights ≥ 0` componentwise. Such a strategy gives
both players a saddle point by playing `(z, z)`, and any saddle payoff is zero. A solution exists
for every nonempty finite action type over a linearly ordered field: Fourier–Motzkin elimination
supplies a nonnegative vector `x` with `P *ᵥ x ≥ 0` and total weight at least one, which is then
normalized. For real matrices indexed by `Fin n` with `0 < n`, the maximin and minimax in the
existing row-maximizing API both equal zero as well.

## References

* Ilan Adler, "The equivalence of linear programs and zero-sum games",
  *International Journal of Game Theory* 42(1), 165–177 (2013), p. 166, equation (3), the
  preceding definition, and Theorem 1 (stated there over the reals).
* Mikhail Lavrov, *Math 482: Linear Programming*, Lecture 20, "Fourier–Motzkin Elimination",
  University of Illinois at Urbana-Champaign, March 13, 2020, §2.1 (elimination of one variable).
-/

@[expose] public section

open Matrix Convexity

namespace MathlibExt.GameTheory

universe v

variable {K ι : Type*} [Field K] [Fintype ι]

private theorem payoff_swap {P : Matrix ι ι K} (hP : Pᵀ = -P) (x y : ι → K) :
    x ⬝ᵥ (P *ᵥ y) = -(y ⬝ᵥ (P *ᵥ x)) := by
  calc
    x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (Pᵀ *ᵥ x) := (dotProduct_transpose_mulVec P y x).symm
    _ = -(y ⬝ᵥ (P *ᵥ x)) := by rw [hP, neg_mulVec, dotProduct_neg]

variable [LinearOrder K]

/-- **Solution of a symmetric zero-sum game.** For a finite common action type `ι` over a
linearly ordered field `K`, `P` defines a symmetric game if `Pᵀ = -P`. A solution of that game
is a mixed strategy `z` whose nonnegative weights sum to `1` and for which `0 ≤ P *ᵥ z.weights`
componentwise. A row player facing `z` pays the column player at least zero for each pure row.
If `ι` is empty there are no mixed strategies. The predicate itself requires only a field and a
linear order on `K`, not compatibility between them. This is Adler's definition and equation (3),
p. 166, extended from `ℝ` and from numbered to arbitrary finite actions. -/
def IsSymmetricZeroSumSolution (P : Matrix ι ι K) (z : StdSimplex K ι) : Prop :=
  Pᵀ = -P ∧ 0 ≤ P *ᵥ z.weights

variable [IsStrictOrderedRing K]

/-- **Solutions guarantee nonnegative payoff against every mixed row.** Over a linearly ordered
field with a finite common action type, a mixed strategy `z` solves `P` exactly when `P` is
skew-symmetric and the payoff to the column player using `z` is nonnegative against every mixed
row strategy. The forward direction averages the pure row payoffs; the converse tests pure rows
to recover the componentwise condition in Adler's equation (3), p. 166. -/
theorem isSymmetricZeroSumSolution_iff_forall_payoff_nonneg
    {P : Matrix ι ι K} {z : StdSimplex K ι} :
    IsSymmetricZeroSumSolution P z ↔ Pᵀ = -P ∧
      ∀ p : StdSimplex K ι, 0 ≤ p.weights ⬝ᵥ (P *ᵥ z.weights) := by
  constructor
  · rintro ⟨hP, hnonneg⟩
    exact ⟨hP, fun p => Finset.sum_nonneg fun i _ => mul_nonneg (p.weights_nonneg i) (hnonneg i)⟩
  · rintro ⟨hP, hnonneg⟩
    refine ⟨hP, fun i => ?_⟩
    classical
    change (0 : K) ≤ (P *ᵥ z.weights) i
    simpa only [StdSimplex.weights_single, Finsupp.single_eq_pi_single, single_dotProduct, one_mul]
      using hnonneg (StdSimplex.single i)

private theorem self_payoff_eq_zero {P : Matrix ι ι K} (hP : Pᵀ = -P) (x : ι → K) :
    x ⬝ᵥ (P *ᵥ x) = 0 := by
  have h := add_eq_zero_iff_eq_neg.mpr (payoff_swap hP x x)
  rw [← two_mul, mul_eq_zero] at h
  exact h.resolve_left two_ne_zero

/-- **A solution is a symmetric saddle point.** In a finite symmetric matrix game over a
linearly ordered field, if `z` solves the game then neither player gains by deviating from
`(z, z)` when the row player pays the column player. -/
theorem IsSymmetricZeroSumSolution.isSaddlePointOn {P : Matrix ι ι K} {z : StdSimplex K ι}
    (hz : IsSymmetricZeroSumSolution P z) :
    IsSaddlePointOn Set.univ Set.univ
      (fun p q : StdSimplex K ι => p.weights ⬝ᵥ (P *ᵥ q.weights)) z z := by
  obtain ⟨hP, hnonneg⟩ := isSymmetricZeroSumSolution_iff_forall_payoff_nonneg.mp hz
  intro p _ q _
  have hnonpos : z.weights ⬝ᵥ (P *ᵥ q.weights) ≤ 0 := by
    rw [payoff_swap hP z.weights q.weights]
    exact neg_nonpos.mpr (hnonneg q)
  exact hnonpos.trans (hnonneg p)

/-- **A symmetric game's saddle payoff is zero.** Over a linearly ordered field, if `P` is
skew-symmetric on a finite common action type and `(p, q)` is a saddle point with the row player
paying the column player, its expected payoff is zero. This does not assume that a saddle point
exists without the given `p` and `q`. -/
theorem symmetric_zero_sum_saddle_payoff_eq_zero {P : Matrix ι ι K} (hP : Pᵀ = -P)
    {p q : StdSimplex K ι} (h : IsSaddlePointOn Set.univ Set.univ
      (fun p' q' : StdSimplex K ι => p'.weights ⬝ᵥ (P *ᵥ q'.weights)) p q) :
    p.weights ⬝ᵥ (P *ᵥ q.weights) = 0 := by
  apply le_antisymm
  · simpa only [self_payoff_eq_zero hP] using h q (Set.mem_univ q) q (Set.mem_univ q)
  · simpa only [self_payoff_eq_zero hP] using h p (Set.mem_univ p) p (Set.mem_univ p)

-- Fourier–Motzkin elimination preserves positive combinations; a consistent family of
-- affine inequalities closed under those combinations has a solution to every finite subsystem.
private theorem fin_feasible_of_consistent (n : ℕ) :
    ∀ {I : Type v} [Finite I] (a : I → Fin n → K) (b : I → K)
      (C : (Fin n → K) → K → Prop),
      (∀ i, C (a i) (b i)) →
      (∀ {u w r s}, C u r → C w s → C (u + w) (r + s)) →
      (∀ {u r c}, 0 ≤ c → C u r → C (c • u) (c * r)) →
      (∀ {r}, C 0 r → 0 ≤ r) →
      ∃ x : Fin n → K, ∀ i, a i ⬝ᵥ x ≤ b i := by
  classical
  induction n with
  | zero =>
    intro I _ a b C hC _ _ hzero
    refine ⟨0, fun i => ?_⟩
    rw [dotProduct_zero]
    exact hzero (Subsingleton.elim (a i) 0 ▸ hC i)
  | succ n ih =>
    intro I _ a b C hC hadd hsmul hzero
    let _ := Fintype.ofFinite I
    -- Keep zero-coefficient rows and combine each lower bound with each upper bound.
    let Z := {i : I // a i 0 = 0}
    let L := {i : I // a i 0 < 0}
    let U := {i : I // 0 < a i 0}
    let a' : Z ⊕ (L × U) → Fin (n + 1) → K := Sum.elim (fun i => a i.val)
      (fun ij => (a ij.2.val 0) • a ij.1.val + (-a ij.1.val 0) • a ij.2.val)
    let b' : Z ⊕ (L × U) → K := Sum.elim (fun i => b i.val)
      (fun ij => a ij.2.val 0 * b ij.1.val + (-a ij.1.val 0) * b ij.2.val)
    have ha0 (i : Z ⊕ (L × U)) : a' i 0 = 0 := by
      rcases i with i | ⟨i, j⟩
      · exact i.property
      · simp only [a', Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have ha' (i : Z ⊕ (L × U)) : C (a' i) (b' i) := by
      rcases i with i | ⟨i, j⟩
      · exact hC i.val
      · exact hadd (hsmul (le_of_lt j.property) (hC i.val))
          (hsmul (neg_nonneg.mpr (le_of_lt i.property)) (hC j.val))
    let zcons : (Fin n → K) → Fin (n + 1) → K := Fin.cons (α := fun _ => K) 0
    have hcons (i : Z ⊕ (L × U)) : zcons (Fin.tail (a' i)) = a' i := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [zcons, ha0 i, Fin.tail]
    have hconsAdd (u w : Fin n → K) : zcons (u + w) = zcons u + zcons w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [zcons]
    have hconsSmul (c : K) (u : Fin n → K) : zcons (c • u) = c • zcons u := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [zcons, Pi.smul_apply, smul_eq_mul]
    have hconsZero : zcons 0 = 0 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [zcons]
    obtain ⟨x, hx⟩ := ih (fun i => Fin.tail (a' i)) b' (fun a₀ b₀ => C (zcons a₀) b₀)
      (fun i => hcons i ▸ ha' i)
      (fun {_ _ _ _} hu hw => by simpa only [hconsAdd] using hadd hu hw)
      (fun {_ _ _} hc hu => by simpa only [hconsSmul] using hsmul hc hu)
      (fun {_} hr => hzero (hconsZero ▸ hr))
    let r (i : I) := b i - (Fin.tail (a i) ⬝ᵥ x)
    let lower (i : L) := r i.val / a i.val 0
    let upper (j : U) := r j.val / a j.val 0
    have hpair (i : L) (j : U) : lower i ≤ upper j := by
      change r i.val / a i.val 0 ≤ r j.val / a j.val 0
      apply (le_div_iff₀ j.property).mpr
      rw [mul_comm, ← mul_div_assoc]
      apply (div_le_iff_of_neg i.property).mpr
      have h := hx (Sum.inr (i, j))
      change (a j.val 0 • Fin.tail (a i.val) + (-a i.val 0) • Fin.tail (a j.val)) ⬝ᵥ x ≤
        a j.val 0 * b i.val + (-a i.val 0) * b j.val at h
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
      dsimp [r]
      nlinarith only [h]
    obtain ⟨t, htL, htU⟩ : ∃ t : K, (∀ i, lower i ≤ t) ∧ (∀ j, t ≤ upper j) := by
      rcases isEmpty_or_nonempty L with hL | hL
      · let _ := hL
        rcases isEmpty_or_nonempty U with hU | hU
        · let _ := hU
          exact ⟨0, isEmptyElim, isEmptyElim⟩
        · obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ upper Finset.univ_nonempty
          exact ⟨upper j, isEmptyElim, fun k => hj k (Finset.mem_univ k)⟩
      · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ lower Finset.univ_nonempty
        exact ⟨lower i, fun k => hi k (Finset.mem_univ k), hpair i⟩
    refine ⟨Fin.cons t x, fun i => ?_⟩
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change a i 0 * t + Fin.tail (a i) ⬝ᵥ x ≤ b i
    rw [← le_sub_iff_add_le]
    rcases lt_trichotomy (a i 0) 0 with hi | hi | hi
    · exact (div_le_iff_of_neg' hi).mp (htL ⟨i, hi⟩)
    · rw [hi, zero_mul, sub_nonneg]
      exact hx (Sum.inl (⟨i, hi⟩ : Z))
    · exact (le_div_iff₀' hi).mp (htU ⟨i, hi⟩)

private theorem finite_feasible_of_consistent {I J : Type*} [Finite I] [Fintype J]
    (a : I → J → K) (b : I → K) (C : (J → K) → K → Prop)
    (hC : ∀ i, C (a i) (b i))
    (hadd : ∀ {u w r s}, C u r → C w s → C (u + w) (r + s))
    (hsmul : ∀ {u r c}, 0 ≤ c → C u r → C (c • u) (c * r))
    (hzero : ∀ {r}, C 0 r → 0 ≤ r) :
    ∃ x : J → K, ∀ i, a i ⬝ᵥ x ≤ b i := by
  let e := Fintype.equivFin J
  obtain ⟨x, hx⟩ := fin_feasible_of_consistent (Fintype.card J) (fun i => a i ∘ e.symm) b
    (fun u r => C (u ∘ e) r)
    (fun i => by simpa [Function.comp_def] using hC i)
    (fun {_ _ _ _} hu hw => hadd hu hw)
    (fun {_ _ _} hc hu => hsmul hc hu)
    (fun {_} hr => hzero hr)
  refine ⟨x ∘ e, fun i => ?_⟩
  have heq : (a i ∘ e.symm) ⬝ᵥ x = a i ⬝ᵥ (x ∘ e) := comp_equiv_symm_dotProduct (a i) x e
  exact heq ▸ hx i

private theorem unnormalized_solution {J : Type*} [Fintype J] [Nonempty J]
    {P : Matrix J J K} (hP : Pᵀ = -P) :
    ∃ x : J → K, 0 ≤ x ∧ 0 ≤ P *ᵥ x ∧ 1 ≤ ∑ i, x i := by
  classical
  let a : Unit ⊕ (J ⊕ J) → J → K :=
    Sum.elim (fun _ _ => -1) (Sum.elim (fun i => -Pi.single i 1) (fun i j => -P i j))
  let b : Unit ⊕ (J ⊕ J) → K := Sum.elim (fun _ => -1) (fun _ => 0)
  -- These are the nonnegative combinations of the three kinds of constraints.
  -- Skew-symmetry rewrites the contribution of the payoff rows as `P *ᵥ y`.
  let C (v : J → K) (r : K) : Prop :=
    ∃ (y s : J → K) (t : K), 0 ≤ y ∧ 0 ≤ s ∧ 0 ≤ t ∧
      v = P *ᵥ y - s - (fun _ => t) ∧ r = -t
  have hrows (i : Unit ⊕ (J ⊕ J)) : C (a i) (b i) := by
    rcases i with - | i | i
    · refine ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, ?_, rfl⟩
      funext j
      simp [a]
    · refine ⟨0, Pi.single i 1, 0, le_rfl, ?_, le_rfl, ?_, by simp [b]⟩
      · intro j
        by_cases h : j = i <;> simp [h]
      · funext j
        simp [a]
    · refine ⟨Pi.single i 1, 0, 0, ?_, le_rfl, le_rfl, ?_, by simp [b]⟩
      · intro j
        by_cases h : j = i <;> simp [h]
      · funext j
        have hij := congr_fun (congr_fun hP j) i
        change P i j = -P j i at hij
        simpa [a, mulVec_single_one, Matrix.col] using congrArg Neg.neg hij
  have hadd {u w : J → K} {r s : K} (hu : C u r) (hw : C w s) : C (u + w) (r + s) := by
    obtain ⟨y, d, t, hy, hd, ht, rfl, rfl⟩ := hu
    obtain ⟨y', d', t', hy', hd', ht', rfl, rfl⟩ := hw
    refine ⟨y + y', d + d', t + t', add_nonneg hy hy', add_nonneg hd hd', add_nonneg ht ht', ?_,
      by ring⟩
    funext j
    simp only [mulVec_add, Pi.add_apply, Pi.sub_apply]
    ring
  have hsmul {u : J → K} {r c : K} (hc : 0 ≤ c) (hu : C u r) : C (c • u) (c * r) := by
    obtain ⟨y, d, t, hy, hd, ht, rfl, rfl⟩ := hu
    refine ⟨c • y, c • d, c * t, fun i => mul_nonneg hc (hy i), fun i => mul_nonneg hc (hd i),
      mul_nonneg hc ht, ?_, by rw [mul_neg]⟩
    funext j
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  have hzero {r : K} (hr : C 0 r) : 0 ≤ r := by
    obtain ⟨y, s, t, hy, hs, _, h, rfl⟩ := hr
    have hle (j : J) : t ≤ (P *ᵥ y) j := by
      have hj := congr_fun h j
      change (0 : K) = (P *ᵥ y) j - s j - t at hj
      have hsj : (0 : K) ≤ s j := hs j
      linarith only [hj, hsj]
    -- A negative constant would force `P *ᵥ y ≥ t > 0`, contradicting self-payoff.
    apply neg_nonneg.mpr
    by_contra! ht
    have hpay : (∑ j, y j) * t ≤ y ⬝ᵥ (P *ᵥ y) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (hy j)
    rw [self_payoff_eq_zero hP] at hpay
    have hsum : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => hy j
    have hys : ∑ j, y j = 0 := le_antisymm ((nonpos_of_mul_nonpos_left hpay ht)) hsum
    have hy0 : y = 0 := by
      funext j
      have hjle : y j ≤ ∑ k, y k := Finset.single_le_sum (fun k _ => hy k) (Finset.mem_univ j)
      rw [hys] at hjle
      exact le_antisymm hjle (hy j)
    obtain ⟨j⟩ := ‹Nonempty J›
    simpa [hy0, ht.not_ge] using hle j
  obtain ⟨x, hx⟩ := finite_feasible_of_consistent a b C hrows @hadd @hsmul @hzero
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    simpa [a, b, neg_dotProduct, single_dotProduct] using hx (Sum.inr (Sum.inl i))
  · intro i
    have hi := hx (Sum.inr (Sum.inr i))
    change (-(P i)) ⬝ᵥ x ≤ 0 at hi
    rw [neg_dotProduct, neg_nonpos] at hi
    exact hi
  · simpa [a, b, dotProduct] using hx (Sum.inl ())

/-- **Every nonempty finite symmetric zero-sum game has a solution.** If `P` is skew-symmetric
on a nonempty finite action type over a linearly ordered field, there is a mixed strategy `z`
with nonnegative weights summing to one and `P *ᵥ z.weights ≥ 0` componentwise. This theorem
proves existence only; `IsSymmetricZeroSumSolution.isSaddlePointOn` and
`symmetric_zero_sum_saddle_payoff_eq_zero` give the zero-payoff saddle as a consequence.
This extends Ilan Adler's real statement (Theorem 1, p. 166) to arbitrary linearly ordered
fields. The proof only uses finite linear inequalities and does not require suprema in `K`. -/
theorem exists_isSymmetricZeroSumSolution {J : Type*} [Fintype J] [Nonempty J]
    {P : Matrix J J K} (hP : Pᵀ = -P) : ∃ z : StdSimplex K J, IsSymmetricZeroSumSolution P z := by
  classical
  obtain ⟨x, hx, hPx, hsum⟩ := unnormalized_solution hP
  have hpos : 0 < ∑ i, x i := zero_lt_one.trans_le hsum
  let w : J → K := (∑ i, x i)⁻¹ • x
  have hw (i : J) : 0 ≤ w i := mul_nonneg (inv_nonneg.mpr hpos.le) (hx i)
  have hwtotal : ∑ i, w i = 1 := by
    simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  let z : StdSimplex K J :=
    ⟨Finsupp.equivFunOnFinite.symm w, fun i => by simpa using hw i,
      by simpa [Finsupp.sum_fintype] using hwtotal⟩
  refine ⟨z, hP, fun i => ?_⟩
  have hwz : (z.weights : J → K) = w := by simp [z]
  change (0 : K) ≤ (P *ᵥ (z.weights : J → K)) i
  rw [hwz]
  change 0 ≤ (P *ᵥ ((∑ j, x j)⁻¹ • x)) i
  rw [mulVec_smul]
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (hPx i)

/-- **Real symmetric zero-sum games have value zero.** For a skew-symmetric real `n × n` payoff
matrix with `0 < n`, both the row player's maximin and the column player's minimax equal zero,
in the convention of `matrixGame_minimax` where the row player receives the payoff. -/
theorem symmetric_zero_sum_real_value_eq_zero {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = -P) :
    (⨆ p : StdSimplex ℝ (Fin n), ⨅ q : StdSimplex ℝ (Fin n),
      p.weights ⬝ᵥ (P *ᵥ q.weights)) = 0 ∧
    (⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin n),
      p.weights ⬝ᵥ (P *ᵥ q.weights)) = 0 := by
  have hInf (f : StdSimplex ℝ (Fin n) → ℝ) : (⨅ q, -f q) = -(⨆ q, f q) := by
    change sInf (Set.range (Neg.neg ∘ f)) = -sSup (Set.range f)
    rw [Set.range_comp, Set.image_neg_eq_neg, Real.sInf_neg]
  have hSup (f : StdSimplex ℝ (Fin n) → ℝ) : (⨆ p, -f p) = -(⨅ p, f p) := by
    change sSup (Set.range (Neg.neg ∘ f)) = -sInf (Set.range f)
    rw [Set.range_comp, Set.image_neg_eq_neg, Real.sSup_neg]
  have hneg :
      (⨆ p : StdSimplex ℝ (Fin n), ⨅ q : StdSimplex ℝ (Fin n),
        p.weights ⬝ᵥ (P *ᵥ q.weights)) =
      -(⨅ q : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin n),
        p.weights ⬝ᵥ (P *ᵥ q.weights)) := calc
    _ = ⨆ p : StdSimplex ℝ (Fin n), ⨅ q : StdSimplex ℝ (Fin n),
          -(q.weights ⬝ᵥ (P *ᵥ p.weights)) := by
        congr with p
        congr with q
        exact payoff_swap hP p.weights q.weights
    _ = _ := by simp only [hInf, hSup]
  have heq := matrixGame_minimax hn hn P
  have h := add_eq_zero_iff_eq_neg.mpr (heq.symm.trans hneg)
  rw [← two_mul, mul_eq_zero] at h
  exact ⟨heq.trans (h.resolve_left two_ne_zero), h.resolve_left two_ne_zero⟩

/-- A finite nonempty symmetric zero-sum game over a linearly ordered field has value zero,
attained at a symmetric saddle point. Its solutions are precisely the mixed strategies `z`
with `P *ᵥ z.weights ≥ 0` componentwise. `StdSimplex` supplies nonnegative weights summing to one.
Symmetry means `Pᵀ = -P`; the row player pays the column player, so the row minimizes and the
column maximizes the payoff. Each pure row facing a solution therefore pays at least zero.

Source: Ilan Adler, "The equivalence of linear programs and zero-sum games",
International Journal of Game Theory 42(1), 165–177 (2013), p. 166, equation (3), the preceding
definition, and Theorem 1. The finite nonempty action set is explicit; the ordered-field
formulation extends the real statement by expressing value through an attained saddle payoff. -/
theorem symmetric_zero_sum_game_value_and_solutions
    {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [Nonempty ι] (P : Matrix ι ι K) (hP : Pᵀ = -P) :
    (∀ z : StdSimplex K ι,
      IsSymmetricZeroSumSolution P z ↔ ∀ i, 0 ≤ (P *ᵥ z.weights) i) ∧
    ∃ z : StdSimplex K ι, IsSymmetricZeroSumSolution P z ∧
      IsSaddlePointOn Set.univ Set.univ
        (fun p q : StdSimplex K ι => p.weights ⬝ᵥ (P *ᵥ q.weights)) z z ∧
      z.weights ⬝ᵥ (P *ᵥ z.weights) = 0 := by
  obtain ⟨z, hz⟩ := exists_isSymmetricZeroSumSolution hP
  exact ⟨fun _ => and_iff_right hP, z, hz, hz.isSaddlePointOn,
    symmetric_zero_sum_saddle_payoff_eq_zero hP hz.isSaddlePointOn⟩

end MathlibExt.GameTheory
