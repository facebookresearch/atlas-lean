/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformation
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The InfoNCE objective is at most the mutual information and at most the log of the draws

For a joint law $p$ of $(X, Y)$ on finite sets, $K \ge 1$ draws and every real critic $f(x, y)$,
draw the pair $(x, y_0)$ from $p$ and $y_1, \dots, y_{K-1}$ from the marginal law of $Y$, the
$K - 1$ other draws independent of one another and of the pair. The InfoNCE objective, the mean of

$$\log \frac{e^{f(x, y_0)}}{\frac{1}{K} \sum_{k < K} e^{f(x, y_k)}},$$

is at most the mutual information $I(X; Y)$, in nats, and at most $\log K$: the objective of every
critic is a lower bound on $I(X; Y)$ that cannot exceed $\log K$.

* `infoNCE`: the InfoNCE objective of a critic, with $K = n + 1$ draws.
* `infoNCE_le_mutualInfo`: the objective is at most the mutual information.
* `infoNCE_le_log`: the objective is at most $\log K$.

## References

* A. van den Oord, Y. Li and O. Vinyals, *Representation learning with contrastive predictive
  coding*, preprint, 2018.
* B. Poole, S. Ozair, A. van den Oord, A. A. Alemi and G. Tucker, *On variational bounds of mutual
  information*, International Conference on Machine Learning, 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.InfoNCE

open Finset Real InformationTheory

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **The InfoNCE objective of a critic $f$ with $K = n + 1$ draws.** Let $p$ be a joint law on
finite sets $X \times Y$, with marginal law $p_Y(y) = \sum_{x'} p(x', y)$, and $f(x, y)$ a real
function. Draw $(x, y_0)$ from $p$ and $y_1, \dots, y_n$ from $p_Y$, the $n$ other draws
independent of one another and of the pair. The objective is the mean of

$$\log \frac{e^{f(x, y_0)}}{\frac{1}{n + 1} \sum_{k \le n} e^{f(x, y_k)}}.$$

Source: the InfoNCE loss, in substance in A. van den Oord, Y. Li and O. Vinyals, *Representation
learning with contrastive predictive coding*, preprint, 2018; introduced here as notation. -/
noncomputable def infoNCE (n : ℕ) (p : PMF (X × Y)) (f : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y : Fin (n + 1) → Y,
    (p (x, y 0)).toReal * (∏ k : Fin n, ∑ x', (p (x', y k.succ)).toReal) *
      log (exp (f x (y 0)) / ((∑ k, exp (f x (y k))) / (n + 1)))

-- The masses of a law on a finite set are nonnegative and sum to one.
private theorem sum_toReal (p : PMF (X × Y)) : ∑ x, ∑ y, (p (x, y)).toReal = 1 := by
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [← Fintype.sum_prod_type' (fun x y => (p (x, y)).toReal), ← ENNReal.toReal_sum
    (fun c _ => p.apply_ne_top c), h, ENNReal.toReal_one]

-- A sum over `n + 1` draws splits into the first draw and the `n` others.
private theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Y) → ℝ) :
    ∑ y, F y = ∑ a, ∑ b : Fin n → Y, F (Fin.cons a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Y) _ _ fun _ => rfl).symm

-- Independent draws from a law have total mass one.
private theorem sum_prod_marginal {n : ℕ} (q : Y → ℝ) (hq : ∑ y, q y = 1) :
    ∑ b : Fin n → Y, ∏ k, q (b k) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) y => q y), hq, prod_const_one]

-- Exchanging the first draw with draw `j` leaves the mean of a symmetric weight unchanged.
private theorem sum_swap {n : ℕ} (w : Y → ℝ) (g : Y → ℝ) (S : (Fin (n + 1) → Y) → ℝ)
    (hS : ∀ (y : Fin (n + 1) → Y) (σ : Equiv.Perm (Fin (n + 1))), S (y ∘ σ) = S y)
    (j : Fin (n + 1)) :
    ∑ y : Fin (n + 1) → Y, (∏ k, w (y k)) * (g (y j) / S y) =
      ∑ y : Fin (n + 1) → Y, (∏ k, w (y k)) * (g (y 0) / S y) := by
  let e : (Fin (n + 1) → Y) ≃ (Fin (n + 1) → Y) :=
    (Equiv.swap 0 j).arrowCongr (Equiv.refl Y)
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun y _ => ?_
  have he : ∀ k, e y k = y (Equiv.swap 0 j k) := fun k => by
    simp [e, Equiv.arrowCongr_apply, Equiv.symm_swap]
  have hey : e y = y ∘ Equiv.swap 0 j := funext he
  rw [hey, hS]
  simp only [Function.comp_apply, Equiv.swap_apply_right]
  congr 1
  exact Equiv.prod_comp (Equiv.swap 0 j) fun k => w (y k)

-- The pair and the other draws have total mass one.
private theorem sum_pair_mass (n : ℕ) (p : PMF (X × Y)) :
    ∑ x, ∑ y : Fin (n + 1) → Y,
      (p (x, y 0)).toReal * ∏ k : Fin n, ∑ x', (p (x', y k.succ)).toReal = 1 := by
  have hsum := sum_toReal p
  have hsumY : ∑ y, ∑ x', (p (x', y)).toReal = 1 := by rw [Finset.sum_comm]; exact hsum
  rw [← hsum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_cons]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← mul_sum, sum_prod_marginal (fun y => ∑ x', (p (x', y)).toReal) hsumY, mul_one]

/-- **For every critic $f$ and $K = n + 1 \ge 1$ draws, the InfoNCE objective is at most the mutual
information $I(X; Y)$.** Let $p$ be a joint law on finite sets $X \times Y$ and $f(x, y)$ a real
function. With $(x, y_0)$ drawn from $p$ and $y_1, \dots, y_n$ from the marginal law of $Y$, the
$n$ other draws independent of one another and of the pair, the mean of
$\log \bigl(e^{f(x, y_0)} / (\frac{1}{n + 1} \sum_{k \le n} e^{f(x, y_k)})\bigr)$ is at most the
mutual information in nats, with $p_X$ and $p_Y$ the marginal laws of $X$ and $Y$:

$$I(X; Y) = \sum_{x, y} p(x, y) \log \frac{p(x, y)}{p_X(x)\, p_Y(y)}.$$

Source: in substance, A. van den Oord, Y. Li and O. Vinyals, *Representation learning with
contrastive predictive coding*, preprint, 2018, and B. Poole, S. Ozair, A. van den Oord, A. A. Alemi
and G. Tucker, *On variational bounds of mutual information*, ICML 2019; derived here: this
statement. -/
theorem infoNCE_le_mutualInfo (n : ℕ) (p : PMF (X × Y)) (f : X → Y → ℝ) :
    infoNCE n p f ≤ mutualInfo p := by
  classical
  set P : X → Y → ℝ := fun x y => (p (x, y)).toReal with hPdef
  set pY : Y → ℝ := fun y => ∑ x', P x' y with hpY
  set pX : X → ℝ := fun x => ∑ y', P x y' with hpX
  have hP : ∀ x y, 0 ≤ P x y := fun _ _ => ENNReal.toReal_nonneg
  have hpY0 : ∀ y, 0 ≤ pY y := fun y => sum_nonneg fun x _ => hP x y
  have hpX0 : ∀ x, 0 ≤ pX x := fun x => sum_nonneg fun y _ => hP x y
  have hsum : ∑ x, ∑ y, P x y = 1 := sum_toReal p
  have hsumY : ∑ y, pY y = 1 := by rw [hpY, Finset.sum_comm]; exact hsum
  have hPY : ∀ x y, P x y ≤ pY y := fun x y =>
    single_le_sum (f := fun x' => P x' y) (fun x' _ => hP x' y) (mem_univ x)
  have hPX : ∀ x y, P x y ≤ pX x := fun x y =>
    single_le_sum (f := fun y' => P x y') (fun y' _ => hP x y') (mem_univ y)
  -- the normalizer of the critic
  set S : X → (Fin (n + 1) → Y) → ℝ := fun x y => ∑ k, exp (f x (y k)) with hSdef
  have hSpos : ∀ x y, 0 < S x y := fun x y => sum_pos (fun k _ => exp_pos _) univ_nonempty
  set ρ : X → (Fin (n + 1) → Y) → ℝ := fun x y => exp (f x (y 0)) / (S x y / (n + 1)) with hρ
  have hρpos : ∀ x y, 0 < ρ x y := fun x y =>
    div_pos (exp_pos _) (div_pos (hSpos x y) (by positivity))
  -- the law of the pair and the other draws, and the reweighted law of independent draws
  set q : X × (Fin (n + 1) → Y) → ℝ := fun c => P c.1 (c.2 0) * ∏ k : Fin n, pY (c.2 k.succ)
    with hq
  set r : X × (Fin (n + 1) → Y) → ℝ := fun c => pX c.1 * (∏ k, pY (c.2 k)) * ρ c.1 c.2 with hr
  have hq0 : ∀ c, 0 ≤ q c := fun c => mul_nonneg (hP _ _) (prod_nonneg fun k _ => hpY0 _)
  have hr0 : ∀ c, 0 ≤ r c := fun c =>
    mul_nonneg (mul_nonneg (hpX0 _) (prod_nonneg fun k _ => hpY0 _)) (hρpos _ _).le
  -- total masses
  have hqsum : ∑ c, q c = 1 := by
    rw [Fintype.sum_prod_type]
    exact sum_pair_mass n p
  have hmean : ∀ x, ∑ y : Fin (n + 1) → Y, (∏ k, pY (y k)) * ρ x y = 1 := by
    intro x
    have hall : ∀ j : Fin (n + 1),
        ∑ y : Fin (n + 1) → Y, (∏ k, pY (y k)) * (exp (f x (y j)) / S x y) =
          ∑ y : Fin (n + 1) → Y, (∏ k, pY (y k)) * (exp (f x (y 0)) / S x y) :=
      sum_swap pY (fun z => exp (f x z)) (S x) (fun y σ => by
        simp only [hSdef, Function.comp_apply]
        exact Equiv.sum_comp σ fun k => exp (f x (y k)))
    have htot : ∑ j : Fin (n + 1), ∑ y : Fin (n + 1) → Y,
        (∏ k, pY (y k)) * (exp (f x (y j)) / S x y) = 1 := by
      rw [Finset.sum_comm]
      have : ∀ y : Fin (n + 1) → Y, ∑ j, (∏ k, pY (y k)) * (exp (f x (y j)) / S x y) =
          ∏ k, pY (y k) := fun y => by
        rw [← mul_sum, ← sum_div, div_self (hSpos x y).ne', mul_one]
      rw [sum_congr rfl fun y _ => this y]
      rw [← Fintype.prod_sum (fun (_ : Fin (n + 1)) z => pY z), hsumY, prod_const_one]
    rw [sum_congr rfl fun j _ => hall j, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at htot
    rw [← htot, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [hρ]
    field_simp
    push_cast
    ring
  have hrsum : ∑ c, r c = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hr]
    have : ∀ x, ∑ y : Fin (n + 1) → Y, pX x * (∏ k, pY (y k)) * ρ x y = pX x := fun x => by
      conv_rhs => rw [← mul_one (pX x), ← hmean x]
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [sum_congr rfl fun x _ => this x]
    simp only [hpX]
    exact hsum
  -- the reweighted law charges every case that the pair can produce
  have hsupp : ∀ c, r c = 0 → q c = 0 := by
    rintro ⟨x, y⟩ hrc
    simp only [hr, Fin.prod_univ_succ, mul_eq_zero, (hρpos x y).ne', or_false] at hrc
    simp only [hq, mul_eq_zero]
    rcases hrc with hx | hy0 | hW
    · exact Or.inl (le_antisymm ((hPX x (y 0)).trans_eq hx) (hP _ _))
    · exact Or.inl (le_antisymm ((hPY x (y 0)).trans_eq hy0) (hP _ _))
    · exact Or.inr hW
  have gibbs := (Real.sum_mul_log_div_nonneg_eq_zero_iff q r hq0 hr0 hsupp
    (by rw [hqsum, hrsum])).1
  -- the divergence splits into the mutual information minus the objective
  have hsplit : ∀ c, q c * log (q c / r c) =
      q c * log (P c.1 (c.2 0) / (pX c.1 * pY (c.2 0))) - q c * log (ρ c.1 c.2) := by
    rintro ⟨x, y⟩
    by_cases hqc : q (x, y) = 0
    · rw [hqc]; ring
    have hPne : P x (y 0) ≠ 0 := fun h => hqc (by simp only [hq, h, zero_mul])
    have hWne : (∏ k : Fin n, pY (y k.succ)) ≠ 0 := fun h => hqc (by simp only [hq, h, mul_zero])
    have hXne : pX x ≠ 0 := fun h => hPne (le_antisymm ((hPX x (y 0)).trans_eq h) (hP _ _))
    have hYne : pY (y 0) ≠ 0 := fun h => hPne (le_antisymm ((hPY x (y 0)).trans_eq h) (hP _ _))
    have hρne := (hρpos x y).ne'
    have hqr : q (x, y) / r (x, y) = P x (y 0) / (pX x * pY (y 0)) / ρ x y := by
      simp only [hq, hr, Fin.prod_univ_succ]
      field_simp
    rw [hqr, log_div (div_ne_zero hPne (mul_ne_zero hXne hYne)) (hρpos x y).ne', mul_sub]
  have hI : ∑ c, q c * log (P c.1 (c.2 0) / (pX c.1 * pY (c.2 0))) = mutualInfo p := by
    rw [mutualInfo_eq_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_cons]
    refine sum_congr rfl fun a _ => ?_
    simp only [hq, Fin.cons_zero, Fin.cons_succ]
    have : ∀ b : Fin n → Y, (P x a * ∏ k, pY (b k)) * log (P x a / (pX x * pY a)) =
        P x a * log (P x a / (pX x * pY a)) * ∏ k, pY (b k) := fun b => by ring
    rw [sum_congr rfl fun b _ => this b, ← mul_sum, sum_prod_marginal pY hsumY, mul_one]
  have hN : ∑ c, q c * log (ρ c.1 c.2) = infoNCE n p f := by
    rw [infoNCE, Fintype.sum_prod_type]
  have := gibbs
  simp only [hsplit, sum_sub_distrib, hI, hN] at this
  linarith

/-- **For every critic $f$ and $K = n + 1 \ge 1$ draws, the InfoNCE objective is at most
$\log K$.** Let $p$ be a joint law on finite sets $X \times Y$ and $f(x, y)$ a real function. With
$(x, y_0)$ drawn from $p$ and $y_1, \dots, y_n$ from the marginal law of $Y$, the $n$ other draws
independent of one another and of the pair, the mean of
$\log \bigl(e^{f(x, y_0)} / (\frac{1}{n + 1} \sum_{k \le n} e^{f(x, y_k)})\bigr)$ is at most
$\log (n + 1)$.

Source: in substance, A. van den Oord, Y. Li and O. Vinyals, *Representation learning with
contrastive predictive coding*, preprint, 2018, and B. Poole, S. Ozair, A. van den Oord, A. A. Alemi
and G. Tucker, *On variational bounds of mutual information*, ICML 2019; derived here: this
statement. -/
theorem infoNCE_le_log (n : ℕ) (p : PMF (X × Y)) (f : X → Y → ℝ) :
    infoNCE n p f ≤ log (n + 1) := by
  have hP : ∀ x y, 0 ≤ (p (x, y)).toReal := fun _ _ => ENNReal.toReal_nonneg
  have hpY0 : ∀ y, 0 ≤ ∑ x', (p (x', y)).toReal := fun y => sum_nonneg fun x _ => hP x y
  have hterm : ∀ x (y : Fin (n + 1) → Y),
      log (exp (f x (y 0)) / ((∑ k, exp (f x (y k))) / (n + 1))) ≤ log (n + 1) := by
    intro x y
    have hS : 0 < ∑ k, exp (f x (y k)) := sum_pos (fun k _ => exp_pos _) univ_nonempty
    apply log_le_log (div_pos (exp_pos _) (div_pos hS (by positivity)))
    rw [div_le_iff₀ (div_pos hS (by positivity)), mul_div_cancel₀ _ (by positivity)]
    exact single_le_sum (f := fun k => exp (f x (y k))) (fun k _ => (exp_pos _).le)
      (mem_univ 0)
  calc infoNCE n p f
      ≤ ∑ x, ∑ y : Fin (n + 1) → Y,
          (p (x, y 0)).toReal * (∏ k : Fin n, ∑ x', (p (x', y k.succ)).toReal) * log (n + 1) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hterm x y)
            (mul_nonneg (hP _ _) (prod_nonneg fun k _ => hpY0 _))
    _ = log (n + 1) := by
        simp only [← sum_mul]
        rw [sum_pair_mass n p, one_mul]

end Cslib.MachineLearning.InfoNCE
