/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # A four-frequency cutoff with certified rational enclosures -/

namespace MetaMathlibExt
open Real Finset
private def q (i : Fin 4) : ℕ :=
  ![2, 3, 4, 5] i

private def p (i : Fin 4) : ℕ :=
  ![2, 3, 2, 5] i

private noncomputable def b (i : Fin 4) :=
  log (q i)

private noncomputable def a (i : Fin 4) :=
  log (p i) / √(q i)

private noncomputable def mom (j : ℕ) :=
  ∑ i : Fin 4, a i * b i ^ j

private noncomputable def F (t : ℝ) :=
  -∑ i : Fin 4, a i * cos (t * b i)

private def L (x : ℚ) :=
  ∑ j ∈ range 40, x ^ (2 * j + 1) / (2 * (j : ℚ) + 1)

private theorem logbound (x : ℚ) (hh : 0 ≤ x) (h1 : x < 1) :
    (2 * L x : ℚ) ≤ log ((1 + (x : ℝ)) / (1 - (x : ℝ))) ∧
      log ((1 + (x : ℝ)) / (1 - (x : ℝ))) ≤ (2 * (L x + x ^ 81 / (1 - x ^ 2)) : ℚ) := by
  have lo :=
    Real.sum_range_le_log_div (by exact_mod_cast hh : 0 ≤ (x : ℝ))
      (by exact_mod_cast h1 : (x : ℝ) < 1) 40
  have hi :=
    Real.log_div_le_sum_range_add (by exact_mod_cast hh : 0 ≤ (x : ℝ))
      (by exact_mod_cast h1 : (x : ℝ) < 1) 40
  have e : (L x : ℝ) = ∑ i ∈ range 40, (x : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    unfold L; push_cast; rfl
  push_cast; rw [e]; constructor <;> linarith

private def lgLo : Fin 4 → ℚ :=
  ![69314718055 / 100000000000, 109861228866 / 100000000000, 138629436111 / 100000000000,
    160943791243 / 100000000000]

private def lgHi (i : Fin 4) :=
  lgLo i + 1 / 100000000000

private def rtLo : Fin 4 → ℚ :=
  ![141421356237 / 100000000000, 173205080756 / 100000000000, 2, 223606797749 / 100000000000]

private def rtHi (i : Fin 4) :=
  rtLo i + 1 / 100000000000

private def u (i : Fin 4) : ℚ :=
  (q i - 1 : ℚ) / (q i + 1)

private theorem lgb (i : Fin 4) : (lgLo i : ℝ) ≤ b i ∧ b i ≤ (lgHi i : ℝ) := by
  have split :
    ∀ j : Fin 4,
      0 ≤ u j ∧
        u j < 1 ∧
          lgLo j ≤ 2 * L (u j) ∧ 2 * (L (u j) + (u j) ^ 81 / (1 - (u j) ^ 2)) ≤ lgHi j :=
    by decide +kernel
  obtain ⟨h, h', l, r⟩ := split i; obtain ⟨low, high⟩ := logbound _ h h';
  have e : (1 + (u i : ℝ)) / (1 - (u i : ℝ)) = q i := by fin_cases i <;> norm_num [u, q]
  rw [e] at low high;
  exact ⟨le_trans (by exact_mod_cast l) low, le_trans high (by exact_mod_cast r)⟩

private theorem sqrtb (i : Fin 4) : (rtLo i : ℝ) ≤ √(q i) ∧ √(q i) ≤ (rtHi i : ℝ) := by
  have h :
    ∀ j : Fin 4,
      0 < rtLo j ∧ 0 < rtHi j ∧ (rtLo j) ^ 2 ≤ (q j : ℚ) ∧ (q j : ℚ) ≤ (rtHi j) ^ 2 :=
    by decide +kernel
  obtain ⟨l, r, s, t⟩ := h i; have l' : 0 < (rtLo i : ℝ) := by exact_mod_cast l
  have r' : 0 < (rtHi i : ℝ) := by exact_mod_cast r
  have s' : (rtLo i : ℝ) ^ 2 ≤ q i := by exact_mod_cast s
  have t' : (q i : ℝ) ≤ (rtHi i : ℝ) ^ 2 := by exact_mod_cast t
  constructor <;>
    nlinarith [sq_sqrt (Nat.cast_nonneg (q i) : 0 ≤ (q i : ℝ)), sqrt_nonneg (q i)]

private def which (i : Fin 4) : Fin 4 :=
  ![0, 1, 0, 3] i

private def al (i : Fin 4) :=
  lgLo (which i) / rtHi i

private def ah (i : Fin 4) :=
  lgHi (which i) / rtLo i

private theorem coeffs (i : Fin 4) : (al i : ℝ) ≤ a i ∧ a i ≤ (ah i : ℝ) := by
  have e : p i = q (which i) := (by decide +kernel : ∀ j : Fin 4, p j = q (which j)) i
  have l := lgb (which i); have r := sqrtb i;
  have h : ∀ j : Fin 4, 0 < lgLo j ∧ 0 < rtLo j ∧ 0 < q j := by decide +kernel
  have bl : 0 < (lgLo (which i) : ℝ) := by exact_mod_cast (h _).1
  have rl : 0 < (rtLo i : ℝ) := by exact_mod_cast (h i).2.1
  unfold a al ah; push_cast; rw [e];
  exact
    ⟨div_le_div₀ (le_trans bl.le l.1) l.1 (rl.trans_le r.1) r.2,
      div_le_div₀ ((bl.le.trans l.1).trans l.2) l.2 rl r.1⟩

private theorem nonneg (i : Fin 4) : 0 ≤ a i ∧ 0 ≤ b i := by
  have pos : ∀ j : Fin 4, 0 ≤ al j ∧ 0 ≤ lgLo j := by decide +kernel
  exact
    ⟨le_trans (by exact_mod_cast (pos i).1) (coeffs i).1,
      le_trans (by exact_mod_cast (pos i).2) (lgb i).1⟩

private theorem D0 : iteratedDeriv 0 cos = cos :=
  iteratedDeriv_zero

private theorem D1 : iteratedDeriv 1 cos = (fun x ↦ -sin x) := by
  rw [show 1 = 0 + 1 by decide, iteratedDeriv_succ, D0]; funext x; simp only [Real.deriv_cos]

private theorem D2 : iteratedDeriv 2 cos = (fun x ↦ -cos x) := by
  rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ, D1]; funext x;
  simp only [deriv.fun_neg, Real.deriv_sin]

private theorem D3 : iteratedDeriv 3 cos = (sin) := by
  rw [show 3 = 2 + 1 by decide, iteratedDeriv_succ, D2]; funext x;
  simp only [deriv.fun_neg, Real.deriv_cos, neg_neg]

private theorem D4 : iteratedDeriv 4 cos = (cos) := by
  rw [show 4 = 3 + 1 by decide, iteratedDeriv_succ, D3]; funext x; simp only [Real.deriv_sin]

private theorem D5 : iteratedDeriv 5 cos = (fun x ↦ -sin x) := by
  rw [show 5 = 4 + 1 by decide, iteratedDeriv_succ, D4]; funext x; simp only [Real.deriv_cos]

private theorem D6 : iteratedDeriv 6 cos = (fun x ↦ -cos x) := by
  rw [show 6 = 5 + 1 by decide, iteratedDeriv_succ, D5]; funext x;
  simp only [deriv.fun_neg, Real.deriv_sin]

private theorem D7 : iteratedDeriv 7 cos = (sin) := by
  rw [show 7 = 6 + 1 by decide, iteratedDeriv_succ, D6]; funext x;
  simp only [deriv.fun_neg, Real.deriv_cos, neg_neg]

private theorem D8 : iteratedDeriv 8 cos = (cos) := by
  rw [show 8 = 7 + 1 by decide, iteratedDeriv_succ, D7]; funext x; simp only [Real.deriv_sin]

private theorem D9 : iteratedDeriv 9 cos = (fun x ↦ -sin x) := by
  rw [show 9 = 8 + 1 by decide, iteratedDeriv_succ, D8]; funext x; simp only [Real.deriv_cos]

private theorem D10 : iteratedDeriv 10 cos = (fun x ↦ -cos x) := by
  rw [show 10 = 9 + 1 by decide, iteratedDeriv_succ, D9]; funext x;
  simp only [deriv.fun_neg, Real.deriv_sin]

private noncomputable def poly5 (z : ℝ) :=
  1 - z ^ 2 / 2 + z ^ 4 / 24

private theorem error5 (z : ℝ) : |cos z - poly5 z| ≤ |z| ^ 6 / 720 := by
  by_cases zz : z = 0; · simp [zz, poly5]
  have nz : 0 ≠ z := Ne.symm zz
  obtain ⟨y, _, e⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := cos) (n := 5) nz
      contDiff_cos.contDiffOn
  have d (i : ℕ) : iteratedDerivWithin i cos (Set.uIcc 0 z) 0 = iteratedDeriv i cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc nz) contDiff_cos.contDiffAt
      Set.left_mem_uIcc
  have t : taylorWithinEval cos 5 (Set.uIcc 0 z) 0 z = poly5 z := by
    rw [taylor_within_apply]
    simp_rw [d];
    norm_num [Finset.sum_range_succ, poly5, Nat.factorial, D0, D1, D2, D3, D4, D5]; ring
  rw [t, show 5 + 1 = 6 by decide, D6, sub_zero] at e; rw [e, abs_div, abs_mul, abs_pow];
  norm_num [Nat.factorial];
  nlinarith [mul_le_mul_of_nonneg_right (abs_cos_le_one y) (pow_nonneg (abs_nonneg z) 6)]

private noncomputable def poly9 (z : ℝ) :=
  1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320

private theorem error9 (z : ℝ) : |cos z - poly9 z| ≤ |z| ^ 10 / 3628800 := by
  by_cases zz : z = 0; · simp [zz, poly9]
  have nz : 0 ≠ z := Ne.symm zz
  obtain ⟨y, _, e⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := cos) (n := 9) nz
      contDiff_cos.contDiffOn
  have d (i : ℕ) : iteratedDerivWithin i cos (Set.uIcc 0 z) 0 = iteratedDeriv i cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc nz) contDiff_cos.contDiffAt
      Set.left_mem_uIcc
  have t : taylorWithinEval cos 9 (Set.uIcc 0 z) 0 z = poly9 z := by
    rw [taylor_within_apply]
    simp_rw [d];
    norm_num [Finset.sum_range_succ, poly9, Nat.factorial, D0, D1, D2, D3, D4, D5, D6, D7, D8,
      D9];
    ring
  rw [t, show 9 + 1 = 10 by decide, D10, sub_zero] at e; rw [e, abs_div, abs_mul, abs_pow];
  norm_num [Nat.factorial];
  nlinarith [mul_le_mul_of_nonneg_right (abs_cos_le_one y) (pow_nonneg (abs_nonneg z) 10)]

private def ML (k : ℕ) :=
  ∑ i : Fin 4, al i * (lgLo i) ^ k

private def MH (k : ℕ) :=
  ∑ i : Fin 4, ah i * (lgHi i) ^ k

private theorem boundsM (k : ℕ) : (ML k : ℝ) ≤ mom k ∧ mom k ≤ (MH k : ℝ) := by
  unfold ML MH mom; push_cast;
  have pos (i : Fin 4) : (0 : ℝ) ≤ al i ∧ (0 : ℝ) ≤ lgLo i := by
    exact_mod_cast (by decide +kernel : ∀ j : Fin 4, 0 ≤ al j ∧ 0 ≤ lgLo j) i
  constructor
  · apply sum_le_sum; intro i _;
    exact
      mul_le_mul (coeffs i).1 (pow_le_pow_left₀ (pos i).2 (lgb i).1 _)
        (pow_nonneg (pos i).2 _) (nonneg i).1
  · apply sum_le_sum; intro i _;
    exact
      mul_le_mul (coeffs i).2 (pow_le_pow_left₀ (nonneg i).2 (lgb i).2 _)
        (pow_nonneg (nonneg i).2 _) ((nonneg i).1.trans (coeffs i).2)

private def cl (l u : ℚ) :=
  1 - u ^ 2 / 2 + l ^ 4 / 24 - u ^ 6 / 720 + l ^ 8 / 40320 - u ^ 10 / 3628800

private def cu (l u : ℚ) :=
  1 - l ^ 2 / 2 + u ^ 4 / 24 - l ^ 6 / 720 + u ^ 8 / 40320 + u ^ 10 / 3628800

private theorem cosine {l u : ℚ} {x : ℝ} (h : 0 ≤ l) (hx : (l : ℝ) ≤ x) (hy : x ≤ (u : ℝ)) :
    (cl l u : ℝ) ≤ cos x ∧ cos x ≤ (cu l u : ℝ) := by
  have la : (0 : ℝ) ≤ l := by exact_mod_cast h
  have xa := la.trans hx; have left (k : ℕ) : (l : ℝ) ^ k ≤ x ^ k := pow_le_pow_left₀ la hx k
  have right (k : ℕ) : x ^ k ≤ (u : ℝ) ^ k := pow_le_pow_left₀ xa hy k
  have e := abs_le.mp (error9 x); rw [abs_of_nonneg xa] at e; unfold cl cu poly9 at *;
  push_cast;
  constructor <;>
    linarith [left 2, left 4, left 6, left 8, right 2, right 4, right 6, right 8, right 10]

private def tl : Fin 3 → ℚ :=
  ![0, 1 / 8, 1 / 4]

private def bottom : Fin 3 → ℚ :=
  ![-2190750 / 1000000, -2163233 / 1000000, -2081549 / 1000000]

private def lowerC (j : Fin 3) (i : Fin 4) :=
  cl (tl j * lgLo i) (tl j * lgHi i)

private def aboveC (j : Fin 3) (i : Fin 4) :=
  cu (tl j * lgLo i) (tl j * lgHi i)

private theorem evaluate (j : Fin 3) :
    (bottom j : ℝ) < F (tl j) ∧ F (tl j) < (bottom j : ℝ) + 1 / 1000000 := by
  have num :
    ∀ j : Fin 3,
      0 ≤ tl j ∧
        bottom j < -(∑ i : Fin 4, ah i * aboveC j i) ∧
          -(∑ i : Fin 4, al i * lowerC j i) < bottom j + 1 / 1000000 ∧
            ∀ i : Fin 4, 0 ≤ tl j * lgLo i ∧ 0 ≤ lowerC j i ∧ 0 ≤ al i :=
    by decide +kernel
  obtain ⟨tpos, low, high, nn⟩ := num j; have t : 0 ≤ (tl j : ℝ) := by exact_mod_cast tpos
  have c (i : Fin 4) :
    (lowerC j i : ℝ) ≤ cos ((tl j : ℝ) * b i) ∧ cos ((tl j : ℝ) * b i) ≤ (aboveC j i : ℝ) := by
    apply cosine (nn i).1 <;> push_cast <;>
      first
      | exact mul_le_mul_of_nonneg_left (lgb i).1 t
      | exact mul_le_mul_of_nonneg_left (lgb i).2 t
  have l :
    (∑ i : Fin 4, al i * lowerC j i : ℚ) ≤ (∑ i : Fin 4, a i * cos ((tl j : ℝ) * b i)) := by
    push_cast; apply sum_le_sum; intro i _;
    exact mul_le_mul (coeffs i).1 (c i).1 (by exact_mod_cast (nn i).2.1) (nonneg i).1
  have u :
    (∑ i : Fin 4, a i * cos ((tl j : ℝ) * b i)) ≤ (∑ i : Fin 4, ah i * aboveC j i : ℚ) := by
    push_cast; apply sum_le_sum; intro i _;
    exact
      mul_le_mul (coeffs i).2 (c i).2
        ((show (0 : ℝ) ≤ lowerC j i by exact_mod_cast (nn i).2.1).trans (c i).1)
        ((nonneg i).1.trans (coeffs i).2)
  unfold F; constructor
  · exact lt_of_lt_of_le (by exact_mod_cast low) (neg_le_neg u)
  · have h := (Rat.cast_lt (K := ℝ)).mpr high
    push_cast at h; push_cast at l; exact lt_of_le_of_lt (neg_le_neg l) h

private theorem rem4 (t : ℝ) :
    |F t - (-mom 0 + t ^ 2 * mom 2 / 2 - t ^ 4 * mom 4 / 24)| ≤ |t| ^ 6 * mom 6 / 720 := by
  have e :
    F t - (-mom 0 + t ^ 2 * mom 2 / 2 - t ^ 4 * mom 4 / 24) =
      ∑ i : Fin 4, -a i * (cos (t * b i) - poly5 (t * b i)) := by
    unfold F mom poly5
    simp only [mul_sum, sum_div, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib,
      pow_zero, mul_one];
    apply sum_congr rfl; intro i _; ring
  rw [e];
  calc
    _ ≤ ∑ i : Fin 4, |-a i * (cos (t * b i) - poly5 (t * b i))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, a i * (|t * b i| ^ 6 / 720) :=
      sum_le_sum
        (fun i _ ↦ by
          rw [abs_mul, abs_neg, abs_of_nonneg (nonneg i).1]
          exact mul_le_mul_of_nonneg_left (error5 _) (nonneg i).1)
    _ = _ := by
      unfold mom; rw [mul_sum, sum_div]; apply sum_congr rfl; intro i _
      rw [abs_mul, abs_of_nonneg (nonneg i).2]; ring

private theorem moments :
    3531475 / 1000000 < mom 2 ∧ mom 2 < 3531476 / 1000000 ∧ mom 6 / 720 < 22416 / 1000000 := by
  have v :
    (3531475 / 1000000 : ℚ) < ML 2 ∧
      MH 2 < 3531476 / 1000000 ∧ MH 6 / 720 < 22416 / 1000000 :=
    by decide +kernel
  have l := (Rat.cast_lt (K := ℝ)).mpr v.1; have r := (Rat.cast_lt (K := ℝ)).mpr v.2.1;
  have h := (Rat.cast_lt (K := ℝ)).mpr v.2.2
  push_cast at l r h;
  exact
    ⟨l.trans_le (boundsM 2).1, lt_of_le_of_lt (boundsM 2).2 r, by linarith [(boundsM 6).2]⟩

/-- **A certified four-term prime-power cosine cutoff**

At the cutoff $p^k\le5$, the four pairs $(p,q=p^k)$ are $(2,2),(3,3),(2,4),(5,5)$.
Put $a_q=\log(p)/\sqrt q$, $b_q=\log q$, $F(t)=-\sum_q a_q\cos(tb_q)$ and
$M_j=\sum_q a_qb_q^j$. The term at 4 has numerator $\log2$, not $\log4$.
The error of $-M_0+t^2M_2/2-t^4M_4/24$ is at most $|t|^6M_6/720$.
We have $3.531475<M_2<3.531476$ and $M_6/720<0.022416$.
At $t=0,1/8,1/4$ the respective strict bounds on $F(t)$ are
$(-2.190750,-2.190749)$, $(-2.163233,-2.163232)$ and $(-2.081549,-2.081548)$.
They follow from rational logarithm and square-root bounds and the cosine Taylor
remainder. No claim is made about zeta zeros or the behavior of an infinite sum.

Source: Barry Mazur and William Stein, [Prime Numbers and the Riemann Hypothesis](https://github.com/williamstein/rh/blob/6f31aafa5bfb3f52ba1ae4b39c4ba409bdc01a34/rh/rh.tex#L3253-L3282),
“A sneak preview of Part III”, the four-term warm-up. -/
public theorem validated_four_term_prime_power_cosine_cutoff :
    let q : Fin 4 → ℕ := ![2, 3, 4, 5]
    let p : Fin 4 → ℕ := ![2, 3, 2, 5]
    let a (i : Fin 4) := log (p i) / √(q i)
    let b (i : Fin 4) := log (q i)
    let F (t : ℝ) := -∑ i : Fin 4, a i * cos (t * b i)
    let M (k : ℕ) := ∑ i : Fin 4, a i * b i ^ k
    (∀ t : ℝ, |F t - (-M 0 + t ^ 2 * M 2 / 2 - t ^ 4 * M 4 / 24)| ≤ |t| ^ 6 * M 6 / 720) ∧
      3531475 / 1000000 < M 2 ∧
        M 2 < 3531476 / 1000000 ∧
          M 6 / 720 < 22416 / 1000000 ∧
            ∀ j : Fin 3,
              let t : ℚ := ![0, 1 / 8, 1 / 4] j;
              let z : ℚ := ![-2190750 / 1000000, -2163233 / 1000000, -2081549 / 1000000] j
              (z : ℝ) < F t ∧ F t < (z : ℝ) + 1 / 1000000 :=
  by intro q p a b f m; exact ⟨rem4, moments.1, moments.2.1, moments.2.2, evaluate⟩

end MetaMathlibExt
