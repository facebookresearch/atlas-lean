/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib

/-! # Six-divisor Selberg weights over a complete period -/

namespace MetaMathlibExt
open Finset
private abbrev I :=
  Fin 6

private def d : I → ℕ :=
  ![1, 2, 3, 5, 6, 7]

private def P (n : ℕ) :=
  n * (n + 2) * (n + 6) * (n + 8)

private def pick (n : ℕ) (i : I) : ℤ :=
  if d i ∣ P n then 1 else 0

private def b : I → ℤ :=
  ![34, -18, -18, -15, 18, -7]

private noncomputable def best (i : I) : ℝ :=
  (b i : ℝ) / 34

private def z (n : ℕ) : ℤ :=
  ∑ i : I, pick n i * b i

private noncomputable def L (x : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i : I, (pick n i : ℝ) * x i

private noncomputable def energy (x : I → ℝ) (s : ℕ) : ℝ :=
  ∑ n ∈ range 210, (L x (s + n)) ^ 2

private theorem zbest (n : ℕ) : L best n = (z n : ℝ) / 34 := by
  unfold L best z; push_cast
  rw [sum_div]; apply sum_congr rfl; intro i _; ring

private theorem per (x : I → ℝ) (n : ℕ) : L x (n + 210) = L x n := by
  unfold L; apply sum_congr rfl; intro i _;
  have dv : d i ∣ 210 := (by decide +kernel : ∀ k : I, d k ∣ 210) i
  have e : n + 210 ≡ n [MOD d i] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, add_zero, Nat.mod_mod]
  have eq : P (n + 210) ≡ P n [MOD d i] :=
    ((e.mul (e.add_right 2)).mul (e.add_right 6)).mul (e.add_right 8)
  have iff : d i ∣ P (n + 210) ↔ d i ∣ P n := eq.dvd_iff (dvd_refl _)
  simp only [pick, iff]

private theorem shift (x : I → ℝ) (s : ℕ) : energy x s = energy x 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih]; unfold energy
    have e := sum_range_succ' (fun n ↦ (L x (s + n)) ^ 2) 210
    rw [sum_range_succ, per, Nat.add_zero] at e
    have h : ∀ j : ℕ, s + 1 + j = s + (j + 1) := by omega
    simp only [h]; linarith only [e]

private theorem normal : ∀ i : I, i ≠ 0 → ∑ n ∈ range 210, z n * pick n i = 0 := by
  decide +kernel

private theorem opt : energy best 0 = 315 / 17 := by
  unfold energy; simp only [zero_add, zbest, div_pow, ← sum_div];
  have e : (∑ n ∈ range 210, (z n) ^ 2) = 21420 := by decide +kernel
  have r : (∑ n ∈ range 210, (z n : ℝ) ^ 2) = 21420 := by exact_mod_cast e
  rw [r]; norm_num

private theorem ortho (x : I → ℝ) (hx : x 0 = 0) : (∑ n ∈ range 210, L best n * L x n) = 0 := by
  simp only [zbest]; unfold L
  simp_rw [mul_sum]; rw [sum_comm]; apply sum_eq_zero; intro i _
  by_cases ez : i = 0; · subst i; simp [hx]
  have e : (∑ n ∈ range 210, (z n : ℝ) * (pick n i : ℝ)) = 0 := by exact_mod_cast normal i ez
  calc
    _ = (∑ n ∈ range 210, (z n : ℝ) * (pick n i : ℝ)) * (x i / 34) := by
      rw [sum_mul]
      apply sum_congr rfl; intro n _; ring
    _ = _ := by rw [e, zero_mul]

private theorem add (x y : I → ℝ) (n : ℕ) : L (x + y) n = L x n + L y n := by
  unfold L
  simp [mul_add, sum_add_distrib]

private theorem square (x : I → ℝ) (hx : x 0 = 1) :
    energy x 0 = 315 / 17 + energy (x - best) 0 := by
  let y := x - best; have e : x = best + y := by dsimp [y]; abel
  have h : y 0 = 0 := by change x 0 - best 0 = 0; rw [hx]; norm_num [best, b]
  have id (n : ℕ) : (L x n) ^ 2 = (L best n) ^ 2 + 2 * (L best n * L y n) + (L y n) ^ 2 := by
    conv_lhs => rw [e, add]
    ring
  have g :
    energy x 0 = energy best 0 + 2 * (∑ n ∈ range 210, L best n * L y n) + energy y 0 := by
    unfold energy; simp only [zero_add, id, sum_add_distrib, mul_sum]
  rw [g, opt, ortho y h, mul_zero, add_zero]

private theorem unique (y : I → ℝ) (hy : y 0 = 0) (zero : energy y 0 = 0) : y = 0 := by
  change ∑ n ∈ range 210, (L y (0 + n)) ^ 2 = 0 at zero; simp only [zero_add] at zero
  have all0 (n : ℕ) (h : n < 210) : L y n = 0 :=
    sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun n _ ↦ sq_nonneg (L y n))).mp zero n (mem_range.mpr h))
  have u := all0 86 (by
  decide); have v := all0 31 (by decide); have w := all0 17 (by decide)
  have t := all0 16 (by decide); have a := all0 41 (by decide)
  norm_num [L, pick, P, d, Fin.sum_univ_succ, hy] at u v w t a
  funext i; fin_cases i <;> simp_all

private theorem minimum (x : I → ℝ) (s : ℕ) (h : x 0 = 1) :
    315 / 17 ≤ energy x s ∧ (energy x s = 315 / 17 ↔ x = best) := by
  rw [shift, square x h];
  have nn : 0 ≤ energy (x - best) 0 := sum_nonneg (fun n _ ↦ sq_nonneg _)
  refine ⟨by linarith, ?_⟩; constructor
  · intro eq; apply sub_eq_zero.mp; apply unique _ _ (by
    linarith); change x 0 - best 0 = 0
    rw [h]; norm_num [best, b]
  · rintro rfl; simp [energy, L]

private def gm (i j : I) :=
  ((range 210).filter fun n ↦ (d i).lcm (d j) ∣ P n).card

private def matrix : I → I → ℕ :=
  ![![210, 105, 140, 168, 70, 120], ![105, 105, 70, 84, 70, 60], ![140, 70, 140, 112, 70, 80],
    ![168, 84, 112, 168, 56, 96], ![70, 70, 70, 56, 70, 40], ![120, 60, 80, 96, 40, 120]]

private theorem matdata : ∀ i j, gm i j = matrix i j := by decide +kernel

private def values : I → ℤ :=
  ![1, 9, 12, 16, 19, 27]

private def vals : Fin 8 → ℤ :=
  ![-6, 1, 9, 12, 16, 19, 27, 34]

private def freq : Fin 8 → ℕ :=
  ![80, 60, 20, 16, 15, 12, 4, 3]

private theorem valueData :
    ∀ i : Fin 8, ((range 210).filter (fun n ↦ z n = vals i)).card = freq i := by
  decide +kernel

private def polyZ (n : ℤ) :=
  n * (n + 2) * (n + 6) * (n + 8)

private noncomputable def linear (x : I → ℝ) (n : ℤ) :=
  ∑ i : I, if (d i : ℤ) ∣ polyZ n then x i else 0

private noncomputable def period (x : I → ℝ) (s : ℤ) :=
  ∑ n ∈ range 210, (linear x (s + n)) ^ 2

private theorem castL (x : I → ℝ) (s : ℤ) (n : ℕ) :
    linear x (s + n) = L x ((s % 210).toNat + n) := by
  apply sum_congr rfl; intro i _; let m : ℕ := (s % 210).toNat + n;
  have e : s ≡ ((s % 210).toNat : ℤ) [ZMOD 210] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; exact (Int.emod_emod _ _).symm
  have dd : (d i : ℤ) ∣ 210 := by exact_mod_cast (by decide +kernel : ∀ j : I, d j ∣ 210) i
  have eq : (s + n) ≡ (m : ℤ) [ZMOD ↑(d i)] := by dsimp [m]; exact (e.of_dvd dd).add_right _
  have q : polyZ (s + n) ≡ (P m : ℤ) [ZMOD ↑(d i)] := by
    unfold polyZ P; push_cast
    exact ((eq.mul (eq.add_right 2)).mul (eq.add_right 6)).mul (eq.add_right 8)
  have u : ((d i : ℤ) ∣ polyZ (s + n)) ↔ d i ∣ P m := q.dvd_iff.trans Int.natCast_dvd_natCast
  change (if _ then _ else _) = (pick m i : ℝ) * x i;
  by_cases h : d i ∣ P m <;> simp [pick, h, u]

private theorem periodEq (x : I → ℝ) (s : ℤ) : period x s = energy x 0 := by
  unfold period
  simp only [castL]; exact shift x _

private theorem gramSum (i j : I) : (∑ n ∈ range 210, pick n i * pick n j) = (gm i j : ℤ) := by
  exact
    (by decide +kernel : ∀ i j : I, (∑ n ∈ range 210, pick n i * pick n j) = (gm i j : ℤ)) i j

private theorem gram (x : I → ℝ) : energy x 0 = ∑ i : I, ∑ j : I, (gm i j : ℝ) * x i * x j := by
  have e (n : ℕ) :
    L x n ^ 2 = ∑ i : I, ∑ j : I, ((pick n i : ℝ) * (pick n j : ℝ)) * x i * x j := by
    unfold L; rw [pow_two, sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum];
    apply sum_congr rfl; intro j _; ring
  unfold energy; simp only [zero_add, e]; rw [sum_comm]; apply sum_congr rfl; intro i _;
  rw [sum_comm]; apply sum_congr rfl; intro j _; rw [← sum_mul, ← sum_mul]; congr 2;
  exact_mod_cast gramSum i j

private theorem actualVal (n : ℕ) : 34 * linear best n = (z n : ℝ) := by
  have e := castL best 0 n; simp only [zero_add, Int.zero_emod, Int.toNat_zero] at e;
  rw [e, zbest]; ring

private theorem histReal {v : ℕ → ℝ} {a : ℤ} (sa : Finset ℕ) (eq : ∀ n, v n = (z n : ℝ)) :
    (sa.filter (fun n ↦ v n = (a : ℝ))).card = (sa.filter (fun n ↦ z n = a)).card := by
  congr 1; apply filter_congr; intro n _; rw [eq, Int.cast_inj]

/-- **Optimal six-divisor sieve weights over a period of 210**

For $P(n)=n(n+2)(n+6)(n+8)$ use divisors $d=(1,2,3,5,6,7)$ and real weights
$x=(x_1,x_2,x_3,x_5,x_6,x_7)$ with $x_1=1$. Put $L(n)=\sum_{d\mid P(n)}x_d$, taking
all other weights zero. Over any 210 consecutive integers the minimum of $\sum_n L(n)^2$
is $315/17$, or $3/34$ per integer. Only $34x=(34,-18,-18,-15,18,-7)$ attains it.
The quadratic form uses $G_{ab}=\#\{0\le n<210:\mathrm{lcm}(a,b)\mid P(n)\}$.
Its diagonal is $210,105,140,168,70,120$; for $a<b$ its entries in increasing index
order are $105,140,168,70,120;\ 70,84,70,60;\ 112,70,80;\ 56,96;\ 40$.
At the optimum $34L(n)$ takes the values $-6,1,9,12,16,19,27,34$ with respective
multiplicities $80,60,20,16,15,12,4,3$ in one period.

Source: K. Soundararajan, [Small gaps between prime numbers: The work of Goldston–Pintz–Yıldırım](https://arxiv.org/pdf/math/0605696#page=10),
pp. 9–11, equations (5)–(7). The minimum concerns only six divisor weights at this finite level. -/
public theorem optimal_six_divisor_sieve_weights_at_period_210 :
    let d : Fin 6 → ℕ := ![1, 2, 3, 5, 6, 7]
    let p (n : ℤ) := n * (n + 2) * (n + 6) * (n + 8)
    let w (i : Fin 6) : ℝ := ((![(34 : ℤ), -18, -18, -15, 18, -7] i : ℤ) : ℝ) / 34
    let l (x : Fin 6 → ℝ) (n : ℤ) := ∑ i : Fin 6, if (d i : ℤ) ∣ p n then x i else 0
    let f (x : Fin 6 → ℝ) (s : ℤ) := ∑ n ∈ range 210, (l x (s + n)) ^ 2
    let g (i j : Fin 6) :=
      ((range 210).filter fun n ↦ (d i).lcm (d j) ∣ n * (n + 2) * (n + 6) * (n + 8)).card
    (∀ i j : Fin 6,
        g i j =
          (![![210, 105, 140, 168, 70, 120], ![105, 105, 70, 84, 70, 60],
                ![140, 70, 140, 112, 70, 80], ![168, 84, 112, 168, 56, 96],
                ![70, 70, 70, 56, 70, 40], ![120, 60, 80, 96, 40, 120]] :
              Fin 6 → Fin 6 → ℕ)
            i j) ∧
      (∀ x s, f x s = ∑ i : Fin 6, ∑ j : Fin 6, (g i j : ℝ) * x i * x j) ∧
        (∀ (x : Fin 6 → ℝ) (s : ℤ), x 0 = 1 → 315 / 17 ≤ f x s ∧ (f x s = 315 / 17 ↔ x = w)) ∧
          (∀ s : ℤ, f w s / 210 = 3 / 34) ∧
            ∀ i : Fin 8,
              ((range 210).filter fun n : ℕ ↦
                    34 * l w n = (![(-6 : ℤ), 1, 9, 12, 16, 19, 27, 34] i : ℤ)).card =
                ![80, 60, 20, 16, 15, 12, 4, 3] i := by
  classical
  intro d p w l f g; refine ⟨matdata, fun x s ↦ (periodEq x s).trans (gram x), ?_, ?_, ?_⟩
  · intro x s hx; change _ ≤ period x s ∧ (period x s = _ ↔ _); rw [periodEq];
    exact minimum _ _ hx
  · intro s; change period best s / 210 = _; rw [periodEq, opt]; norm_num
  · intro i
    have e (n : ℕ) : 34 * l w n = (z n : ℝ) := actualVal n
    exact (histReal (a := vals i) (range 210) e).trans (valueData i)

end MetaMathlibExt
