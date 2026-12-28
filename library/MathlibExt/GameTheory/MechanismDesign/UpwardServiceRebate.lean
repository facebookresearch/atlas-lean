/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Consecutive-shift rebates at a fixed service obligation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UpwardServiceRebate
open Finset

/-- **Operating profit under an upward-only shift rebate.** Service alternates
between two sets of shifts. After the first and second shifts indexed by $i$ the
next first shift is indexed by $s(i)$. The permutation may give one cycle or
several. Levels are in the unit interval. Each positive change earns rate $t$;
there is no charge for decreases. Every shift costs the square of its level.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
choices. The service schedule and rebate rule are specified here. -/
def profit {I : Type*} [Fintype I] (s : I ≃ I) (t : ℝ) (a b : I → ℝ) :=
  t * (∑ i, (max 0 (b i - a i) + max 0 (a (s i) - b i))) - (∑ i, ((a i) ^ 2 + (b i) ^ 2))

/-- **Alternating high and low service is optimal without changing mean output.**
Let $m$ be the required mean in the unit interval, $t≥0$ the reward per unit of
increase, and $d$ the minimum of $t/2,m,1-m$. Over every feasible schedule, the
greatest per-shift profit is $td-d²-m²$. It is attained by alternating $m-d$ and
$m+d$. Thus a higher rebate initially enlarges fluctuations but eventually leaves
the attaining levels unchanged, even though the same quota is in force throughout.
The total bound also applies to an empty schedule without dividing by its length.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the feasible
choice comparison. The global cost bound and optimal fluctuation are derived here. -/
theorem shifts {I : Type*} [Fintype I] (s : I ≃ I) (m t : ℝ) (quota : m ∈ Set.Icc 0 1)
    (rebate : 0 ≤ t) : let n : ℝ := Fintype.card I; let d := min (t / 2) (min m (1 - m))
    let feasible := fun a b : I → ℝ => (∀ i, a i ∈ Set.Icc 0 1 ∧ b i ∈ Set.Icc 0 1) ∧
      (∑ i, (a i + b i))=2 * n * m
    feasible (fun _ => m - d) (fun _ => m + d) ∧
      profit s t (fun _ => m - d) (fun _ => m + d)=2 * n * (t * d - d ^ 2 - m ^ 2) ∧
      ∀ a b, feasible a b → profit s t a b≤2 * n * (t * d - d ^ 2 - m ^ 2) := by
  intro n d feasible
  have dn : 0≤d := le_min (by linarith) (le_min quota.1 (sub_nonneg.mpr quota.2))
  have dm : d≤m := (min_le_right ..).trans (min_le_left ..)
  have dy : d≤1 - m := (min_le_right ..).trans (min_le_right ..)
  have dt : d≤t / 2 := min_le_left ..
  have flat : max 0 (m + d - (m - d))=2 * d := by rw [max_eq_right (by linarith)]; ring
  have down : max 0 (m - d - (m + d))=0 := max_eq_left (by linarith)
  constructor
  · refine ⟨fun _ => ⟨⟨by linarith, by linarith [quota.2]⟩,
      ⟨by linarith [quota.1], by linarith⟩⟩, ?_⟩
    simp [n]; ring
  · refine ⟨?_, ?_⟩
    · dsimp only [profit]; rw [flat, down]; simp [n]; ring
    · rintro a b ⟨ok, mean⟩
      let next := fun i => a (s i)
      let T := fun x : I → ℝ => ∑ i, x i
      let V := fun x : I → ℝ => ∑ i, (x i) ^ 2
      let Z := fun x : I → ℝ => ∑ i, (x i - m) ^ 2
      let U := fun x y : I → ℝ => ∑ i, max 0 (y i - x i)
      have cycle (f : ℝ → ℝ) : (∑ i, f (next i))=∑ i, f (a i) :=
        Fintype.sum_equiv s _ _ (fun _ => rfl)
      have same : T next=T a := cycle id
      have zsame : Z next=Z a := cycle (fun y => (y - m) ^ 2)
      have use : T a + T b=2 * n * m := by simpa [T, sum_add_distrib] using mean
      have var (x : I → ℝ) : Z x=V x - 2 * m * T x + n * m ^ 2 := by
        dsimp [Z, V, T, n]
        simp_rw [show ∀ v : ℝ, (v - m) ^ 2=v ^ 2 - 2 * m * v + m ^ 2 by intro v; ring]
        simp [sum_add_distrib, sum_sub_distrib, mul_sum]
      have edge (x y : I → ℝ) : 4 * d * U x y≤Z x + Z y + 2 * n * d ^ 2 + 2 * d * (T y - T x) := by
        have point i : 4 * d * max 0 (y i - x i)≤
            (x i - m) ^ 2 + (y i - m) ^ 2 + 2 * d ^ 2 + 2 * d * (y i - x i) := by
          rcases le_total (x i) (y i) with l|r
          · rw [max_eq_right (sub_nonneg.mpr l)]
            nlinarith only [sq_nonneg (x i - m + d), sq_nonneg (y i - m - d)]
          · rw [max_eq_left (sub_nonpos.mpr r)]
            nlinarith only [sq_nonneg (x i - m - d), sq_nonneg (y i - m + d)]
        have sm := sum_le_sum (s := (univ : Finset I)) (fun i _ => point i)
        simp only [sum_add_distrib,← mul_sum, sum_sub_distrib,
          sum_const, card_univ, nsmul_eq_mul] at sm
        dsimp [U, Z, T, n]; nlinarith only [sm]
      let u := U a b + U b next
      have ub (x y : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1) (hy : ∀ i, y i ∈ Set.Icc 0 1) :
          U x y≤T y ∧ U x y≤n - T x := by
        refine ⟨sum_le_sum (fun i _ => max_le (hy i).1 (by linarith [(hx i).1])), ?_⟩
        have sm := sum_le_sum (s := (univ : Finset I)) (fun i _ => show max 0 (y i - x i)≤1 - x i
          from max_le (sub_nonneg.mpr (hx i).2) (by linarith [(hy i).2]))
        simpa [U, T, n, sum_sub_distrib] using sm
      have ⟨a₁, a₂⟩ := ub a b (fun i => (ok i).1) (fun i => (ok i).2)
      have ⟨b₁, b₂⟩ := ub b next (fun i => (ok i).2) (fun i => (ok (s i)).1)
      have ua : u≤2 * n * m := by dsimp [u]; linarith only [a₁, b₁, use, same]
      have ub' : u≤2 * n * (1 - m) := by dsimp [u]; linarith only [a₂, b₂, use, same]
      have reward : (t - 2 * d) * u≤(t - 2 * d) * (2 * n * d) := by
        by_cases atRate : d=t / 2
        · rw [atRate]; ring_nf; rfl
        · have bound : u≤2 * n * d := by
            have cmp : min m (1 - m) ≤ t / 2 := le_of_not_ge (fun le => atRate (min_eq_left le))
            have eq : d=min m (1 - m) := min_eq_right cmp
            rcases le_total m (1 - m) with l|r
            · rw [eq, min_eq_left l]; exact ua
            · rw [eq, min_eq_right r]; exact ub'
          exact mul_le_mul_of_nonneg_left bound (by linarith only [dt])
      have two := edge b next; rw [same, zsame] at two
      have dev : 2 * d * u≤V a + V b - 2 * n * m ^ 2 + 2 * n * d ^ 2 := by
        dsimp [u]; nlinarith only [edge a b, two, var a, var b, congrArg (fun x : ℝ => m * x) use]
      have val : profit s t a b=t * u - (V a + V b) := by
        simp [profit, u, U, V, next, sum_add_distrib]
      rw [val]; nlinarith only [dev, reward]

end MathlibExt.GameTheory.UpwardServiceRebate
