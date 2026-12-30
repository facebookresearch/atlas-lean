/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Polynomial
import MathlibExt.Analysis.Normed.Module.BestApproximation

/-!
# Chebyshev equioscillation theorem and de la Vallée Poussin's theorem

Let `f` be a real-valued function on an interval `[a, b]` and let `p` be a real
polynomial of degree at most `n`. If the error `f - p` equioscillates at `n + 2`
points of `[a, b]`: the error satisfies `|f y - p.eval y| ≤ E` throughout
`[a, b]`, and there are `x₀ < x₁ < ⋯ < xₙ₊₁` in `[a, b]` and a sign
`σ = ±1` with `f (xᵢ) - p (xᵢ) = σ * (-1) ^ i * E` for all `i`, then `p` is the
*unique* best uniform approximation to `f` among polynomials of degree at most
`n` on `[a, b]`: no such polynomial has uniform error `< E` on `[a, b]`, and any
whose error is `≤ E` at the `n + 2` points `xᵢ` is `p` itself (in particular any with
uniform error `≤ E`).

More generally, de la Vallée Poussin's theorem says that if instead the error
`f - p` merely alternates with a one-sided lower bound `η` at `n + 2` points,
`η ≤ σ * (-1) ^ i * (f (xᵢ) - p (xᵢ))` for a weight `σ` with `|σ| ≤ 1`, then every
polynomial of degree at most `n` has uniform error at least `η` on `[a, b]`. The
classical statement, with a sign `σ = ±1`, is the special case.

Both theorems follow from one alternation lemma: a nonzero polynomial of degree
at most `n` cannot have its values at `n + 2` strictly increasing points
alternate in sign in the sense `(-1) ^ i * r (xᵢ) ≤ 0` for all `i`. The lemma is
proved by induction on `n`, factoring `r` at `x₀`, at `x₁`, or at a root in
`(x₀, x₁)` supplied by the intermediate value theorem, and applying the induction
hypothesis to `-s` where `r = (X - c) * s`.

For continuous functions on a nondegenerate compact interval, a best approximation
exists. Unless the fit is exact, the residual must alternate at `n + 2` extreme points:
with fewer sign changes, a sign-matching polynomial gives a uniform improvement.
See L. N. Trefethen, *Approximation Theory and Approximation Practice*
(SIAM, 2013), Chapter 10 (Theorem 10.1), and R. A. DeVore and G. G. Lorentz,
*Constructive Approximation*, Chapter 3.
-/

@[expose] public section

namespace MathlibExt.Analysis.Approximation.Equioscillation

open Polynomial

/-- A polynomial `p` of degree at most `n` equioscillates against `f` on `[a, b]`
with amplitude `E` and sign `σ = ±1` at the `n + 2` points `x 0 < ⋯ < x (n+1)`,
if `f (x i) - p (x i) = σ * (-1) ^ i * E` for every `i ≤ n + 1`, and
`|f y - p.eval y| ≤ E` for every `y ∈ [a, b]`. -/
def Equioscillates (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (p : ℝ[X]) (E σ : ℝ) (x : ℕ → ℝ) :
    Prop :=
  (σ = 1 ∨ σ = -1) ∧
  p.natDegree ≤ n ∧
  StrictMonoOn x (Set.Icc 0 (n + 1)) ∧
  (∀ i ∈ Set.Icc 0 (n + 1), x i ∈ Set.Icc a b) ∧
  (∀ i ∈ Set.Icc 0 (n + 1), f (x i) - p.eval (x i) = σ * (-1 : ℝ) ^ i * E) ∧
  (∀ y ∈ Set.Icc a b, |f y - p.eval y| ≤ E)

/-- **Factoring step of the alternation lemma.** If `c` is a root of a real polynomial `r`
of degree at most `n + 1`, then `r = (X - C c) * s` for some `s` with
`(-s).natDegree ≤ n`, and at every point `t > c` and for every `i`, the sign condition
`(-1) ^ (i + 1) * r t ≤ 0` implies `(-1) ^ i * (-s) t ≤ 0`. -/
private theorem exists_factor_of_isRoot {r : ℝ[X]} {n : ℕ} {c : ℝ}
    (hr : r.natDegree ≤ n + 1) (hc : r.IsRoot c) :
    ∃ s : ℝ[X], r = (X - C c) * s ∧ (-s).natDegree ≤ n ∧
      ∀ t, c < t → ∀ i : ℕ, (-1 : ℝ) ^ (i + 1) * r.eval t ≤ 0 →
        (-1 : ℝ) ^ i * (-s).eval t ≤ 0 := by
  have hs : r = (X - C c) * (r /ₘ (X - C c)) := (mul_divByMonic_eq_iff_isRoot.mpr hc).symm
  have hdeg : (r /ₘ (X - C c)).natDegree ≤ n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C c), natDegree_X_sub_C]
    omega
  refine ⟨r /ₘ (X - C c), hs, by rwa [natDegree_neg], fun t hct i hsi => ?_⟩
  have h : (t - c) * ((-1 : ℝ) ^ i * (-(r /ₘ (X - C c))).eval t) ≤ 0 := by
    have h3 : (t - c) * ((-1 : ℝ) ^ i * (-(r /ₘ (X - C c))).eval t)
        = (-1 : ℝ) ^ (i + 1) * r.eval t := by
      conv_rhs => rw [hs]
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_neg, pow_succ]
      ring
    rw [h3]
    exact hsi
  exact nonpos_of_mul_nonpos_right h (sub_pos.mpr hct)

/-- **Alternation lemma.** If the values of a real polynomial `r` of degree at
most `n` at `n + 2` strictly increasing points alternate in sign, in the sense
that `(-1) ^ i * r (x i) ≤ 0` for every `i`, then `r = 0`. -/
private theorem eq_zero_of_alternating_le : ∀ (n : ℕ) (r : ℝ[X]),
    r.natDegree ≤ n → ∀ x : ℕ → ℝ, StrictMonoOn x (Set.Icc 0 (n + 1)) →
    (∀ i ∈ Set.Icc 0 (n + 1), (-1 : ℝ) ^ i * r.eval (x i) ≤ 0) → r = 0 := by
  intro n
  induction n with
  | zero =>
    intro r hr x _hx hsign
    have h0 : r.natDegree = 0 := Nat.eq_zero_of_le_zero hr
    have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hle0 : r.coeff 0 ≤ 0 := by
      have h := hsign 0 (by decide)
      rw [hrC] at h
      simp only [eval_C, pow_zero, one_mul] at h
      exact h
    have hle1 : 0 ≤ r.coeff 0 := by
      have h := hsign 1 (by decide)
      rw [hrC] at h
      simp only [eval_C, pow_one] at h
      linarith
    have hcoeff : r.coeff 0 = 0 := le_antisymm hle0 hle1
    rw [hrC, hcoeff]
    simp
  | succ n ih =>
    intro r hr x hx hsign
    have h01 : x 0 < x 1 :=
      hx (Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        (Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) zero_lt_one
    have hs0 : r.eval (x 0) ≤ 0 := by
      have h := hsign 0 (Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      simpa using h
    have hs1 : 0 ≤ r.eval (x 1) := by
      have h := hsign 1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      simpa using h
    by_cases hroot1 : r.eval (x 1) = 0
    · -- Factor at `x 1`; apply the induction hypothesis to `-s` at
      -- `x 0, x 2, …, x (n+2)`.
      obtain ⟨s, hs, hdeg', hsign_s⟩ := exists_factor_of_isRoot hr hroot1
      -- The point set `x 0, x 2, …, x (n+2)`: update the shifted sequence at `0`.
      set y : ℕ → ℝ := Function.update (fun k => x (k + 1)) 0 (x 0) with hy
      have hy0 : y 0 = x 0 := Function.update_self _ _ _
      have hyj : ∀ j ≠ 0, y j = x (j + 1) := fun j hj => Function.update_of_ne hj _ _
      have hmono : StrictMonoOn y (Set.Icc 0 (n + 1)) := by
        intro i hi j hj hij
        rcases eq_or_ne i 0 with rfl | hi0
        · rw [hy0, hyj j (by omega)]
          exact hx (Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
            (Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hj.2; omega⟩) (by omega)
        · rw [hyj i hi0, hyj j (by omega)]
          exact hx (Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hi.2; omega⟩)
            (Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hj.2; omega⟩) (by omega)
      have hsign' : ∀ i ∈ Set.Icc 0 (n + 1),
          (-1 : ℝ) ^ i * (-s).eval (y i) ≤ 0 := by
        intro i hi
        rcases eq_or_ne i 0 with rfl | hi0
        · -- At `i = 0`: `s (x 0) = r (x 0) / (x 0 - x 1) ≥ 0` (nonpositive over negative).
          rw [hy0]
          have hpos : x 0 - x 1 < 0 := sub_neg.mpr h01
          have hev : r.eval (x 0) = (x 0 - x 1) * s.eval (x 0) := by
            rw [hs]
            simp [eval_mul, eval_sub]
          have hs_nonneg : 0 ≤ s.eval (x 0) := by
            have hdiv : s.eval (x 0) = r.eval (x 0) / (x 0 - x 1) := by
              rw [hev]
              exact (mul_div_cancel_left₀ _ (ne_of_lt hpos)).symm
            rw [hdiv]
            exact div_nonneg_of_nonpos hs0 hpos.le
          simp only [pow_zero, one_mul, eval_neg]
          linarith
        · -- At `i ≥ 1`: the point `x (i + 1)` lies to the right of the root `x 1`.
          rw [hyj i hi0]
          exact hsign_s _ (hx (Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
              (Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hi.2; omega⟩) (by omega)) i
            (hsign (i + 1) (Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hi.2; omega⟩))
      have happly := ih (-s) hdeg' y hmono hsign'
      have hs_eq : s = 0 := neg_eq_zero.mp happly
      rw [hs, hs_eq, mul_zero]
    · -- There is a root `c < x 1`: either `x 0` itself, or, when the signs at `x 0` and
      -- `x 1` are strictly opposite, a root `c ∈ (x 0, x 1)` supplied by the intermediate
      -- value theorem. Factor there; apply the induction hypothesis to `-s` at
      -- `x 1, …, x (n+2)`.
      obtain ⟨c, hc1, hc⟩ : ∃ c < x 1, r.IsRoot c := by
        by_cases hroot0 : r.eval (x 0) = 0
        · exact ⟨x 0, h01, hroot0⟩
        have hlt0 : r.eval (x 0) < 0 := lt_of_le_of_ne hs0 hroot0
        have hgt1 : 0 < r.eval (x 1) := lt_of_le_of_ne' hs1 hroot1
        obtain ⟨c, hc_mem, hc_eval⟩ := intermediate_value_Ioo (le_of_lt h01)
          (r.continuous.continuousOn)
          (show (0 : ℝ) ∈ Set.Ioo (r.eval (x 0)) (r.eval (x 1)) from ⟨hlt0, hgt1⟩)
        exact ⟨c, hc_mem.2, hc_eval⟩
      obtain ⟨s, hs, hdeg', hsign_s⟩ := exists_factor_of_isRoot hr hc
      have hmono : StrictMonoOn (fun k => x (k + 1)) (Set.Icc 0 (n + 1)) := by
        intro i hi j hj hij
        apply hx
        · exact Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hi.2; omega⟩
        · exact Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hj.2; omega⟩
        · omega
      have hsign' : ∀ i ∈ Set.Icc 0 (n + 1),
          (-1 : ℝ) ^ i * (-s).eval (x (i + 1)) ≤ 0 := by
        intro i hi
        have hle : x 1 ≤ x (i + 1) :=
          hx.monotoneOn (Set.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
            (Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hi.2; omega⟩) (by omega)
        exact hsign_s _ (hc1.trans_le hle) i
          (hsign (i + 1) (Set.mem_Icc.mpr ⟨Nat.zero_le _, by have h2 := hi.2; omega⟩))
      have happly := ih (-s) hdeg' (fun k => x (k + 1)) hmono hsign'
      have hs_eq : s = 0 := neg_eq_zero.mp happly
      rw [hs, hs_eq, mul_zero]

/-- The absolute value of `(-1) ^ i * σ * z` is `|z|` when `σ = ±1`. -/
private theorem abs_neg_one_pow_mul_sigma_mul (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (i : ℕ) (z : ℝ) : |(-1 : ℝ) ^ i * σ * z| = |z| := by
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rcases hσ with rfl | rfl <;> simp

/-- **Reduction to the alternation lemma.** Let `p` and `q` be real polynomials of degree
at most `n`, let `σ ≠ 0`, and let `x 0 < ⋯ < x (n + 1)` be strictly increasing.
If `(-1) ^ i * σ * (p (x i) - q (x i)) ≤ 0` for every `i ≤ n + 1`, then `q = p`. -/
private theorem eq_of_alternating_sign {p q : ℝ[X]} {n : ℕ} {σ : ℝ} {x : ℕ → ℝ}
    (hσ : σ ≠ 0) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hx : StrictMonoOn x (Set.Icc 0 (n + 1)))
    (hs : ∀ i ∈ Set.Icc 0 (n + 1), (-1 : ℝ) ^ i * σ * (p.eval (x i) - q.eval (x i)) ≤ 0) :
    q = p := by
  have hdeg : (C σ * (p - q)).natDegree ≤ n := by
    calc (C σ * (p - q)).natDegree
        ≤ (C σ).natDegree + (p - q).natDegree := natDegree_mul_le
      _ ≤ 0 + max n n := add_le_add (natDegree_C σ).le (natDegree_sub_le_of_le hp hq)
      _ = n := by simp
  have hsign : ∀ i ∈ Set.Icc 0 (n + 1),
      (-1 : ℝ) ^ i * (C σ * (p - q)).eval (x i) ≤ 0 := by
    intro i hi
    simpa only [eval_mul, eval_C, eval_sub, mul_assoc] using hs i hi
  have hr0 := eq_zero_of_alternating_le n _ hdeg x hx hsign
  have hσ0 : (C σ : ℝ[X]) ≠ 0 := by simpa using hσ
  have hpq : p - q = 0 := by
    rcases mul_eq_zero.mp hr0 with h | h
    · exact absurd h hσ0
    · exact h
  exact (sub_eq_zero.mp hpq).symm

/-- If `p` equioscillates against `f` on `[a, b]` at the points `x 0 < ⋯ < x (n + 1)`, then
`p` is the unique polynomial of degree at most `n` whose error at those `n + 2` points is at
most `E`. The special case of uniform error at most `E` on `[a, b]` shows that `p` is the
unique best uniform approximation to `f` among polynomials of degree at most `n`. -/
theorem eq_of_equioscillates {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {p : ℝ[X]} {E σ : ℝ}
    {x : ℕ → ℝ} (heq : Equioscillates f a b n p E σ x) {q : ℝ[X]}
    (hq : q.natDegree ≤ n) (herr : ∀ i ∈ Set.Icc 0 (n + 1), |f (x i) - q.eval (x i)| ≤ E) :
    q = p := by
  obtain ⟨hσ, hp, hx, -, halt, _⟩ := heq
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  exact eq_of_alternating_sign hσ0 hp hq hx fun i hi => by
    have halt_i := halt i hi
    have h1 : (-1 : ℝ) ^ i * σ * (f (x i) - q.eval (x i)) ≤ E :=
      le_trans (le_abs_self _)
        (by rw [abs_neg_one_pow_mul_sigma_mul σ hσ i]; exact herr i hi)
    have h2 : (-1 : ℝ) ^ i * σ * (f (x i) - p.eval (x i)) = E := by
      rw [halt_i]
      rcases hσ with rfl | rfl
      · have h3 : (-1 : ℝ) ^ i * 1 * (1 * (-1 : ℝ) ^ i * E)
            = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * E := by ring
        rw [h3, ← pow_add]
        have hev : Even (i + i) := ⟨i, rfl⟩
        rw [Even.neg_one_pow hev, one_mul]
      · have h3 : (-1 : ℝ) ^ i * (-1 : ℝ) * ((-1 : ℝ) * (-1 : ℝ) ^ i * E)
            = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * E := by ring
        rw [h3, ← pow_add]
        have hev : Even (i + i) := ⟨i, rfl⟩
        rw [Even.neg_one_pow hev, one_mul]
    have hkey : (-1 : ℝ) ^ i * σ * (p.eval (x i) - q.eval (x i))
        = (-1 : ℝ) ^ i * σ * (f (x i) - q.eval (x i)) - E := by
      linear_combination -h2
    rw [hkey]
    linarith

/-- If `p` equioscillates against `f`, then no polynomial of degree at most `n`
has uniform error strictly less than `E` on `[a, b]`: `p` is a best uniform
approximation. -/
theorem not_lt_of_equioscillates {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {p : ℝ[X]} {E σ : ℝ}
    {x : ℕ → ℝ} (heq : Equioscillates f a b n p E σ x) {q : ℝ[X]}
    (hq : q.natDegree ≤ n) : ¬ ∀ y ∈ Set.Icc a b, |f y - q.eval y| < E := by
  have hσ := heq.1
  have hxI := heq.2.2.2.1
  have halt := heq.2.2.2.2.1
  intro herr
  have hqp : q = p :=
    eq_of_equioscillates heq hq (fun i hi => (herr (x i) (hxI i hi)).le)
  have h0 := halt 0 (Set.mem_Icc.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)
  have herr0 := herr (x 0) (hxI 0 (Set.mem_Icc.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩))
  rw [hqp] at herr0
  have habs : |f (x 0) - p.eval (x 0)| = |E| := by
    rw [h0]
    rcases hσ with rfl | rfl <;> simp
  rw [habs] at herr0
  exact absurd herr0 (not_lt_of_ge (le_abs_self E))

/-- **De la Vallée Poussin's theorem.** If the error `f - p` of a polynomial
`p` of degree at most `n` alternates with a one-sided lower bound `η` at
`n + 2` strictly increasing points of `[a, b]`,
`η ≤ σ * (-1) ^ i * (f (x i) - p (x i))` for a weight `σ` with `|σ| ≤ 1`, then every
polynomial of degree at most `n` has uniform error at least `η` on `[a, b]`. The classical
statement, with a sign `σ = 1` or `σ = -1`, is the special case. -/
theorem de_la_vallee_poussin {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {p : ℝ[X]} {η σ : ℝ}
    {x : ℕ → ℝ} (hσ : |σ| ≤ 1) (hp : p.natDegree ≤ n)
    (hx : StrictMonoOn x (Set.Icc 0 (n + 1)))
    (hxI : ∀ i ∈ Set.Icc 0 (n + 1), x i ∈ Set.Icc a b)
    (halt : ∀ i ∈ Set.Icc 0 (n + 1), η ≤ σ * (-1 : ℝ) ^ i * (f (x i) - p.eval (x i)))
    {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ¬ ∀ y ∈ Set.Icc a b, |f y - q.eval y| < η := by
  intro herr
  have h0 : (0 : ℕ) ∈ Set.Icc 0 (n + 1) := Set.mem_Icc.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hηpos : 0 < η := (abs_nonneg _).trans_lt (herr (x 0) (hxI 0 h0))
  have hshrink (i : ℕ) (z : ℝ) : (-1 : ℝ) ^ i * σ * z ≤ |z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    have := halt 0 h0
    simp only [zero_mul] at this
    linarith
  have hqp : q = p := eq_of_alternating_sign hσ0 hp hq hx fun i hi => by
    have halt_i := halt i hi
    have h1 : (-1 : ℝ) ^ i * σ * (f (x i) - q.eval (x i)) < η :=
      (hshrink i _).trans_lt (herr (x i) (hxI i hi))
    have hkey : (-1 : ℝ) ^ i * σ * (p.eval (x i) - q.eval (x i))
        = (-1 : ℝ) ^ i * σ * (f (x i) - q.eval (x i))
          - σ * (-1 : ℝ) ^ i * (f (x i) - p.eval (x i)) := by
      ring
    rw [hkey]
    linarith
  have halt0 := halt 0 h0
  have herr0 := herr (x 0) (hxI 0 h0)
  rw [hqp] at herr0
  have hle := hshrink 0 (f (x 0) - p.eval (x 0))
  simp only [pow_zero, mul_one, one_mul] at halt0 hle
  linarith

open MathlibExt.Analysis.Normed.Module.BestApproximation

/-- Existence of a best uniform approximant follows by restricting the finite-dimensional
space of polynomials of bounded degree to the compact interval. -/
private theorem exists_best_uniform {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (n : ℕ) :
    ∃ (p : ℝ[X]) (E : ℝ), p.natDegree ≤ n ∧ 0 ≤ E ∧
      (∀ y ∈ Set.Icc a b, |f y - p.eval y| ≤ E) ∧
      ∀ q : ℝ[X], q.natDegree ≤ n → ¬ ∀ y ∈ Set.Icc a b, |f y - q.eval y| < E := by
  classical
  let K := Set.Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty K := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  let P := degreeLE ℝ (n : WithBot ℕ)
  let : FiniteDimensional ℝ P := by
    apply (Submodule.fg_iff_finiteDimensional P).mp
    refine ⟨(Finset.range (n + 1)).image (fun i => (X : ℝ[X]) ^ i), ?_⟩
    exact (degreeLE_eq_span_X_pow (R := ℝ) (n := n)).symm
  let L := (toContinuousMapOnAlgHom (R := ℝ) K).toLinearMap
  let F : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨v, hv, hmin⟩ := exists_bestApproximation_of_finiteDimensional (F := P.map L) F
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hv
  refine ⟨p, ‖F - L p‖, natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hp),
    norm_nonneg _, ?_, ?_⟩
  · intro y hy
    have hy' := (F - L p).norm_coe_le_norm ⟨y, hy⟩
    change ‖f y - p.eval y‖ ≤ ‖F - L p‖ at hy'
    simpa only [Real.norm_eq_abs] using hy'
  · intro q hq hbetter
    have hq' : L q ∈ P.map L :=
      Submodule.mem_map.mpr ⟨q, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hq), rfl⟩
    have hlt : ‖F - L q‖ < ‖F - L p‖ := (F - L q).norm_lt_iff_of_nonempty.mpr fun y => by
      change ‖f y - q.eval (y : ℝ)‖ < ‖F - L p‖
      simpa only [Real.norm_eq_abs] using hbetter y y.property
    exact (not_lt_of_ge (hmin (L q) hq')) hlt

/-- In the exact-fit case every point is extremal; take equally spaced points. -/
private theorem equioscillates_zero {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {p : ℝ[X]}
    (hab : a < b) (hp : p.natDegree ≤ n)
    (hfit : ∀ y ∈ Set.Icc a b, |f y - p.eval y| ≤ 0) :
    ∃ x : ℕ → ℝ, Equioscillates f a b n p 0 1 x := by
  let d : ℝ := (b - a) / (n + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr hab) (by positivity)
  let x : ℕ → ℝ := fun i => a + (i : ℝ) * d
  have hx : ∀ i ∈ Set.Icc 0 (n + 1), x i ∈ Set.Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi.2
    have hb : a + ((n : ℝ) + 1) * d = b := by
      dsimp [d]
      rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
      ring
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le), ?_⟩
    rw [← hb]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hi' hd.le) _
  refine ⟨x, Or.inl rfl, hp, ?_, hx, ?_, hfit⟩
  · intro i _ j _ hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd) _
  · intro i hi
    have hz := abs_eq_zero.mp (le_antisymm (hfit _ (hx i hi)) (abs_nonneg _))
    simpa only [mul_zero] using hz

/-- A continuous perturbation that has the sign of the error at every extremum
strictly decreases the uniform error bound `E` when its positive coefficient is small enough.
If no point attains `E`, the condition is vacuous and the error already stays below `E`. -/
private theorem exists_step_of_extremal_sign {α : Type*} [TopologicalSpace α]
    [CompactSpace α] (e q : C(α, ℝ)) {E : ℝ}
    (he : ∀ x, |e x| ≤ E)
    (hsign : ∀ x, |e x| = E → 0 < e x * q x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, |e x - δ * q x| < E := by
  by_cases hatt : ∃ x, |e x| = E
  swap
  · -- No extremal point: the error stays a fixed distance below `E`.
    push Not at hatt
    have hlt (x : α) : |e x| < E := lt_of_le_of_ne (he x) (hatt x)
    rcases isEmpty_or_nonempty α with hα | hα
    · exact ⟨1, one_pos, fun x => (IsEmpty.false x).elim⟩
    obtain ⟨x₁, -, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty e.continuous.abs.continuousOn
    let M := ‖q‖ + 1
    have hM : 0 < M := by dsimp [M]; linarith [norm_nonneg q]
    have hq (x : α) : |q x| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (q.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
    have hgap : 0 < E - |e x₁| := sub_pos.mpr (hlt x₁)
    obtain ⟨δ, hδ, hδM⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * M < E - |e x₁| :=
      ⟨(E - |e x₁|) / (2 * M), div_pos hgap (by positivity), by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hgap hM]⟩
    refine ⟨δ, hδ, fun x => ?_⟩
    calc
      |e x - δ * q x| ≤ |e x| + δ * |q x| := by
        simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos hδ] using
          abs_add_le (e x) (-(δ * q x))
      _ ≤ |e x₁| + δ * M :=
        add_le_add (hmax (Set.mem_univ x)) (mul_le_mul_of_nonneg_left (hq x) hδ.le)
      _ < E := by linarith
  have hE : 0 < E := by
    obtain ⟨x, hx⟩ := hatt
    have h := hsign x hx
    refine lt_of_le_of_ne (hx ▸ abs_nonneg _) fun h0 => ?_
    rw [← h0, abs_eq_zero] at hx
    rw [hx, zero_mul] at h
    exact lt_irrefl _ h
  let S : Set α := {x | |e x| = E}
  have hS : IsCompact S := (isClosed_eq e.continuous.abs continuous_const).isCompact
  have hc : Continuous fun x => e x * q x := e.continuous.mul q.continuous
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hatt hc.continuousOn
  let m := e x₀ * q x₀
  have hm : 0 < m := hsign x₀ hx₀
  let B : Set α := {x | e x * q x ≤ m / 2}
  have hB : IsCompact B := (isClosed_le hc continuous_const).isCompact
  have hseparate (x : α) (hx : x ∈ B) : |e x| < E := by
    refine lt_of_le_of_ne (he x) fun h => ?_
    have h1 : m ≤ e x * q x := hmin (show x ∈ S from h)
    have h2 : e x * q x ≤ m / 2 := hx
    linarith
  obtain ⟨A, hA, hAE, hbound⟩ :
      ∃ A : ℝ, 0 ≤ A ∧ A < E ∧ ∀ x ∈ B, |e x| ≤ A := by
    by_cases hne : B.Nonempty
    · obtain ⟨x, hx, hmax⟩ := hB.exists_isMaxOn hne e.continuous.abs.continuousOn
      exact ⟨|e x|, abs_nonneg _, hseparate x hx, fun _ hy => hmax hy⟩
    · exact ⟨0, le_rfl, hE, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let M := ‖q‖ + 1
  have hM : 0 < M := by dsimp [M]; linarith [norm_nonneg q]
  have hq (x : α) : |q x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (q.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
  have hmM : 0 < m / M ^ 2 := div_pos hm (pow_pos hM _)
  have hAM : 0 < (E - A) / M := div_pos (sub_pos.mpr hAE) hM
  obtain ⟨δ, hδ, hδlt⟩ := exists_between (lt_min hmM hAM)
  have hδsq : δ * M ^ 2 < m :=
    (lt_div_iff₀ (pow_pos hM _)).mp (hδlt.trans_le (min_le_left _ _))
  have hδlin : δ * M < E - A :=
    (lt_div_iff₀ hM).mp (hδlt.trans_le (min_le_right _ _))
  refine ⟨δ, hδ, fun x => ?_⟩
  by_cases hx : x ∈ B
  · calc
      |e x - δ * q x| ≤ |e x| + δ * |q x| := by
        simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos hδ] using
          abs_add_le (e x) (-(δ * q x))
      _ ≤ A + δ * M := add_le_add (hbound x hx) (mul_le_mul_of_nonneg_left (hq x) hδ.le)
      _ < E := by linarith
  · have hprod : m / 2 < e x * q x := lt_of_not_ge hx
    have hq2 : q x ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hM] using hq x)
    have hgain : δ * q x ^ 2 < 2 * (e x * q x) := by
      calc
        δ * q x ^ 2 ≤ δ * M ^ 2 := mul_le_mul_of_nonneg_left hq2 hδ.le
        _ < m := hδsq
        _ < 2 * (e x * q x) := by linarith
    have he2 : e x ^ 2 ≤ E ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hE] using he x)
    have hdecrease := mul_pos hδ (sub_pos.mpr hgain)
    exact abs_lt_of_sq_lt_sq (by nlinarith only [he2, hdecrease]) hE.le

/-- An increasing chain in which even indices belong to `S` and odd indices to `T`.
The parameter is its last index, so a chain ending at `k` has `k + 1` points. -/
private def AlternatingChain (S T : Set ℝ) (k : ℕ) : Prop :=
  ∃ x : ℕ → ℝ, StrictMonoOn x (Set.Iic k) ∧
    (∀ i ≤ k, Even i → x i ∈ S) ∧ (∀ i ≤ k, ¬ Even i → x i ∈ T)

private theorem alternating_prepend {S T U V : Set ℝ} {k : ℕ} {a : ℝ}
    (ha : a ∈ S) (hU : U ⊆ T) (hV : V ⊆ S) (hgt : ∀ z ∈ U ∪ V, a < z)
    (hc : AlternatingChain U V k) : AlternatingChain S T (k + 1) := by
  obtain ⟨x, hx, he, ho⟩ := hc
  let y : ℕ → ℝ := fun i => Nat.rec a (fun j _ => x j) i
  have hflip (i : ℕ) : Even (i + 1) ↔ ¬ Even i := by
    simp only [Nat.even_iff]
    omega
  have hmem (i : ℕ) (hi : i ≤ k) : x i ∈ U ∪ V := by
    by_cases h : Even i
    · exact Or.inl (he i hi h)
    · exact Or.inr (ho i hi h)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    change i ≤ k + 1 at hi
    change j ≤ k + 1 at hj
    cases i with
    | zero =>
        cases j with
        | zero => exact (Nat.lt_irrefl _ hij).elim
        | succ j => exact hgt _ (hmem j (by omega))
    | succ i =>
        cases j with
        | zero => exact (Nat.not_lt_zero _ hij).elim
        | succ j => exact hx (show i ≤ k by omega) (show j ≤ k by omega) (by omega)
  · intro i hi h
    cases i with
    | zero => exact ha
    | succ i => exact hV (ho i (by omega) ((hflip i).mp h))
  · intro i hi h
    cases i with
    | zero => exact (h (by decide)).elim
    | succ i =>
        exact hU (he i (by omega) (not_not.mp fun hn => h ((hflip i).mpr hn)))

/-- If the two colors do not alternate often enough, a low-degree polynomial strictly
separates them. Its initial sign is also valid everywhere to the left of their first point. -/
private theorem sign_polynomial_of_no_chain (n : ℕ) {S T : Set ℝ} {a : ℝ}
    (hS : IsClosed S) (hT : IsClosed T) (hD : Disjoint S T) (ha : a ∈ S)
    (haMin : IsLeast (S ∪ T) a) (hno : ¬ AlternatingChain S T (n + 1)) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ (∀ x ∈ S, 0 < q.eval x) ∧
      (∀ x ∈ T, q.eval x < 0) ∧ ∀ x ≤ a, 0 < q.eval x := by
  classical
  induction n generalizing S T a with
  | zero =>
      by_cases ht : T.Nonempty
      · obtain ⟨b, hb⟩ : ∃ b, IsLeast T b :=
          ⟨_, hT.isLeast_csInf ht ⟨a, fun x hx => haMin.2 (Or.inr hx)⟩⟩
        have hab : a < b := lt_of_le_of_ne (haMin.2 (Or.inr hb.1)) fun hab =>
          Set.disjoint_left.mp hD ha (hab.symm ▸ hb.1)
        have hsingle : AlternatingChain T ∅ 0 := by
          refine ⟨fun _ => b, ?_, fun _ _ _ => hb.1, ?_⟩
          · intro i _ j hj hij
            change j ≤ 0 at hj
            omega
          · intro i hi h
            have : i = 0 := Nat.eq_zero_of_le_zero hi
            subst i
            exact (h (by decide)).elim
        exact (hno (alternating_prepend ha Set.Subset.rfl (Set.empty_subset _)
          (fun x hx => hab.trans_le (hb.2 (by simpa only [Set.union_empty] using hx)))
          hsingle)).elim
      · exact ⟨1, by simp, fun _ _ => by simp, fun x hx => (ht ⟨x, hx⟩).elim,
          fun _ _ => by simp⟩
  | succ n ih =>
      by_cases ht : T.Nonempty
      · obtain ⟨b, hb⟩ : ∃ b, IsLeast T b :=
          ⟨_, hT.isLeast_csInf ht ⟨a, fun x hx => haMin.2 (Or.inr hx)⟩⟩
        have hab : a < b := lt_of_le_of_ne (haMin.2 (Or.inr hb.1)) fun hab =>
          Set.disjoint_left.mp hD ha (hab.symm ▸ hb.1)
        obtain ⟨r, hr⟩ : ∃ r, IsGreatest (S ∩ Set.Iic b) r :=
          ⟨_, (hS.inter isClosed_Iic).isGreatest_csSup ⟨a, ha, hab.le⟩
            ⟨b, fun x hx => hx.2⟩⟩
        have hrb : r < b := lt_of_le_of_ne hr.1.2 fun hrb =>
          Set.disjoint_left.mp hD hr.1.1 (hrb.symm ▸ hb.1)
        obtain ⟨c, hrc, hcb⟩ := exists_between hrb
        have hac : a < c := (haMin.2 (Or.inl hr.1.1)).trans_lt hrc
        let V := S ∩ Set.Ici c
        have hV : ∀ x ∈ V, b < x := by
          intro x hx
          exact lt_of_not_ge fun hxb =>
            (not_lt_of_ge (hx.2.trans (hr.2 ⟨hx.1, hxb⟩))) hrc
        have hbMin : IsLeast (T ∪ V) b :=
          ⟨Or.inl hb.1, fun x hx => hx.elim (fun hx => hb.2 hx) (fun hx => (hV x hx).le)⟩
        have hD' : Disjoint T V := Set.disjoint_left.mpr fun _ hx hy =>
          Set.disjoint_left.mp hD hy.1 hx
        have hno' : ¬ AlternatingChain T V (n + 1) := fun h =>
          hno (alternating_prepend ha Set.Subset.rfl Set.inter_subset_left
            (fun x hx => hx.elim (fun hx => hab.trans_le (hb.2 hx))
              (fun hx => hab.trans (hV x hx))) h)
        obtain ⟨q, hq, hPos, hNeg, hLeft⟩ :=
          ih hT (hS.inter isClosed_Ici) hD' hb.1 hbMin hno'
        have hC : (C c : ℝ[X]).natDegree ≤ 1 := by simp
        have hX : (X : ℝ[X]).natDegree ≤ 1 := by simp
        have hfactor : (C c - X : ℝ[X]).natDegree ≤ 1 := natDegree_sub_le_of_le hC hX
        refine ⟨(C c - X) * q, ?_, ?_, ?_, ?_⟩
        · exact natDegree_mul_le.trans (by simpa [Nat.add_comm] using add_le_add hfactor hq)
        · intro x hx
          simp only [eval_mul, eval_sub, eval_C, eval_X]
          by_cases hxc : x < c
          · exact mul_pos (sub_pos.mpr hxc) (hLeft x (hxc.trans hcb).le)
          · have hxV : x ∈ V := ⟨hx, le_of_not_gt hxc⟩
            exact mul_pos_of_neg_of_neg (sub_neg.mpr (hcb.trans (hV x hxV))) (hNeg x hxV)
        · intro x hx
          simp only [eval_mul, eval_sub, eval_C, eval_X]
          exact mul_neg_of_neg_of_pos (sub_neg.mpr (hcb.trans_le (hb.2 hx))) (hPos x hx)
        · intro x hx
          simp only [eval_mul, eval_sub, eval_C, eval_X]
          exact mul_pos (sub_pos.mpr (hx.trans_lt hac)) (hLeft x (hx.trans hab.le))
      · exact ⟨1, by simp, fun _ _ => by simp, fun x hx => (ht ⟨x, hx⟩).elim,
          fun _ _ => by simp⟩

private theorem compact_error_level {e : ℝ → ℝ} {a b : ℝ}
    (he : ContinuousOn e (Set.Icc a b)) (E : ℝ) :
    IsCompact {x | x ∈ Set.Icc a b ∧ e x = E} := by
  let K := Set.Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have he' : Continuous (K.domRestrict e) := continuousOn_iff_continuous_domRestrict.mp he
  have hs : IsClosed {x : K | e x = E} := isClosed_eq he' continuous_const
  have himg : (Subtype.val '' {x : K | e x = E}) = {x | x ∈ K ∧ e x = E} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hxe⟩
      exact ⟨⟨x, hx⟩, hxe, rfl⟩
  rw [← himg]
  exact hs.isCompact.image continuous_subtype_val

private theorem equioscillates_of_chain {f : ℝ → ℝ} {a b E σ : ℝ} {n : ℕ} {p : ℝ[X]}
    {S T : Set ℝ} (hp : p.natDegree ≤ n) (hσ : σ = 1 ∨ σ = -1)
    (hS : ∀ y ∈ S, y ∈ Set.Icc a b ∧ f y - p.eval y = σ * E)
    (hT : ∀ y ∈ T, y ∈ Set.Icc a b ∧ f y - p.eval y = -σ * E)
    (hbound : ∀ y ∈ Set.Icc a b, |f y - p.eval y| ≤ E)
    (hchain : AlternatingChain S T (n + 1)) :
    ∃ x : ℕ → ℝ, Equioscillates f a b n p E σ x := by
  obtain ⟨x, hx, he, ho⟩ := hchain
  refine ⟨x, hσ, hp, fun i hi j hj hij => hx hi.2 hj.2 hij, ?_, ?_, hbound⟩
  · intro i hi
    by_cases hv : Even i
    · exact (hS _ (he i hi.2 hv)).1
    · exact (hT _ (ho i hi.2 hv)).1
  · intro i hi
    by_cases hv : Even i
    · rw [hv.neg_one_pow, mul_one]
      exact (hS _ (he i hi.2 hv)).2
    · have hi' : i = 2 * (i / 2) + 1 := by
        rw [Nat.even_iff] at hv
        omega
      have hj : Even (2 * (i / 2)) := ⟨i / 2, by omega⟩
      have hpow : (-1 : ℝ) ^ i = -1 := by rw [hi', pow_succ, hj.neg_one_pow, one_mul]
      rw [hpow, mul_neg_one]
      exact (hT _ (ho i hi.2 hv)).2

end MathlibExt.Analysis.Approximation.Equioscillation

namespace MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

open Polynomial Equioscillation

/-- **Existence and equioscillation of the best approximation** (Chebyshev's alternation
theorem, necessity and existence). A continuous function on a nondegenerate compact interval
has an equioscillating approximation of degree at most `n`, with the maximum absolute error
attained at `n + 2` alternating points. By `not_lt_of_equioscillates` and `eq_of_equioscillates`,
this is the unique best approximation. See Trefethen, *Approximation Theory and Approximation
Practice*, Theorem 10.1. -/
theorem exists_equioscillates_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (n : ℕ) :
    ∃ (p : ℝ[X]) (E σ : ℝ) (x : ℕ → ℝ), Equioscillates f a b n p E σ x := by
  classical
  obtain ⟨p, E, hp, hE, hbound, hbest⟩ := exists_best_uniform hab.le hf n
  by_cases hzero : E = 0
  · subst E
    obtain ⟨x, hx⟩ := equioscillates_zero hab hp hbound
    exact ⟨p, 0, 1, x, hx⟩
  have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hzero)
  let K := Set.Icc a b
  let e : ℝ → ℝ := fun x => f x - p.eval x
  have hcont : ContinuousOn e K := hf.sub p.continuous.continuousOn
  let S : Set ℝ := {x | x ∈ K ∧ e x = E}
  let T : Set ℝ := {x | x ∈ K ∧ e x = -E}
  have hS : IsCompact S := compact_error_level hcont E
  have hT : IsCompact T := compact_error_level hcont (-E)
  have hd : Disjoint S T := by
    refine Set.disjoint_left.mpr fun x hxS hxT => ?_
    have hx : e x = E := hxS.2
    have hx' : e x = -E := hxT.2
    linarith
  have hat : ∃ y ∈ K, |e y| = E := by
    by_contra! hn
    exact hbest p hp fun y hy => lt_of_le_of_ne (hbound y hy) (hn y hy)
  have hUnion {x : ℝ} (hx : x ∈ K) (he : |e x| = E) : x ∈ S ∪ T := by
    by_cases h : 0 ≤ e x
    · exact Or.inl ⟨hx, (abs_of_nonneg h).symm.trans he⟩
    · have h' := (abs_of_neg (lt_of_not_ge h)).symm.trans he
      exact Or.inr ⟨hx, by linarith⟩
  by_cases hpos : AlternatingChain S T (n + 1)
  · obtain ⟨x, hx⟩ := equioscillates_of_chain (S := S) (T := T) (σ := 1) hp (Or.inl rfl)
        (fun y hy => ⟨hy.1, by simpa only [one_mul] using hy.2⟩)
        (fun y hy => ⟨hy.1, by simpa only [neg_mul, one_mul] using hy.2⟩) hbound hpos
    exact ⟨p, E, 1, x, hx⟩
  by_cases hneg : AlternatingChain T S (n + 1)
  · obtain ⟨x, hx⟩ := equioscillates_of_chain (S := T) (T := S) (σ := -1) hp (Or.inr rfl)
        (fun y hy => ⟨hy.1, by simpa only [neg_mul, one_mul] using hy.2⟩)
        (fun y hy => ⟨hy.1, by simpa only [neg_neg, one_mul] using hy.2⟩) hbound hneg
    exact ⟨p, E, -1, x, hx⟩
  have hne : (S ∪ T).Nonempty := by
    obtain ⟨y, hy, hy'⟩ := hat
    exact ⟨y, hUnion hy hy'⟩
  obtain ⟨z, hz⟩ := (hS.union hT).exists_isLeast hne
  obtain ⟨q, hq, hqS, hqT⟩ : ∃ q : ℝ[X], q.natDegree ≤ n ∧
      (∀ x ∈ S, 0 < q.eval x) ∧ (∀ x ∈ T, q.eval x < 0) := by
    rcases hz.1 with hzS | hzT
    · obtain ⟨q, hq, hs, ht, _⟩ :=
        sign_polynomial_of_no_chain n hS.isClosed hT.isClosed hd hzS hz hpos
      exact ⟨q, hq, hs, ht⟩
    · have hz' : IsLeast (T ∪ S) z := by simpa only [Set.union_comm] using hz
      obtain ⟨q, hq, ht, hs, _⟩ :=
        sign_polynomial_of_no_chain n hT.isClosed hS.isClosed hd.symm hzT hz' hneg
      refine ⟨-q, by simpa only [natDegree_neg] using hq, ?_, ?_⟩
      · intro x hx
        simpa only [eval_neg] using neg_pos.mpr (hs x hx)
      · intro x hx
        simpa only [eval_neg] using neg_neg_of_pos (ht x hx)
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let ee : C(K, ℝ) := ⟨K.domRestrict e, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  let qq := q.toContinuousMapOn K
  have hatt : ∃ x, |ee x| = E := by
    obtain ⟨x, hx, he⟩ := hat
    exact ⟨⟨x, hx⟩, he⟩
  have hsign (x : K) (hx : |ee x| = E) : 0 < ee x * qq x := by
    change 0 < e x * q.eval (x : ℝ)
    rcases hUnion x.property (show |e x| = E from hx) with hs | ht
    · have hxp : 0 < e x := by rw [hs.2]; exact hEpos
      exact mul_pos hxp (hqS x hs)
    · have hxn : e x < 0 := by rw [ht.2]; exact neg_lt_zero.mpr hEpos
      exact mul_pos_of_neg_of_neg hxn (hqT x ht)
  obtain ⟨δ, _, hδ⟩ := exists_step_of_extremal_sign ee qq
    (fun x => hbound x x.property) hsign
  have hq' : (C δ * q).natDegree ≤ n :=
    natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using hq)
  exfalso
  apply hbest (p + C δ * q) (natDegree_add_le_of_degree_le hp hq')
  intro x hx
  have hlt := hδ ⟨x, hx⟩
  change |f x - p.eval x - δ * q.eval x| < E at hlt
  simpa only [eval_add, eval_mul, eval_C, sub_sub] using hlt

end MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
