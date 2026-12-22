/-
Copyright (c) 2026 Sky (GitHub: ChironTheCentaur). All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
Authors: Sky (GitHub: ChironTheCentaur)

Ported from `PartitionsJensen/EulerMaclaurin.lean`
(ChironTheCentaur/rh-lab-partitions-jensen, commit 57beb8dbff7b84e125931fe2e53080f325f4f108).
-/

/-
Copyright (c) 2026 Peter Shiller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Shiller

Ported into rh-lab `problems/partitions_jensen` on 2026-11-26 from girving/interval commit
2c89204b806f4acd9b8530a38e656369d0a4d7f3, files `Interval/EulerMaclaurin/PeriodizedBernoulli.lean`
and
`Interval/EulerMaclaurin/Formula.lean` (Apache License 2.0,
http://www.apache.org/licenses/LICENSE-2.0).
Changes: `module`/`public import`/`public section` removed, everything placed in namespace
`MetaMathlibExt.PartitionsModPrimeJensen.EMPort`, and the section "Euler–Maclaurin on `[0, ∞)`"
appended at the end.
-/
module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# the Euler–Maclaurin formula to every order, on `[0, ∞)`

The finite-interval formula `EMPort.EulerMaclaurin.sum_Ioc_eq_integral_add_of_hasDerivWithinAt` is
ported verbatim
(see the header). The section lets the upper end point go to infinity:

* `MetaMathlibExt.PartitionsModPrimeJensen.EMPort.tendsto_sum_range`: for a family `F k` of
successive derivatives within `[0, ∞)`
  (`k ≤ N`, `N ≥ 1`), with `F k → 0` at `∞` for `k < N`, `F 0` and `F N` integrable on `(0, ∞)`,
  `∑_{n < M} F 0 n → ∫_0^∞ F 0 + F 0 0 − ∑_{k<N} B'_{k+1}/(k+1)! · F k 0 + (−1)^{N+1}/N! ∫_0^∞ P_N F
  N`.
* `exists_norm_integral_Ioi_periodizedBernoulli_smul_le`: the remainder is at most `C_N ∫_0^∞ ‖F
N‖`.
-/

@[expose] public section

namespace MetaMathlibExt.PartitionsModPrimeJensen.EMPort

/-! ## Ported: `Interval/EulerMaclaurin/PeriodizedBernoulli.lean` -/

section PB

namespace AddCircle

variable {T : ℝ} [Fact (0 < T)] {β : Type*} [MeasurableSpace β] {a : ℝ} {f : ℝ → β}

/-- The periodization `AddCircle.liftIco T a f` of a measurable function `f : ℝ → β`, which agrees
with `f` on `[a, a + T)`, is measurable. -/
@[fun_prop]
theorem measurable_liftIco (hf : Measurable f) : Measurable (AddCircle.liftIco T a f) :=
  (hf.comp measurable_subtype_coe).comp (_root_.AddCircle.measurableEquivIco T a).measurable

end AddCircle

open MeasureTheory

/-- The periodized Bernoulli polynomial at the class of a real number `x` is `B_k` at the
fractional part of `x`. This is the bridge between `periodizedBernoulli`, defined on the unit
circle, and the periodic function on `ℝ`. -/
theorem periodizedBernoulli_coe (k : ℕ) (x : ℝ) :
    periodizedBernoulli k x = bernoulliFun k (Int.fract x) := by
  rw [← AddCircle.coe_fract x]
  exact AddCircle.liftIco_zero_coe_apply
    (show Int.fract x ∈ Set.Ico (0 : ℝ) 1 from ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)

/-- On `[m, m + 1)`, for an integer `m`, the periodized Bernoulli polynomial is the translate
`x ↦ bernoulliFun k (x - m)` of the Bernoulli polynomial. -/
theorem periodizedBernoulli_coe_of_mem_Ico_intCast {k : ℕ} {m : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (m : ℝ) (m + 1)) : periodizedBernoulli k x = bernoulliFun k (x - m) := by
  rw [periodizedBernoulli_coe, ← Int.self_sub_floor, Int.floor_eq_iff.2 ⟨hx.1, hx.2⟩]

/-- At an integer, the periodized Bernoulli polynomial is the Bernoulli number. -/
@[simp]
theorem periodizedBernoulli_intCast (k : ℕ) (m : ℤ) :
    periodizedBernoulli k (m : ℝ) = bernoulli k := by
  rw [periodizedBernoulli_coe, Int.fract_intCast, bernoulliFun_eval_zero]

/-- At a natural number, the periodized Bernoulli polynomial is the Bernoulli number. -/
@[simp]
theorem periodizedBernoulli_natCast (k n : ℕ) : periodizedBernoulli k (n : ℝ) = bernoulli k := by
  have h := periodizedBernoulli_intCast k n
  rwa [Int.cast_natCast] at h

/-- At a numeral `n ≥ 2`, the periodized Bernoulli polynomial is the Bernoulli number. -/
@[simp]
theorem periodizedBernoulli_ofNat (k n : ℕ) [n.AtLeastTwo] :
    periodizedBernoulli k (ofNat(n) : ℝ) = bernoulli k :=
  periodizedBernoulli_natCast k n

/-- The periodized Bernoulli polynomial of order `k` at the real number `1` is the Bernoulli number
`B_k`. Here `one` in the name refers to the argument, not to the order. -/
@[simp]
theorem periodizedBernoulli_apply_one (k : ℕ) : periodizedBernoulli k (1 : ℝ) = bernoulli k := by
  have h := periodizedBernoulli_natCast k 1
  rwa [Nat.cast_one] at h

/-- The periodized Bernoulli polynomial of order `k` at the zero of the circle is the Bernoulli
number `B_k`. Here `zero` in the name refers to the argument, not to the order. It is the form to
which `simp` reduces the value at the real number `0`. -/
@[simp]
theorem periodizedBernoulli_apply_zero (k : ℕ) : periodizedBernoulli k 0 = bernoulli k := by
  have h := periodizedBernoulli_natCast k 0
  rw [Nat.cast_zero] at h
  exact h

/-- The periodized Bernoulli polynomial is measurable on the circle for every `k`, including
`k = 1`, where it jumps at the origin. -/
@[fun_prop]
theorem measurable_periodizedBernoulli (k : ℕ) : Measurable (periodizedBernoulli k) :=
  AddCircle.measurable_liftIco (continuous_bernoulliFun k).measurable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of the periodized Bernoulli polynomial with an interval integrable function is
interval integrable. No continuity is needed: the periodized Bernoulli polynomial is measurable
and bounded. -/
theorem IntervalIntegrable.periodizedBernoulli_smul {k : ℕ} {g : ℝ → E} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ periodizedBernoulli k t • g t) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  have hmeas : Measurable fun x : ℝ ↦ periodizedBernoulli k (x : UnitAddCircle) := by
    fun_prop
  have hbound : ∀ x : ℝ, ‖periodizedBernoulli k (x : UnitAddCircle)‖ ≤ C := fun x ↦ by
    rw [periodizedBernoulli_coe]
    exact hC _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rw [intervalIntegrable_iff] at hg ⊢
  exact hg.bdd_smul C hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

variable [CompleteSpace E]

/-- **Integration by parts against a translated Bernoulli polynomial.** If `f` has derivative
`f'` within `[a, b]`, with `f'` interval integrable, then
`∫ B_n(t - c) • f(t) dt = (n + 1)⁻¹ • (B_{n+1}(b - c) • f(b) - B_{n+1}(a - c) • f(a)
  - ∫ B_{n+1}(t - c) • f'(t) dt)`. -/
theorem integral_bernoulliFun_comp_sub_right_smul (n : ℕ) {f f' : ℝ → E} {a b c : ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt f (f' x) (Set.uIcc a b) x)
    (hf' : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, bernoulliFun n (t - c) • f t =
      ((n : ℝ) + 1)⁻¹ • (bernoulliFun (n + 1) (b - c) • f b - bernoulliFun (n + 1) (a - c) • f a -
        ∫ t in a..b, bernoulliFun (n + 1) (t - c) • f' t) := by
  have hu : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ bernoulliFun (n + 1) (t - c) / ((n : ℝ) + 1))
      (bernoulliFun n (x - c)) x := fun x ↦
    HasDerivAt.comp_sub_const x c (antideriv_bernoulliFun n (x - c))
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (a := a) (b := b) (u := fun t : ℝ ↦ bernoulliFun (n + 1) (t - c) / ((n : ℝ) + 1))
    (u' := fun t : ℝ ↦ bernoulliFun n (t - c)) (v := f) (v' := f')
    (fun x _ ↦ (hu x).hasDerivWithinAt) hf
    (((continuous_bernoulliFun n).comp (continuous_sub_right c)).intervalIntegrable _ _) hf'
  have hscal : ∫ t in a..b, (bernoulliFun (n + 1) (t - c) / ((n : ℝ) + 1)) • f' t =
      ((n : ℝ) + 1)⁻¹ • ∫ t in a..b, bernoulliFun (n + 1) (t - c) • f' t := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [smul_smul, div_eq_inv_mul]
  rw [hscal] at hibp
  linear_combination (norm := module) hibp

end PB

/-! ## Ported: `Interval/EulerMaclaurin/Formula.lean` -/

section IteratedDeriv

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {f : 𝕜 → F} {s : Set 𝕜} {x : 𝕜}

/- Derivative form of `ContDiffWithinAt.differentiableWithinAt_iteratedDerivWithin` via
`iteratedDerivWithin_succ`. -/
private theorem ContDiffWithinAt.hasDerivWithinAt_iteratedDerivWithin {n : ℕ∞ω} {m : ℕ}
    (h : ContDiffWithinAt 𝕜 n f s x) (hmn : m < n) (hs : UniqueDiffOn 𝕜 (insert x s)) :
    HasDerivWithinAt (iteratedDerivWithin m f s) (iteratedDerivWithin (m + 1) f s x) s x := by
  rw [iteratedDerivWithin_succ]
  exact (h.differentiableWithinAt_iteratedDerivWithin hmn hs).hasDerivWithinAt

/- Set-wide version of `ContDiffWithinAt.hasDerivWithinAt_iteratedDerivWithin`. -/
private theorem ContDiffOn.hasDerivWithinAt_iteratedDerivWithin {n : ℕ∞ω} {m : ℕ}
    (h : ContDiffOn 𝕜 n f s) (hmn : m < n) (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s) :
    HasDerivWithinAt (iteratedDerivWithin m f s) (iteratedDerivWithin (m + 1) f s x) s x :=
  ContDiffWithinAt.hasDerivWithinAt_iteratedDerivWithin
    (h x hx) hmn <| by rwa [Set.insert_eq_of_mem hx]

end IteratedDeriv

open MeasureTheory

open scoped Nat

namespace EulerMaclaurin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Repeated integration by parts** against the translated Bernoulli polynomials
`B_{k+1}(t - c)`: the formula of order `p` over `[x, y]`, with the polynomial `B_p(t - c)` in the
remainder in place of the periodic Bernoulli function, and with no sum over the integers. -/
private theorem integral_add_sum_add_integral_bernoulliFun_eq_zero {F : ℕ → ℝ → E} {x y c : ℝ}
    (p : ℕ) (hF : ∀ k < p, ∀ t ∈ Set.uIcc x y,
      HasDerivWithinAt (F k) (F (k + 1) t) (Set.uIcc x y) t)
    (hFp : IntervalIntegrable (F p) volume x y) :
    (∫ t in x..y, F 0 t) +
      ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
        (bernoulliFun (k + 1) (y - c) • F k y - bernoulliFun (k + 1) (x - c) • F k x) +
      ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in x..y, bernoulliFun p (t - c) • F p t = 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hcp : ContinuousOn (F p) (Set.uIcc x y) := fun t ht ↦
      (hF p (Nat.lt_add_one p) t ht).continuousWithinAt
    have h1 := ih (fun k hk t ht ↦ hF k (by omega) t ht) hcp.intervalIntegrable
    have h2 := integral_bernoulliFun_comp_sub_right_smul p (c := c)
      (hF p (Nat.lt_add_one p)) hFp
    have hfac : (((p + 1)! : ℕ) : ℝ) = ((p : ℝ) + 1) * (p ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hne : ((p ! : ℕ) : ℝ) ≠ 0 := by positivity
    have hA : (-1 : ℝ) ^ (p + 1) / (((p + 1)! : ℕ) : ℝ) =
        (-1 : ℝ) ^ (p + 1) / (p ! : ℝ) * ((p : ℝ) + 1)⁻¹ := by
      rw [hfac]
      field_simp
    have hB : (-1 : ℝ) ^ (p + 1 + 1) / (((p + 1)! : ℕ) : ℝ) =
        -((-1 : ℝ) ^ (p + 1) / (p ! : ℝ) * ((p : ℝ) + 1)⁻¹) := by
      rw [hfac, pow_succ]
      field_simp
    rw [h2] at h1
    rw [Finset.sum_range_succ, hA, hB]
    linear_combination (norm := module) h1

/-- If `x ≤ y` have the same integer part, the right-hand side of the Euler-Maclaurin formula over
`[x, y]` is zero: there is no integer in `(x, y]`, and the periodic Bernoulli function is a
translate of the Bernoulli polynomial on `[x, y]`. -/
private theorem rhs_eq_zero {p : ℕ} {F : ℕ → ℝ → E} {x y : ℝ} (hxy : x ≤ y) (hfl : ⌊x⌋ = ⌊y⌋)
    (hF : ∀ k < p, ∀ t ∈ Set.Icc x y, HasDerivWithinAt (F k) (F (k + 1) t) (Set.Icc x y) t)
    (hFp : IntervalIntegrable (F p) volume x y) :
    (∫ t in x..y, F 0 t) +
      ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
        (periodizedBernoulli (k + 1) y • F k y - periodizedBernoulli (k + 1) x • F k x) +
      ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in x..y, periodizedBernoulli p t • F p t = 0 := by
  have hx : x ∈ Set.Ico (⌊x⌋ : ℝ) (⌊x⌋ + 1) := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
  have hy : y ∈ Set.Ico (⌊x⌋ : ℝ) (⌊x⌋ + 1) := by
    rw [hfl]
    exact ⟨Int.floor_le y, Int.lt_floor_add_one y⟩
  have hmem : ∀ t ∈ Set.Icc x y, t ∈ Set.Ico (⌊x⌋ : ℝ) (⌊x⌋ + 1) := fun t ht ↦
    ⟨hx.1.trans ht.1, ht.2.trans_lt hy.2⟩
  have hint : ∫ t in x..y, periodizedBernoulli p t • F p t =
      ∫ t in x..y, bernoulliFun p (t - ⌊x⌋) • F p t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hxy] at ht
    rw [periodizedBernoulli_coe_of_mem_Ico_intCast (hmem t ht)]
  have h := integral_add_sum_add_integral_bernoulliFun_eq_zero (c := (⌊x⌋ : ℝ)) p
    (by rw [Set.uIcc_of_le hxy]; exact hF) hFp
  rw [hint]
  simp only [periodizedBernoulli_coe_of_mem_Ico_intCast hx,
    periodizedBernoulli_coe_of_mem_Ico_intCast hy]
  exact h

/-- If `x` lies in `[m, m + 1)` and `n = m + 1`, the right-hand side of the Euler-Maclaurin formula
over `[x, n]` is `F 0 n`, the value at the one integer in `(x, n]`. The periodic Bernoulli
function at the integer `n` is `B_k(0)`, which differs from `B_k(1)` by `1` for `k = 1` and by `0`
otherwise (`bernoulliFun_eval_one`). -/
private theorem rhs_eq_of_floor_add_one {p : ℕ} (hp : p ≠ 0) {F : ℕ → ℝ → E} {x : ℝ} {n : ℤ}
    (hn : ⌊x⌋ + 1 = n)
    (hF : ∀ k < p, ∀ t ∈ Set.Icc x (n : ℝ),
      HasDerivWithinAt (F k) (F (k + 1) t) (Set.Icc x (n : ℝ)) t)
    (hFp : IntervalIntegrable (F p) volume x (n : ℝ)) :
    (∫ t in x..(n : ℝ), F 0 t) +
      ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
        (periodizedBernoulli (k + 1) (n : ℝ) • F k n - periodizedBernoulli (k + 1) x • F k x) +
      ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in x..(n : ℝ), periodizedBernoulli p t • F p t =
    F 0 n := by
  have hx : x ∈ Set.Ico (⌊x⌋ : ℝ) (⌊x⌋ + 1) := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
  have hn' : (n : ℝ) = ⌊x⌋ + 1 := by exact_mod_cast hn.symm
  have hxn : x ≤ n := by
    rw [hn']
    exact hx.2.le
  have hint : ∫ t in x..(n : ℝ), periodizedBernoulli p t • F p t =
      ∫ t in x..(n : ℝ), bernoulliFun p (t - ⌊x⌋) • F p t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le hxn] at ht
    have hmem : t ∈ Set.Ico (⌊x⌋ : ℝ) (⌊x⌋ + 1) := ⟨hx.1.trans ht.1.le, by linarith [ht.2]⟩
    rw [periodizedBernoulli_coe_of_mem_Ico_intCast hmem]
  have h := integral_add_sum_add_integral_bernoulliFun_eq_zero (c := (⌊x⌋ : ℝ)) p
    (by rw [Set.uIcc_of_le hxn]; exact hF) hFp
  have hy1 : (n : ℝ) - ⌊x⌋ = 1 := by
    rw [hn']
    ring
  rw [hy1] at h
  have hjump : ∀ k : ℕ, bernoulliFun (k + 1) 1 =
      (bernoulli (k + 1) : ℝ) + if k = 0 then 1 else 0 := fun k ↦ by
    rw [bernoulliFun_eval_one, bernoulliFun_eval_zero]
    simp
  have hterm : ∀ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
        (bernoulliFun (k + 1) 1 • F k n - bernoulliFun (k + 1) (x - ⌊x⌋) • F k x) =
      ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
        ((bernoulli (k + 1) : ℝ) • F k n - bernoulliFun (k + 1) (x - ⌊x⌋) • F k x) +
      if k = 0 then (-1 : ℝ) • F 0 n else 0 := by
    intro k _
    rw [hjump k]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      module
    · simp [hk]
  have hdelta : ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
        ((bernoulli (k + 1) : ℝ) • F k n - bernoulliFun (k + 1) (x - ⌊x⌋) • F k x) =
      ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
        (bernoulliFun (k + 1) 1 • F k n - bernoulliFun (k + 1) (x - ⌊x⌋) • F k x) + F 0 n := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.2 (Nat.pos_of_ne_zero hp)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [h0, ↓reduceIte]
    module
  rw [hint]
  simp only [periodizedBernoulli_intCast, periodizedBernoulli_coe_of_mem_Ico_intCast hx]
  linear_combination (norm := module) h + hdelta

/-- The Euler-Maclaurin formula for real end points, by induction on the number `N` of integers
in `(a, b]`. -/
private theorem sum_Ioc_floor_aux {p : ℕ} (hp : p ≠ 0) {F : ℕ → ℝ → E} {a b : ℝ} (N : ℕ)
    (hab : a ≤ b) (hN : ⌊b⌋ - ⌊a⌋ = N)
    (hF : ∀ k < p, ∀ x ∈ Set.Icc a b, HasDerivWithinAt (F k) (F (k + 1) x) (Set.Icc a b) x)
    (hFp : IntervalIntegrable (F p) volume a b) :
    ∑ i ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, F 0 (i : ℝ) =
      (∫ t in a..b, F 0 t) +
        ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
          (periodizedBernoulli (k + 1) b • F k b - periodizedBernoulli (k + 1) a • F k a) +
        ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in a..b, periodizedBernoulli p t • F p t := by
  induction N generalizing a with
  | zero =>
    have hfl : ⌊a⌋ = ⌊b⌋ := by omega
    rw [hfl, Finset.Ioc_self, Finset.sum_empty]
    exact (rhs_eq_zero hab hfl hF hFp).symm
  | succ N ih =>
    -- Split `(a, b]` at the integer `n = ⌊a⌋ + 1`: the piece over `[a, n]` is
    -- `rhs_eq_of_floor_add_one`, and the piece over `[n, b]` is the induction hypothesis
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ⌊a⌋ + 1 = n := ⟨_, rfl⟩
    have hn_le : n ≤ ⌊b⌋ := by omega
    have hnb : (n : ℝ) ≤ b := by
      have h1 : (n : ℝ) ≤ ⌊b⌋ := by exact_mod_cast hn_le
      linarith [Int.floor_le b]
    have han : a ≤ n := by
      have h : (n : ℝ) = ⌊a⌋ + 1 := by exact_mod_cast hn.symm
      rw [h]
      exact (Int.lt_floor_add_one a).le
    have hfln : ⌊(n : ℝ)⌋ = n := Int.floor_intCast n
    have hsub1 : Set.Icc a (n : ℝ) ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hnb
    have hsub2 : Set.Icc (n : ℝ) b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left han
    have hmem : (n : ℝ) ∈ Set.uIcc a b := Set.mem_uIcc_of_le han hnb
    have hFp1 : IntervalIntegrable (F p) volume a (n : ℝ) :=
      hFp.mono_set (Set.uIcc_subset_uIcc_left hmem)
    have hFp2 : IntervalIntegrable (F p) volume (n : ℝ) b :=
      hFp.mono_set (Set.uIcc_subset_uIcc_right hmem)
    have hc0 : ContinuousOn (F 0) (Set.Icc a b) := fun x hx ↦
      (hF 0 (Nat.pos_of_ne_zero hp) x hx).continuousWithinAt
    have hI1 : IntervalIntegrable (F 0) volume a (n : ℝ) :=
      (hc0.mono hsub1).intervalIntegrable_of_Icc han
    have hI2 : IntervalIntegrable (F 0) volume (n : ℝ) b :=
      (hc0.mono hsub2).intervalIntegrable_of_Icc hnb
    have ih' := ih (a := (n : ℝ)) hnb (by rw [hfln]; omega)
      (fun k hk x hx ↦ (hF k hk x (hsub2 hx)).mono hsub2) hFp2
    have hstep := rhs_eq_of_floor_add_one hp hn
      (fun k hk x hx ↦ (hF k hk x (hsub1 hx)).mono hsub1) hFp1
    have hsplit : Finset.Ioc ⌊a⌋ ⌊b⌋ = insert n (Finset.Ioc n ⌊b⌋) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hrem : ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in a..b, periodizedBernoulli p t • F p t =
        ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • (∫ t in a..(n : ℝ), periodizedBernoulli p t • F p t) +
        ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in (n : ℝ)..b, periodizedBernoulli p t • F p t := by
      rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals
        (IntervalIntegrable.periodizedBernoulli_smul hFp1)
          (IntervalIntegrable.periodizedBernoulli_smul hFp2)]
    have hbd : ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
          (periodizedBernoulli (k + 1) b • F k b - periodizedBernoulli (k + 1) a • F k a) =
        ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
          (periodizedBernoulli (k + 1) b • F k b - periodizedBernoulli (k + 1) (n : ℝ) • F k n) +
        ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
          (periodizedBernoulli (k + 1) (n : ℝ) • F k n -
            periodizedBernoulli (k + 1) a • F k a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_add]
      congr 1
      abel
    rw [hfln] at ih'
    rw [hsplit, Finset.sum_insert (by simp),
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hrem, hbd]
    linear_combination (norm := module) ih' - hstep

/-- **The Euler-Maclaurin summation formula** for real end points, for a family `F : ℕ → ℝ → E` of
successive derivatives valued in a real Banach space `E`. Let `a ≤ b` be real numbers, `p ≥ 1`,
and suppose that for `k < p` the
function `F k` has derivative `F (k + 1)` within `[a, b]`, and that `F p` is interval integrable on
`[a, b]`. Then the sum of `F 0 i` over the integers `i ∈ (a, b]` equals
$$\int_a^b F_0 + \sum_{k < p} \frac{(-1)^{k + 1}}{(k + 1)!}
  \bigl(P_{k + 1}(b) F_k(b) - P_{k + 1}(a) F_k(a)\bigr)
  + \frac{(-1)^{p + 1}}{p!} \int_a^b P_p F_p,$$
where `P_n = periodizedBernoulli n`, evaluated at the class of a real number. -/
theorem sum_Ioc_eq_integral_add_of_hasDerivWithinAt {p : ℕ} (hp : p ≠ 0) {F : ℕ → ℝ → E}
    {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ k < p, ∀ x ∈ Set.Icc a b, HasDerivWithinAt (F k) (F (k + 1) x) (Set.Icc a b) x)
    (hFp : IntervalIntegrable (F p) volume a b) :
    ∑ i ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, F 0 (i : ℝ) =
      (∫ t in a..b, F 0 t) +
        ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
          (periodizedBernoulli (k + 1) b • F k b - periodizedBernoulli (k + 1) a • F k a) +
        ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in a..b, periodizedBernoulli p t • F p t :=
  sum_Ioc_floor_aux hp (⌊b⌋ - ⌊a⌋).toNat hab
    (Int.toNat_of_nonneg (sub_nonneg.2 (Int.floor_mono hab))).symm hF hFp

/-- **The Euler-Maclaurin summation formula** for real end points and a `C^p` function `f : ℝ → E`
valued in a real Banach space `E`. Let `a ≤ b` be real numbers and `p ≥ 1`. If `f` is `C^p` on
`[a, b]`, then the sum of `f i` over the
integers `i ∈ (a, b]` equals
$$\int_a^b f + \sum_{k < p} \frac{(-1)^{k + 1}}{(k + 1)!}
  \bigl(P_{k + 1}(b) f^{(k)}(b) - P_{k + 1}(a) f^{(k)}(a)\bigr)
  + \frac{(-1)^{p + 1}}{p!} \int_a^b P_p f^{(p)},$$
where `P_n = periodizedBernoulli n` and the derivatives `f^(k)` are `iteratedDerivWithin` on
`[a, b]`. -/
theorem sum_Ioc_eq_integral_add {f : ℝ → E} {p : ℕ} (hp : p ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ p f (Set.Icc a b)) :
    ∑ i ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f (i : ℝ) =
      (∫ t in a..b, f t) +
        ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
          (periodizedBernoulli (k + 1) b • iteratedDerivWithin k f (Set.Icc a b) b -
            periodizedBernoulli (k + 1) a • iteratedDerivWithin k f (Set.Icc a b) a) +
        ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in a..b,
          periodizedBernoulli p t • iteratedDerivWithin p f (Set.Icc a b) t := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hU : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    simpa only [iteratedDerivWithin_zero] using
      sum_Ioc_eq_integral_add_of_hasDerivWithinAt
        (F := fun k ↦ iteratedDerivWithin k f (Set.Icc a b)) hp hab
        (fun k hk x hx ↦ ContDiffOn.hasDerivWithinAt_iteratedDerivWithin hf
          (by exact_mod_cast hk) hU hx)
        ((hf.continuousOn_iteratedDerivWithin le_rfl hU).intervalIntegrable_of_Icc hab)

omit [CompleteSpace E] in
/-- At integer end points the coefficients `(-1)^(k+1) B_{k+1} / (k+1)!` of the boundary terms
are `B'_{k+1} / (k+1)!`, where `B'_n = (-1)^n B_n` is `bernoulli'`. -/
private theorem sum_bernoulli'_smul_sub {p : ℕ} (u v : ℕ → E) :
    ∑ k ∈ Finset.range p, ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) • (u k - v k) =
      ∑ k ∈ Finset.range p, ((-1 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ)) •
        ((bernoulli (k + 1) : ℝ) • u k - (bernoulli (k + 1) : ℝ) • v k) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernoulli'_eq_bernoulli]
  push_cast
  module

/-- **The Euler-Maclaurin summation formula** for integer end points, for a family
`F : ℕ → ℝ → E` of successive derivatives valued in a real Banach space `E`. Let `a ≤ b` be
integers, `p ≥ 1`, and suppose that for
`k < p` the function `F k` has derivative `F (k + 1)` within `[a, b]`, and that `F p` is interval
integrable on `[a, b]`. Then `∑ i ∈ Finset.Ioc a b, F 0 i` equals
$$\int_a^b F_0 + \sum_{k < p} \frac{B'_{k + 1}}{(k + 1)!} (F_k(b) - F_k(a))
  + \frac{(-1)^{p + 1}}{p!} \int_a^b P_p F_p,$$
where `B'_n = bernoulli' n` and `P_p = periodizedBernoulli p`. -/
theorem sum_Ioc_int_eq_integral_add_of_hasDerivWithinAt {p : ℕ} (hp : p ≠ 0) {F : ℕ → ℝ → E}
    {a b : ℤ} (hab : a ≤ b)
    (hF : ∀ k < p, ∀ x ∈ Set.Icc (a : ℝ) b,
      HasDerivWithinAt (F k) (F (k + 1) x) (Set.Icc (a : ℝ) b) x)
    (hFp : IntervalIntegrable (F p) volume (a : ℝ) b) :
    ∑ i ∈ Finset.Ioc a b, F 0 (i : ℝ) =
      (∫ t in (a : ℝ)..b, F 0 t) +
        ∑ k ∈ Finset.range p, ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) • (F k b - F k a) +
        ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ)) • ∫ t in (a : ℝ)..b, periodizedBernoulli p t • F p t := by
  have h := sum_Ioc_eq_integral_add_of_hasDerivWithinAt hp (a := (a : ℝ)) (b := (b : ℝ))
    (by exact_mod_cast hab) hF hFp
  simp only [Int.floor_intCast, periodizedBernoulli_intCast] at h
  rw [sum_bernoulli'_smul_sub]
  exact h

end EulerMaclaurin

/-! ## (not part of the port): Euler–Maclaurin on `[0, ∞)` -/

open MeasureTheory Filter Topology
open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The periodized Bernoulli function of order `N` is bounded on `ℝ`, by a constant depending only
on `N`. -/
theorem exists_abs_periodizedBernoulli_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |periodizedBernoulli N x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun N).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  rw [periodizedBernoulli_coe]
  exact (hC _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans (le_max_left _ _)

omit [CompleteSpace E] in
/-- `P_N • g` is integrable on `(0, ∞)` when `g` is. -/
theorem IntegrableOn.periodizedBernoulli_smul_Ioi {N : ℕ} {g : ℝ → E}
    (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ => periodizedBernoulli N t • g t) (Set.Ioi 0) := by
  obtain ⟨C, -, hC⟩ := exists_abs_periodizedBernoulli_le N
  have hmeas : Measurable fun x : ℝ => periodizedBernoulli N (x : UnitAddCircle) :=
    (measurable_periodizedBernoulli N).comp measurable_quotient_mk''
  exact Integrable.bdd_smul hg C hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

omit [CompleteSpace E] in
/-- **The remainder bound.** There is `C_N` with `‖∫_0^∞ P_N g‖ ≤ C_N ∫_0^∞ ‖g‖` for every
integrable `g`. -/
theorem exists_norm_integral_Ioi_periodizedBernoulli_smul_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → E, IntegrableOn g (Set.Ioi 0) →
      ‖∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • g t‖
        ≤ C * ∫ t in Set.Ioi (0 : ℝ), ‖g t‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_periodizedBernoulli_le N
  refine ⟨C, hC0, fun g hg => ?_⟩
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul C) (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The sum over the integers in `(0, M]` as a sum over `range M`. -/
theorem sum_Ioc_zero_natCast (g : ℝ → E) (M : ℕ) :
    ∑ i ∈ Finset.Ioc (0 : ℤ) M, g (i : ℝ) = ∑ n ∈ Finset.range M, g ((n : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hs : Finset.Ioc (0 : ℤ) ((M + 1 : ℕ) : ℤ) = insert ((M : ℤ) + 1) (Finset.Ioc (0 : ℤ) M) :=
      by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]
    push_cast
    rfl

/-- **Euler–Maclaurin to order `N ≥ 1` on `[0, ∞)`**, for a family `F : ℕ → ℝ → E` of successive
derivatives within `[0, ∞)` valued in a real Banach space `E`: if `F k → 0` at `∞` for `k < N`,
and `F 0`, `F N` are integrable on `(0, ∞)`, then
`∑_{n < M} F 0 n` tends to
`∫_0^∞ F 0 + F 0 0 − ∑_{k<N} B'_{k+1}/(k+1)! • F k 0 + (−1)^{N+1}/N! • ∫_0^∞ P_N • F N`
(`B'_j = bernoulli' j`, `P_N = periodizedBernoulli N`). States convergence of the partial sums
`∑_{n < M} F 0 n` (see `hasSum_of_summable` for the separate `HasSum` lemma). -/
theorem tendsto_sum_range {N : ℕ} (hN : N ≠ 0) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F N) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, F 0 n) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N
          + 1) / (N ! : ℝ)) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t)) := by
  -- the finite formula on `[0, M]`, rewritten as a statement about `∑_{n < M + 1}`
  have hfin : ∀ M : ℕ, ∑ n ∈ Finset.range (M + 1), F 0 n =
      F 0 0 + ((∫ t in (0 : ℝ)..M, F 0 t) +
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) • (F k M - F k 0) +
        ((-1 : ℝ) ^ (N + 1) / (N ! : ℝ)) • ∫ t in (0 : ℝ)..M, periodizedBernoulli N t • F N t) := by
    intro M
    have hsub : Set.Icc (0 : ℝ) M ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have h := EulerMaclaurin.sum_Ioc_int_eq_integral_add_of_hasDerivWithinAt hN
      (a := 0) (b := (M : ℤ)) (F := F) (by exact_mod_cast Nat.zero_le M)
      (fun k hk x hx => by
        simpa using (hF k hk x (hsub (by simpa using hx))).mono (by simpa using hsub))
      (by
        have := (hFN.mono_set ((Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) M ⊆ Set.Ioi 0)))
        simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg M)] using this)
    simp only [Int.cast_zero, Int.cast_natCast] at h
    rw [Finset.sum_range_succ']
    push_cast
    rw [← sum_Ioc_zero_natCast (F 0) M, h]
    abel
  have hM : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hF0 hM
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 (IntegrableOn.periodizedBernoulli_smul_Ioi
    (N := N) hFN) hM
  have h3 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range N,
      ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) • (F k M - F k 0)) atTop
      (𝓝 (∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) • ((0 : E) - F k 0))) :=
    tendsto_finsetSum _ fun k hk =>
      (((hlim k (Finset.mem_range.1 hk)).comp hM).sub_const _).const_smul _
  have hlimit := ((h1.add h3).add (h2.const_smul ((-1 : ℝ) ^ (N
    + 1) / (N ! : ℝ)))).const_add (F 0 0)
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  convert hlimit.congr (fun M => (hfin M).symm) using 2
  simp only [zero_sub, smul_neg, Finset.sum_neg_distrib]
  abel

/-- The `HasSum` form, when the series is known to be summable (for `ℂ`: absolutely convergent). -/
theorem hasSum_of_summable {N : ℕ} (hN : N ≠ 0) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F N) (Set.Ioi 0))
    (hs : Summable fun n : ℕ => F 0 n) :
    HasSum (fun n : ℕ => F 0 n)
      ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N
          + 1) / (N ! : ℝ)) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t) := by
  rw [← tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (tendsto_sum_range hN hF hlim hF0 hFN)]
  exact hs.hasSum

/-- **Euler–Maclaurin to order `N ≥ 1` on `[0, ∞)`** for a real Banach-space-valued function
`f : ℝ → E` that is `C^N` on `[0, ∞)` (with derivatives taken within `[0, ∞)`, one-sided at `0`),
assuming `iteratedDerivWithin k f (Set.Ici 0) → 0` at `∞` for all `k < N` and that both `f` and
`iteratedDerivWithin N f (Set.Ici 0)` are integrable on `(0, ∞)`. -/
theorem tendsto_sum_range_of_contDiffOn {N : ℕ} (hN : N ≠ 0) {f : ℝ → E}
    (hf : ContDiffOn ℝ N f (Set.Ici 0))
    (hlim : ∀ k < N, Tendsto (iteratedDerivWithin k f (Set.Ici 0)) atTop (𝓝 0))
    (hf0 : IntegrableOn f (Set.Ioi 0))
    (hfN : IntegrableOn (iteratedDerivWithin N f (Set.Ici 0)) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, f n) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), f t) + f 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1)! : ℝ)) •
          iteratedDerivWithin k f (Set.Ici 0) 0 +
        ((-1 : ℝ) ^ (N + 1) / (N ! : ℝ)) • ∫ t in Set.Ioi (0 : ℝ),
          periodizedBernoulli N t • iteratedDerivWithin N f (Set.Ici 0) t)) := by
  have hU : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  simpa only [iteratedDerivWithin_zero] using
    tendsto_sum_range (F := fun k => iteratedDerivWithin k f (Set.Ici 0)) hN
      (fun k hk x hx => ContDiffOn.hasDerivWithinAt_iteratedDerivWithin hf
        (by exact_mod_cast hk) hU hx)
      hlim (by simpa only [iteratedDerivWithin_zero] using hf0) hfN

end MetaMathlibExt.PartitionsModPrimeJensen.EMPort
