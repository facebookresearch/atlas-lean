/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.PoissonEquationMinorization
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Poisson equation under a minorization condition: tests

* Executed fixtures over `ℚ`, for two chains: a two-state chain with `π = (1/3, 2/3)`, `r = 1` and
  `δ = 3/4`, and a three-state chain with a zero diagonal entry, `π = (1/6, 2/3, 1/6)`, `r = 2` and
  `δ = 3/4`. For several functions `f` with `π f = 0`, the solution `h` of `(I - P + Π) h = f`
  (with `Π` the matrix whose rows are `π`) is computed exactly; the checks are `h - P h = f`,
  `π h = 0` and `|h(x)| ≤ r (b - a) / δ`. For several rewards `g`, with `h` the solution for
  `g - π g`, the identity `∑_{t < n} (Pᵗ g)(x) = n π g + h(x) - (Pⁿ h)(x)` and the bound
  `2 r (b - a) / δ` on the offset are checked for `n < 16` and every state. It throws otherwise.
* Closed checks over `ℝ`: the two-state chain satisfies the hypotheses; the bound on the Poisson
  solution for it; and, for any chain satisfying the hypotheses, the average reward of the first
  `n` steps converges to `π g`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix Filter Topology
open MathlibExt.Probability.MarkovMixing
open MathlibExt.Probability.MarkovChain.PoissonEquationMinorization

namespace MathlibExtTest.Probability.MarkovChain.PoissonEquationMinorization

/-! ### Executed fixtures over `ℚ` -/

private meta abbrev Mat := Array (Array ℚ)

private meta def matMulVec (M : Mat) (v : Array ℚ) : Array ℚ :=
  M.map fun row => (row.zip v).foldl (fun s (p, q) => s + p * q) 0

private meta def dot (u v : Array ℚ) : ℚ := (u.zip v).foldl (fun s (p, q) => s + p * q) 0

/-- Solve `M v = f` by Gauss-Jordan elimination (`M` invertible). -/
private meta def solve (M : Mat) (f : Array ℚ) : Array ℚ := Id.run do
  let n := M.size
  let mut m : Mat := (M.zip f).map fun (row, c) => row.push c
  for c in [0:n] do
    let some p := (List.range' c (n - c)).find? (fun r => ((m.getD r #[]).getD c 0) != 0)
      | pure ()
    let tmp := m.getD c #[]
    m := (m.set! c (m.getD p #[])).set! p tmp
    let pivot := (m.getD c #[]).getD c 0
    m := m.set! c ((m.getD c #[]).map (· / pivot))
    for r in [0:n] do
      if r != c then
        let fr := (m.getD r #[]).getD c 0
        m := m.set! r (((m.getD r #[]).zip (m.getD c #[])).map fun (x, y) => x - fr * y)
  return m.map fun row => row.getD n 0

/-- The Poisson solution with `π h = 0`: solve `(I - P + Π) h = f`. -/
private meta def poisson (P : Mat) (π : Array ℚ) (f : Array ℚ) : Array ℚ :=
  let n := P.size
  let M : Mat := (List.range n).toArray.map fun i => (List.range n).toArray.map fun j =>
    (if i = j then 1 else 0) - (P.getD i #[]).getD j 0 + π.getD j 0
  solve M f

/-- The two chains: their matrices, stationary distributions, `r` and `δ`. -/
private meta def chainMat : ℕ → Mat
  | 0 => #[#[1/2, 1/2], #[1/4, 3/4]]
  | _ => #[#[0, 1, 0], #[1/4, 1/2, 1/4], #[0, 1, 0]]

private meta def chainLaw : ℕ → Array ℚ
  | 0 => #[1/3, 2/3]
  | _ => #[1/6, 2/3, 1/6]

private meta def chainR : ℕ → ℕ
  | 0 => 1
  | _ => 2

private meta def chainName : ℕ → String
  | 0 => "two states"
  | _ => "three states"

private meta def maxQ (v : Array ℚ) : ℚ := v.foldl max (v.getD 0 0)
private meta def minQ (v : Array ℚ) : ℚ := v.foldl min (v.getD 0 0)

#eval do
  let mut checks := 0
  for i in [0:2] do
    let name := chainName i
    let P := chainMat i
    let π := chainLaw i
    let r := chainR i
    let δ : ℚ := 3 / 4
    let n := P.size
    -- stationarity and the minorization, checked exactly
    let πP : Array ℚ := (List.range n).toArray.map fun j =>
      (List.range n).foldl (fun s i => s + π.getD i 0 * (P.getD i #[]).getD j 0) 0
    unless πP == π do throw (IO.userError s!"{name}: π is not stationary")
    let Pr : Mat := Id.run do
      let mut Q : Mat := (List.range n).toArray.map fun i => (List.range n).toArray.map fun j =>
        if i = j then (1 : ℚ) else 0
      for _ in [0:r] do
        Q := Q.map fun (row : Array ℚ) => (List.range n).toArray.map fun j =>
          (List.range n).foldl (fun s k => s + row.getD k 0 * (P.getD k #[]).getD j 0) 0
      return Q
    unless (List.range n).all fun x => (List.range n).all fun y =>
        δ * π.getD y 0 ≤ (Pr.getD x #[]).getD y 0 do
      throw (IO.userError s!"{name}: the minorization fails")
    let rewards : List (Array ℚ) :=
      if n = 2 then [#[1, 0], #[3, -2], #[0, 5]] else [#[1, 0, 0], #[2, -1, 4], #[0, 0, 1]]
    for g in rewards do
      let c := dot π g
      let f := g.map (· - c)
      let h := poisson P π f
      let a := minQ f
      let b := maxQ f
      -- the Poisson equation, `π h = 0` and the bound
      unless (List.range n).all fun x => h.getD x 0 - (matMulVec P h).getD x 0 == f.getD x 0 do
        throw (IO.userError s!"{name}: h - P h ≠ f")
      unless dot π h == 0 do throw (IO.userError s!"{name}: π h ≠ 0")
      unless h.all fun v => |v| ≤ r * (b - a) / δ do
        throw (IO.userError s!"{name}: |h| exceeds r (b - a) / δ")
      checks := checks + 3
      -- the total-reward identity and the offset bound
      let mut Ptg := g
      let mut Pth := h
      let mut total : Array ℚ := g.map fun _ => 0
      for t in List.range 16 do
        let tq : ℚ := Nat.cast t
        for x in List.range n do
          let lhs := total.getD x 0
          unless lhs == tq * c + h.getD x 0 - Pth.getD x 0 do
            throw (IO.userError s!"{name}: total-reward identity fails at n = {t}")
          unless |lhs - tq * c| ≤ 2 * r * (maxQ g - minQ g) / δ do
            throw (IO.userError s!"{name}: offset bound fails at n = {t}")
          checks := checks + 2
        total := (total.zip Ptg).map fun (s, v) => s + v
        Ptg := matMulVec P Ptg
        Pth := matMulVec P Pth
  IO.println s!"Poisson equation under minorization: {checks} exact checks passed"

/-! ### Closed checks over `ℝ` -/

/-- The two-state chain. -/
noncomputable def skew : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 4, 3 / 4]

/-- Its stationary distribution. -/
noncomputable def skewLaw : Fin 2 → ℝ := ![1 / 3, 2 / 3]

theorem skew_mem : skew ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic.2 ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [skew]
  · funext i; fin_cases i <;> norm_num [skew, mulVec, dotProduct, Fin.sum_univ_two]

theorem skewLaw_nonneg : ∀ y, 0 ≤ skewLaw y := fun y => by fin_cases y <;> norm_num [skewLaw]

theorem skewLaw_sum : ∑ y, skewLaw y = 1 := by norm_num [skewLaw, Fin.sum_univ_two]

theorem skewLaw_stat : skewLaw ᵥ* skew = skewLaw := by
  funext y; fin_cases y <;> norm_num [vecMul, dotProduct, skewLaw, skew, Fin.sum_univ_two]

/-- The minorization with `r = 1` and `δ = 3/4`. -/
theorem skew_minorization : ∀ x y, 3 / 4 * skewLaw y ≤ (skew ^ 1) x y := fun x y => by
  rw [pow_one]; fin_cases x <;> fin_cases y <;> norm_num [skew, skewLaw]

/-- The Poisson solution for `f = (2, -1)` (with `π f = 0`) is bounded by `1 · 3 / (3/4) = 4`. -/
example (x : Fin 2) :
    |(∑' n, (skew ^ n) *ᵥ ![(2 : ℝ), -1]) x| ≤ ((1 : ℕ) : ℝ) * (2 - (-1)) / (3 / 4) :=
  (poisson_solution_of_minorization skew_mem skewLaw_nonneg skewLaw_sum skewLaw_stat one_pos
    (by norm_num) skew_minorization (f := ![(2 : ℝ), -1])
    (by norm_num [dotProduct, skewLaw, Fin.sum_univ_two]) (a := -1) (b := 2)
    (fun y => by fin_cases y <;> norm_num) (fun y => by fin_cases y <;> norm_num)).2.2.2 x

/-- Under the hypotheses, the average reward of the first `n` steps converges to `π g`. -/
example {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) (hstat : π ᵥ* P = π) {r : ℕ}
    (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ x y, δ * π y ≤ (P ^ r) x y) (g : S → ℝ)
    {a b : ℝ} (ha : ∀ y, a ≤ g y) (hb : ∀ y, g y ≤ b) (x : S) :
    Tendsto (fun n : ℕ => (∑ t ∈ range n, ((P ^ t) *ᵥ g) x) / n) atTop (𝓝 (π ⬝ᵥ g)) := by
  set K := 2 * r * (b - a) / δ
  have hbound : ∀ n : ℕ, 0 < n →
      |(∑ t ∈ range n, ((P ^ t) *ᵥ g) x) / n - π ⬝ᵥ g| ≤ K * (1 / n) := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h := (sum_range_pow_mulVec_of_minorization hP hπ0 hπ1 hstat hr hδ hmin ha hb n x).2
    have e : (∑ t ∈ range n, ((P ^ t) *ᵥ g) x) / n - π ⬝ᵥ g =
        (∑ t ∈ range n, ((P ^ t) *ᵥ g) x - n * (π ⬝ᵥ g)) / n := by field_simp
    rw [e, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ t ∈ range n, ((P ^ t) *ᵥ g) x - n * (π ⬝ᵥ g)| ≤ K := h
      _ = K * (1 / n) * n := by field_simp
  have hK : Tendsto (fun n : ℕ => K * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hK
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  exact hbound n hn

end MathlibExtTest.Probability.MarkovChain.PoissonEquationMinorization
