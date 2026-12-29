/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RelativeSzemeredi
import Mathlib.Tactic

/-!
# Counting pairs with a prescribed sum set

For every `ε > 0` there are tolerances `η,δ > 0` for positive odd moduli `N`. Suppose two
nonnegative weights share a majorant satisfying the parameter-one linear forms condition at
`η` and each is within `δ` in arithmetic cut norm of a weight in `[0,1]`. Their ordered pair
counts for any sum set differ from the comparison counts by at most `ε N²`. The middle face of
a three-term progression tests the sum set.
-/

open Finset
open scoped BigOperators
open MathlibExt.Combinatorics.Additive
open RelativeSimplexCounting RelativeSzemeredi DenseModel

namespace MathlibExt.NumberTheory.PrimeClosure

variable {N : ℕ} [NeZero N]

/-- Unnormalized weighted count of ordered pairs modulo `N > 0` with sum in `B`. -/
@[expose] public noncomputable def pairs (g h : ZMod N → ℝ) (B : Finset (ZMod N)) : ℝ :=
  ∑ x, ∑ y, if x + y ∈ B then g x * h y else 0

private abbrev Fac (N : ℕ) (j : Fin 3) := Face (fun _ : Fin 3 => ZMod N) j

private noncomputable def triangle (g h : ZMod N → ℝ) (B : Finset (ZMod N))
    (j : Fin 3) (y : Fac N j) : ℝ :=
  let z := apLinearForm (m := 1) j y
  if j = 0 then g z else if j = 1 then (if 2 * z ∈ B then 1 else 0) else h z

omit [NeZero N] in
private theorem ends (x : Fin 3 → ZMod N) :
    apLinearForm (m := 1) 0 (Fin.removeNth 0 x) = -x 1 - 2 * x 2 ∧
    apLinearForm (m := 1) 1 (Fin.removeNth 1 x) = x 0 - x 2 ∧
    apLinearForm (m := 1) 2 (Fin.removeNth 2 x) = 2 * x 0 + x 1 := by
  simp [apLinearForm, Fin.sum_univ_two, Fin.removeNth, Fin.succAbove]
  norm_num
  constructor <;> ring

private theorem triangle_mean (hn : N.Coprime 2) (g h : ZMod N → ℝ) (B : Finset (ZMod N)) :
    (𝔼 x : Fin 3 → ZMod N, ∏ j, triangle g h B j (Fin.removeNth j x)) =
      pairs g h B / (N : ℝ) ^ 2 := by
  let F (x : Fin 3 → ZMod N) := (x 1, -x 1 - 2 * x 2, 2 * x 0 + x 1)
  have hu : IsUnit (2 : ZMod N) := by
    simpa using (ZMod.isUnit_iff_coprime 2 N).mpr hn.symm
  have hf : Function.Injective F := by
    intro x y hxy
    obtain ⟨h₁, h₂, h₀⟩ := Prod.mk.inj hxy |>.imp_right Prod.mk.inj
    rw [h₁] at h₂ h₀
    have hx := hu.mul_right_inj.mp (add_right_cancel h₀)
    have hy := hu.mul_right_inj.mp (sub_right_inj.mp h₂)
    funext i
    fin_cases i
    · exact hx
    · exact h₁
    · exact hy
  let e := Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,
    by simp; ring⟩)
  rw [Fintype.expect_equiv e _
    (fun z => if z.2.1 + z.2.2 ∈ B then g z.2.1 * h z.2.2 else 0)]
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
      ZMod.card, Nat.cast_mul, pairs]
    field_simp
  intro x
  obtain ⟨h₁, h₂, h₃⟩ := ends x
  have hs : -x 1 - 2 * x 2 + (2 * x 0 + x 1) = 2 * (x 0 - x 2) := by ring
  simp [e, F, triangle, Fin.prod_univ_three, h₂, h₃, hs]
  split <;> simp_all

/-- In the parameter-one linear forms condition on a positive cyclic
modulus, replace the middle face by one. Set its exponents to false in the
defining product, the specialization of `lf_update_one` to this face. -/
private theorem masked {ν : ZMod N → ℝ} {η : ℝ}
    (h : IsArithLinearFormsPseudorandom (m := 1) ν η) :
    IsLinearFormsPseudorandom (m := 1) (X := fun _ => ZMod N)
      (fun j y => if j = 1 then 1 else apHypergraph ν j y) η := by
  constructor
  · intro j y
    change 0 ≤ if j = 1 then 1 else apHypergraph ν j y
    split_ifs
    · exact zero_le_one
    exact h.1 j y
  intro e
  have hh := h.2 (fun j ω => if j = 1 then false else e j ω)
  convert hh using 1
  congr 2
  apply congrArg
  funext x
  refine prod_congr rfl fun j _ => prod_congr rfl fun ω _ => ?_
  by_cases hj : j = 1 <;> simp [hj]

/-- Given a positive error `ε`, there are positive linear forms and cut
norm tolerances `η, δ`. For a positive odd modulus `N`, suppose `g,h`
are nonnegative and dominated by the same majorant with the linear
forms condition at parameter one and tolerance `η`. If `a,b` take values
in `[0,1]` and approximate them in arithmetic cut norm within `δ`,
the pair counts differ by at most `ε N²` for every set of sums. -/
public theorem compare_pairs {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∃ δ > 0, ∀ {N : ℕ} [NeZero N], N.Coprime 2 →
    ∀ ν g h a b : ZMod N → ℝ, IsArithLinearFormsPseudorandom (m := 1) ν η →
    (∀ x, 0 ≤ g x ∧ g x ≤ ν x) → (∀ x, 0 ≤ h x ∧ h x ≤ ν x) →
    (∀ x, 0 ≤ a x ∧ a x ≤ 1) → (∀ x, 0 ≤ b x ∧ b x ≤ 1) →
    arithCutNorm 1 (g - a) ≤ δ → arithCutNorm 1 (h - b) ≤ δ →
    ∀ B, |pairs g h B - pairs a b B| ≤ ε * (N : ℝ) ^ 2 := by
  obtain ⟨η, hη, δ, hδ, hf⟩ := relative_simplex_counting.{0} 1 ε he
  refine ⟨η, hη, δ, hδ, ?_⟩
  intro N _ hn ν g h a b hv hg hh ha hb h₁ h₂ B
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [← div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2), ← abs_of_pos (by positivity :
    0 < (N : ℝ) ^ 2), ← abs_div, sub_div, ← triangle_mean hn, ← triangle_mean hn]
  refine hf _ (triangle g h B) (triangle a b B) (masked hv) ?_ ?_ ?_
  · intro j y
    fin_cases j
    · exact hg _
    · simp [triangle]; split <;> norm_num
    · exact hh _
  · intro j y
    fin_cases j
    · exact ha _
    · simp [triangle]; split <;> norm_num
    · exact hb _
  intro j
  have hn' : N.Coprime (1 + 1).factorial := by simpa using hn
  fin_cases j
  · exact (faceCutNorm_apHypergraph hn' (g - a) 0).le.trans h₁
  · have hzero : arithCutNorm 1 (0 : ZMod N → ℝ) ≤ δ :=
      (arithCutNorm_le_expect_abs ..).trans (by simpa using hδ.le)
    convert (faceCutNorm_apHypergraph hn' (0 : ZMod N → ℝ) 1).le.trans hzero using 2
    · rfl
    funext y
    simp [triangle, apHypergraph]
  · exact (faceCutNorm_apHypergraph hn' (h - b) 2).le.trans h₂

end MathlibExt.NumberTheory.PrimeClosure
