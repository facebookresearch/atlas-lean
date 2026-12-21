/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalZariskiClosure
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks of the coal Zariski closure on concrete instances -/

public section

open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalZariskiClosure

/-- For two lineages every lift is `1`, so the spanning set is the whole line. -/
private theorem span_two_one : {v : Fin 1 → ℂ | ∃ (u₀ : ℂ) (w s t : Fin 1 → ℂ),
    (∀ j, s j ≠ 0 ∨ t j ≠ 0) ∧
    v = u₀ • monomialLift 2 1 1 + ∑ j, w j • monomialLift 2 (s j) (t j)} =
    Set.univ := by
  ext v
  simp only [Set.mem_univ, Set.mem_ofPred_eq, iff_true]
  have h1 : monomialLift 2 1 1 = fun _ : Fin 1 => (1 : ℂ) := by
    funext i
    fin_cases i
    norm_num [monomialLift, show (0 + 2).choose 2 = 1 from by decide,
      show Nat.choose 2 2 = 1 from by decide]
  refine ⟨v 0, 0, fun _ => 1, fun _ => 0, fun j => Or.inl one_ne_zero, ?_⟩
  rw [h1]
  funext i
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst hi
  simp

/-- The join cone in the point case is the whole line. -/
private theorem joinCone_two_one : monomialJoinCone 2 1 = Set.univ := by
  have hvan : MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin 1 → ℂ)) = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hp
    have hzero : p = 0 := MvPolynomial.funext (fun x => by
      have h0 := hp x (Set.mem_univ x)
      rw [congrFun (MvPolynomial.aeval_eq_eval x) p] at h0
      simpa using h0)
    rw [hzero]
    exact Submodule.zero_mem _
  simp only [monomialJoinCone]
  rw [span_two_one, hvan, MvPolynomial.zeroLocus_bot]
  exact Set.top_eq_univ

-- For `n = 2` the projective image is a point, and the affine closure is everything.
example : MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
    ((fun v : Fin (2 - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet 2 2)) = Set.univ := by
  rw [coal_zariski_closure (by decide) (by decide)]
  show monomialJoinCone 2 1 = Set.univ
  exact joinCone_two_one

/-- The base inverse-pair-count point always lies in the join cone. -/
private theorem base_mem_joinCone (n r : ℕ) :
    monomialLift n 1 1 ∈ monomialJoinCone n r := by
  apply MvPolynomial.zeroLocus_vanishingIdeal_le
  exact ⟨1, 0, fun _ => 1, fun _ => 0, fun j => Or.inl one_ne_zero, by simp⟩

-- The four-lineage base point `(1, 1/3, 1/6)` is in the two-epoch closure.
example : ![1, 1 / 3, 1 / 6] ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
    ((fun v : Fin (4 - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet 4 2)) := by
  rw [coal_zariski_closure (by decide) (by decide)]
  show ![1, 1 / 3, (1 : ℂ) / 6] ∈ monomialJoinCone 4 (2 - 1)
  have hbase : monomialLift 4 1 1 = ![1, 1 / 3, (1 : ℂ) / 6] := by
    funext i
    fin_cases i
    · norm_num [monomialLift, show (0 + 2).choose 2 = 1 from by decide,
        show Nat.choose 4 2 = 6 from by decide]
    · norm_num [monomialLift, show (1 + 2).choose 2 = 3 from by decide,
        show Nat.choose 4 2 = 6 from by decide]
    · norm_num [monomialLift, show (2 + 2).choose 2 = 6 from by decide,
        show Nat.choose 4 2 = 6 from by decide]
  rw [← hbase]
  exact base_mem_joinCone 4 (2 - 1)

/-- An explicit non-degenerate two-epoch history: factor `1/2`, sizes `1, 2`. -/
private noncomputable def hist2 : PiecewiseHistory 2 :=
  ofFactors (fun _ => 1 / 2) (fun j => if j = 0 then 1 else 2)
    (fun _ _ => by norm_num) (fun j _ => by by_cases hj : j = 0 <;> simp [hj])

-- Its embedded coal vector lies in the two-epoch join cone, via the closure theorem.
example : (fun i => ((coalVector 4 hist2.sizeFn i : ℝ) : ℂ)) ∈
    monomialJoinCone 4 (2 - 1) := by
  rw [← coal_zariski_closure (by decide) (by decide)]
  apply MvPolynomial.zeroLocus_vanishingIdeal_le
  exact ⟨coalVector 4 hist2.sizeFn, ⟨hist2, rfl⟩, rfl⟩

-- With three epochs both secant points are used: `(1,0,1/6)` lies in the closure of
-- `coalSet 4 3` but outside its real image (the middle coordinate vanishes).
example : ![1, 0, (1 : ℂ) / 6] ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
    ((fun v : Fin (4 - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet 4 3)) := by
  rw [coal_zariski_closure (by decide) (by decide)]
  show ![1, 0, (1 : ℂ) / 6] ∈ monomialJoinCone 4 2
  apply MvPolynomial.zeroLocus_vanishingIdeal_le
  refine ⟨0, ![1, 1], ![1, 0], ![0, 1], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · funext i
    fin_cases i
    · norm_num [monomialLift, Fin.sum_univ_two,
        show (0 + 2).choose 2 = 1 from by decide,
        show Nat.choose 4 2 = 6 from by decide]
    · norm_num [monomialLift, Fin.sum_univ_two,
        show (1 + 2).choose 2 = 3 from by decide,
        show Nat.choose 4 2 = 6 from by decide]
    · norm_num [monomialLift, Fin.sum_univ_two,
        show (2 + 2).choose 2 = 6 from by decide,
        show Nat.choose 4 2 = 6 from by decide]

end DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalZariskiClosure
