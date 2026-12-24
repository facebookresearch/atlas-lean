/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Biochemistry.MultisiteHillCoefficient

/-!
# Tests for the Hill coefficient of multisite binding

With the fraction of occupied sites as activity ($a(x) = x$), one site of weight $1$ in both
configurations has Hill coefficient $1$ at every positive concentration, and all-or-none binding
at two sites (weight $1$ on the empty and on the fully occupied configuration, $0$ on the two
others) has Hill coefficient $2$ at every positive concentration. For every number of sites,
weights positive on every configuration give the largest occupied level $k^* = N$, and for any
weights the tilted law at $p = 1/2$ is the binding law at concentration $1$.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace DomainsTest.Biology.Biochemistry.MultisiteHillCoefficient

open Domains.Biology.Biochemistry.MultisiteHillCoefficient

/-- For every number $N$ of sites, weights that are positive on every configuration give the
largest occupied level $k^* = N$. -/
example (N : ℕ) (μ : Finset (Fin N) → ℝ≥0) (hμ : ∀ n, 0 < μ n) : maxOccupancy μ = N := by
  refine le_antisymm (Finset.sup_le fun n _ => ?_) ?_
  · exact (Finset.card_le_univ n).trans (Fintype.card_fin N).le
  · have h : (Finset.univ : Finset (Fin N)).card ≤ maxOccupancy μ :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ _⟩)
    simpa using h

/-- The weights of one site: weight $1$ on both configurations (site empty and site occupied). -/
private def oneSite : Finset (Fin 1) → ℝ≥0 := fun _ => 1

/-- With the fraction of occupied sites as activity ($a(x) = x$) and the weights `oneSite` (one
site, weight $1$ on both configurations), the Hill coefficient is $1$ at every positive
concentration. -/
example {v : ℝ} (hv : 0 < v) : hillCoefficient oneSite id v = 1 := by
  have univ_finset_fin_one : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hμ : oneSite ≠ 0 := fun h => by simpa [oneSite] using congrFun h ∅
  obtain ⟨-, hinf, hform⟩ := hillCoefficient_eq_covariance oneSite id hμ
  have hk : maxOccupancy oneSite = 1 := by
    refine le_antisymm (Finset.sup_le fun n _ => ?_) ?_
    · exact (Finset.card_le_univ n).trans (Fintype.card_fin 1).le
    · have h : ({0} : Finset (Fin 1)).card ≤ maxOccupancy oneSite :=
        Finset.le_sup (f := Finset.card)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [oneSite]⟩)
      simpa using h
  have hZ : partitionFunction oneSite v = 1 + v := by
    simp [partitionFunction, univ_finset_fin_one, oneSite]
  have h1v : (0 : ℝ) < 1 + v := by linarith
  have hf : response oneSite id v = v / (1 + v) := by
    rw [response_eq_sum _ _ hv.le, univ_finset_fin_one, Finset.sum_pair (by decide)]
    simp [mass, hZ, oneSite]
  have hcov : covariance (fun n : Finset (Fin 1) => id ((n.card : ℝ) / (1 : ℕ)))
      (fun n => (n.card : ℝ) / (1 : ℕ)) (bindingLaw oneSite v) =
        v / (1 + v) * (1 - v / (1 + v)) := by
    rw [covariance_bindingLaw _ hμ hv, univ_finset_fin_one,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [mass, hZ, oneSite]
    field_simp
  have hf0 : 0 < response oneSite id v := by rw [hf]; positivity
  have hf1 : response oneSite id v < responseAtInfinity oneSite id := by
    rw [hf, hinf, hk]
    simp only [Nat.cast_one, div_one, id]
    rw [div_lt_one h1v]
    linarith
  rw [hform v hv hf0 hf1, hcov, hk, hf]
  simp only [Nat.cast_one, div_one, id]
  have hne : v / (1 + v) * (1 - v / (1 + v)) ≠ 0 := by
    have : v / (1 + v) < 1 := by rw [div_lt_one h1v]; linarith
    have : 0 < v / (1 + v) := by positivity
    nlinarith
  field_simp

/-- For every number of sites and any weights, the tilted law at $p = 1/2$ is the binding law at
concentration $1$. -/
example (N : ℕ) (μ : Finset (Fin N) → ℝ≥0) : tiltedLaw μ (1 / 2) = bindingLaw μ 1 := by
  rw [tiltedLaw_eq_bindingLaw μ (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

/-- The weights of all-or-none binding at two sites: weight $1$ on the empty configuration and on
the fully occupied one, and $0$ on the two configurations with exactly one site occupied. -/
private noncomputable def allOrNone : Finset (Fin 2) → ℝ≥0 :=
  fun n => if n = ∅ ∨ n = Finset.univ then 1 else 0

/-- With the fraction of occupied sites as activity ($a(x) = x$) and the all-or-none weights
`allOrNone` at two sites (weight $1$ on the empty and on the fully occupied configuration, $0$
otherwise), the Hill coefficient is $2$ at every positive concentration. -/
example {v : ℝ} (hv : 0 < v) : hillCoefficient allOrNone id v = 2 := by
  have h01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have univ_finset_fin_two :
      (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hμ : allOrNone ≠ 0 := fun h => by simpa [allOrNone] using congrFun h ∅
  obtain ⟨-, hinf, hform⟩ := hillCoefficient_eq_covariance allOrNone id hμ
  have hk : maxOccupancy allOrNone = 2 := by
    refine le_antisymm (Finset.sup_le fun n _ => ?_) ?_
    · exact (Finset.card_le_univ n).trans (Fintype.card_fin 2).le
    · have h : (Finset.univ : Finset (Fin 2)).card ≤ maxOccupancy allOrNone :=
        Finset.le_sup (f := Finset.card)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [allOrNone]⟩)
      simpa using h
  have hsum : ∀ g : Finset (Fin 2) → ℝ, ∑ n, g n = g ∅ + g {0} + g {1} + g {0, 1} := by
    intro g
    rw [univ_finset_fin_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    ring
  have hval : ∀ n : Finset (Fin 2), (allOrNone n : ℝ) =
      if n = ∅ ∨ n = Finset.univ then 1 else 0 := fun n => by
    unfold allOrNone
    split_ifs <;> simp
  have hZ : partitionFunction allOrNone v = 1 + v ^ 2 := by
    rw [partitionFunction, hsum]
    simp [hval, h01]
  have h1v : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have hf : response allOrNone id v = v ^ 2 / (1 + v ^ 2) := by
    rw [response_eq_sum _ _ hv.le, hsum]
    simp [mass, hZ, hval, h01]
  have hcov : covariance (fun n : Finset (Fin 2) => id ((n.card : ℝ) / (2 : ℕ)))
      (fun n => (n.card : ℝ) / (2 : ℕ)) (bindingLaw allOrNone v) =
        v ^ 2 / (1 + v ^ 2) * (1 - v ^ 2 / (1 + v ^ 2)) := by
    rw [covariance_bindingLaw _ hμ hv, hsum, hsum, hsum]
    simp [mass, hZ, hval, h01]
    field_simp
  have hlt : v ^ 2 / (1 + v ^ 2) < 1 := by rw [div_lt_one h1v]; linarith
  have hf0 : 0 < response allOrNone id v := by rw [hf]; positivity
  have hf1 : response allOrNone id v < responseAtInfinity allOrNone id := by
    rw [hf, hinf, hk]
    norm_num
    exact hlt
  rw [hform v hv hf0 hf1, hcov, hk, hf]
  have hne : v ^ 2 / (1 + v ^ 2) * (1 - v ^ 2 / (1 + v ^ 2)) ≠ 0 := by
    have : 0 < v ^ 2 / (1 + v ^ 2) := by positivity
    nlinarith
  norm_num
  field_simp

end DomainsTest.Biology.Biochemistry.MultisiteHillCoefficient
