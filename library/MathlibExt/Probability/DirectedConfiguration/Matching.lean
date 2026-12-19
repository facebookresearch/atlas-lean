/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# The directed configuration model

A labeled out-stub is matched to a labeled in-stub, not to a uniformly sampled vertex.
The sampled bijection gives a directed multigraph: forgetting stub labels retains edge
multiplicities, including loops.

Source: L. Avena, F. Capannoli, R. S. Hazra and M. Quattropani, *Meeting, coalescence and
consensus time on random directed graphs*, arXiv:2308.01832v2, §§2.1 and 2.5.
-/

@[expose] public section

open scoped ENNReal

namespace DirectedConfiguration

/-- Prescribed degrees on `n` vertices. Every vertex can take a walk step; in-degree may be zero. -/
structure Degrees (n : ℕ) where
  outDeg : Fin n → ℕ
  inDeg : Fin n → ℕ
  out_pos : ∀ x, 0 < outDeg x
  balance : ∑ x, outDeg x = ∑ x, inDeg x

namespace Degrees

variable {n : ℕ} (d : Degrees n)

/-- A realization pairs all labeled out-stubs with all labeled in-stubs. -/
abbrev Matching := (Σ x, Fin (d.outDeg x)) ≃ (Σ y, Fin (d.inDeg y))

instance : Nonempty d.Matching := by
  apply Fintype.card_eq.mp
  simpa using d.balance

/-- Each labeled matching has the same mass. Projecting it to edge counts gives the DCM,
not the uniform law on adjacency matrices. -/
noncomputable def matchingLaw : PMF d.Matching := PMF.uniformFintype _

/-- A particular labeled matching has mass `1/m!`, where `m` is the common stub count. -/
theorem matchingLaw_apply (w : d.Matching) :
    d.matchingLaw w = ((∑ x, d.outDeg x).factorial : ℝ≥0∞)⁻¹ := by
  rw [matchingLaw, PMF.uniformFintype_apply, Fintype.card_equiv w]
  simp

/-- The number of directed edges from `x` to `y`, counting repeated targets separately. -/
def adjacency (w : d.Matching) (x y : Fin n) : ℕ :=
  ∑ i : Fin (d.outDeg x), if (w ⟨x, i⟩).1 = y then 1 else 0

/-- The row sums of the sampled matrix are the prescribed out-degrees. -/
theorem sum_adjacency_out (w : d.Matching) (x : Fin n) :
    ∑ y, d.adjacency w x y = d.outDeg x := by
  unfold adjacency
  rw [Finset.sum_comm]
  simp

/-- Bijection of the stubs forces the column sums to be the prescribed in-degrees. -/
theorem sum_adjacency_in (w : d.Matching) (y : Fin n) :
    ∑ x, d.adjacency w x y = d.inDeg y := by
  let f := fun e : (Σ z, Fin (d.inDeg z)) => if e.1 = y then 1 else 0
  calc
    _ = ∑ e, f (w e) := (Fintype.sum_sigma _).symm
    _ = ∑ e, f e := Equiv.sum_comp w f
    _ = _ := by
      rw [Fintype.sum_sigma]
      calc
        _ = ∑ x, if x = y then d.inDeg x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : x = y <;> simp [f, h]
        _ = _ := by simp

end Degrees
end DirectedConfiguration
