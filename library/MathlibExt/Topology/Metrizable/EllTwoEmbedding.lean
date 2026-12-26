/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Embedding second-countable regular spaces in real Hilbert space

Urysohn metrization and the Hilbert cube embedding reduce the problem to embedding the product
of countably many unit intervals into real `ℓ²` with its norm topology. Multiply coordinate `n`
by `2⁻ⁿ`. The resulting sequence belongs even to `ℓ¹`, and a summable uniform bound on its
single-coordinate terms gives continuity of the map into `ℓ²`. The domain of this last map is
compact, so continuity and injectivity suffice for it to be an embedding.

## References

* O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
  [*Elementary Topology: Problem
  Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
  authors' web edition, §16, Problems 16.Xx and 16.Yx, printed p. 91. Separation conventions:
  §15, printed pp. 84–85.
-/

public section

noncomputable section

open Topology TopologicalSpace unitInterval Function
open scoped lp

namespace TopologicalSpace

namespace EllTwoEmbedding

private abbrev weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private def coord (x : ℕ → I) (n : ℕ) : ℝ := weight n * (x n : ℝ)

private lemma coord_bound (n : ℕ) (x : ℕ → I) : ‖coord x n‖ ≤ weight n := by
  have hn : 0 ≤ weight n := by positivity
  rw [coord, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (x n).2.1)]
  exact mul_le_of_le_one_right hn (x n).2.2

private noncomputable def cubeMap (x : ℕ → I) : ℓ²(ℕ, ℝ) := ⟨coord x, by
  refine Memℓp.of_exponent_ge ?_ (by norm_num : (1 : ENNReal) ≤ 2)
  apply memℓp_gen
  simpa using summable_geometric_two.of_nonneg_of_le (fun n ↦ norm_nonneg (coord x n))
    (fun n ↦ coord_bound n x)⟩

private theorem cubeMap_continuous : Continuous cubeMap := by
  have h : Continuous (fun x : ℕ → I ↦ ∑' n, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (coord x n)) := by
    refine continuous_tsum ?_ summable_geometric_two ?_
    · intro n
      have hc : Continuous (fun x : ℕ → I ↦ coord x n) := by unfold coord; fun_prop
      exact (lp.isometry_single (E := fun _ : ℕ ↦ ℝ) (p := 2) n).continuous.comp hc
    · intro n x
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      exact coord_bound n x
  apply h.congr
  intro x
  exact (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) (cubeMap x)).tsum_eq

private theorem cubeMap_injective : Injective cubeMap := by
  intro x y h
  funext n
  apply Subtype.ext
  have hcoord := congrArg (fun z : ℓ²(ℕ, ℝ) ↦ z n) h
  change weight n * (x n : ℝ) = weight n * (y n : ℝ) at hcoord
  exact mul_left_cancel₀ (by positivity : weight n ≠ 0) hcoord

end EllTwoEmbedding

open EllTwoEmbedding

/-- **Embedding a second-countable regular space into real Hilbert space.** Let $X$ be a
$T_1$ space with a countable basis, in which a point and a closed set not containing it have
disjoint open neighbourhoods. There is a topological embedding of $X$ into the space
$\ell^2(\mathbb N,\mathbb R)$ of square-summable real sequences with its norm topology:
$X$ is homeomorphic to a subspace of that space.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf#page=106),
§16, Problems 16.Xx and 16.Yx, printed p. 91: 16.Yx is stated for normal second-countable
spaces and 16.Xx gives normality from regularity and second countability. -/
theorem exists_isEmbedding_ellTwo (X : Type*) [TopologicalSpace X] [T3Space X]
    [SecondCountableTopology X] : ∃ f : X → ℓ²(ℕ, ℝ), IsEmbedding f := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  exact ⟨cubeMap ∘ f, (cubeMap_continuous.isClosedEmbedding cubeMap_injective).isEmbedding.comp hf⟩

end TopologicalSpace
