/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PermutationCompletion.Left
public import MathlibExt.Topology.Algebra.PermutationCompletion.Limits
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Tactic

/-!
# What both directions of observation control
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

local notation "P" => Equiv.Perm ℕ
local notation "B" => ℕ → ℕ
local notation "uniformOf" m:arg =>
  @PseudoMetricSpace.toUniformSpace _ (@MetricSpace.toPseudoMetricSpace _ m)
attribute [local instance] PiNat.metricSpaceNatNat forward forward_group

lemma both_comap : uniformOf bilateral = (uniformOf forward) ⊓
    UniformSpace.comap (fun p : P => p.symm) (uniformOf forward) := by
  change UniformSpace.comap record
    ((UniformSpace.comap Prod.fst _) ⊓ (UniformSpace.comap Prod.snd _)) = _
  rw [UniformSpace.comap_inf,← UniformSpace.comap_comap,← UniformSpace.comap_comap]
  change _ = _ ⊓ UniformSpace.comap _ (UniformSpace.comap feed _)
  rw [← UniformSpace.comap_comap]; rfl

/-- **The two-sided permutation metric combines the left and right group uniformities.**
A basic two-sided test requires agreement of forward values and inverse values, each on a
finite set. Its uniformity is the common refinement of the left and right group uniformities.
It is not equal to the forward uniformity.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem both_uniformity :
    UniformSpace.comap record (inferInstance : UniformSpace (B × B)) =
      IsTopologicalGroup.leftUniformSpace P ⊓ IsTopologicalGroup.rightUniformSpace P ∧
    UniformSpace.comap record inferInstance ≠ UniformSpace.comap feed inferInstance := by
  refine ⟨?_,two_not_forward⟩
  rw [← comap_inv_leftUniformSpace P, ← left_uniformity]; exact both_comap

lemma both_cauchy (s : ℕ → P) : (letI := bilateral; CauchySeq s) ↔
    CauchySeq s ∧ CauchySeq (fun n => (s n).symm) := by
  change @Cauchy P (uniformOf bilateral) (map s atTop) ↔ _
  rw [both_comap,cauchy_inf_uniformSpace]
  refine and_congr_right fun _ => ?_
  rw [cauchy_comap_uniformSpace,Filter.map_map]; rfl

lemma cycles_not_bilateral : letI := bilateral; ¬ CauchySeq cycle :=
  fun h => escaping_inverse.2.2 ((both_cauchy cycle).mp h).2

/-- **Forward Cauchy sequences stabilize each coordinate, with no uniform time required.**
A sequence of permutations of the naturals is Cauchy for the forward first-disagreement
metric $d$ exactly when the value at each input is eventually constant. A sequence is Cauchy
for the metric $\max(d(p,q), d(p^{-1},q^{-1}))$ exactly when, in addition, the inverse value
at each input is eventually constant.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem stabilization (s : ℕ → P) :
    (CauchySeq s ↔ ∀ i, ∃ v, ∀ᶠ n in atTop, s n i = v) ∧
    ((letI := bilateral; CauchySeq s) ↔
      (∀ i, ∃ v, ∀ᶠ n in atTop, s n i = v) ∧ (∀ i, ∃ v, ∀ᶠ n in atTop, (s n).symm i = v)) := by
  have criterion (u : ℕ → P) : CauchySeq u ↔ ∀ i, ∃ v, ∀ᶠ n in atTop, u n i = v := by
    constructor
    · intro h i; have uc := (Pi.uniformContinuous_proj (fun _ : ℕ => ℕ) i).comp
          forward_isometry.uniformContinuous
      obtain ⟨v,lim⟩ := cauchySeq_tendsto_of_complete (uc.comp_cauchySeq h)
      exact ⟨v, lim ((isOpen_discrete {v}).mem_nhds rfl)⟩
    · intro h; choose v hv using h
      apply forward_isometry.isUniformInducing.cauchy_map_iff.mp; rw [Filter.map_map]
      apply Filter.Tendsto.cauchy_map (a := v); apply tendsto_pi_nhds.mpr; intro i
      exact tendsto_const_nhds.congr' ((hv i).mono fun _ e => e.symm)
  exact ⟨criterion s,(both_cauchy s).trans (and_congr (criterion s) (criterion _))⟩

end Topology.PermutationCompletion
