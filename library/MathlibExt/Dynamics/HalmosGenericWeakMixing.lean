/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Dynamics/HalmosGenericWeakMixing.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `halmos_generic_weak_mixing`:
the statement of Halmos's generic weak-mixing theorem.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

The wanted module placed the declaration in its present namespace and revised the docstring.
This module moves it to the proved library and supplies the proof.
-/
module

public import MathlibExt.Dynamics.HalmosGenericWeakMixing.Basic
public import MathlibExt.Dynamics.HalmosGenericWeakMixing.GDelta
public import MathlibExt.Dynamics.HalmosGenericWeakMixing.PermutationApprox
public import MathlibExt.Dynamics.HalmosGenericWeakMixing.RokhlinConjugacy
public import MathlibExt.Dynamics.HalmosGenericWeakMixing.Witness

/-!
# Halmos's generic weak-mixing theorem

On a non-atomic standard probability space `(X, m)`, the weakly mixing automorphisms form a
dense `G_δ` set in the weak topology, and every weakly mixing automorphism is ergodic. Paul
Halmos, *In general a measure-preserving transformation is mixing*, Ann. of Math. **45**
(1944). §90 in Knill's *Some Fundamental Theorems in Mathematics*.

The `G_δ` property is `isGδ_setOf_isWeaklyMixing`. Density follows Halmos's conjugacy argument:
every automorphism moves finitely many sets approximately as a permutation of equal cells
(`exists_permutation_approx`), every such permutation is approximated by conjugates of an
aperiodic automorphism laid along a Rokhlin tower (`exists_conj_approx`), and conjugates of a
weakly mixing automorphism (`exists_isWeaklyMixing`) are weakly mixing.
-/

@[expose] public section

-- The frozen namespace of the wanted statement repeats `Dynamics`.
set_option linter.dupNamespace false

namespace MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
namespace Dynamics
namespace HalmosGenericWeakMixingProblem

open MeasureTheory Filter Topology
open scoped symmDiff ENNReal

variable {X : Type*} [MeasurableSpace X]

-- Approximating one automorphism on finitely many sets by a weakly mixing conjugate.
private theorem exists_isWeaklyMixing_near [StandardBorelSpace X] (m : Measure X)
    [IsProbabilityMeasure m] [NullSingletonClass m] (S : Automorphism m) {ι : Type*}
    [Finite ι] (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) {η : ℝ} (hη : 0 < η) :
    ∃ T : Automorphism m, IsWeaklyMixing m T ∧ ∀ i,
      m (((T.toEquiv : X → X) '' A i) ∆ ((S.toEquiv : X → X) '' A i)) <
        ENNReal.ofReal (3 * η) := by
  have hAt : IsAtomless m := MathlibExt.StandardProbabilitySpace.isAtomless_of_nullSingletonClass m
  obtain ⟨W, hW⟩ := exists_isWeaklyMixing m
  obtain ⟨L, hL, G, hGm, hGd, hGu, hGmeas, σ, J, hJ⟩ :=
    exists_permutation_approx hAt S A hA hη
  obtain ⟨R, hR⟩ := exists_conj_approx W (hW.isAperiodic hAt) hL G hGm hGd hGu hGmeas σ hη
  refine ⟨Automorphism.conj R W, hW.conj R, fun i => ?_⟩
  set T := Automorphism.conj R W
  set P := ⋃ t ∈ J i, G t
  set Q := ⋃ t ∈ J i, G (σ t)
  have h1 : m (((T.toEquiv : X → X) '' A i) ∆ ((T.toEquiv : X → X) '' P)) < ENNReal.ofReal η := by
    rw [T.measure_image_symmDiff]
    exact (hJ i).1
  have h2 := hR (J i)
  have h3 : m (Q ∆ ((S.toEquiv : X → X) '' A i)) < ENNReal.ofReal η := by
    rw [symmDiff_comm]
    exact (hJ i).2
  calc m (((T.toEquiv : X → X) '' A i) ∆ ((S.toEquiv : X → X) '' A i))
      ≤ m (((T.toEquiv : X → X) '' A i) ∆ ((T.toEquiv : X → X) '' P)) +
          m (((T.toEquiv : X → X) '' P) ∆ ((S.toEquiv : X → X) '' A i)) :=
        measure_symmDiff_le _ _ _
    _ ≤ m (((T.toEquiv : X → X) '' A i) ∆ ((T.toEquiv : X → X) '' P)) +
          (m (((T.toEquiv : X → X) '' P) ∆ Q) + m (Q ∆ ((S.toEquiv : X → X) '' A i))) := by
        gcongr
        exact measure_symmDiff_le _ _ _
    _ < ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal η) := by
        gcongr
    _ = ENNReal.ofReal (3 * η) := by
        rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add hη.le (by positivity)]
        ring_nf

/-- **Weakly mixing automorphisms are dense.** Let $X$ be a standard Borel space and $m$ a
probability measure on $X$ under which every singleton has measure $0$. Then the weakly mixing
automorphisms of $(X, m)$ are dense in the weak topology. -/
theorem dense_setOf_isWeaklyMixing [StandardBorelSpace X] (m : Measure X)
    [IsProbabilityMeasure m] [NullSingletonClass m] :
    Dense {T : Automorphism m | IsWeaklyMixing m T} := by
  have hB := TopologicalSpace.isTopologicalBasis_of_subbasis
    (rfl : weakTopologyAutomorphism m = _)
  rw [hB.dense_iff]
  rintro o ⟨f, ⟨hf, hfs⟩, rfl⟩ ⟨S, hS⟩
  have hfin : Finite f := hf.to_subtype
  have hsub : ∀ U : f, ∃ (T₀ : Automorphism m) (A : Set X) (ε : ℝ),
      MeasurableSet A ∧ 0 < ε ∧
        (U : Set (Automorphism m)) = {T : Automorphism m |
          m ((T.toEquiv '' A) ∆ (T₀.toEquiv '' A)) < ENNReal.ofReal ε} :=
    fun U => hfs U.2
  choose T₀ A ε hA hε hU using hsub
  -- The margin by which `S` lies inside each sub-basic set.
  set d : f → ℝ := fun U => (m ((S.toEquiv '' A U) ∆ ((T₀ U).toEquiv '' A U))).toReal
  have hSU : ∀ U : f, m ((S.toEquiv '' A U) ∆ ((T₀ U).toEquiv '' A U)) <
      ENNReal.ofReal (ε U) := by
    intro U
    have := hS U U.2
    rw [hU U] at this
    exact this
  have hd : ∀ U : f, d U < ε U := by
    intro U
    have h := hSU U
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h |>.trans_le
      (by rw [ENNReal.toReal_ofReal (hε U).le])
  obtain ⟨η, hη, hηle⟩ : ∃ η : ℝ, 0 < η ∧ ∀ U : f, 3 * η ≤ ε U - d U := by
    rcases isEmpty_or_nonempty f with hf0 | hf0
    · exact ⟨1, one_pos, fun U => (IsEmpty.false U).elim⟩
    · obtain ⟨U₀, hU₀⟩ := Finite.exists_min (fun U : f => ε U - d U)
      refine ⟨(ε U₀ - d U₀) / 3, by linarith [hd U₀], fun U => ?_⟩
      linarith [hU₀ U]
  obtain ⟨T, hT, hTS⟩ := exists_isWeaklyMixing_near m S A hA hη
  refine ⟨T, ?_, hT⟩
  rintro U hUf
  set V : f := ⟨U, hUf⟩
  change T ∈ (V : Set (Automorphism m))
  rw [hU V]
  calc m ((T.toEquiv '' A V) ∆ ((T₀ V).toEquiv '' A V))
      ≤ m ((T.toEquiv '' A V) ∆ (S.toEquiv '' A V)) +
          m ((S.toEquiv '' A V) ∆ ((T₀ V).toEquiv '' A V)) := measure_symmDiff_le _ _ _
    _ < ENNReal.ofReal (3 * η) + ENNReal.ofReal (d V) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.add_lt_add_of_lt_of_le (by simp) (hTS V) le_rfl
    _ ≤ ENNReal.ofReal (ε V) := by
        rw [← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith [hηle V])

/-- **Halmos's theorem: weak mixing is generic.** Let $X$ be a standard Borel space and $m$ a
probability measure on $X$ for which every singleton has measure $0$. Give the set of
automorphisms of $(X, m)$ the weak topology, the topology generated by the sets of
automorphisms $T$ with $m(T(A) \mathbin{\triangle} T_0(A)) < \varepsilon$, for each automorphism
$T_0$, measurable set $A \subseteq X$ and real number $\varepsilon > 0$. Then there is a dense
$G_\delta$ set of automorphisms all of which are weakly mixing, and every weakly mixing
automorphism of $(X, m)$ is ergodic for $m$.

Source: P.R. Halmos, 'In general a measure-preserving transformation is mixing', Ann. of Math. (2)
45 (1944) 786–792, and *Lectures on Ergodic Theory*, Chelsea, 1956. Related Baire-category
genericity results in ergodic theory: A. Katok and A. Stepin (1967); J.R. Choksi (1965). Listed as
§90 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `halmos_generic_weak_mixing`. -/
public theorem generic_weakly_mixing [StandardBorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m] :
    (∃ G : Set (Automorphism m), IsGδ G ∧ Dense G ∧
      ∀ T ∈ G, IsWeaklyMixing m T) ∧
    (∀ T : Automorphism m, IsWeaklyMixing m T →
      Ergodic (T.toEquiv : X → X) m) :=
  ⟨⟨{T | IsWeaklyMixing m T}, isGδ_setOf_isWeaklyMixing m, dense_setOf_isWeaklyMixing m,
    fun _ hT => hT⟩, fun _ hT => hT.ergodic⟩

end HalmosGenericWeakMixingProblem
end Dynamics

end MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
