/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OrdinalTail.Comparison
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

/-!
# The classical compactification of the countable ordinals
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

private lemma section_equiv (X : Type*) [TopologicalSpace X] :
    ∃ e : StoneCech X ≃ₜ StoneCech (X × Unit),
      ∀ x, e (stoneCechUnit x) = stoneCechUnit (x, ()) := by
  let A := fun x : X => stoneCechUnit (x, ())
  have a : Continuous A := continuous_stoneCechUnit.comp (continuous_id.prodMk continuous_const)
  let B := fun p : X × Unit => stoneCechUnit p.1
  have b : Continuous B := continuous_stoneCechUnit.comp continuous_fst
  let u := stoneCechExtend a; let v := stoneCechExtend b
  have uv : v ∘ u = id := stoneCech_hom_ext ((continuous_stoneCechExtend b).comp
    (continuous_stoneCechExtend a)) continuous_id (by funext x; simp [u, v, A, B, comp_def])
  have vu : u ∘ v = id := stoneCech_hom_ext ((continuous_stoneCechExtend a).comp
    (continuous_stoneCechExtend b)) continuous_id (by funext x; simp [u, v, A, B, comp_def])
  exact ⟨⟨⟨u, v, congrFun uv, congrFun vu⟩, continuous_stoneCechExtend a,
    continuous_stoneCechExtend b⟩,
    stoneCechExtend_stoneCechUnit a⟩

/-- **The first uncountable ordinal caps the Stone–Čech compactification of its open segment.**
The compactification of $[0, \omega_1)$ is homeomorphic to $[0, \omega_1]$ by a map sending
the mark of each countable ordinal to that same ordinal in the closed interval.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The countable-ordinal compactification is classical, not asserted in that passage. -/
theorem first_uncountable : ∃ e : StoneCech (Iio (ω₁ : Ordinal.{u})) ≃ₜ Iic (ω₁ : Ordinal.{u}),
    ∀ x, e (stoneCechUnit x) = inc x := by
  obtain ⟨d, rd⟩ := section_equiv (Iio (ω₁ : Ordinal.{u}))
  obtain ⟨e, re, _⟩ := marked_cap (ω₁ : Ordinal.{u}) Unit (by simp)
  refine ⟨(d.trans e).trans (Homeomorph.prodPUnit _), ?_⟩
  intro x; change (e (d (stoneCechUnit x))).1 = inc x; rw [rd, re]

end Topology.OrdinalTail
