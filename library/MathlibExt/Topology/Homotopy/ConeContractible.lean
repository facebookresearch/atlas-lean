/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.ConeSuspension
public import Mathlib.Topology.Homotopy.Contractible
import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# Contraction of the cone with height zero collapsed

In the quotient of $X\times I$ used by `MetaMathlibExt.TopologicalCone`, every height-zero
representative gives the same vertex. Shrinking the height gives a homotopy fixed at that vertex.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0, p. 9
  (the quotient convention), §2.1, p. 125 (contractibility of that quotient cone in the
  construction for arbitrary pairs), and §4.1, Example 4.4, p. 345 (path-connected base).
  Page numbers here are those of that edition.
-/

@[expose] public section

open ContinuousMap Topology
open scoped unitInterval

namespace MetaMathlibExt.TopologicalCone

variable {X : Type*} [TopologicalSpace X]

-- The quotient projection; use an explicit setoid because several quotients of X × I occur.
private abbrev proj (X : Type*) : X × I → TopologicalCone X := Quotient.mk (topologicalConeSetoid X)

/-- **Radial contraction of the cone.** Choose $a\in X$ and let $v=[(a,0)]$ in the cone
$CX=(X\times[0,1])/(X\times\{0\})$. The homotopy from the identity of $CX$ to the constant
map at $v$ fixes $v$ throughout. At time $t$ it sends $[(x,s)]$ to $[(x,(1-t)s)]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 9, for the quotient and its line segments to the vertex. -/
def contractingHomotopy (a : X) : (ContinuousMap.id (TopologicalCone X)).HomotopyRel
    (const _ (Quotient.mk (topologicalConeSetoid X) (a, 0)))
    {Quotient.mk (topologicalConeSetoid X) (a, 0)} where
  toFun p := Quotient.lift (fun z : X × I ↦ Quotient.mk (topologicalConeSetoid X)
    (z.1, σ p.1 * z.2)) (by
      rintro ⟨x, s⟩ ⟨y, r⟩ (h | ⟨hs, hr⟩)
      · cases h; rfl
      · apply Quotient.sound; right
        exact ⟨by change (σ p.1 : ℝ) * (s : ℝ) = 0; rw [hs, mul_zero],
          by change (σ p.1 : ℝ) * (r : ℝ) = 0; rw [hr, mul_zero]⟩) p.2
  continuous_toFun := by
    have hq : IsQuotientMap (proj X) := isQuotientMap_quotient_mk'
    apply (hq.prodMap_right (K := I)).continuous_iff.mpr
    change Continuous (fun p : I × (X × I) ↦ proj X (p.2.1, σ p.1 * p.2.2))
    apply hq.continuous.comp
    apply continuous_snd.fst.prodMk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd.snd)
  map_zero_left := by
    rintro ⟨x, s⟩
    change proj X (x, σ 0 * s) = proj X (x, s)
    simp
  map_one_left := by
    rintro ⟨x, s⟩
    change proj X (x, σ 1 * s) = proj X (a, 0)
    simp only [unitInterval.symm_one, zero_mul]
    exact Quotient.sound (Or.inr ⟨rfl, rfl⟩)
  prop' := by
    rintro t z hz
    obtain rfl : z = proj X (a, 0) := hz
    change proj X (a, σ t * 0) = proj X (a, 0)
    rw [mul_zero]

@[simp] theorem contractingHomotopy_mk (a x : X) (s t : I) :
    contractingHomotopy a (t, Quotient.mk (topologicalConeSetoid X) (x, s)) =
      Quotient.mk (topologicalConeSetoid X) (x, σ t * s) := rfl

/-- **The cone on a nonempty space is contractible.** For any nonempty topological space $X$,
the quotient of $X\times[0,1]$ that identifies all points at height zero is contractible.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 9 (cone convention), and §2.1, p. 125 (contractibility of the
cone in the mapping-cone construction for arbitrary pairs). -/
theorem contractibleSpace (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ContractibleSpace (TopologicalCone X) := by
  obtain ⟨a⟩ := ‹Nonempty X›
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨(contractingHomotopy a).toHomotopy⟩⟩

end MetaMathlibExt.TopologicalCone
