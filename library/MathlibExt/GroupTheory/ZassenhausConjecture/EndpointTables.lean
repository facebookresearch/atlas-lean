/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.BlockTranslation
public import Mathlib.Data.Fin.VecNotation

/-!
# The two local translation tables

The finite-slope entries are in the ordinary quadratic basis, ordered by slope rather than by
powers of a primitive element. The trivial block uses the zero translation in its varying plane.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

/-- **Seven-plane shifts.** For the trivial and vertical blocks take $(0,0)$ and $(3,6)$.
For slopes $0,\dots,6$ the shifts are respectively $(0,0),(2,1),(2,6),(5,4),(2,5),(6,6),(4,0)$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Proposition 7.11; explicit affine representatives here)][eisele-margolis2018zassenhaus]. -/
def shiftSeven : Option (Option (ZMod 7)) → ZMod 7 × ZMod 7
  | none => 0
  | some none => (3, 6)
  | some (some s) => ![(0, 0), (2, 1), (2, 6), (5, 4), (2, 5), (6, 6), (4, 0)] s

/-- **Nineteen-plane shifts.** In the quadratic basis the trivial and vertical blocks have
shifts $(0,0)$ and $(11,4)$. For finite slopes in increasing order, the pairs are
$(0,0),(2,17),(5,1),(16,2),(14,15),(1,7),(11,11),(10,16),(5,15),(3,11),(2,16),$
$(10,17),(9,7),(11,16),(5,17),(8,16),(16,1),(12,16),(8,0)$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Proposition 7.11; explicit affine representatives here)][eisele-margolis2018zassenhaus]. -/
def shiftNineteen : Option (Option (ZMod 19)) → ZMod 19 × ZMod 19
  | none => 0
  | some none => (11, 4)
  | some (some s) => ![(0, 0), (2, 17), (5, 1), (16, 2), (14, 15), (1, 7), (11, 11), (10, 16),
      (5, 15), (3, 11), (2, 16), (10, 17), (9, 7), (11, 16), (5, 17), (8, 16), (16, 1),
      (12, 16), (8, 0)] s

/-- **First endpoint offsets.** On block $(i,j)$ take the normal-subgroup vector $(s_i,1)$,
where $s_i$ is the seven-plane shift.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Proposition 7.11; block assignment here)][eisele-margolis2018zassenhaus]. -/
def firstOffset (a : PlaneBlockIndex) : Multiplicative CoordinateRing :=
  Multiplicative.ofAdd (⟨(shiftSeven a.1).1, (shiftSeven a.1).2⟩, 1)

/-- **Second endpoint offsets.** On block $(i,j)$ take the normal-subgroup vector $(1,t_j)$,
where $t_j$ is the nineteen-plane shift.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Proposition 7.11; block assignment here)][eisele-margolis2018zassenhaus]. -/
def secondOffset (a : PlaneBlockIndex) : Multiplicative CoordinateRing :=
  Multiplicative.ofAdd (1, ⟨(shiftNineteen a.2).1, (shiftNineteen a.2).2⟩)

/-- **Endpoint periods and actions.** Both explicit rational group-ring elements have
$133$rd power $1$. On every block $E_{ij}$ their actions are multiplication by the corresponding
basis elements of $G$ indexed by $(s_i,1)$ and $(1,t_j)$, respectively.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Proposition 7.11; direct block realization here)][eisele-margolis2018zassenhaus]. -/
theorem endpoint_actions : blockTranslation firstOffset ^ 133 = 1 ∧
    blockTranslation secondOffset ^ 133 = 1 ∧ ∀ i : PlaneBlockIndex,
      groupBlock i * blockTranslation firstOffset =
        groupBlock i * single (SemidirectProduct.inl (firstOffset i)) 1 ∧
      groupBlock i * blockTranslation secondOffset =
        groupBlock i * single (SemidirectProduct.inl (secondOffset i)) 1 :=
  ⟨blockTranslation_pow _, blockTranslation_pow _, fun i ↦
    ⟨groupBlock_mul_translation _ i, groupBlock_mul_translation _ i⟩⟩

end MathlibExt.GroupTheory.ZassenhausConjecture
