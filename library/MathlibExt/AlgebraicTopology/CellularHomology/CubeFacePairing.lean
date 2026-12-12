/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.CubeFacePairing
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integral chains from the oriented faces of the paired cube

A slot is fixed at one endpoint or free to vary. First take the alternating cubical
boundary, then project each face with its gluing sign. The volume generator is oriented
oppositely to the ordered coordinate frame; all lower cells use coordinate order.
-/

@[expose] public section

open CategoryTheory Matrix

namespace CubeFacePairing

abbrev Face := Slot × Slot × Slot
abbrev Mask := Bool × Bool × Bool

def isFree (s : Slot) : Bool := s == .free

def mask (q : Face) : Mask := (isFree q.1, isFree q.2.1, isFree q.2.2)

def lower (b : Bool) : Slot := if b then .free else .lo

def representative (u : Mask) : Face := (lower u.1, lower u.2.1, lower u.2.2)

/-- **Signs of the cube face identifications.** Use increasing coordinate order on the
proper faces and the opposite orientation on the volume generator. A face in the upper
last-coordinate plane reverses orientation precisely in the twisted gluing when its middle
coordinate is free. Projecting an oriented face onto a different marked cell has coefficient zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143, for the two face patterns.
The orientation convention and its expression for all coordinate faces are specified here. -/
def projection (t : Bool) (q : Face) (u : Mask) : ℤ :=
  if mask q != u then 0 else if (mask q == (true, true, true)) ||
    (t && (q.2.2 == .hi) && isFree q.2.1) then -1 else 1

def sides {A : Type*} [AddCommGroup A] (p : Face → A) (q : Face) : A :=
  let (x, y, z) := q
  (if isFree x then p (.hi, y, z) - p (.lo, y, z) else 0) +
  (if isFree y then (if isFree x then (-1 : ℤ) else 1) • (p (x, .hi, z) - p (x, .lo, z)) else 0) +
  (if isFree z then (if isFree x != isFree y then (-1 : ℤ) else 1) •
    (p (x, y, .hi) - p (x, y, .lo)) else 0)

/-- **Oriented incidence from the six sides of a cube.** For each free coordinate of a
face take the projected upper side minus the projected lower side, multiplying by minus one
for each earlier free coordinate. Summing the contributions gives the coefficient of a marked
cell in the boundary after gluing. Fixed coordinates make no contribution.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143. The signed face sum is
used here to compute the incidences of the two pairings. -/
def faceBoundary (t : Bool) (q : Face) (u : Mask) : ℤ :=
  sides (fun v => projection t v u) q

def incidence (t : Bool) (v u : Mask) : ℤ :=
  projection t (representative v) v * faceBoundary t (representative v) u

/-- **The boundary descends under the cube face pairings.** The projected boundary of every
oriented face is its projection sign times the boundary of the corresponding marked cell.
In particular no choice of the upper or lower copy of a face is needed for the differential.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143, for the signed boundaries.
Compatibility on every representative is checked here. -/
theorem boundary_descends (t : Bool) (q : Face) (u : Mask) :
    faceBoundary t q u = projection t q (mask q) * incidence t (mask q) u := by
  rcases q with ⟨i, j, k⟩
  cases t <;> cases i <;> cases j <;> cases k <;> decide +revert

abbrev edge : Fin 3 → Mask := ![(true, false, false), (false, true, false), (false, false, true)]
abbrev square : Fin 3 → Mask := ![(false, true, true), (true, false, true), (true, true, false)]
abbrev vertex : Mask := (false, false, false)
abbrev volume : Mask := (true, true, true)

abbrev Triple := Fin 3 → ℤ

abbrev Term : ℕ → ModuleCat ℤ
  | 0 | 3 => ModuleCat.of ℤ ℤ
  | 1 | 2 => ModuleCat.of ℤ Triple
  | _ + 4 => ModuleCat.of ℤ (Fin 0 → ℤ)

noncomputable def boundary (t : Bool) : (n : ℕ) → Term (n + 1) ⟶ Term n
  | 0 => ModuleCat.ofHom <| Fintype.linearCombination ℤ (fun i => incidence t (edge i) vertex)
  | 1 => ModuleCat.ofHom <| Matrix.mulVecLin (fun i j => incidence t (square j) (edge i))
  | 2 => ModuleCat.ofHom <|
      LinearMap.toSpanSingleton ℤ Triple (fun i => incidence t volume (square i))
  | _ + 3 => 0

lemma boundary₁ (t : Bool) (x : Triple) : boundary t 0 x = 0 := by
  cases t <;> change ∑ i, x i • _ = 0 <;> rw [Fin.sum_univ_three] <;>
    change x 0 * 0 + x 1 * 0 + x 2 * 0 = 0 <;> simp

lemma boundary₂ (t : Bool) (x : Triple) : boundary t 1 x =
    ![0, if t then 2 * x 0 else 0, 0] := by
  ext i; cases t <;> fin_cases i <;> change (∑ j, _ * x j) = _ <;> rw [Fin.sum_univ_three] <;>
    norm_num [incidence, projection, faceBoundary, sides, mask, representative, isFree, lower,
      square, edge]

lemma boundary₃ (t : Bool) (x : ℤ) : boundary t 2 x = ![0, 0, if t then 2 * x else 0] := by
  ext i; cases t <;> fin_cases i <;> change x * incidence _ _ _ = _ <;>
    norm_num [incidence, projection, faceBoundary, sides, mask, representative, isFree, lower,
      square, volume]
  ring

/-- **The marked chain complex of the two cube gluings.** There is one generator at the
vertex and at the volume, and three each at the edges and squares. In the untwisted case all
differentials vanish. In the twisted case the volume has boundary twice the square normal to
the last axis, and the square normal to the first axis has boundary twice the middle edge.
The remaining marked squares and edges have zero boundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143. -/
noncomputable abbrev chains (t : Bool) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of Term (boundary t) fun n => by
    match n with
    | 0 => exact ModuleCat.hom_ext (LinearMap.ext fun x => boundary₁ t _)
    | 1 => apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
           change boundary t 1 (boundary t 2 x) = 0
           rw [boundary₃, boundary₂]; cases t <;> ext i <;> fin_cases i <;> rfl
    | 2 => exact Limits.zero_comp
    | _ + 3 => exact Limits.zero_comp

lemma chains_d (t : Bool) (n : ℕ) : (chains t).d (n + 1) n = boundary t n :=
  ChainComplex.of_d ..

end CubeFacePairing
