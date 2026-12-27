/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AffinePlaneWalkSpectrum
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Line-neighbor walks in characteristic two and odd characteristic

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §4.5, Problem 4.8, pp. 124–125, asks for a plane graph and a base
expander. The explicit vertices, field orders and diagnostic computations below are chosen here.
-/

open Finset MathlibExt.Combinatorics MathlibExt.Combinatorics.AffinePlaneWalk

namespace MathlibExtTest.AffinePlaneWalk

/-- **One loop label, two return paths, and parallel lines over the binary field.** At slope
zero and either intercept, the loop is counted once. From $(0,1)$ there are two length-two
returns, no length-two path to $(0,0)$, and one to $(1,1)$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §4.5, Problem 4.8(1), pp. 124–125, asks for regularity and a
spectral bound. The binary incidences below check the loop and path counting convention. -/
public theorem binary_counts :
    let G := RotationMap.affinePlane (ZMod 2)
    (∀ b, G.adjMatrix (0, b) (0, b) = 1) ∧ G.adjMatrix (1, 0) (1, 0) = 0 ∧
    G.square.adjMatrix (0, 1) (0, 1) = 2 ∧ G.square.adjMatrix (0, 1) (0, 0) = 0 ∧
    G.square.adjMatrix (0, 1) (1, 1) = 1 := by
  intro G
  have h (b : ZMod 2) : b = 0 * 0 - b := (by decide : ∀ b : ZMod 2, b = 0 * 0 - b) b
  constructor
  · intro b; rw [(neighbors ..).1]; split_ifs with hh
    · rfl
    · exact (hh (h b)).elim
  · simp [G, (neighbors ..).1, two_step, ZMod.card]

/-- **A crossing of lines over five elements.** The vertices $(2,1)$ and $(4,2)$ have the
single common neighbor $(3,0)$. Neither source vertex is that common point.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §4.5, Problem 4.8(1), pp. 124–125, gives the defining lines. The
intersection in this example is computed over the five-element field here. -/
public theorem crossing :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let G := RotationMap.affinePlane (ZMod 5)
    let N (v : ZMod 5 × ZMod 5) := univ.image fun i ↦ (G.rot (v, i)).1
    N (2, 1) ∩ N (4, 2) = {(3, 0)} := by
  intro _ G N
  have he : ((2 - 1) / (4 - 2) : ZMod 5) = 3 :=
    (div_eq_iff (by decide)).mpr (by decide)
  refine (common_neighbors (2 : ZMod 5) 1 4 2).trans ?_
  simp [show (2 : ZMod 5) ≠ 4 by decide, he, show (2 * 3 - 1 : ZMod 5) = 0 by decide]

/-- **A concrete field above the base threshold.** With prime field order 4099, seven
zig-zag rounds give a base graph of degree $D=4099^2$, order $D^8$, and gap at least $7/8$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §4.5, Problem 4.8(2), p. 125, asks for existence for large constant
fields. Neither this prime nor this seven-round parameter choice is asserted in the exercise. -/
public theorem odd_prime_base :
    let _ : Fact (Nat.Prime 4099) := ⟨by norm_num⟩
    let F := ZMod 4099
    let D : ℕ := 4099 ^ 2
    Fintype.card (RotationMap.ZigZagFamilyVertex (F × F) 7) = D ^ 8 ∧
    Fintype.card (F × F) = D ∧ (levels F 7).IsNDLambdaGraph (1 / 8) := by
  intro _ F D
  have hq : Fintype.card F = 4099 := ZMod.card 4099
  have h := base_graph F (by rw [hq]; norm_num)
  change _ = (Fintype.card F ^ 2) ^ 8 ∧ _ = Fintype.card F ^ 2 ∧ _ at h
  rwa [hq] at h

end MathlibExtTest.AffinePlaneWalk
