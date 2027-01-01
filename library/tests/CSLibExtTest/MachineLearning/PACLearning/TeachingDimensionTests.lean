/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.TeachingDimension

/-!
# Tests for teaching sets and the teaching dimension

* $3$ points, thresholds: the threshold $1$ has teaching number $2$, the threshold $3$ has
  teaching number $1$, and the teaching dimension is $2$.
* $4$ points, singletons and the empty concept: $5$ concepts, teaching dimension $4$, VC
  dimension $1$.
* Any finite class of $5$ concepts on $4$ points: every concept of the class has teaching number
  at most $4$.

The last example assumes a class of $5$ concepts containing the concept; every other hypothesis is
proved.
-/

namespace CSLibExtTest.MachineLearning.PACLearning.TeachingDimension

open Cslib.MachineLearning.TeachingDimension Cslib.MachineLearning.PACLearning

/-- With $3$ points, the threshold $1$ has teaching number $2$. -/
example : teachingNumber ((Finset.range 4).image fun j (x : Fin 3) => decide (j ≤ (x : ℕ)))
    (fun x : Fin 3 => decide (1 ≤ (x : ℕ))) = 2 := by
  have h := (teachingNumber_thresholds (n := 3) (by norm_num)).1 1 (by norm_num)
  simpa using h

/-- With $3$ points, the threshold $3$, which labels every point $0$, has teaching number $1$, and
the teaching dimension of the thresholds is $2$. -/
example : teachingNumber ((Finset.range 4).image fun j (x : Fin 3) => decide (j ≤ (x : ℕ)))
      (fun x : Fin 3 => decide (3 ≤ (x : ℕ))) = 1 ∧
    teachingDimension ((Finset.range 4).image fun j (x : Fin 3) => decide (j ≤ (x : ℕ))) = 2 := by
  obtain ⟨h1, h2⟩ := teachingNumber_thresholds (n := 3) (by norm_num)
  refine ⟨by simpa using h1 3 le_rfl, h2 (by norm_num)⟩

/-- With $4$ points, the class of the singletons and the empty concept has $5$ concepts, teaching
dimension $4$ and VC dimension $1$. -/
example : (insert (fun _ => false) ((Finset.univ : Finset (Fin 4)).image
        fun j (x : Fin 4) => decide (x = j))).card = 5 ∧
    teachingDimension (insert (fun _ => false) ((Finset.univ : Finset (Fin 4)).image
        fun j (x : Fin 4) => decide (x = j))) = 4 ∧
    vcDim (↑(insert (fun _ => false) ((Finset.univ : Finset (Fin 4)).image
        fun j (x : Fin 4) => decide (x = j))) : Set (Fin 4 → Bool)) = 1 := by
  obtain ⟨h1, -, -, h4, h5⟩ := teachingNumber_singletons 4
  exact ⟨h1, h4, h5 (by norm_num)⟩

/-- For a finite class $C$ of $5$ concepts on $4$ points, every concept of $C$ has teaching number
at most $4$. -/
example (C : Finset (Fin 4 → Bool)) (hC : C.card = 5) (c : Fin 4 → Bool) (hc : c ∈ C) :
    teachingNumber C c ≤ 4 := by
  have h := (teachingNumber_le_card_sub_one C).2.1 c hc
  rw [hC] at h
  exact h

end CSLibExtTest.MachineLearning.PACLearning.TeachingDimension
