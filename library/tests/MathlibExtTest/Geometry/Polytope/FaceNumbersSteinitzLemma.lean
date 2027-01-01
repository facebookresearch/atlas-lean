/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Polytope.FaceNumbersSteinitzLemma

/-!
# Tests for Steinitz's lemma

The tests exercise realization with equal and unequal numbers of vertices and facets.
They also rule out triples that violate Euler's equation or either face-number inequality.
-/

open MathlibExt.Geometry.Polytope MathlibExt.Geometry.Polytope.FaceNumbersWanted

namespace MathlibExtTest.Geometry.Polytope.FaceNumbersSteinitzLemma

example :
    ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
      (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
        faceNumber s 0 = 8 ∧ faceNumber s 1 = 13 ∧ faceNumber s 2 = 7 :=
  (steinitz_lemma 8 13 7).2 (by norm_num)

example :
    ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
      (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
        faceNumber s 0 = 7 ∧ faceNumber s 1 = 13 ∧ faceNumber s 2 = 8 :=
  (steinitz_lemma 7 13 8).2 (by norm_num)

example :
    ∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
      (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
        faceNumber s 0 = 7 ∧ faceNumber s 1 = 12 ∧ faceNumber s 2 = 7 :=
  (steinitz_lemma 7 12 7).2 (by norm_num)

example (s : Finset (EuclideanSpace ℝ (Fin 3)))
    (hs : (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty)
    (hv : faceNumber s 0 = 7) (hf : faceNumber s 2 = 7) :
    faceNumber s 1 ≠ 13 := by
  intro he
  have h := (steinitz_lemma 7 13 7).1 ⟨s, hs, hv, he, hf⟩
  norm_num at h

example (s : Finset (EuclideanSpace ℝ (Fin 3)))
    (hs : (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty)
    (hv : faceNumber s 0 = 5) (he : faceNumber s 1 = 10) :
    faceNumber s 2 ≠ 7 := by
  intro hf
  have h := (steinitz_lemma 5 10 7).1 ⟨s, hs, hv, he, hf⟩
  norm_num at h

example (s : Finset (EuclideanSpace ℝ (Fin 3)))
    (hs : (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty)
    (he : faceNumber s 1 = 10) (hf : faceNumber s 2 = 5) :
    faceNumber s 0 ≠ 7 := by
  intro hv
  have h := (steinitz_lemma 7 10 5).1 ⟨s, hs, hv, he, hf⟩
  norm_num at h

end MathlibExtTest.Geometry.Polytope.FaceNumbersSteinitzLemma
