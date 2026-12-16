/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

namespace MathlibExt.GroupTheory.CoxeterCanonicalFormWanted

/-- **The canonical form and simple reflections of a Coxeter matrix.** For a Coxeter matrix
$M = (m_{st})_{s, t \in S}$, where the entry $m_{st} = 0$ encodes the omitted pair relation
$m_{st} = \infty$, the canonical form is the symmetric bilinear form $B$ on a real vector space
$V$ with basis $(b_s)_{s \in S}$, determined by $B(b_s, b_t) = -1$ when $m_{st} = 0$ and
$B(b_s, b_t) = -\cos(\pi / m_{st})$ otherwise. The associated simple reflection at $s$ is the
linear automorphism sending $v$ to $v - 2B(v, b_s)\,b_s$.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 2, construction in the proof of
Theorem 2.16, p. 40; see also Chapter 1, Example 1.8, p. 10, for bilinear forms,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public def_wanted canonicalForm {S : Type*} (M : CoxeterMatrix S)
    (V : Type*) [AddCommGroup V] [Module ℝ V] (b : Module.Basis S ℝ V) :
    {p : LinearMap.BilinForm ℝ V × (S → V ≃ₗ[ℝ] V) //
      p.1.IsSymm ∧
      (∀ s t, p.1 (b s) (b t) =
        if M s t = 0 then -1 else -Real.cos (Real.pi / (M s t : ℝ))) ∧
      ∀ s v, p.2 s v = v - (2 * p.1 v (b s)) • b s}

end MathlibExt.GroupTheory.CoxeterCanonicalFormWanted
