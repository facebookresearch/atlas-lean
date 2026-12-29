/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import MathlibExt.NumberTheory.CoprimeFractionsClassNumber
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Reduced fractions and class number one

A pair of coprime algebraic integers completes to a determinant-one matrix, and the first column
of such a matrix is a coprime pair. Together with `classNumber_one_iff_coprime_fractions` this
characterizes class number one.

## References

* K. Conrad, *Ideal classes and SL₂*, Theorem 2.1 and the discussion on p. 2,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/SL2classno.pdf>.
-/

namespace NumberField

/-- **Class number one by first columns of $\mathrm{SL}_2$.**
Let $K$ be a number field with ring of integers $O$. Its class number is one if and only
if every $x\in K$ equals $a/c$, where $(a,c)$ is the first column of some matrix in
$\mathrm{SL}_2(O)$ with $c\ne0$.

Source: K. Conrad, *Ideal classes and SL₂*, Theorem 2.1 and surrounding discussion, p. 2,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/SL2classno.pdf>. -/
public theorem classNumber_one_iff_SL2_first_column (K : Type*) [Field K] [NumberField K] :
    classNumber K = 1 ↔ ∀ x : K,
      ∃ M : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K), M 1 0 ≠ 0 ∧ (M 0 0 : K) / M 1 0 = x := by
  rw [classNumber_one_iff_coprime_fractions]; constructor
  · intro H x; obtain ⟨a,b,hb,⟨u,v,h⟩,hx⟩ := H x
    exact ⟨⟨!![a,-v;b,u],by simpa [Matrix.det_fin_two,mul_comm] using h⟩,hb,hx.symm⟩
  · intro H x; obtain ⟨M,hb,hx⟩ := H x
    refine ⟨M 0 0,M 1 0,hb,⟨M 1 1,-M 0 1,?_⟩,hx.symm⟩
    have hd := M.property; rw [Matrix.det_fin_two] at hd
    simpa only [sub_eq_add_neg, neg_mul, mul_comm] using hd

end NumberField
