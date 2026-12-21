/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber

/-!
# Reduced representatives at three negative discriminants

## References

* Evan Dummit, [*Number Theory 2*, lecture 36](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_36_composition_of_quadratic_forms.pdf), Math 4527, Spring 2021, examples on PDF pp. 8–15 and 26.
-/

namespace MetaMathlibExt

/-- **Reduced forms at three negative discriminants.** In the positive-definite Gauss convention,
$D=-40$ has the representatives $(1,0,10),(2,0,5)$; $D=-31$ has $(1,1,8),(2,1,4),(2,-1,4)$;
and $D=-84$ has $(1,0,21),(2,2,11),(3,0,7),(5,4,5)$. Their primitive class numbers are $2,3,4$,
respectively.

Source: Evan Dummit, [*Number Theory 2*, lecture 36](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_36_composition_of_quadratic_forms.pdf), PDF pp. 8–15 and 26. -/
public theorem reducedForms_neg_forty_neg_thirtyOne_neg_eightyFour :
    reducedFormsOfDiscriminant (-40) = {(1, 0, 10), (2, 0, 5)} ∧
    reducedFormsOfDiscriminant (-31) = {(1, 1, 8), (2, 1, 4), (2, -1, 4)} ∧
    reducedFormsOfDiscriminant (-84) = {(1, 0, 21), (2, 2, 11), (3, 0, 7), (5, 4, 5)} ∧
    gaussClassNumber (-40) = 2 ∧ gaussClassNumber (-31) = 3 ∧ gaussClassNumber (-84) = 4 := by
  decide +kernel

end MetaMathlibExt
