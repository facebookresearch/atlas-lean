/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Card

/-!
# Affine changes of the values of a polynomial over a finite field
-/

public section

namespace Polynomial

/-- **Affine changes of output preserve exact images and minimality.** Let $E$ be a finite
field of order $q = p^n$ with $p$ prime and $n \ge 1$. For $h \in E[X]$ put
$V_h = \{h(x) : x \in E\}$. Let $S \subseteq E$ be nonempty, $f \in E[X]$ have positive
degree and $g = af + b$ for $a,b \in E$ with $a \ne 0$. Then $V_g = \{as+b : s \in S\}$
and $|V_g| = \lceil q/\deg g \rceil$ if and only if $V_f = S$ and
$|V_f| = \lceil q/\deg f \rceil$. Degrees refer to the polynomials themselves.
The nonempty set and positive degree conditions follow the definition of minimal value set
polynomials. The set operations and natural-number expressions used here are total.

Source: [H. Borges and L. Reis, *Minimal value set polynomials*, arXiv:2508.07113v1
(p. 1, Definition 2.1 and the identity after Remark 2.3 on p. 3, and the proof of
Lemma 4.2(ii) on p. 9)][borgesReis2025minimalV1]. The identity gives the general case;
Lemma 4.2(ii) uses it for power images. Journal edition: [H. Borges and L. Reis,
*Minimal value set polynomials*, Advances in Mathematics 482, Part B (2025),
article 110627][borgesReis2025minimal] (not read; unverified). -/
lemma affine_minimalValueSet_iff {E : Type*} [Field E] [Finite E]
    {S : Set E} (_hS : S.Nonempty) {f : E[X]} (_hf : 0 < f.natDegree)
    {a : E} (ha : a ≠ 0) (b : E) :
    let g := C a * f + C b
    let V := fun h : E[X] => Set.range fun x => h.eval x
    (V g = (fun s => a * s + b) '' S ∧ (V g).ncard = Nat.card E ⌈/⌉ g.natDegree) ↔
      V f = S ∧ (V f).ncard = Nat.card E ⌈/⌉ f.natDegree := by
  intro g V
  have hinj : Function.Injective (fun s => a * s + b) :=
    fun _ _ h => mul_left_cancel₀ ha (add_right_cancel h)
  have himage : V g = (fun s => a * s + b) '' V f := by
    simp only [V, g, eval_add, eval_mul, eval_C]
    exact Set.range_comp' (fun s => a * s + b) (fun x => f.eval x)
  have hdeg : g.natDegree = f.natDegree := by simp only [g, natDegree_add_C, natDegree_C_mul ha]
  have hcard : ((fun s => a * s + b) '' V f).ncard = (V f).ncard :=
    (Set.ncard_image_iff (V f).toFinite).mpr hinj.injOn
  rw [himage, hinj.image_injective.eq_iff, hcard, hdeg]

end Polynomial
