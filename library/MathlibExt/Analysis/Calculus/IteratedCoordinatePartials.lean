/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.HigherPartials
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Finite lists of coordinate derivatives

A list is read from the inside out, starting at its rightmost entry. Regularity drops by one at
each differentiation; adjacent swaps then give permutation invariance on an open set. For a
function of class $C^{m+1}$ on that set, the derivative at zero along a coordinate line through
a point of the set, after $m$ differentiations, is the partial with that coordinate prepended.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace MetaMathlibExt

variable {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}

/-- **Coordinate derivatives in a prescribed order.** Given a real-valued function $f$ on
$\mathbb R^n$ and a finite list of indices $i_1,\ldots,i_m$, form
$\partial_{i_1}(\partial_{i_2}(\cdots\partial_{i_m}f))$ by differentiating first in the last
listed direction. Each coordinate derivative is the derivative at zero of the translated
coordinate slice and has value zero where that derivative does not exist. The empty list returns
$f$ itself. Indices may be repeated.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Definition
8.6.1 and the preceding description of higher partial derivatives, pp. 59–60. The total
list-indexed definition, including its convention for missing derivatives, is used here. -/
noncomputable def coordinatePartials (f : (Fin n → ℝ) → ℝ) : List (Fin n) → (Fin n → ℝ) → ℝ
  | [] => f
  | i :: l => partialDeriv (coordinatePartials f l) i

private theorem contDiffOn_coordinatePartial {r : ℕ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f U) (i : Fin n) : ContDiffOn ℝ r (partialDeriv f i) U := by
  have hD : ContDiffOn ℝ r (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  apply (hD.clm_apply (contDiffOn_const (c := Pi.single i (1 : ℝ)))).congr
  intro x hx
  exact partialDeriv_eq_fderiv_apply _ _ _ ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp))

/-- **Regularity after a list of coordinate derivatives.** Let $U\subseteq\mathbb R^n$ be open
and suppose a real-valued function $f$ on $\mathbb R^n$ is $C^{r+m}$ on $U$, for nonnegative
integers $r,m$. For every list of $m$ coordinate indices, its successive partial derivative
(rightmost index first) is $C^r$ on $U$. The order-zero derivative is $f$; $C^0$ means continuous.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Definition
8.6.1, p. 60. The source defines finite regularity using existence and continuity of the
coordinate partials. This implication from Fréchet regularity is derived here. -/
theorem contDiffOn_coordinatePartials (hU : IsOpen U) (l : List (Fin n)) (r : ℕ)
    (hf : ContDiffOn ℝ (r + l.length : ℕ) f U) : ContDiffOn ℝ r (coordinatePartials f l) U := by
  induction l generalizing r with
  | nil => simpa [coordinatePartials] using hf
  | cons i l ih =>
    apply contDiffOn_coordinatePartial hU _ i
    apply ih (r + 1)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hf

/-- **Existence of the next coordinate differentiation.** Let a real-valued function $f$ be
$C^{m+1}$ on an open set $U\subseteq\mathbb R^n$. Given a list of $m$ coordinates, let $h$ be
the iterated partial derivative in those coordinates, differentiating the rightmost one first.
For $x\in U$ and any coordinate $i$, the function $t\mapsto h(x+t e_i)$ has a derivative at
zero, equal to the iterated partial derivative with $i$ prepended to the list. Here $e_i$ is the
$i$-th coordinate unit vector.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Definition
8.6.1, p. 60. Existence of the coordinate derivatives under the Fréchet regularity hypothesis
is derived here. -/
theorem hasDerivAt_coordinatePartials_axis (hU : IsOpen U) (l : List (Fin n)) (i : Fin n)
    (hf : ContDiffOn ℝ (l.length + 1 : ℕ) f U) {x : Fin n → ℝ} (hx : x ∈ U) :
    HasDerivAt (fun t : ℝ => coordinatePartials f l (x + t • Pi.single i 1))
      (coordinatePartials f (i :: l) x) 0 := by
  have h := contDiffOn_coordinatePartials hU l 1 (by simpa [Nat.add_comm] using hf)
  have hd := (h.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have haxis : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  rw [coordinatePartials, partialDeriv_eq_fderiv_apply _ _ _ hd]
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq _ haxis (by simp)

private theorem partial_congr_on (hU : IsOpen U) (he : EqOn f g U) (i : Fin n) :
    EqOn (partialDeriv f i) (partialDeriv g i) U := by
  intro x hx
  apply Filter.EventuallyEq.deriv_eq
  have hline : ContinuousAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) 0 := by fun_prop
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • Pi.single i (1 : ℝ) ∈ U :=
    hline.tendsto (by simpa using hU.mem_nhds hx)
  exact hmem.mono fun _ ht => he ht

private theorem two_partials (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (i j : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ U) : partialDeriv (partialDeriv f i) j x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
  have hD := (hf.fderiv_of_isOpen (m := 1) hU (by norm_num)).contDiffAt (hU.mem_nhds hx)
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin n → ℝ)
  have hg := L.hasFDerivAt.comp x (hD.differentiableAt one_ne_zero).hasFDerivAt
  have heq : partialDeriv f i =ᶠ[𝓝 x] L ∘ fderiv ℝ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact partialDeriv_eq_fderiv_apply _ _ _ ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by norm_num))
  have HD := hg.congr_of_eventuallyEq heq
  rw [partialDeriv_eq_fderiv_apply _ _ _ HD.differentiableAt, HD.fderiv]
  rfl

/-- **Permuting coordinate differentiations.** Let $U\subseteq\mathbb R^n$ be open and let $f$
be a real-valued function on $\mathbb R^n$ that is $C^m$ on $U$. Two lists of $m$ coordinate
indices, one a permutation of the other including multiplicities, give equal iterated partial
derivatives at every point of $U$. Differentiation proceeds from the rightmost index to the
leftmost. For $m=0$ both lists give $f$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Proposition
8.6.2, pp. 60–62. The source interchanges two derivatives of a $C^2$ function. The arbitrary
finite permutation statement is derived here by successive adjacent interchanges. -/
theorem coordinatePartials_perm (hU : IsOpen U) {l q : List (Fin n)} (hp : l.Perm q)
    (hf : ContDiffOn ℝ l.length f U) :
    EqOn (coordinatePartials f l) (coordinatePartials f q) U := by
  induction hp with
  | nil => exact fun _ _ => rfl
  | cons i p ih =>
    apply partial_congr_on hU
    apply ih
    exact hf.of_le (by exact_mod_cast Nat.le_succ _)
  | swap i j l =>
    have htail : ContDiffOn ℝ 2 (coordinatePartials f l) U := by
      apply contDiffOn_coordinatePartials hU l 2
      have he : 2 + l.length = (j :: i :: l).length := by simp; omega
      rw [he]; exact hf
    intro x hx
    change partialDeriv (partialDeriv _ i) j x = partialDeriv (partialDeriv _ j) i x
    rw [two_partials hU htail i j hx, two_partials hU htail j i hx]
    exact ((htail.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq _ _
  | trans p₁ p₂ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ (p₁.length_eq ▸ hf))

end MetaMathlibExt
