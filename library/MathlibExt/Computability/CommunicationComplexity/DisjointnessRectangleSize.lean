/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Disjointness

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

/-- **Size of a disjointness rectangle.** Let $A$ and $B$ be families of subsets of an $n$-element
universe, represented by characteristic vectors. If every member of $A$ is disjoint from every
member of $B$, then the rectangle $A\times B$ has at most $2^n$ points. This includes empty
families.

Source: A. Rao and A. Yehudayoff, *Communication Complexity*, author draft of 2016-02-22,
<https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf>, Chapter 1, Claim 1.15, p. 22 (not read; unverified); the case $n = 0$ is derived here. See also T. Roughgarden,
[*Communication Complexity (for Algorithm Designers)*](https://arxiv.org/abs/1509.06257v1),
September 2015, §5.4.5, pp. 83–84. -/
theorem card_disjointness_rectangle_le {n : ℕ} (A B : Finset (Fin n → Bool))
    (h : ∀ x ∈ A, ∀ y ∈ B, disjFn n x y = false) : A.card * B.card ≤ 2 ^ n := by
  classical
  let join (p : A × B) (i : Fin n) := p.1.val i || p.2.val i
  have no (x : A) (y : B) (i : Fin n) : ¬(x.val i = true ∧ y.val i = true) := by
    exact fun hi => of_decide_eq_false (h x x.property y y.property) ⟨i, hi⟩
  have inj : Function.Injective join := by
    rintro ⟨x, y⟩ ⟨u, v⟩ he
    have same (i : Fin n) : x.val i = u.val i ∧ y.val i = v.val i := by
      have e := congrFun he i
      have huv := no u y i
      have hxy := no x v i
      change (x.val i || y.val i) = (u.val i || v.val i) at e
      cases hx : x.val i <;> cases hy : y.val i <;> cases hu : u.val i <;> cases hv : v.val i <;>
        simp_all
    exact Prod.ext (Subtype.ext (funext fun i => (same i).1))
      (Subtype.ext (funext fun i => (same i).2))
  simpa using Fintype.card_le_of_injective join inj

end MathlibExt.Computability.CommunicationComplexity
