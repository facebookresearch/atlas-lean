/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic

/-!
# The finite torsion levels of the multiplicative Lubin–Tate law

## References

* J. S. Milne, *Class Field Theory*, v4.03, I, Examples 2.13 and 3.2.
-/

namespace Padic

/-- **Torsion of the multiplicative Lubin–Tate law is translated cyclotomic torsion.**
For $f(T)=(1+T)^p-1$ in an algebraic closure of $\mathbb Q_p$, the roots of the $n$-fold
iterate form a cyclic group of order $p^n$ under $x+y+xy$. Translation $x\mapsto1+x$
identifies them with the $p^n$th roots of unity; applying $f$ corresponds to the $p$th power.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, I, Example 2.13, p. 33, and Example 3.2, p. 37, identify the law and its finite torsion levels. -/
public theorem multiplicative_lubin_tate_torsion_translation (p n : ℕ) [Fact p.Prime] :
    let L := AlgebraicClosure ℚ_[p]
    let f := fun x : L => (1+x)^p-1
    let T := fun k : ℕ => {x : L // f^[k] x=0}
    ∃ e : T n ≃ rootsOfUnity (p^n) L,
        (∀ x : T n, ((e x).val : L) = 1+x.val) ∧
        (∀ x y : T n, (e.symm (e x * e y)).val = x.val+y.val+x.val*y.val) ∧
        (∃ x : T n, orderOf (e x) = p^n) ∧ Nat.card (T n)=p^n ∧
        ∀ x : T (n+1), ∃ y : T n, y.val=f x.val ∧ ((e y).val:L)=(1+x.val)^p := by
  classical
  intro L f T
  have it (k : ℕ) (x : L) : f^[k] x=(1+x)^(p^k)-1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih]; dsimp [f]; rw [pow_succ,pow_mul]; ring_nf
  have eqn (x : T n) : (1+x.val)^(p^n)=1 := sub_eq_zero.mp ((it n x.val).symm.trans x.2)
  let tr : T n ≃ rootsOfUnity (p^n) L := {
    toFun := fun x => rootsOfUnity.mkOfPowEq _ (eqn x)
    invFun := fun z => ⟨(z.val:L)-1,by rw [it]; simpa using sub_eq_zero.mpr (show
      (z.val:L)^(p^n)=1 from congrArg Units.val z.2)⟩
    left_inv := fun x => Subtype.ext (by change 1+x.val-1=x.val; ring)
    right_inv := fun z => Subtype.ext (Units.ext (by change 1+((z.val:L)-1)=_; ring)) }
  have hval (x : T n) : ((tr x).val:L)=1+x.val := rfl
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p^n)
  refine ⟨tr,hval,?_,?_,(Nat.card_congr tr).trans hζ.card_rootsOfUnity,?_⟩
  · intro x y; change (1+x.val)*(1+y.val)-1=x.val+y.val+x.val*y.val; ring
  · obtain ⟨z,hz⟩ := (rootsOfUnity.isCyclic L (p^n)).exists_ofOrder_eq_natCard
    exact ⟨tr.symm z,by rw [tr.apply_symm_apply,hz,hζ.card_rootsOfUnity]⟩
  · intro x; have H : f^[n] (f x.val)=0 := by rw [←Function.iterate_succ_apply]; exact x.2
    refine ⟨⟨_,H⟩,rfl,?_⟩; rw [hval]; dsimp [f]; ring

end Padic
