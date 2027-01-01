/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FrobeniusTrace
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# A single point detects the trace of the Frobenius action

Choose a primitive root to write the supplied pairing in additive exponent coordinates.
Alternation and nondegeneracy imply that its value on a basis is nonzero. Frobenius
scales this value by the size of the ground field, which computes the determinant. The
two-dimensional characteristic equation now gives the test at any nonzero point.
-/

namespace MathlibExt.NumberTheory
open Module Matrix FiniteField WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine

private lemma singleTest {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (b : Basis (Fin 2) k V) (F : V →ₗ[k] V) (inj : Function.Injective F)
    (e : V →ₗ[k] V →ₗ[k] k) (alt : ∀ v, e v v = 0) (nd : ∀ v, (∀ w, e v w = 0) → v = 0)
    (q : k) (eq : ∀ v w, e (F v) (F w) = q * e v w) :
    let A := LinearMap.toMatrix b b F
    A.det = q ∧ ∀ P : V, P ≠ 0 → ∀ c : k,
      F (F P) - c • F P + q • P = 0 → c = A.trace := by
  intro A
  let w := e (b 0) (b 1)
  have anti : e (b 1) (b 0) = -w := by
    apply eq_neg_of_add_eq_zero_left
    simpa [map_add, alt, w] using alt (b 0 + b 1)
  have decomp (v : V) : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr v).symm
  have wn : w ≠ 0 := fun hz ↦ b.ne_zero 0 (nd _ fun y ↦ by
    rw [decomp y]; simp [map_add,map_smul,alt,show e (b 0) (b 1)=0 from hz])
  have Fcol (j : Fin 2) : F (b j) = A 0 j • b 0 + A 1 j • b 1 := by
    simpa only [A,LinearMap.toMatrix_apply] using decomp (F (b j))
  have det : A.det=q := by
    apply mul_right_cancel₀ wn; rw [← eq, Fcol 0, Fcol 1,Matrix.det_fin_two]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,alt,anti]
    dsimp [w]; ring
  refine ⟨det,?_⟩; intro P hP c h
  have ch : F (F P) - A.trace • F P + q • P = 0 := by
    rw [← det,Matrix.det_fin_two,Matrix.trace_fin_two]; conv_lhs => rw [decomp P]
    simp only [map_add,map_smul,Fcol,smul_add,smul_smul]; module
  have sub : (A.trace-c) • F P = 0 := by rw [sub_smul]; abel_nf at h ch ⊢; grind
  rcases smul_eq_zero.mp sub with z|z
  · exact (sub_eq_zero.mp z).symm
  · exact (hP (inj (z.trans F.map_zero.symm))).elim

/-- **One nonzero geometric torsion point determines the trace of arithmetic Frobenius.**
Let $k$ be a finite field with $q$ elements, $W$ an elliptic curve over $k$, $\ell$ a prime
not dividing $q$, $V$ the $\ell$-torsion of $W$ over an algebraic closure of $k$ (a
$\mathbb Z/\ell$-module) and $F$ the action of the $q$-power Frobenius on $V$. Suppose given a
basis $b$ of $V$ indexed by two elements and a bilinear form $e$ on $V$ with values in
$\mathbb Z/\ell$ that is alternating ($e(v,v)=0$), nondegenerate (if $e(v,w)=0$ for all $w$
then $v=0$) and satisfies $e(Fx,Fy)=q\,e(x,y)$. Then the matrix of $F$ in $b$ has determinant
$q \bmod \ell$, and for any nonzero $P\in V$ and any integer $c$, if
$F^2P-cFP+qP=0$ then $c \bmod \ell$ equals the trace of $F$ on $V$ (`galoisTrace` in the
basis $b$).

The form plays the role of the Weil pairing in exponent coordinates relative to a primitive
root. The trace is the trace on torsion, not a newly proved identification with the
point-count trace, and the statement does not say that $P$ alone, without the test, gives the
integer trace. The hypotheses that $W$ is elliptic and that $\ell \nmid q$ are kept from the
source; the supplied basis, pairing and injectivity of Frobenius suffice for the linear algebra.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 9,
Lemma 9.2 and equation (1), p. 2, <https://math.mit.edu/classes/18.783/2019/LectureNotes9.pdf>.
The determinant deduction from the stated pairing input is supplied here. -/
public theorem schoof_trace_from_one_torsion_point (k : Type*) [Field k] [Fintype k]
    (W : WeierstrassCurve.Affine k) [_hW : W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
    (_hℓ : ¬ ℓ ∣ Fintype.card k)
    [DecidableEq (AlgebraicClosure k)] :
    let V := Submodule.torsionBy ℤ (W⁄(AlgebraicClosure k)).Point ℓ
    let σ := frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
    let F := galoisRepModuleEnd k W ℓ σ
    ∀ (b : Basis (Fin 2) (ZMod ℓ) V) (e : V →ₗ[ZMod ℓ] V →ₗ[ZMod ℓ] ZMod ℓ),
      (∀ v, e v v = 0) → (∀ v, (∀ w, e v w = 0) → v = 0) →
      (∀ x y, e (F x) (F y) = (Fintype.card k : ZMod ℓ)*e x y) →
      (LinearMap.toMatrix b b F).det = (Fintype.card k : ZMod ℓ) ∧
        ∀ P : V, P ≠ 0 → ∀ c : ℤ,
        F (F P) - (c : ZMod ℓ) • F P + (Fintype.card k : ZMod ℓ) • P = 0 →
        (c : ZMod ℓ) = galoisTrace k W ℓ b σ := by
  intro V σ F b e alt nd eq
  have inj : Function.Injective F := fun x y h ↦ by
    have h' := congrArg (fun z : V ↦ σ⁻¹ • z) h
    simpa [F,← mul_smul] using h'
  have T := singleTest b F inj e alt nd _ eq
  exact ⟨T.1,fun P hp c h ↦ T.2 P hp c h⟩

end MathlibExt.NumberTheory
