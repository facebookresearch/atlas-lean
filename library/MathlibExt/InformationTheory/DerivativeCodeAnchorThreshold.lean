/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Reduced
import Mathlib.Tactic

/-!
# Anchoring a polynomial derivative in prime characteristic

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; §2.1, Lemma 2.4, p. 14. Vadhan
describes polynomial evaluation codes and uses a root bound. The derivative report and exact
anchor criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DerivativeCodeAnchorThreshold
open Finset Polynomial
variable {F : Type*} [Field F]

/-- **Derivative report with value anchors.** For a polynomial message send its
whole formal derivative and its ordinary evaluations on the selected sites. This is a
noiseless identifiability question; the derivative is not itself given as noisy samples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; §2.1, Lemma 2.4, p. 14. Vadhan
describes evaluation codes for polynomial messages. The derivative-plus-anchor observation model
is defined here. -/
noncomputable def report (A : Finset F) (f : F[X]) := (f.derivative, fun x : A ↦ f.eval x.val)

/-- **Sharp value-anchor threshold in prime characteristic.** Over a field of
prime characteristic $p$, polynomial messages of degree at most $d$ are uniquely
determined by their derivative and evaluations at $s$ distinct anchors exactly when
$d<ps$. When this fails there is a nonzero invisible message of degree exactly $ps$.
This includes an empty anchor set and the constant ambiguity it leaves. No perfection
or finiteness assumption on the field is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; §2.1, Lemma 2.4, p. 14. Vadhan uses
polynomial evaluations and bounds roots of nonzero messages. The formal-derivative ambiguity and
the sharp anchor threshold are proved here. -/
theorem threshold (p : ℕ) [Fact p.Prime] [CharP F p] (A : Finset F) (d : ℕ) :
    (Set.InjOn (report A) {f : F[X] | f.natDegree≤d} ↔ d<p*A.card) ∧
      ∃ w : F[X],w≠0 ∧ w.natDegree=p*A.card ∧ report A w=report A 0 := by
  classical
  have prime := Fact.out (p := p.Prime)
  let q : F[X] := ∏ x ∈ A,(X-C x)
  have monic : q.Monic := monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)
  have deg : q.natDegree=A.card := by
    dsimp [q]; rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]; simp
  have wz : q^p≠0 := pow_ne_zero _ monic.ne_zero
  have wd : (q^p).natDegree=p*A.card := by rw [natDegree_pow,deg]
  have wr : report A (q^p)=report A 0 := by
    apply Prod.ext
    · change derivative (q^p)=derivative (0:F[X]); rw [derivative_pow,derivative_zero]; simp
    · funext x; change (q^p).eval x.val=(0:F[X]).eval x.val
      rw [eval_pow,eval_zero]; have root : q.eval x.val=0 := by
        dsimp [q]; rw [eval_prod]; exact prod_eq_zero x.property (by simp)
      simp [root,zero_pow prime.ne_zero]
  refine ⟨⟨?_,?_⟩,⟨q^p,wz,wd,wr⟩⟩
  · intro inj; by_contra! room
    exact wz (inj (show (q^p).natDegree≤d from wd.trans_le room) (by simp) wr)
  · intro room f hf g hg same; let h := f-g
    have zero : h.derivative=0 := by
      change derivative (f-g)=0; rw [derivative_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst same)
    let v := contract p h
    have form : expand F p v=h := expand_contract p zero prime.ne_zero
    by_contra ne; have hn : h≠0 := sub_ne_zero.mpr ne
    have vn : v≠0 := fun e ↦ hn (by rw [← form,e,map_zero])
    let B := A.image (fun x ↦ x^p)
    have bc : B.card=A.card := card_image_of_injective _ (frobenius_inj F p)
    have roots : B.val ⊆ v.roots := by
      intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; apply (mem_roots vn).mpr
      have atx := congrFun (congrArg Prod.snd same) ⟨x,hx⟩
      have hx0 : h.eval x=0 := by dsimp [h]; rw [eval_sub]; exact sub_eq_zero.mpr atx
      change v.eval (x^p)=0; rw [← hx0,← form]; change _=(v.comp (X^p)).eval x; rw [eval_comp]; simp
    have limit := card_le_degree_of_subset_roots roots; rw [bc] at limit
    have bound : h.natDegree≤d := (natDegree_sub_le f g).trans (max_le hf hg)
    rw [← form,natDegree_expand] at bound
    exact (not_lt_of_ge ((Nat.mul_le_mul_right p limit).trans bound))
      (by simpa [Nat.mul_comm] using room)

end MathlibExt.InformationTheory.DerivativeCodeAnchorThreshold
