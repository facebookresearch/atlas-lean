/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real

private lemma chi_sign (a : ZMod 2) : (if a = 0 then (1:ℝ) else -1)^2 = 1 := by split <;> norm_num
private def char (a : ZMod 2) : ℝ := if a = 0 then 1 else -1
private lemma char_add (a b : ZMod 2) : char (a+b) = char a * char b := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
    simp only [show (1:ZMod 2)+1=0 by decide,char,ite_true,one_ne_zero,ite_false] <;> norm_num

/-- **Bent sign oracles remain flat under affine products.** Let $f,g$ be sign tables on
finite binary vector spaces $V,W$. Assume their squared correlations with every linear
parity are respectively $1/|V|$ and $1/|W|$, using uniform inputs. Multiply their outputs
on the two blocks, precompose with an arbitrary invertible affine transformation of the
joint input, then multiply by any signed linear parity. The new table has exactly the same
squared correlation, $1/(|V||W|)$, with every parity of the joint input. A linear parity
maps a binary linear functional's output bit $t$ to the sign $(-1)^t$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Propositions 6.27–6.28, p. 152, state bentness preservation by block
product, signed-character multiplication and invertible linear changes of variables on binary
cubes. The combined affine-space formulation is proved here. -/
theorem bent_table_affine_products {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype V] [Fintype W]
    (f : V → ℝ) (g : W → ℝ)
    (hf : ∀ l : V →ₗ[ZMod 2] ZMod 2, (𝔼 x, f x * (if l x = 0 then 1 else -1))^2 = 1/Fintype.card V)
    (hg : ∀ l : W →ₗ[ZMod 2] ZMod 2, (𝔼 x, g x * (if l x = 0 then 1 else -1))^2 = 1/Fintype.card W)
    (e : (V × W) ≃ₗ[ZMod 2] (V × W)) (z : V × W) (s : ZMod 2)
    (twist l : (V × W) →ₗ[ZMod 2] ZMod 2) :
    (𝔼 x : V × W, f (e x+z).1 * g (e x+z).2 * (if s+twist x = 0 then 1 else -1) *
        (if l x = 0 then 1 else -1))^2 = 1/(Fintype.card V * Fintype.card W : ℝ) := by
  classical
  let h := (twist+l).comp e.symm.toLinearMap
  let t := e.toEquiv.trans (Equiv.addRight z)
  have decompose (x : V × W) : h x = h (x.1,0) + h (0,x.2) := by rw [← map_add]; simp
  have atom (x : V × W) : char (s+twist x) * char (l x) =
      char (s-h z) * (char (h ((t x).1,0))*char (h (0,(t x).2))) := by
    simp only [← char_add]; congr 1
    rw [← decompose]; change _ = s - h z + h (e x + z)
    rw [map_add]; dsimp [h]; simp; abel
  let l₁ := h.comp (LinearMap.inl (ZMod 2) V W); let l₂ := h.comp (LinearMap.inr (ZMod 2) V W)
  let a x := f x * char (l₁ x); let b y := g y * char (l₂ y)
  have term (x : V × W) : f (e x+z).1*g (e x+z).2*char (s+twist x)*char (l x) =
      char (s-h z)*(a (t x).1*b (t x).2) := by
    rw [mul_assoc _ (char _) (char _),atom]; change _ = char _ *
      (f (e x+z).1*char _*(g (e x+z).2*char _)); dsimp [t,l₁,l₂]; ring
  change (𝔼 x, f (e x+z).1*g (e x+z).2*char (s+twist x)*char (l x))^2 = _
  simp_rw [term]; rw [← mul_expect,Fintype.expect_equiv t _ (fun x => a x.1*b x.2) (fun _ => rfl),
    ← univ_product_univ,expect_product]; simp only [← mul_expect, ← expect_mul,mul_pow]
  rw [show (char (s-h z))^2 = 1 from chi_sign _,show (𝔼 x,a x)^2 = _ from hf l₁,
    show (𝔼 x,b x)^2 = _ from hg l₂]; ring

/-- **Accuracy of affine predictions after bent-table composition.** On a finite binary
vector space, a sign oracle whose squared correlation with every linear parity is $1/N$,
with $N$ denoting the domain cardinality, gives every affine parity predictor an accuracy $p$
satisfying $(2p-1)^2=1/N$. This applies in particular to the joint oracle obtained from
two bent tables by an affine change of variables and a signed parity multiplier.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Propositions 6.27–6.28, p. 152, preserve bentness under the indicated
operations. The exact equation relating the quality of each affine prediction to the domain
size after composition is proved here. -/
theorem bent_parity_prediction_accuracy {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (f : V → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (flat : ∀ l : V →ₗ[ZMod 2] ZMod 2,
      (𝔼 x, f x * (if l x = 0 then 1 else -1)) ^ 2 = 1 / Fintype.card V)
    (l : V →ₗ[ZMod 2] ZMod 2) (s : ZMod 2) :
    let p := 𝔼 x, if f x = (if s + l x = 0 then 1 else -1) then (1:ℝ) else 0
    (2*p-1)^2 = 1 / Fintype.card V := by
  classical
  intro p
  have e x : 2*(if f x = char (s+l x) then (1:ℝ) else 0)-1 =
      char s * (f x * char (l x)) := by
    rw [char_add]
    have vals (t : ZMod 2) : char t = 1 ∨ char t = -1 := by dsimp [char]; split <;> simp
    rcases sign x with a|a <;> rcases vals s with b|b <;> rcases vals (l x) with c|c <;>
      norm_num [a,b,c]
  have ex : (2*p-1) = char s * (𝔼 x, f x * char (l x)) := by
    have avg : (𝔼 x, (2*(if f x = char (s+l x) then (1:ℝ) else 0)-1)) =
        𝔼 x, char s*(f x*char (l x)) := expect_congr rfl fun x _ => e x
    simp only [expect_sub_distrib, ← mul_expect,Fintype.expect_const] at avg
    exact avg
  rw [ex,mul_pow,show char s^2 = 1 from chi_sign _,one_mul]; exact flat l

end BooleanCube
