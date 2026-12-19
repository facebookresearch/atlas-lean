/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierTransversalComposition
public import MathlibExt.GroupTheory.SchreierTransversalEquiv
public import Mathlib.Data.ZMod.Basic

/-!
# **A two-step Schreier decomposition in the cyclic group of order four**

Write \(G=\mathbf Z/4\mathbf Z\) multiplicatively, \(u=1\pmod4\), and
\(s=2\pmod4\). The subgroup \(H=\{1,s\}\) has the right transversal
\(T=\{1,u\}\). The full transversal of \(1\le H\), followed by \(T\),
gives the product representatives of the genuine tower \(1\le H\le G\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace SchreierOrderFour

abbrev G := Multiplicative (ZMod 4)
def u : G := Multiplicative.ofAdd (1 : ZMod 4)
def s : G := Multiplicative.ofAdd (2 : ZMod 4)

/-- **The subgroup of order two.** In \(G=\mathbf Z/4\mathbf Z\),
\(H=\{1,s\}\) with \(s^2=1\).

Source: derived here.
-/
def H : Subgroup G where
  carrier := {g | g = 1 ∨ g = s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl <;> decide

instance : DecidablePred (· ∈ H) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = s))

/-- **The two coset representatives.** The set \(T=\{1,u\}\) is a right
transversal for \(H\le G\).

Source: derived here.
-/
def T : H.RightTransversal := by
  refine ⟨{g | g = 1 ∨ g = u}, ?_⟩
  change Function.Bijective
    (fun p : H × {g : G // g = 1 ∨ g = u} => (p.1 : G) * (p.2 : G))
  decide

def tOne : (T : Set G) := ⟨1, Or.inl rfl⟩
def tU : (T : Set G) := ⟨u, Or.inr rfl⟩
def hS : H := ⟨s, Or.inr rfl⟩

/-- **The first Schreier step.** Multiplying the identity representative by
\(u\) gives factor \(1\) and representative \(u\).

Source: derived here.
-/
theorem first_step : (T.schreierFactor tOne u, T.schreierRep tOne u) = (1, tU) := by
  apply T.2.1
  change (T.schreierFactor tOne u : G) * (T.schreierRep tOne u : G) = (1 : G) * u
  rw [T.schreierFactor_mul_schreierRep]
  rfl

/-- **The second Schreier step.** The product \(u^2=s\) gives factor \(s\)
and the identity representative.

Source: derived here.
-/
theorem second_step : (T.schreierFactor tU u, T.schreierRep tU u) = (hS, tOne) := by
  apply T.2.1
  change (T.schreierFactor tU u : G) * (T.schreierRep tU u : G) = s * 1
  rw [T.schreierFactor_mul_schreierRep]
  decide

/-- **The lower transversal in the subgroup tower.** The whole group \(H\)
is a right transversal for its identity subgroup.

Source: derived here.
-/
def S : (⊥ : Subgroup H).RightTransversal := by
  refine ⟨Set.univ, ?_⟩
  simpa only [Subgroup.coe_bot] using
    (Subgroup.isComplement_singleton_univ (g := (1 : H)))

/-- **A nonidentity product representative.** The product coordinates
\((s,u)\) for \(1\le H\le G\) represent \(3\pmod4\).

Source: derived here.
-/
theorem product_at_three :
    Subgroup.RightTransversal.productRep S T (⟨hS, Set.mem_univ _⟩, tU) =
      Multiplicative.ofAdd (3 : ZMod 4) := by
  decide

/-- **The product-transversal reader.** The canonical product-transversal
equivalence sends the same pair \((s,u)\) to the element \(3\pmod4\).

Source: derived here.
-/
theorem product_equiv_at_three :
    ((Subgroup.RightTransversal.productRepEquiv S T
      (⟨hS, Set.mem_univ _⟩, tU) :
        (Subgroup.RightTransversal.productSet S T : Set G)) : G) =
      Multiplicative.ofAdd (3 : ZMod 4) := by
  rw [Subgroup.RightTransversal.productRepEquiv_coe_apply]
  exact product_at_three

/-- **Transport by inversion is nontrivial.** The canonical transported
representative of \(u\) under inversion is \(3\pmod4\), rather than \(u\).

Source: derived here.
-/
theorem inverted_representative :
    ((Subgroup.RightTransversal.mapMulEquivRepEquiv (MulEquiv.inv G) T tU :
      (Subgroup.RightTransversal.mapMulEquiv (MulEquiv.inv G) T : Set G)) : G) =
        Multiplicative.ofAdd (3 : ZMod 4) := by
  rw [Subgroup.RightTransversal.mapMulEquivRepEquiv_coe_apply]
  decide

end SchreierOrderFour
