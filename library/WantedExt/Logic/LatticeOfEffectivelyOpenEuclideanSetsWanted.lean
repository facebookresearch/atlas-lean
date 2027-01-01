/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.SpecialSets
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Logic.LatticeOfEffectivelyOpenEuclideanSetsWanted

/-- **The lattice of effectively open Euclidean sets.** The dimension is restricted to
$n \ge 1$. Fix a bijection from $\mathbb N$ to $\mathbb Q^n \times \mathbb Q$ for which
each center coordinate and the radius are computable in reduced numerator–denominator form.
If $i$ codes $(c,r)$, let $\beta_n(i)=\{x\in\mathbb R^n:\lVert x-c\rVert_2<r\}$,
with $\beta_n(i)=\varnothing$ for $r\le 0$. For the standard enumeration
$(W_e)_{e\in\mathbb N}$ of the computably enumerable subsets of $\mathbb N$, put
$\pi_n(e)=\bigcup_{i\in W_e}\beta_n(i)$.

The carrier is $\mathcal U_n=\{\pi_n(e):e\in\mathbb N\}$: its elements are sets,
not indices. The first-order structure is $L_n=(\mathcal U_n;\subseteq)$, with
inclusion as its sole nonlogical symbol. Meet is intersection, join is union,
and the bottom and top elements are $\varnothing$ and $\mathbb R^n$, respectively.

Source: Oleg Kudinov and Victor Selivanov, “First Order Theories of Some Lattices
of Open Sets”, §2. -/
def_wanted latticeOfEffectivelyOpenEuclideanSets
    (n : ℕ) (_hn : 1 ≤ n) (decode : ℕ ≃ ((Fin n → ℚ) × ℚ))
    (_hcenter : ∀ j : Fin n, Computable (fun i : ℕ ↦
      Encodable.encode (((decode i).1 j).num, ((decode i).1 j).den)))
    (_hradius : Computable (fun i : ℕ ↦
      Encodable.encode ((decode i).2.num, (decode i).2.den))) :
    let X := EuclideanSpace ℝ (Fin n)
    let basic : ℕ → Set X := fun i ↦
      let c : X := WithLp.toLp 2 (fun j : Fin n ↦ ((decode i).1 j : ℝ))
      let r := (decode i).2
      if r ≤ 0 then ∅ else Metric.ball c (r : ℝ)
    let numbering : ℕ → Set X := fun e ↦
      {x | ∃ i : ℕ, Cslib.Decidability.enumRE e i ∧ x ∈ basic i}
    let U := {A : Set X // A ∈ Set.range numbering}
    let incl : U → U → Prop := fun A B ↦ A.val ⊆ B.val
    {D : Lattice U × (U × U) //
      letI : Lattice U := D.1
      D.1.le = incl ∧
        (∀ A B : U, (A ⊓ B).val = A.val ∩ B.val) ∧
        (∀ A B : U, (A ⊔ B).val = A.val ∪ B.val) ∧
        D.2.1.val = ∅ ∧ D.2.2.val = Set.univ}

end WantedExt.Logic.LatticeOfEffectivelyOpenEuclideanSetsWanted
