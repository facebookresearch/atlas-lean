/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset

/-- **Two Markov factorizations force independence on a positive rectangle.**
Take a joint law of three finite variables $A,B,C$, with nonempty alphabets for $B,C$ and
positive marginal mass for every pair $(b,c)$. If the conditional law of $A$ given $(b,c)$
depends on $b$ alone and also on $c$ alone, then $A$ is independent of the pair $(B,C)$.
Conversely this independence gives both conditional factorizations. No positivity is needed
for individual triple masses. Equivalently these are the chains $A\to B\to C$ and
$A\to C\to B$, written with the conditional law of $A$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.29(a), p. 180, asks for the independence implication
under positivity of the conditional side channel. The finite joint-table equivalence on a
positive side-pair rectangle, including normalized conditional witnesses, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem double_markov_independence {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty C] (q : A → B → C → ℝ) (qp : ∀ a b c, 0 ≤ q a b c)
    (qn : ∑ a, ∑ b, ∑ c, q a b c = 1) :
    let m := fun b c => ∑ a, q a b c
    let p := fun a => ∑ b, ∑ c, q a b c
    (∀ b c, 0 < m b c) →
      ((∃ (u : B → A → ℝ) (v : C → A → ℝ), (∀ b a, 0 ≤ u b a) ∧ (∀ c a, 0 ≤ v c a) ∧
        (∀ b, ∑ a, u b a = 1) ∧ (∀ c, ∑ a, v c a = 1) ∧
        (∀ a b c, q a b c = m b c * u b a) ∧ (∀ a b c, q a b c = m b c * v c a)) ↔
        ∀ a b c, q a b c = p a * m b c) := by
  intro m p pos
  have mn : ∑ b, ∑ c, m b c = 1 := by
    have ex b : ∑ c, m b c = ∑ a, ∑ c,q a b c := by dsimp only [m]; rw [sum_comm]
    simp_rw [ex]; rw [sum_comm,qn]
  constructor
  · rintro ⟨u,v,_,_,_,_,hu,hv⟩
    have same a b c : u b a = v c a :=
      mul_left_cancel₀ (pos _ _).ne' ((hu _ _ _).symm.trans (hv _ _ _))
    let c₀ : C := Classical.arbitrary C
    have marg a : p a = v c₀ a := by
      dsimp only [p]; simp_rw [hu,same a _ c₀,← sum_mul,mn,one_mul]
    intro a b c; rw [hu,same a b c₀,marg,mul_comm]
  · intro ind
    have h a : 0≤p a := sum_nonneg fun b _ => sum_nonneg fun c _ => qp a b c
    exact ⟨fun _ => p,fun _ => p,fun _ => h,fun _ => h,fun _ => qn,fun _ => qn,
      fun a b c => (ind a b c).trans (mul_comm _ _),fun a b c => (ind a b c).trans (mul_comm _ _)⟩

end InformationTheory
