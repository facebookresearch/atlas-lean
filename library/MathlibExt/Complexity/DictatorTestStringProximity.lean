/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def join {I : Type*} (x y : I → Bool) := fun i => x i == y i
private lemma shift {I : Type*} [Fintype I] [DecidableEq I] (v : I → Bool) (g : (I → Bool) → ℝ) :
    (𝔼 x, g (join x v)) = 𝔼 x, g x := by
  let e : (I → Bool) ≃ (I → Bool) := {
    toFun := (join · v)
    invFun := (join · v)
    left_inv := by intro x; funext i; dsimp [join]; cases x i <;> cases v i <;> rfl
    right_inv := by intro x; funext i; dsimp [join]; cases x i <;> cases v i <;> rfl }
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

/-- **From dictator testing to a proximity proof for a string property.** Fix a nonempty coordinate
set of size $n$ and an arbitrary collection $C$ of Boolean words on it. A proof is a Boolean oracle
indexed by all masks on the set of $2^n$ possible words. Its entry for a mask is intended to be that
mask evaluated at a single word of $C$. The supplied dictator tester draws a seed uniformly from a
finite set. The seed fixes three masks and a Boolean decision rule on their answers. Suppose this
tester accepts every such coordinate projection perfectly and a proof with rejection at most
$\eta/100$ differs from some such projection on at most an $\eta$ fraction of masks, for
$0\le\eta\le1$. With equal probability run the supplied tester or check one random input position
against a self-corrected proof bit using two proof probes. Every word of $C$ has a perfectly
accepted proof. Rejection at most $\varepsilon/1000$, for $0\le\varepsilon\le1$, implies the input
differs from a word of $C$ on at most an $\varepsilon$ fraction of coordinates. The proof length is
$2^{2^n}$ bits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 7.16, pp. 181–182, states a three-query proximity system of length
$2^{2^n}$ and rejection rate $.001$ for any class of $n$-bit strings. The parameterized
implication from the stated hypotheses on a supplied tester is proved here. -/
theorem dictator_test_string_proximity {n : ℕ} [NeZero n] (C : Set (Fin n → Bool))
    {R : Type*} [Fintype R] (query : R → Fin 3 → (Fin n → Bool) → Bool)
    (judge : R → (Fin 3 → Bool) → Bool) :
    let fail := fun F : (((Fin n → Bool) → Bool) → Bool) => 𝔼 r,
      if judge r (fun j => F (query r j)) then (0:ℝ) else 1
    let dist := fun F (u : Fin n → Bool) =>
      𝔼 x : (Fin n → Bool) → Bool, if F x ≠ x u then (1:ℝ) else 0
    (∀ u ∈ C, fail (fun x => x u) = 0) →
    (∀ F η, 0 ≤ η → η ≤ 1 → fail F ≤ η/100 → ∃ u ∈ C, dist F u ≤ η) →
    let check := fun (w : Fin n → Bool) F => 𝔼 j : Fin n, 𝔼 x : (Fin n → Bool) → Bool,
      if (F x == F (fun u => x u == u j)) = w j then (0:ℝ) else 1
    let rej := fun w F => (fail F + check w F)/2
    (∀ w ∈ C, ∃ F, rej w F = 0) ∧ ∀ w F ε, 0 ≤ ε → ε ≤ 1 → rej w F ≤ ε/1000 →
      ∃ u ∈ C, (𝔼 j : Fin n, if w j ≠ u j then (1:ℝ) else 0) ≤ ε := by
  classical
  intro fail dist complete sound check rej
  constructor
  · intro w hw; refine ⟨fun x => x w,?_⟩; dsimp only [rej]; rw [complete w hw]
    have good (j : Fin n) (x : (Fin n → Bool) → Bool) : (x w == (x w == w j)) = w j := by
      cases x w <;> cases w j <;> rfl
    simp [check,good]
  intro w F ε e0 e1 small
  have f0 : 0 ≤ fail F := expect_nonneg fun r _ => by split <;> norm_num
  have c0 : 0 ≤ check w F := expect_nonneg fun j _ => expect_nonneg fun x _ => by split <;> norm_num
  obtain ⟨u,hu,near⟩ := sound F (ε/5) (by linarith) (by linarith) (by
    dsimp [rej] at small; linarith)
  let err (x : (Fin n → Bool) → Bool) := if F x ≠ x u then (1:ℝ) else 0
  let bad (j : Fin n) x := if (F x == F (fun a => x a == a j)) = w j then (0:ℝ) else 1
  have cover (j : Fin n) (x : (Fin n → Bool) → Bool) : (if w j ≠ u j then (1:ℝ) else 0) ≤
      bad j x + err x + err (join x (fun a => a j)) := by
    have bound (a b c d e : Bool) : (if a ≠ b then (1:ℝ) else 0) ≤
        (if (c == d) = a then 0 else 1) + (if c ≠ e then 1 else 0) +
        (if d ≠ (e == b) then 1 else 0) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> norm_num
    exact bound _ _ _ _ _
  have row (j : Fin n) : (if w j ≠ u j then (1:ℝ) else 0) ≤ (𝔼 x, bad j x) + 2 * dist F u := by
    have av := expect_le_expect (s := univ) fun x _ => cover j x
    simp only [Fintype.expect_const,expect_add_distrib,shift] at av
    change _ ≤ _ + dist F u + dist F u at av; linarith
  have av := expect_le_expect (s := univ) fun j _ => row j
  simp only [expect_add_distrib,Fintype.expect_const] at av
  change _ ≤ check w F + 2*dist F u at av
  refine ⟨u,hu,?_⟩; dsimp [rej] at small; linarith

end BooleanCube
