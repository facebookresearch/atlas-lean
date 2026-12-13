/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **A total-count repeat separates balanced bags whose discordance records hide the sizes.**
Two bags each contain both colors in equal numbers. With probability $h\in(0,1]$ exchange
one independently uniform ticket from each bag, once for the batch. In every subsequent
pair draw one ticket with replacement from each of the same two resulting bags. With
$u,v$ the reciprocals of the original bag sizes, knowing the law of every sequence of
within-pair disagreements identifies exactly $h$ and $uv$: even all lengths together do
not split the product. A one-pair and a two-pair all-disagreement rate already suffice for
this equivalence. Additionally score each pair by its number of marked tickets less one.
One product mean for two such scores recovers the unordered pair $u,v$, without knowing
which bag produced a marked ticket. Algebraically $0<u,v\le1/2$ suffices; physical bag
sizes must be even integers. A regression uses two different integer factorizations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The balanced transfer and discordance ambiguity are derived here. -/
theorem balanced_bag_transfer_discordance (u v h U V H : ℝ)
    (live : u ∈ Ioc (0 : ℝ) (1 / 2) ∧ v ∈ Ioc (0 : ℝ) (1 / 2) ∧ h ∈ Ioc (0 : ℝ) 1)
    (other : U ∈ Ioc (0 : ℝ) (1 / 2) ∧ V ∈ Ioc (0 : ℝ) (1 / 2) ∧ H ∈ Ioc (0 : ℝ) 1) :
    let read := fun (x y h : ℝ) (a b : ℕ) =>
      (1-h/2)*(1/2)^a*(1/2)^b+h/2*(1/2+2*x*y)^a*(1/2-2*x*y)^b
    let cross := fun (x y h : ℝ) => h/4*((x-y)^2+(y-x)^2)
    let short := read u v h 1 0=read U V H 1 0 ∧ read u v h 2 0=read U V H 2 0
    (short ↔ h=H ∧ u*v=U*V) ∧ (short ↔ ∀ a b,read u v h a b=read U V H a b) ∧
      ((short ∧ cross u v h=cross U V H) ↔ h=H ∧ ((u=U ∧ v=V) ∨ (u=V ∧ v=U))) := by
  intro read cross short
  have first x y r : read x y r 1 0=1/2+r*(x*y) := by dsimp only [read]; ring
  have second x y r : read x y r 2 0=1/4+r*(x*y)+2*r*(x*y)^2 := by dsimp only [read]; ring
  have enough : short ↔ h=H ∧ u*v=U*V := by
    constructor
    · rintro ⟨p,q⟩; rw [first,first] at p; rw [second,second] at q
      have m := add_left_cancel p
      have g : 0<h*(u*v) := mul_pos live.2.2.1 (mul_pos live.1.1 live.2.1.1)
      have s : u*v=U*V := by
        apply mul_left_cancel₀ g.ne'; linear_combination (q-p)/2-(U*V)*m
      rw [←s] at m; exact ⟨mul_right_cancel₀ (mul_pos live.1.1 live.2.1.1).ne' m,s⟩
    · rintro ⟨rfl,s⟩; exact ⟨by rw [first,first,s],by rw [second,second,s]⟩
  refine ⟨enough,⟨?_,fun e => ⟨e 1 0,e 2 0⟩⟩,?_⟩
  · intro e a b; obtain ⟨rfl,s⟩ := enough.mp e
    dsimp only [read]; rw [mul_assoc (2:ℝ) u v,mul_assoc (2:ℝ) U V,s]
  · constructor
    · rintro ⟨e,t⟩; obtain ⟨rfl,s⟩ := enough.mp e; dsimp only [cross] at t
      have sumSq : (u+v)^2=(U+V)^2 := by
        apply mul_left_cancel₀ other.2.2.1.ne'; linear_combination 2*t+4*h*s
      have sum := (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn
        (add_pos live.1.1 live.2.1.1).le (add_pos other.1.1 other.2.1.1).le sumSq
      have roots : (u-U)*(u-V)=0 := by linear_combination u*sum-s
      rcases mul_eq_zero.mp roots with eq|eq
      · exact ⟨rfl,Or.inl ⟨sub_eq_zero.mp eq,by linarith only [sum,eq]⟩⟩
      · exact ⟨rfl,Or.inr ⟨sub_eq_zero.mp eq,by linarith only [sum,eq]⟩⟩
    · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ⟨enough.mpr ⟨rfl,rfl⟩,rfl⟩
      · exact ⟨enough.mpr ⟨rfl,mul_comm ..⟩,by dsimp only [cross]; ring⟩

end MathlibExt.Probability
