/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private theorem rankLedger (A B C : ℝ) (pa : 0 < A) (ba : A < B) (pc : 0 < C) :
    let L : Fin 6 → ℝ := ![0,A,C,A+B,B+C,A+B+C]
    let adj := fun i j : Fin 6 => (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨ (i=3 ∧ j=4) ∨ (i=4 ∧ j=3)
    let mid := fun i j : Fin 6 => (i=2 ∧ j=3) ∨ (i=3 ∧ j=2)
    ∀ i j,L i=L j ↔ i=j ∨ (A=C ∧ adj i j) ∨ (C=A+B ∧ mid i j) := by
  intro L adj mid i j; fin_cases i <;> fin_cases j <;> norm_num [L,adj,mid] <;>
    first | linarith | constructor <;> intro h <;> linarith

/-- **A third matching draw orders three known masses when the repeat challenge is ambiguous.**
Three distinct positive masses summing to one are known up to their order on three score
levels. Conditional on a unanimous pair of iid draws, ask if its score is strictly above that
of an independent challenger from the same law. With masses $x<y<z$ this reading separates
the six candidate orders except when $y(x+z)=x^2+z^2$ or $z^2=(x+y)z+xy$. At either equality
at least two orders agree. Repeat the comparison after a unanimous triple. The pair and triple
readings together separate all six in every case. The readings below are the raw joint masses
for unanimity and a win. For normalized masses, dividing by the known sum of squares or cubes
gives the respective conditional reading. For unnormalized weights, divide also by the total
weight. No individual level labels on accepted trials are needed. The regression realizes
both kinds of ambiguity at rational weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent draws in finite
coordinates. The two rank resonances and joint pair-and-triple ordering are derived here. -/
theorem unanimous_challenge_rank_resonance (x y z : ℝ) (px : 0 < x) (xy : x < y) (yz : y < z) :
    let score := fun (k : ℕ) (a b c : ℝ) => b^k*a+c^k*(a+b)
    let deck := fun k => (![score k x y z,score k y x z,score k x z y,score k y z x,
      score k z x y,score k z y x] : Fin 6 → ℝ)
    (Function.Injective (deck 2) ↔ y*(x+z)≠x^2+z^2 ∧ z^2≠(x+y)*z+x*y) ∧
      Function.Injective (fun i => (deck 2 i,deck 3 i)) := by
  intro score deck
  let A := x*y*(y-x); let B := x*z*(z-x); let C := y*z*(z-y)
  have py := px.trans xy; have pz := py.trans yz; have xz := xy.trans yz
  have pa : 0<A := mul_pos (mul_pos px py) (sub_pos.mpr xy)
  have pc : 0<C := mul_pos (mul_pos py pz) (sub_pos.mpr yz)
  have ba : A<B := by
    have hp : 0<z+y-x := by linarith only [pz,xy]
    dsimp only [A,B]; nlinarith only [mul_pos (mul_pos px (sub_pos.mpr yz)) hp]
  let L := fun (a b c : ℝ) => (![0,a,c,a+b,b+c,a+b+c] : Fin 6 → ℝ)
  have two i : deck 2 i=score 2 x y z-L A B C i := by
    fin_cases i <;> dsimp [deck,score,L,A,B,C] <;> ring
  let a := (x+y)*A; let b := (x+z)*B; let c := (y+z)*C
  have three i : deck 3 i=score 3 x y z-L a b c i := by
    fin_cases i <;> dsimp [deck,score,L,a,b,c,A,B,C] <;> ring
  have classes := rankLedger A B C pa ba pc
  have reson1 : A=C ↔ y*(x+z)=x^2+z^2 := by
    dsimp only [A,C]; constructor
    · intro eq; apply mul_left_cancel₀ py.ne'; linear_combination eq
    · intro eq; linear_combination y*eq
  have reson2 : C=A+B ↔ z^2=(x+y)*z+x*y := by
    dsimp only [A,B,C]; constructor
    · intro eq; apply mul_left_cancel₀ (sub_pos.mpr xy).ne'; linear_combination eq
    · intro eq; linear_combination (y-x)*eq
  constructor
  · constructor
    · intro inj; constructor
      · intro eq; have ev := reson1.mpr eq
        have bad : (1:Fin 6)=2 := inj (show deck 2 1=deck 2 2 by
          rw [two,two]; change _-A=_-C; rw [ev])
        exact (by decide : (1:Fin 6)≠2) bad
      · intro eq; have ev := reson2.mpr eq
        have bad : (2:Fin 6)=3 := inj (show deck 2 2=deck 2 3 by
          rw [two,two]; change _-C=_-(A+B); rw [ev])
        exact (by decide : (2:Fin 6)≠3) bad
    · rintro ⟨n1,n2⟩ i j eq; rw [two,two] at eq; obtain e|⟨r,_⟩|⟨r,_⟩ :=
        (classes i j).mp (sub_right_inj.mp eq)
      · exact e
      · exact (n1 (reson1.mp r)).elim
      · exact (n2 (reson2.mp r)).elim
  · intro i j eq; obtain ⟨t,f⟩ := Prod.mk.inj eq; rw [two,two] at t; rw [three,three] at f
    rcases (classes i j).mp (sub_right_inj.mp t) with e|⟨h,adj⟩|⟨h,mid⟩; · exact e
    · have sep : a≠c := by dsimp only [a,c]; rw [←h]; nlinarith only [mul_pos (sub_pos.mpr xz) pa]
      rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exfalso <;> apply sep
      · change _-a=_-c at f; linarith only [f]
      · change _-c=_-a at f; linarith only [f]
      · change _-(a+b)=_-(b+c) at f; linarith only [f]
      · change _-(b+c)=_-(a+b) at f; linarith only [f]
    · have sep : c≠a+b := by
        dsimp only [a,b,c]; rw [h]
        nlinarith only [mul_pos (sub_pos.mpr xz) pa,mul_pos (sub_pos.mpr xy) (pa.trans ba)]
      rcases mid with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exfalso <;> apply sep
      · change _-c=_-(a+b) at f; linarith only [f]
      · change _-(a+b)=_-c at f; linarith only [f]

end MathlibExt.Probability
