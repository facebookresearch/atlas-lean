/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Four-way lies for balanced binary questions -/

@[expose] public section
namespace FourReply

/-- **Counts of answers differing from the first secret record a balanced reply transcript.**
The three kinds of coordinates pair the first secret with the second, third or
fourth secret. Each position splits the four secrets two against two. Within a
kind, any number of flips from zero to its multiplicity can be chosen.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary decision
queries. The three-class feasibility model is local. Defined here. -/
def common (A B C e₀ e₁ e₂ e₃ : ℤ) := ∃ x y z : ℤ,
  0≤x ∧ x≤A ∧ 0≤y ∧ y≤B ∧ 0≤z ∧ z≤C ∧ x+y+z≤e₀ ∧
  x+B-y+C-z≤e₁ ∧ A-x+y+C-z≤e₂ ∧ A-x+B-y+z≤e₃

/-- **The three split counts preserve feasibility for actual named answer bits.**
Normalize each question so that the first secret predicts zero; its paired
secret also predicts zero and the remaining two predict one. A reply is then a
choice of the one positions separately in the three named classes. Each allowed
integer triple in the corridor is realized by actual subsets of those questions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies binary queries. The
transcript realization is local. Proved here. -/
theorem replies (A B C : Nat) (p q r s : ℤ) : common A B C p q r s ↔
    ∃ X : Finset (Fin A),∃ Y : Finset (Fin B),∃ Z : Finset (Fin C),
      (X.card:ℤ)+Y.card+Z.card≤p ∧ (X.card:ℤ)+Yᶜ.card+Zᶜ.card≤q ∧
      ((Xᶜ.card:Nat):ℤ)+Y.card+Zᶜ.card≤r ∧ ((Xᶜ.card:Nat):ℤ)+Yᶜ.card+Z.card≤s := by
  have realize {N : Nat} (u : ℤ) (l : 0≤u) (h : u≤N) : ∃ S : Finset (Fin N),(S.card:ℤ)=u := by
    obtain ⟨S,_,eq⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin N)))
      (n:=u.toNat) (by simp; omega); exact ⟨S,by omega⟩
  have comp {N} (S : Finset (Fin N)) : (Sᶜ.card:ℤ)=(N:ℤ)-S.card := by
    have e:=Finset.card_compl_add_card S; simp only [Fintype.card_fin] at e; omega
  constructor
  · rintro ⟨x,y,z,lx,hx,ly,hy,lz,hz,one,two,three,four⟩
    obtain ⟨X,ex⟩:=realize x lx hx; obtain ⟨Y,ey⟩:=realize y ly hy; obtain ⟨Z,ez⟩:=realize z lz hz
    exact ⟨X,Y,Z,by rw [comp,comp,comp,ex,ey,ez]; omega⟩
  · rintro ⟨X,Y,Z,one,two,three,four⟩; simp only [comp] at two three four
    refine ⟨X.card,Y.card,Z.card,by positivity,?_,by positivity,?_,by positivity,?_,one,?_⟩
    · have := Finset.card_le_univ X; simpa using this
    · have := Finset.card_le_univ Y; simpa using this
    · have := Finset.card_le_univ Z; simpa using this
    · omega

/-- **Four independent lie budgets have a common reply exactly in an integer corridor.**
The test has a constant number of arithmetic operations, independent of the
number of questions. It must check bounds on two sums and differences together:
pairwise intersections of the four balls are not enough. Integer halves here
are floors, including for negative intermediate bounds.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies decision queries. The
four-budget test is local. Proved here. -/
theorem corridor (A B C : ℤ) (cap : 0 ≤ C) (p q r s : ℤ) :
    let lo := fun v : ℤ => -((-v)/2)
    let X := max 0 (lo (2*A+B+C-r-s))
    let U := min A ((p+q-B-C)/2)
    let Y := max 0 (lo (A+2*B+C-q-s))
    let V := min B ((p+r-A-C)/2)
    let S := A+B-s
    let D := A-r
    let F := q-B
    common A B C p q r s ↔ Y≤V ∧ S≤p ∧ D≤F ∧
      max (max X (S-V)) (max (Y+D) (lo (S+D)))≤
        min (min U (p-Y)) (min (V+F) ((p+F)/2)) := by
  intro lo X U Y V S D F
  let L := max (max X (S-V)) (max (Y+D) (lo (S+D)))
  let H := min (min U (p-Y)) (min (V+F) ((p+F)/2))
  change common A B C p q r s ↔ Y≤V ∧ S≤p ∧ D≤F ∧ L≤H
  have xy x y : (∃ z : ℤ,0≤z ∧ z≤C ∧ x+y+z≤p ∧ x+B-y+C-z≤q ∧ A-x+y+C-z≤r ∧ A-x+B-y+z≤s) ↔
      S≤x+y ∧ x+y≤p ∧ D≤x-y ∧ x-y≤F ∧ 2*x≤p+q-B-C ∧ 2*A+B+C-r-s≤2*x ∧
        2*y≤p+r-A-C ∧ A+2*B+C-q-s≤2*y := by
    dsimp only [S,D,F]; constructor
    · rintro ⟨z,a,b,c,d,e,f⟩; omega
    · rintro ⟨a,b,c,d,e,f,g,h⟩; refine ⟨max 0 (max (x+B+C-y-q) (A+C-x+y-r)),?_⟩; omega
  constructor
  · rintro ⟨x,y,z,xp,xu,yp,yu,hs⟩; have k := (xy x y).1 ⟨z,hs⟩
    have bx : X≤x ∧ x≤U := by dsimp [X,U,lo]; omega
    have by' : Y≤y ∧ y≤V := by dsimp [Y,V,lo]; omega
    refine ⟨by omega,by omega,by omega,?_⟩; dsimp [L,H,lo]; omega
  · rintro ⟨yv,sp,df,both⟩; let x:=L; let y:=max Y (max (S-x) (x-F))
    have xl : X≤x ∧ S-V≤x ∧ Y+D≤x ∧ lo (S+D)≤x := by
      have h : max (max X (S-V)) (max (Y+D) (lo (S+D)))≤x := le_rfl
      simpa only [max_le_iff,and_assoc] using h
    have xu : x≤U ∧ x≤p-Y ∧ x≤V+F ∧ x≤(p+F)/2 := by
      change x≤min (min U (p-Y)) (min (V+F) ((p+F)/2)) at both
      simpa only [le_min_iff,and_assoc] using both
    have v : Y≤y ∧ y≤V ∧ S≤x+y ∧ x+y≤p ∧ D≤x-y ∧ x-y≤F := by
      obtain ⟨_,a,b,c⟩ := xl; obtain ⟨_,d,e,f⟩ := xu; dsimp [lo] at c
      dsimp only [y]; omega
    have capx : 0≤x ∧ x≤A ∧ 2*x≤p+q-B-C ∧ 2*A+B+C-r-s≤2*x := by
      have l:=xl.1; have u:=xu.1; dsimp [X,U,lo] at l u; clear * - l u; omega
    have capy : 0≤y ∧ y≤B ∧ 2*y≤p+r-A-C ∧ A+2*B+C-q-s≤2*y := by
      have l:=v.1; have u:=v.2.1; dsimp [Y,V,lo] at l u; clear * - l u; omega
    obtain ⟨z,hz⟩ := (xy x y).2 (by tauto)
    exact ⟨x,y,z,capx.1,capx.2.1,capy.1,capy.2.1,hz⟩

/-- **Exactly two odd split multiplicities cost an extra lie at the common center.**
Each coordinate contributes two disagreements across the four secrets. The
rounded average is attainable except when exactly two of the three split
classes have odd size, in which case one additional disagreement is necessary.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary answers. The
radius and parity obstruction are local. Proved here. -/
theorem radius (A B C : Nat) (e : ℤ) :
    common A B C e e e e ↔ ((A+B+C+1)/2 : Nat)+(if A%2+B%2+C%2=2 then (1:ℤ) else 0)≤e := by
  constructor
  · rintro ⟨x,y,z,ax,bx,ay,by',az,bz,p,q,r,s⟩; split_ifs <;> omega
  · intro bill; refine ⟨(A:ℤ)/2,(B:ℤ)/2,(C:ℤ)/2,?_⟩; split_ifs at bill <;> omega

end FourReply
