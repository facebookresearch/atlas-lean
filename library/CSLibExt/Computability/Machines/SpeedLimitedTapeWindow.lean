/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic

/-! # A translating integer tape window at bounded speed -/

@[expose] public section
namespace WindowTrack
open Finset

/-- **A fitting window meets two endpoint conditions per observation and its travel budget.** Each
observation has an integer timestamp and inclusive low and high tape addresses. The conditions are
$\mathrm{left}\le\mathrm{lo}$ and $\mathrm{hi}\le\mathrm{left}+b$. When $\mathrm{lo}\le\mathrm{hi}$
they say that the window, whose span $b$ covers $b+1$ cells, contains the required interval; for
reversed bounds that interval is empty, but both conditions are still imposed. The left endpoint may
move at most $r$ cells per unit of time; observations with equal timestamps therefore share an
endpoint.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed tape locations and head motion. Defined here. -/
def Fits {I : Type*} (time lo hi : I → Int) (r b : Nat) (left : I → Int) :=
  (∀ i,left i≤lo i ∧ hi i≤left i+(b:Int)) ∧
  ∀ i j,|left i-left j|≤(r:Int)*|time i-time j|

/-- **The required span is the maximum pairwise address separation after allowed travel.**
The two snapshots in an ordered pair need not differ. Negative deficits contribute zero;
with no snapshots the maximum in the natural numbers is zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes tapes with independent heads. Defined here. -/
def need {I : Type*} [Fintype I] (time lo hi : I → Int) (r : Nat) :=
  (univ : Finset (I × I)).sup (fun p => (hi p.1-lo p.2-(r:Int)*|time p.1-time p.2|).toNat)

/-- **The pairwise deficit is the least feasible span and every larger span works.**
For a fixed span, the pointwise least feasible left endpoint, when one exists, is the
maximum transported lower bound from all snapshots. Its values at the observation times
obey the travel constraint even if times are repeated. No bound on the physical tape's
absolute integer addresses is imposed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies tape positions. Proved here. -/
theorem optimum {I : Type*} [Fintype I] (time lo hi : I → Int) (r b : Nat) :
    let B := need time lo hi r
    (∀ z,(∃ l,Fits time lo hi r z l) ↔ B≤z) ∧
    (B≤b → ∃ l, Fits time lo hi r b l ∧ ∀ u,Fits time lo hi r b u → ∀ i,l i≤u i) := by
  classical
  intro B; let travel (i j : I) := (r:Int)*|time i-time j|
  have tri (i j k : I) : travel i k≤travel i j+travel j k := by
    dsimp [travel]; rw [←mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le ..) (by positivity)
  have sym (i j : I) : travel i j=travel j i := by simp only [travel,abs_sub_comm (time i) (time j)]
  have lower (z : Nat) (u : I → Int) (h : Fits time lo hi r z u) : B≤z := by
    apply Finset.sup_le; rintro ⟨i,j⟩ _; have a := (h.1 i).2; have c := (h.1 j).1
    have d := (abs_sub_le_iff.mp (h.2 i j)).1; dsimp only; omega
  have make (z : Nat) (room : B≤z) : ∃ l, Fits time lo hi r z l ∧
      ∀ u,Fits time lo hi r z u → ∀ i,l i≤u i := by
    let cone (j i : I) := hi j-(z:Int)-travel j i
    let l (i : I) := univ.sup' ⟨i,mem_univ _⟩ (fun j => cone j i)
    have inside (i : I) : l i≤lo i := by
      apply Finset.sup'_le; intro j _
      have gap : (hi j-lo i-travel j i).toNat≤B := Finset.le_sup (s:=univ)
        (f:=fun p : I × I => (hi p.1-lo p.2-travel p.1 p.2).toNat) (mem_univ (j,i))
      dsimp only [cone]; omega
    have covers (i : I) : hi i≤l i+(z:Int) := by
      have own : cone i i≤l i := le_sup' (fun q => cone q i) (mem_univ i)
      simp [cone,travel] at own; omega
    have drift (i j : I) : l i-l j≤travel i j := by
      suffices bound : l i≤l j+travel i j by omega
      apply Finset.sup'_le; intro p _
      have x : cone p j≤l j := le_sup' (fun q => cone q j) (mem_univ p)
      have y := tri p i j; dsimp [cone] at x ⊢; omega
    refine ⟨l,⟨fun i => ⟨inside i,covers i⟩,fun i j => abs_sub_le_iff.mpr ⟨drift i j,?_⟩⟩,?_⟩
    · simpa only [←sym i j] using drift j i
    · intro u ok i; apply Finset.sup'_le; intro j _; have a := (ok.1 j).2
      have d := (abs_sub_le_iff.mp (ok.2 j i)).1; change u j-u i≤travel j i at d
      dsimp only [cone]; omega
  refine ⟨fun z => ⟨fun ⟨u,h⟩ => lower z u h,?_⟩,make b⟩
  intro hz; obtain ⟨u,hu,_⟩ := make _ hz; exact ⟨u,hu⟩

/-- **The same least span suffices for a trajectory defined at every integer clock time.** The
window meets both endpoint conditions of each observation at its own timestamp, so it covers the
prescribed interval whenever the two bounds are in order. Its left edge is defined also between and
outside the observations, and cannot move farther than the speed times the elapsed time. With no
observations a stationary window works at every span.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
clocked tape-head positions. Proved here. -/
theorem trajectory {I : Type*} [Fintype I] (time lo hi : I → Int) (r b : Nat) :
    (∃ g : Int → Int,(∀ i,g (time i)≤lo i ∧ hi i≤g (time i)+(b:Int)) ∧
      ∀ x y,|g x-g y|≤(r:Int)*|x-y|) ↔ need time lo hi r≤b := by
  classical
  have criterion := (optimum time lo hi r b).1 b
  constructor
  · rintro ⟨g,h,s⟩; exact criterion.mp ⟨fun i => g (time i),h,fun i j => s _ _⟩
  · intro h; obtain ⟨l,cover,limit⟩ := criterion.mpr h
    cases isEmpty_or_nonempty I with
    | inl emp =>
      exact ⟨fun _ => 0,fun i => isEmptyElim i,by
        intro x y; simp only [sub_self,abs_zero]; positivity⟩
    | inr non =>
      let F (t : Int) := univ.sup' (univ_nonempty (α:=I)) (fun i => l i-(r:Int)*|time i-t|)
      have atT (i : I) : F (time i)=l i := by
        apply le_antisymm
        · apply sup'_le; intro j _; have bound := (abs_sub_le_iff.mp (limit j i)).1; omega
        · have a := le_sup' (fun j => l j-(r:Int)*|time j-time i|) (mem_univ i)
          simpa only [sub_self,abs_zero,mul_zero,sub_zero] using a
      have move (x y : Int) : F x-F y≤(r:Int)*|x-y| := by
        suffices bound : F x≤F y+(r:Int)*|x-y| by omega
        apply sup'_le; intro i _
        have here : l i-(r:Int)*|time i-y|≤F y :=
          le_sup' (fun j => l j-(r:Int)*|time j-y|) (mem_univ i)
        have triangle := mul_le_mul_of_nonneg_left (abs_sub_le (time i) x y)
          (show (0:Int)≤r by positivity)
        rw [mul_add] at triangle; omega
      refine ⟨F,by simpa only [atT] using cover,fun x y => abs_sub_le_iff.mpr ⟨move x y,?_⟩⟩
      simpa only [abs_sub_comm y x] using move y x

end WindowTrack
