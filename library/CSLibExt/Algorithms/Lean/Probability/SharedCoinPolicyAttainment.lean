/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import MathlibExt.Complexity.DecisionPathRepeatLikelihood
import Mathlib.Tactic

/-! # When one coin bias per tag suffices for optimal adaptive branching -/

@[expose] public section
namespace SharedBias

/-- **A tagged reward tree stops at a rational reward or chooses between two continuations.**
On reaching each fork, conditional on the preceding path, take the right branch with its
tag’s assigned probability. Forks of the same tag share the bias, not the toss, even across
different depths.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary probabilistic
computation paths. Only the tree type is shared; the evaluation below uses fresh tosses. -/
abbrev Tree (I : Type*) := PathLaw.Tree I ℚ

/-- **A binary branch mixes its left and right continuation rewards.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies probabilistic
branches. The mixture is the affine line map on rational rewards. -/
abbrev mix (p u v : ℚ) := AffineMap.lineMap u v p

private theorem mix_eq (p u v : ℚ) : mix p u v = (1 - p) * u + p * v :=
  AffineMap.lineMap_apply_ring u v p

/-- **The shared-policy value weights the right continuation by its tag's bias.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies probabilistic
branches. The tag rule is local. Defined here. -/
def value {I : Type*} (p : I → ℚ) : Tree I → ℚ
  | .stop v => v | .ask i l r => mix (p i) (value p l) (value p r)

/-- **The fully adaptive upper value chooses the better endpoint separately at each fork.**
The score at a leaf is its given reward. The interval endpoints are common to all
forks; the decision of which one to use need not respect tags in this upper value.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies binary paths. The
adaptive objective is local. Defined here. -/
def upper {I : Type*} (lo hi : ℚ) : Tree I → ℚ
  | .stop v => v
  | .ask _ l r => max (mix lo (upper lo hi l) (upper lo hi r))
      (mix hi (upper lo hi l) (upper lo hi r))

/-- **A fully adaptive policy can choose the bias independently at every fork occurrence.**
Two occurrences with the same tag need not agree. This is the comparison model,
not the restricted policy that must choose one bias for each tag.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the branching
computation model. Defined here. -/
inductive Pay {I : Type*} (lo hi : ℚ) : Tree I → ℚ → Prop where
  | stop (u) : Pay lo hi (.stop u) u
  | branch {l r u v} (i) (p : ℚ) : lo ≤ p → p ≤ hi → Pay lo hi l u → Pay lo hi r v →
      Pay lo hi (.ask i l r) (mix p u v)

/-- **The backward value is attained among all fully adaptive choices from the interval.**
At a fork the two already attainable optimal continuation values can be combined
using the better of the two allowed endpoint probabilities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives the binary choice. The
interval optimum is local. Proved here. -/
theorem adaptive {I : Type*} (lo hi : ℚ) (a : 0 ≤ lo) (b : lo ≤ hi) (c : hi ≤ 1)
    (t : Tree I) : IsGreatest {z | Pay lo hi t z} (upper lo hi t) := by
  constructor
  · induction t with
    | stop u => exact .stop u
    | ask i l r il ir =>
      rw [upper]; rcases le_total (mix lo (upper lo hi l) (upper lo hi r))
          (mix hi (upper lo hi l) (upper lo hi r)) with e|e
      · rw [max_eq_right e]; exact .branch i hi b le_rfl il ir
      · rw [max_eq_left e]; exact .branch i lo le_rfl b il ir
  · intro z fit; change Pay lo hi t z at fit; induction fit with
    | stop => exact le_rfl
    | @branch l r u v i p hp ph _ _ il ir =>
      let L := upper lo hi l; let R := upper lo hi r
      have mono : mix p u v ≤ mix p L R := by
        simp only [mix_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left il (sub_nonneg.mpr (ph.trans c)))
          (mul_le_mul_of_nonneg_left ir (a.trans hp))
      apply mono.trans; change mix p L R ≤ max (mix lo L R) (mix hi L R)
      rcases le_total L R with e|e
      · apply le_max_of_le_right; simp only [mix_eq]
        nlinarith [mul_nonneg (sub_nonneg.mpr ph) (sub_nonneg.mpr e)]
      · apply le_max_of_le_left; simp only [mix_eq]
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr e)]

/-- **The two demand sets collect tags requiring the high or low endpoint at some fork.**
A fork with equal optimal continuation values imposes neither requirement. The left
component records high requirements and the right component records low requirements.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives probabilistic
computation paths. Defined here. -/
def needs {I : Type*} [DecidableEq I] (lo hi : ℚ) : Tree I → Finset I × Finset I
  | .stop _ => (∅,∅)
  | .ask i l r =>
    let a := needs lo hi l; let b := needs lo hi r
    let u := upper lo hi l; let v := upper lo hi r
    (a.1 ∪ b.1 ∪ (if u < v then {i} else ∅),a.2 ∪ b.2 ∪ (if v < u then {i} else ∅))

/-- **The deficit accumulates local losses with the actual policy's branch probabilities.**
Each local loss compares the chosen bias to the better endpoint using optimal child
values, rather than the possibly suboptimal continuations under the shared policy.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies branching paths;
the deficit is local. Defined here. -/
def deficit {I : Type*} (lo hi : ℚ) (p : I → ℚ) : Tree I → ℚ
  | .stop _ => 0
  | .ask i l r => upper lo hi (.ask i l r)-mix (p i) (upper lo hi l) (upper lo hi r)+
      mix (p i) (deficit lo hi p l) (deficit lo hi p r)

/-- **A shared policy attains the adaptive value exactly when no tag has conflicting demands.**
Assume both admissible endpoints lie strictly between zero and one, and the upper
endpoint exceeds the lower. Since the assigned bias applies conditional on every preceding
path, every fork is then reached with positive probability.
The value gap equals the recursively weighted sum of local regrets. A particular
policy has zero gap exactly when it obeys every demanded endpoint. Such a policy
exists exactly when no tag occurs in both demand sets.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies probabilistic paths.
The shared-policy test is local. Proved here. -/
theorem attainment {I : Type*} [DecidableEq I] (lo hi : ℚ) (pos : 0 < lo) (sep : lo < hi)
    (small : hi < 1) (t : Tree I) :
    let N := needs lo hi t; let U := upper lo hi t
    let legal := fun (p : I → ℚ) => ∀ i,lo ≤ p i ∧ p i ≤ hi
    (∀ p,legal p → U-value p t=deficit lo hi p t ∧ 0 ≤ deficit lo hi p t ∧
      (value p t=U ↔ (∀ i ∈ N.1,p i=hi) ∧ ∀ i ∈ N.2,p i=lo)) ∧
      ((∃ p,legal p ∧ value p t=U) ↔ Disjoint N.1 N.2) := by
  classical
  intro N U legal
  have one (p : I → ℚ) (ok : legal p) (s : Tree I) :
      upper lo hi s-value p s=deficit lo hi p s ∧ 0 ≤ deficit lo hi p s ∧
      (value p s=upper lo hi s ↔
        (∀ i ∈ (needs lo hi s).1,p i=hi) ∧ ∀ i ∈ (needs lo hi s).2,p i=lo) := by
    induction s with
    | stop v => simp [upper,value,deficit,needs]
    | ask i l r il ir =>
      let u := upper lo hi l; let v := upper lo hi r
      let best := max (mix lo u v) (mix hi u v)
      have low := (ok i).1; have high := (ok i).2
      have strict : 0 < p i := pos.trans_le low; have below : p i < 1 := high.trans_lt small
      have localLaw : mix (p i) u v ≤ best ∧
          (mix (p i) u v=best ↔ (u < v → p i=hi) ∧ (v < u → p i=lo)) := by
        dsimp only [best]; rcases lt_trichotomy u v with lt|eq|gt
        · have h : mix lo u v ≤ mix hi u v := by
            simp only [mix_eq]
            nlinarith [mul_nonneg (sub_nonneg.mpr sep.le) (sub_nonneg.mpr lt.le)]
          rw [max_eq_right h]; simp only [mix_eq]; constructor
          · nlinarith [mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr lt.le)]
          · constructor
            · intro e; have z : (hi-p i)*(v-u)=0 := by linarith only [e]
              exact ⟨fun _ => by rcases mul_eq_zero.mp z with k|k <;> linarith,by grind⟩
            · rintro ⟨a,_⟩; rw [a lt]
        · rw [eq]; simp [mix_eq]; ring_nf; simp
        · have h : mix hi u v ≤ mix lo u v := by
            simp only [mix_eq]
            nlinarith [mul_nonneg (sub_nonneg.mpr sep.le) (sub_nonneg.mpr gt.le)]
          rw [max_eq_left h]; simp only [mix_eq]; constructor
          · nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr gt.le)]
          · constructor
            · intro e; have z : (p i-lo)*(u-v)=0 := by linarith only [e]
              exact ⟨by grind,fun _ => by rcases mul_eq_zero.mp z with k|k <;> linarith⟩
            · rintro ⟨_,a⟩; rw [a gt]
      have gap : upper lo hi (.ask i l r)-value p (.ask i l r)=deficit lo hi p (.ask i l r) := by
        dsimp only [deficit,value]; rw [←il.1,←ir.1]; simp only [mix_eq]; ring
      have nn : 0 ≤ deficit lo hi p (.ask i l r) := by
        apply add_nonneg (sub_nonneg.mpr localLaw.1)
        rw [mix_eq]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr below.le) il.2.1)
          (mul_nonneg strict.le ir.2.1)
      refine ⟨gap,nn,?_⟩
      have exact' : value p (.ask i l r)=upper lo hi (.ask i l r) ↔
          (u < v → p i=hi) ∧ (v < u → p i=lo) ∧ value p l=u ∧ value p r=v := by
        constructor
        · intro e; have eq0 := gap; rw [e,sub_self] at eq0
          change 0 = best - mix (p i) u v + mix (p i) (deficit lo hi p l) (deficit lo hi p r) at eq0
          rw [mix_eq (p i) (deficit lo hi p l) (deficit lo hi p r)] at eq0
          have m := localLaw.1; have dl := il.2.1; have dr := ir.2.1
          have pl := mul_nonneg (sub_nonneg.mpr below.le) dl; have pr := mul_nonneg strict.le dr
          have h : mix (p i) u v=best := by linarith
          have zl : deficit lo hi p l=0 := by
            rcases mul_eq_zero.mp (show (1-p i)*deficit lo hi p l=0 by linarith) with z|z <;>
              linarith
          have zr : deficit lo hi p r=0 := by
            rcases mul_eq_zero.mp (show p i*deficit lo hi p r=0 by linarith) with z|z <;>
              linarith
          exact ⟨(localLaw.2.mp h).1,(localLaw.2.mp h).2,by dsimp [u]; linarith [il.1],
            by dsimp [v]; linarith [ir.1]⟩
        · rintro ⟨a,b,l',r'⟩; change mix (p i) (value p l) (value p r)=best
          rw [l',r']; exact localLaw.2.mpr ⟨a,b⟩
      rw [exact',show u=upper lo hi l from rfl,show v=upper lo hi r from rfl,il.2.2,ir.2.2]
      dsimp only [needs]
      by_cases lt : upper lo hi l < upper lo hi r <;>
        by_cases gt : upper lo hi r < upper lo hi l <;>
        simp [lt,gt] <;> grind
  refine ⟨fun p h => one p h t,?_⟩; constructor
  · rintro ⟨p,ok,e⟩; have c := (one p ok t).2.2.mp e; apply Finset.disjoint_left.mpr
    intro i a b; have h := c.1 i a; have g := c.2 i b; linarith
  · intro dis; let p (i : I) := if i ∈ N.1 then hi else lo
    have ok : legal p := by intro i; dsimp [p]; split_ifs <;> grind
    refine ⟨p,ok,(one p ok t).2.2.mpr ⟨?_,?_⟩⟩
    · intro i m; simp [p,show i ∈ N.1 from m]
    · intro i m; have no : i ∉ N.1 := fun h => Finset.disjoint_left.mp dis h m; simp [p,no]

end SharedBias
