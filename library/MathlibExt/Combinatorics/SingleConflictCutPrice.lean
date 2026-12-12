/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A single conflicting edge and the terminal cut threshold

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. Vadhan formulates the ordinary
unweighted MaxCut problem. This signed weighted single-conflict sensitivity theorem is proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SingleConflictCutPrice
open Finset
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Cost of old edges crossing a flip set.** Relative to a reference coloring
that satisfies every old preference, flipping exactly a set of vertices breaks precisely
the edges with one endpoint inside it. Parallel edges are allowed and counted separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. Vadhan defines the cut of a
vertex set. This boundary accepts arbitrary real edge costs. -/
noncomputable def boundary (ends : E → V × V) (w : E → ℝ) (S : Finset V) :=
  ∑ e,if decide ((ends e).1 ∈ S)=decide ((ends e).2 ∈ S) then 0 else w e

/-- **One contradictory edge has a terminal-cut threshold.** On a finite graph whose old edges have
nonnegative costs, specify the preferred parity of each old edge by a satisfying reference coloring.
Add one edge of nonnegative cost $b$ preferring the opposite of the reference parity between
distinct terminals. The least violated weight over all bit colorings is $\min(b,\lambda)$, where
$\lambda$ is the least old boundary weight separating the terminals. A coloring is optimal exactly
when its flips leave the terminals together with zero old boundary and $b\le\lambda$, or separate
them with boundary $\lambda$ and $\lambda\le b$. Both classes are available at equality; no
uniqueness or positive old weights are required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. Vadhan formulates ordinary
MaxCut. The signed preferences, added conflict and full threshold characterization are proved
here. -/
theorem threshold (ends : E → V × V) (w : E → ℝ) (nn : ∀ e, 0 ≤ w e) (ref : V → Bool)
    (a b : V) (ne : a ≠ b) (price : ℝ) (np : 0 ≤ price) :
    let sep := fun (S : Finset V) ↦ decide (a ∈ S) ≠ decide (b ∈ S)
    let flips := fun (f : V → Bool) ↦ univ.filter (fun i ↦ f i ≠ ref i)
    let parity := fun (f : V → Bool) (i j : V) ↦ xor (f i) (f j)
    let loss := fun f ↦ (∑ e,if parity f (ends e).1 (ends e).2=parity ref (ends e).1 (ends e).2
      then 0 else w e)+(if parity f a b=parity ref a b then price else 0)
    ∃ c : ℝ,IsLeast {x | ∃ S,sep S ∧ boundary ends w S=x} c ∧ 0≤min price c ∧
      IsLeast {x | ∃ f,loss f=x} (min price c) ∧ ∀ f,loss f=min price c ↔
        (¬sep (flips f) ∧ boundary ends w (flips f)=0 ∧ price≤c) ∨
          (sep (flips f) ∧ boundary ends w (flips f)=c ∧ c≤price) := by
  classical
  intro sep flips parity loss
  have pos S : 0≤boundary ends w S := sum_nonneg (fun e _ ↦ by split_ifs <;> simp [nn])
  have non : (univ.filter sep).Nonempty := ⟨{a},mem_filter.mpr ⟨mem_univ _,by simp [sep,ne.symm]⟩⟩
  obtain ⟨best,hb,least⟩ := exists_min_image _ (boundary ends w) non; let c := boundary ends w best
  have minCut S (s : sep S) : c≤boundary ends w S := least S (mem_filter.mpr ⟨mem_univ _,s⟩)
  have toggle S : ∃ f,flips f=S := by
    refine ⟨fun i ↦ xor (ref i) (decide (i ∈ S)),?_⟩; ext i
    simp only [flips,mem_filter,mem_univ,true_and]; by_cases h : i ∈ S <;> cases ref i <;> simp [h]
  have delta f i j : (parity f i j=parity ref i j) ↔
      decide (i ∈ flips f)=decide (j ∈ flips f) := by
    simp only [flips,mem_filter,mem_univ,true_and,parity]; cases f i <;> cases f j <;>
      cases ref i <;> cases ref j <;> decide
  have id f : loss f=boundary ends w (flips f)+(if sep (flips f) then 0 else price) := by
    dsimp only [loss,boundary,sep]; simp_rw [delta]; split_ifs <;> simp_all
  have empty : boundary ends w ∅=0 := by simp [boundary]
  have eqmin f : min price c≤loss f := by
    rw [id]; by_cases s : sep (flips f)
    · rw [ite_eq_left s,add_zero]; exact (min_le_right ..).trans (minCut _ s)
    · rw [ite_eq_right s]; linarith [min_le_left price c,pos (flips f)]
  have root : loss ref=price := by rw [id]; simp [flips,sep,empty]
  obtain ⟨f,hf⟩ := toggle best
  have alt : loss f=c := by rw [id,hf,ite_eq_left (mem_filter.mp hb).2,add_zero]
  refine ⟨c,⟨⟨best,(mem_filter.mp hb).2,rfl⟩,?_⟩,le_min np (pos best),⟨?_,?_⟩,?_⟩
  · rintro x ⟨S,h,rfl⟩; exact minCut S h
  · by_cases h : price≤c
    · exact ⟨ref,root.trans (min_eq_left h).symm⟩
    · exact ⟨f,alt.trans (min_eq_right (le_of_not_ge h)).symm⟩
  · rintro x ⟨h,rfl⟩; exact eqmin h
  · intro g; rw [id]; by_cases s : sep (flips g)
    · simp only [s,ite_true,add_zero,not_true_eq_false,false_and,true_and,false_or]; constructor
      · intro eq; have lb := minCut _ s; have r := min_le_left price c
        have l := min_le_right price c; constructor <;> linarith
      · rintro ⟨eq,h⟩; rw [eq,min_eq_right h]
    · simp only [s,ite_false,not_false_eq_true,true_and,false_and,or_false]; constructor
      · intro eq; have r := min_le_left price c
        have l := min_le_right price c
        have z := pos (flips g); constructor <;> linarith
      · rintro ⟨eq,h⟩; rw [eq,min_eq_left h,zero_add]

end MathlibExt.Combinatorics.SingleConflictCutPrice
