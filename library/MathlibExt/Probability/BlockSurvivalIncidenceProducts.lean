/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Shared point survival in finite set systems

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, intersecting set designs, pp. 73–74; §2.3.1, independent trials, pp. 24–25.
Vadhan asks about small intersections in designs. The block-survival experiment and the
identifiable products by incidence type are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BlockSurvivalIncidenceProducts
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Joint pass probability for a requested collection of named blocks.** Each point
has a set of incident blocks. Points survive independently with retention probabilities
in $(0,1]$. A requested block passes if and only if all its incident points survive.
Unused points need not survive.
A private reporting gate can be represented by a point incident to one block only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, intersecting set designs, pp. 73–74; §2.3.1, independent trials, pp. 24–25.
Vadhan studies intersecting families of blocks. The heterogeneous retention experiment is defined
here. -/
noncomputable def joint {X : Type*} [Fintype X] (L : X → Finset I) (p : X → ℝ) (S : Finset I) :=
  ∏ x,if Disjoint (L x) S then 1 else p x

private noncomputable def group {Z : Type*} [Fintype Z] (K : Z → Finset I) (w : Z → ℝ) T :=
    if T=∅ then 1 else ∏ z ∈ univ.filter (fun z ↦ K z=T),w z

private noncomputable def readout [Fintype I] (g : Finset I → ℝ) (S : Finset I) :=
  ∏ T,if Disjoint T S then 1 else g T

private theorem collect [Fintype I] {Z : Type*} [Fintype Z] (K : Z → Finset I) (w : Z → ℝ) S :
      joint K w S=readout (group K w) S := by
    classical
    dsimp only [joint,readout]; rw [← prod_fiberwise univ K]; apply prod_congr rfl; intro T _
    by_cases skip : Disjoint T S
    · rw [ite_eq_left skip]; apply prod_eq_one; intro z hz; simp [(mem_filter.mp hz).2,skip]
    · rw [ite_eq_right skip]; have ne : T≠∅ := by rintro rfl; simp at skip
      simp only [group,ite_eq_right ne]; apply prod_congr rfl; intro z hz
      simp [(mem_filter.mp hz).2,skip]

private theorem factor {Z : Type*} [Fintype Z] (K : Z → Finset I) (w : Z → ℝ)
    (pw : ∀ x, 0 < w x) T :
      0 < group K w T := by
    dsimp only [group]; split_ifs <;> first | exact zero_lt_one | exact prod_pos fun z _ ↦ pw z

/-- **Joint survival reads identify the product of rates at each nonempty incidence type.**
Allow the two models to have different finite point sets but the same finite block names.
Arbitrary reference factors and positive comparison factors are allowed algebraically;
the probability interpretation requires factors in $[0,1]$.
The full table of joint pass measurements agrees precisely
when the products of rates agree separately for every nonempty set of incident blocks.
In particular, no measurement separates two private factors on the same block or detects
an extra point unused by every block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, intersecting set designs, pp. 73–74; §2.3.1, independent trials, pp. 24–25.
Vadhan asks for set designs with controlled intersections. The exact identifiability criterion
for heterogeneous shared survival factors is proved here. -/
theorem fibers [Finite I] {X Y : Type*} [Fintype X] [Fintype Y]
    (L : X → Finset I) (M : Y → Finset I)
    (p : X → ℝ) (q : Y → ℝ) (good : ∀ y, 0 < q y) :
    joint L p=joint M q ↔ ∀ T : Finset I,T.Nonempty →
      (∏ x ∈ univ.filter (fun x ↦ L x=T),p x)=∏ y ∈ univ.filter (fun y ↦ M y=T),q y := by
  classical
  let _ := Fintype.ofFinite I
  let g := group L p; let h := group M q
  have cumulative (v : Finset I → ℝ) (empty : v ∅=1) (S : Finset I) :
      (∏ T ∈ S.powerset,v T)*readout v Sᶜ=readout v univ := by
    have pref : (∏ T ∈ S.powerset,v T)=∏ T : Finset I,if T⊆S then v T else 1 := by
      rw [← prod_filter]; congr 1; ext T; simp [mem_powerset]
    rw [pref]; dsimp only [readout]; rw [← prod_mul_distrib]; apply prod_congr rfl; intro T _
    have swap : Disjoint T Sᶜ ↔ T⊆S := by simp [Finset.disjoint_left,Finset.subset_iff]
    by_cases emp : T=∅
    · subst T; simp [empty]
    · have visible : ¬Disjoint T univ := by
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr emp
        exact fun h ↦ Finset.disjoint_left.mp h hx (mem_univ x)
      rw [ite_eq_right visible]; by_cases inside : T⊆S
      · simp [inside,swap.mpr inside]
      · have no : ¬Disjoint T Sᶜ := fun e ↦ inside (swap.mp e)
        simp [inside,no]
  have ge : g ∅=1 := by simp [g,group]
  have he : h ∅=1 := by simp [h,group]
  constructor
  · intro eq; have obs S : readout g S=readout h S :=
      (collect L p S).symm.trans ((congrFun eq S).trans (collect M q S))
    have all (S : Finset I) : (∏ T ∈ S.powerset,g T)=∏ T ∈ S.powerset,h T := by
      have a := cumulative g ge S; have b := cumulative h he S; rw [obs,obs] at a
      have nz : readout h Sᶜ ≠ 0 := by
        dsimp only [readout]; apply (prod_pos _).ne'; intro T _; split_ifs
        · exact zero_lt_one
        · exact factor M q good T
      exact mul_right_cancel₀ nz (a.trans b.symm)
    have eqg T : g T=h T := by
      induction T using Finset.strongInductionOn
      rename_i T ih
      have e := all T; have mem : T∈T.powerset := mem_powerset.mpr Subset.rfl
      rw [← prod_erase_mul _ _ mem,← prod_erase_mul _ _ mem] at e
      have tail : (∏ U ∈ T.powerset.erase T,g U)=∏ U ∈ T.powerset.erase T,h U := by
        apply prod_congr rfl; intro U hu; obtain ⟨ne,sub⟩ := mem_erase.mp hu
        exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub,ne⟩)
      rw [tail] at e; exact mul_left_cancel₀ (prod_pos fun U _ ↦ factor M q good U).ne' e
    intro T nz; simpa [g,h,group,nz.ne_empty] using eqg T
  · intro same; funext S; rw [collect,collect]; dsimp only [readout]
    apply prod_congr rfl; intro T _
    rcases T.eq_empty_or_nonempty with rfl|nz
    · simp
    · simp only [group,ite_eq_right nz.ne_empty]; rw [same T nz]

end MathlibExt.Probability.BlockSurvivalIncidenceProducts
